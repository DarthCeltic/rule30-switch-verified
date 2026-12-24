#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs python_outputs
rm -f lean/*.olean
# Dependencies precede importers.  Build every module afresh, with the same
# autoImplicit setting used by Prove2Me, rather than relying on cached oleans.
modules=(
  RuleComparison RuleCounts
  Claim1 Claim2 Claim3 TighterBound Claim3Wrapper
  ArtifactAudit Claim3All Claim4Audit Claim5 Claim5Ring
  EntropyGap Gap Q1SeedAudit Rule30Orbits Rule30Periodic
  SeamAudit SeamRealizability
)
declare -A seen=()
for base in "${modules[@]}"; do
  echo "LEAN $base"
  seen[$base]=1
  (cd lean && LEAN_PATH=.:${LEAN_PATH:-} lean -DautoImplicit=false \
    -o "$base.olean" "$base.lean") > "logs/${base}.axioms.txt" 2>&1
done
for f in lean/*.lean; do
  base=$(basename "$f" .lean)
  if [[ -z "${seen[$base]+present}" ]]; then
    echo "ERROR: $base is missing from the explicit module build order" >&2
    exit 1
  fi
done
run_py() {
  local script=$1 name=$2
  echo "PYTHON $name"
  (cd python_outputs && python3 "../python/$script") > "logs/${name}.txt" 2>&1
}
run_py claim1_check.py claim1
run_py audit_claims12.py seam
run_py seam_realizability.py realizability
run_py claim3_checks.py claim3
run_py tighter_bound.py tighter_bound
run_py claim3_audit.py claim3_independent
run_py audit_claim4.py claim4
run_py audit_rules.py claim4_independent
run_py audit_full_cones.py claim4_parity
run_py audit_generalization.py generalization
run_py small_scalar_audit.py claim5_scalar
echo "CPP claim5_s2"
(cd python_outputs && g++ -O3 -std=c++17 -Wall -Wextra -pedantic ../python/s2_scalar_audit.cpp -o s2_scalar_audit && ./s2_scalar_audit) > logs/claim5_s2.txt 2>&1
run_py verify_periodic.py periodic_orbits
run_py audit_artifacts.py artifacts
run_py entropy_gap_checks.py entropy_gap
run_py temporal_orbits_check.py temporal_orbits
python3 - <<'PY'
from pathlib import Path
import re
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
count = 0
for path in Path('logs').glob('*.axioms.txt'):
    text = path.read_text()
    assert 'sorryAx' not in text and 'ofReduceBool' not in text, path
    for line in text.splitlines():
        if 'depends on axioms:' in line:
            payload = line.split('depends on axioms:', 1)[1].strip()
            names = re.findall(r'[A-Za-z][A-Za-z0-9_.]*', payload)
            assert set(names) <= allowed, (path, line)
            count += 1
        elif 'does not depend on any axioms' in line:
            count += 1
for path in Path('lean').glob('*.lean'):
    text = path.read_text()
    assert not re.search(r'(?m)^\s*(axiom|sorry|admit)\b', text), path
    assert not re.search(r'(:=|\bby)\s*native_decide\b', text), path
    assert 'debug.skipKernelTC' not in text and 'sorryAx' not in text, path
    declarations = re.findall(r'(?m)^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma)\s+([A-Za-z0-9_\'.]+)', text)
    for name in declarations:
        assert re.search(r'(?m)^#print\s+axioms\s+(?:[A-Za-z0-9_]+\.)*' + re.escape(name) + r'\s*$', text), (path, name)
print(f'PASS: {count} axiom reports contain only standard axioms; every declaration is printed; no proof placeholders or native_decide')
PY
echo 'ALL VERIFICATION CHECKS PASSED'
