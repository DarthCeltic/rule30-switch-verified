# m4 / d7 — Source-artifact provenance and formal claim ledger

Status: complete for direction d7. Compiled Lean file: `ArtifactAudit.lean`
(zero `sorry`; every theorem's `#print axioms` is in `lean_output.txt`).
Independent Python reproduction: `audit_artifacts.py` + `bitplane_lib.py`,
output in `audit_output.txt`. All tests below ran and passed.

## 1. Artifact inventory and provenance

Source artifacts (only files in `attachments/audit-and-formally-verify-ugn7/`):

- `GENERALIZATION.json` (60,981 bytes), SHA-256 `76017aa8d11c14623c1c0010a405d062cc36f6535f77879c3bed4e9ce74e3e21`
- `GENERALIZATION.md` (7,396 bytes), SHA-256 `8aa1252e1fae1fbf717c940a44e1974cdd9410f31bcc27b71012cdf0ff37b639`

Top-level JSON keys: `cross_check`, `protocol`, `q001_extremal_triangles`,
`q001_s1_two_window_graph`, `q001_s2_graph`, `q001_s2_width_sweep`,
`word_results`. `protocol` is `"finite subgoal-selection diagnostic only"`.

**Missing from the artifacts (claim-provenance finding).** Claims 1–4 of the
prompt are not in either artifact: full-text search finds no occurrence of
`339/250`, `M_{w`, `M[50`, `switch`, `impedance`, `Law 1`, `Law 2`, rules
`90/150/210`, `50/37`, or the entropy constants. The JSON/MD contain only
(a) period-word 01/011 projection vs black-phase finite width sweeps, and
(b) Q001 S1/S2 finite projected graph and width diagnostics. Hence Claims 1–4
cannot be cited to these artifacts; they are external claims whose audit is
handled by d1/d2/d4. The prompt's Claim 5 infinite-orbit assertion is also
absent. The MD explicitly disclaims it: the S2 self-loop is "not an infinite
ray or a finite-support survivor", the SCC is "a limitation of the projected
proof, not a global counterexample", and "no invariant proving when the finite
outer tail must break it has been found". `protocol` also restricts the source
to a finite diagnostic. The source does **not** claim Q1 solved.

Provenance gaps: `generalization.py`, `RESULTS.json`, and the announced
canonical digest (`d298276d...`) are not present, so the MD's `--write` /
`--verify` replay, the runtime/RAM figures, the MathCase registry lookup, the
`q001_r68_width_rows_matched` flag, and `r68_source_results_sha256` cannot be
independently verified. They are self-reported metadata only. Everything
stored numerically in the JSON was reproduced (below).

## 2. Independent reproduction of every stored number (PASS)

Run `python3 audit_artifacts.py` (about 6 s). It reconstructs bitplanes and
finite cones from Rule 30 `F(l,c,r)=l XOR (c OR r)` with bit 0 = nearest to
center (W1/E1), strings displayed nearest-to-farthest.

- **Word `01`** (P=2): all 2^4=16 radius-2 cones; projection states
  `{10(1),01(2)}` and exact east extensions reproduced; black-phase set is
  identical. All 24 width rows R=1..24 reproduced exactly (first-failure
  block, phase, survivor count, witness, and exact survivor-set equality
  between projection and black screen); maximum failure block 21; no censor.
- **Word `011`** (P=3): all 2^6=64 radius-3 cones; projection states
  `{000(0),111(7)}`, east extensions exact, black-phase set identical. All 24
  width rows R=1..24 reproduced exactly; maximum failure block 12.
- **S1 two-window graph**: radius-7 paired cones, center trace `00100100`
  (t=0..7), 128 of 16,384 cones; 4 states, 8 edges, every minimal assignment
  index and summary SCC matches JSON. SCCs: `{0011(12),0111(14)}` and
  `{0110(6),1101(11)}`.
- **S2 graph**: radius-10 paired cones, center trace `00100100100` (t=0..10),
  1024 of 1,048,576 cones; 8 states, all 14 edges and minimal assignment
  indices match JSON exactly. The witness edge 0111110→0111110 with west mask
  318, east mask 4, assignment 4414=4*1024+318, scalar center trace and t=3
  state replay exactly. All four SCCs reproduced: cyclic
  `{0011000(12),0011111(124),0111001(78),0111110(62)}` (closed sink) and
  cyclic `{0110011(102),1101001(75)}` (with exits), plus two transient
  singletons `1101000(11)`, `1101111(123)` which feed into SCC1.
- **S2 width sweep**: all R=1..24 first-failure blocks and complete survivor
  lists match; max failure block 9 at R=16 and R=22; R=24 fails at block 9 with
  {9481958,15026278,16672870}.
- **S1 width R=16..24 and R24 triangles**: all first-failure blocks, survivor
  masks, `highest_mask`, `W1_outward` survivor strings and trajectories match.
  R=24 fails at block 13 with the four listed masks. All four R24 survivors
  enter the SCC2 cycle `0110011 <-> 1101001` at block 5, stay through block 11,
  show prefix `1101100` outside S2 at block 12, and 4-bit prefix `0001`
  outside S1 at block 13. Every one of the 160 triangle rows t=0..39 matches.
- The MD tables (24 word rows + 9 R16..24 rows) match the JSON verbatim.

## 3. Claim 5 audit, counterexample, repair, and positive lifting result

All statements below are checked in `ArtifactAudit.lean` (axioms are only
`propext`, `Classical.choice`, `Quot.sound`; many theorems depend on no
axioms at all). State codes: bit `i` = W_{i+1} spatial (bit 0 = W1), so the
displayed nearest-to-farthest string is the bit sequence from low to high.

1. **Pointwise "SCC1 iff W1(3m)=0 ∧ W1(3m+2)=1" is false.**
   In SCC2, state `0110011` (code 102) has forced temporal W1 triple
   `011` under center phases `0,0,1`, so it satisfies the condition, yet it is
   not in SCC1. State `1101001` (code 75) has triple `101` and fails. All four
   SCC1 states satisfy the condition. In fact on all eight S2 states,
   `condW1 s = true` is equivalent to `bit s 0 = false` (i.e. W1(3m)=0);
   the second conjunct W1(3m+2)=1 is redundant whenever W1(3m)=0. If read
   spatially as W1=bit0 and W3=bit2, the same extra state 0110011 satisfies
   (0,1), so that reading is also not an iff. Lean:
   `pointwise_scc1_iff_counterexample`, `condW1_iff_zero_on_s2`,
   `scc2_condition_alternates`.
2. **Repair with a quantifier.** For an infinite path in the S2 graph that
   eventually stays in a cyclic SCC: SCC1 satisfies the condition at every
   block, while SCC2 alternates 102/75, so the condition fails at every other
   block. Thus "eventually in SCC1" is equivalent to "the condition holds at
   every sufficiently large aligned block" (not just eventually once), for
   projected infinite paths. Also SCC2 is not closed: it has exits to
   1101000/1101111 which lead to SCC1; "stays forever in SCC2" is an extra
   assumption, not a consequence of being in SCC2.
3. **Conditional period-6 forcing is true (for projected alternating paths).**
   State 102 gives temporal triple 011; state 75 gives 101. Alternating the
   two gives `011101` or its cyclic shift `101011`, primitive period 6. Lean:
   `scc2_temporal_triples`, `scc2_forces_period6_words`.
4. **New positive result: the SCC2 cycle lifts to an infinite west half-line.**
   Starting from center `cPat` = `001` periodic and W1 `w1Pat` = `011101`
   periodic, recursively solving
   `W_{i+1}(t) = W_i(t+1) XOR (W_i(t) OR W_{i-1}(t))` gives a well-defined
   temporally 6-periodic west profile for all positions i≥1. It satisfies the
   Rule 30 west recurrence at every i≥1 (Lean `scc2_west_lift_rule30`), its
   7-bit spatial profiles at block times 0 and 3 are exactly 102 (`0110011`)
   and 75 (`1101001`) (`scc2_west_lift_block_states`), and the center local
   equation has an E1 witness (`scc2_west_lift_center_local`). Thus the SCC2
   cycle is not merely independent local edge witnesses on the west side.
   The remaining unproved step is a full east half-line / global two-sided
   orbit; the artifacts do not supply it. (Auxiliary finite exploration found
   no temporally 6-periodic east completion and no small temporally periodic
   full ring orbit in SCC2; these are finite negative checks, not a proof of
   nonexistence.)
5. **Explicit actual SCC1 orbit for center `(001)^∞`.** The 12-bit spatially
   periodic row `001001111100` (bit 0 = center, integer 996) satisfies
   Rule 30 on the 12-cycle for three steps 996→1086→3651→996 (Lean
   `actual_orbit_ring12_scc1`). Its center column is `001` forever; its aligned
   7-bit west profile is `0011111` (code 124) in SCC1. This confirms the SCC1
   branch is realized by a genuine two-sided spatially bi-infinite orbit,
   while the SCC2 branch remains open at the level of full two-sided lifts.

## 4. Bottom line / open gap

The source artifacts are internally consistent and all finite stored numbers
reproduce exactly, but they prove only finite-width/projected diagnostics.
They do not contain Claims 1–4 or any infinite-orbit theorem, and the MD says
so explicitly. The prompt's pointwise SCC1 iff condition is refuted by
0110011; its corrected version needs an "all sufficiently large blocks"
quantifier and still applies only to projected paths. The period-6 W1
consequence for SCC2 is correct conditionally, and the SCC2 cycle has now been
lifted to an infinite west half-line, but the east/global two-sided lift (and
all statements needed for Q1) remains unproved. Nothing here solves or claims
to solve Wolfram Rule 30 Problem 1.
