#!/usr/bin/env python3
"""Exact finite cross-check of the Lean-proved tighter base 88/65."""
from fractions import Fraction as Q
r=Q(88,65)
claimed=Q(339,250)
assert r < claimed
for b in range(1,40):
    for w in range(1,200):
        M=((1,w),(1,w-1)) if b==1 else ((w+1,0),(w,0))
        lhs=(M[0][0]*50+M[0][1]*37,M[1][0]*50+M[1][1]*37)
        for i,v in enumerate((50,37)):
            assert lhs[i] <= r**(w+b)*v,(w,b,i)
print('PASS: M_(w,b) [50,37] <= (88/65)^(w+b) [50,37] for w<200,b<40')
print('general all-w,b induction certificate: results/lean/TighterBound.lean')
