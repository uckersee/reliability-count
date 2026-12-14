"""Exact values of the disconnection probability 1 - R(q) from the counts in the Lean files.
Usage: python3 scripts/eval_poly.py [q ...]     (q as fractions or decimals, default 1/100 1/10)"""
import sys
from fractions import Fraction
from independent_count import ints, read

pc = ints(read('ReliabilityCount/Petersen/Count.lean', 'def petCounts', 'theorem petersen10_adj_petL'))
ic = ints(read('ReliabilityCount/Icosidodecahedron/Count.lean', 'def icoCounts', 'theorem icosidodecahedron_adj_icoFL'))


def R(c, q):
    m = len(c) - 1
    return sum(Fraction(ck) * (1 - q) ** k * q ** (m - k) for k, ck in enumerate(c))


for a in (sys.argv[1:] or ['1/100', '1/10']):
    q = Fraction(a)
    print(f'q = {a}:  Petersen 1 - R = {float(1 - R(pc, q)):.6e},  icosidodecahedral 1 - R = {float(1 - R(ic, q)):.6e}')
