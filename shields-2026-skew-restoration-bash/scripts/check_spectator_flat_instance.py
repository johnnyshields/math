"""Spectator flatness of a monic response on the smallest row mark (an instance test).

The mark `rowInnerThree` has period `p = 2`, width `w = 1`, so its row probes are the rows
`(2m + 1)` and its coarse images are `y_m = A^(m-1) h_(2m+1)` with `A` a polynomial in the lower
letters.  Take the selected prime of the row `(2)`, so `top = 2` and the residue sets `h_2 = 0`;
the raws above the span are `h_3, h_4, h_5`.  With `M0 = 2`, a derivation `D = a d_3 + b d_4 + c d_5`
fixes `y_1, y_2` exactly when `a = c = 0`, so `SpectatorFlat` of `x = S / (d S / d h_5)` for a
numerator `S` of top 5 says `d_4 x = 0`.  The monic response of the row probe `(5)` is flat; that of
the hook `(4, 1)` is not.

Paper section: `rs:packed-intervals`, "Select one maximal class and earn only the needed projections" (the coarse-only quotient through the spectator-flat numerator).
Evidence only; no Lean data is read.
"""
import sympy as sp

h = {i: sp.Symbol(f'h{i}') for i in range(0, 7)}
h[0] = sp.Integer(1)

def residue(e):
    return sp.expand(e.subs(h[2], 0)) if hasattr(e, 'subs') else e

def jacobi_trudi(shape):
    n = len(shape)
    M = sp.Matrix(n, n, lambda i, j: h.get(shape[i] - i + j, 0) if shape[i] - i + j >= 0 else 0)
    return sp.expand(M.det())

def monic_response(S):
    return sp.simplify(residue(S) / residue(sp.diff(S, h[5])))

row5 = jacobi_trudi([5])
hook41 = jacobi_trudi([4, 1])
x5 = monic_response(row5)
x41 = monic_response(hook41)
assert sp.simplify(sp.diff(x5, h[4])) == 0          # the row probe is flat
assert sp.simplify(sp.diff(x41, h[4]) + h[1]) == 0   # d_4 x = -h_1 for the hook
assert sp.diff(x41, h[4]) != 0                       # so the hook is not flat
print('row (5): d_4 x =', sp.diff(x5, h[4]), '; hook (4,1): d_4 x =', sp.diff(x41, h[4]))
print('PASS')
