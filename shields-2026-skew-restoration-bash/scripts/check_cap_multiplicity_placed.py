"""The multiplicity of a prime in an actual cap equals its placed count in the cap window.

For a connected whole with a true square cut before `w + 1`, the actual cap of the read is the
board of its proper flags below the cut (no column is replaced).  Its Jacobi--Trudi determinant is
the product of the Schur functions of the interior components lying below the cut, each irreducible,
so the number of irreducible factors of the determinant (with multiplicity) is the number of
interior components whose diagonals lie wholly below `w + 1`, that is, the number of placed copies of
the component's prime in the cap window.

For every connected inner shape of at most `MAX_E` cells, every legal mark of width at least two,
every connected outer shape of two or three cells with span at least two, and both readings (the
composite and its half-turn) having the square cut, the script builds the cap board from the
closed row and column words, factors its determinant in the independent letters `h_1, ..., h_w`,
and requires the number of nonconstant irreducible factors with multiplicity to equal the number
of interior components below the cut.

Paper section: `rs:two-window-cutoff` (the two cap counts `r_-`, `r_+` of the mate, "by the complete
paired cap determinant product").  Evidence for the searched range only: the multiplicities
occurring are 0 and 1.  No Lean data is read.
"""
import sys
import sympy as sp
from check_slot_residual_cut import shapes, marks, compose, norm, shift, diag, bits, span, endpoints

def rotate(S):
    return norm(frozenset((-i, -j) for i, j in S))

def content(x): return x[1]-x[0]

def words(S):
    """X_k, Y_k for 0<=k<=span: row/column flag memberships, via the diagonal bits."""
    A, B = bits(S)          # A_k = lo_{k-1}-lo_k, B_k = hi_{k-1}-hi_k  (k = 1..span-1)
    N = span(S)
    X = {k: B[k] for k in range(1, N)}
    Y = {k: A[k] for k in range(1, N)}
    return N, X, Y

def cap_det(S, w):
    N, X, Y = words(S)
    # height check: sum_{k<=w} (Y_k - X_k) + 1 == 1  (Y_0 = 1, X_0 = 0)
    h = 1 + sum(Y[k] - X[k] for k in range(1, w+1))
    if h != 1: return None
    R = [k for k in range(1, w+1) if X[k]]
    C = [k for k in range(1, w+1) if Y[k]]
    if len(R) != len(C): return None
    hs = sp.symbols('h1:%d' % (w+2))
    def hh(k):
        if k < 0: return 0
        if k == 0: return 1
        return hs[k-1]
    M = sp.Matrix(len(R), len(C), lambda i, j: hh(R[i]-C[j]))
    return sp.expand(M.det()) if len(R) else sp.Integer(1)

def nfactors(p):
    if p == 1: return 0
    c, fl = sp.factor_list(p)
    return sum(m for f, m in fl if sp.Poly(f).total_degree() > 0)

def placed_count(S, w):
    off = min(content(x) for x in S)
    n = 0
    inter = {x for x in S if (x[0]+1, x[1]+1) in S}
    seen = set(); k = 0
    for x in sorted(inter):
        if x in seen: continue
        comp = {x}; todo = [x]; seen.add(x)
        for (i, j) in todo:
            for q in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
                if q in inter and q not in seen:
                    seen.add(q); comp.add(q); todo.append(q)
        c0 = min(content(y) for y in comp) - off
        c1 = max(content(y) for y in comp) - off
        if c1 + 1 <= w: k += 1
    return k

bad = 0; tot = 0; examples = []
from collections import Counter
dist = Counter()
MAX_E = 8
for n in range(2, MAX_E+1):
    for E in shapes(n):
        for m in marks(E):
            if m.w < 2: continue
            for dn in (2, 3):
                for D in shapes(dn):
                    if span(D) < 2: continue
                    F = compose(D, m)
                    for S, name in ((F, 'F'), (rotate(F), 'rotF')):
                        w = m.w
                        det = cap_det(S, w)
                        if det is None: continue
                        r = nfactors(det); pc = placed_count(S, w)
                        tot += 1
                        dist[(r, pc)] += 1
                        if r != pc:
                            bad += 1
                            if len(examples) < 5:
                                examples.append((sorted(E), m.p, m.w, m.case, sorted(D), name, r, pc))
assert bad == 0, examples
assert tot >= 100 and any(r > 0 for r, _ in dist), dist
print(tot, 'cap boards; (multiplicity, placed count) occurrences', sorted(dist.items()))
print('PASS')
