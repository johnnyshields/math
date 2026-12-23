r"""The Wronskian of the local mark (rt:mark-wronskian, proof of rt:principal-star).

For marked cuts Bp, Cp (equal size, inside [1, v] and [0, v]), phases s, t with s not in Bp,
t not in Cp, v the largest row label (v in Bp + {s}) and 0 in Cp + {t}, over symbolic letters
h_1, h_2, ... (h_0 = 1, h_n = 0 for n < 0), the script asserts, in the ascending convention of
the Lean file `SourceReductionStarMark.lean`:

* A and B are affine in h_v, so the Wronskian W = B dA - A dB omits h_v;
* B dA - A dB = eps B^2 L_W R_W, where B = det JT(Bp, Cp), A = det JT(Bp + s, Cp + t),
  eps = (-1)^(#{b in Bp: b < s} + #{c in Cp: c < t}), and L_W, R_W are the coordinates at the
  labels v and 0 of the full one-port null row (-l N^-1, 1) and column (-N^-1 u, 1)^T.
"""
import itertools

from sympy import Matrix, Symbol, diff, expand, simplify

V = 4
H = {n: Symbol(f'h{n}') for n in range(1, V + 1)}


def h(n):
    if n < 0:
        return 0
    if n == 0:
        return 1
    return H[n]


def run(Bp, Cp, s, t):
    k = len(Bp)
    N = Matrix(k, k, lambda i, j: h(Bp[i] - Cp[j])) if k else Matrix(0, 0, [])
    u = Matrix(k, 1, lambda i, _: h(Bp[i] - t))
    ll = Matrix(1, k, lambda _, j: h(s - Cp[j]))
    rows = sorted(Bp + [s])
    cols = sorted(Cp + [t])
    A = Matrix(k + 1, k + 1, lambda i, j: h(rows[i] - cols[j])).det()
    B = N.det() if k else 1
    dA, dB = diff(A, H[V]), diff(B, H[V])
    assert expand(diff(A, H[V], 2)) == 0 and expand(diff(B, H[V], 2)) == 0
    W = expand(B * dA - A * dB)
    assert diff(W, H[V]) == 0
    eps = (-1) ** (sum(1 for b in Bp if b < s) + sum(1 for c in Cp if c < t))
    Ninv = N.inv() if k else Matrix(0, 0, [])
    Vrow = (-(ll * Ninv)) if k else Matrix(1, 0, [])
    Ucol = (-(Ninv * u)) if k else Matrix(0, 1, [])
    if s == V:
        LW = 1
    else:
        LW = Vrow[0, Bp.index(V)]
    if t == 0:
        RW = 1
    else:
        RW = Ucol[Cp.index(0), 0]
    assert simplify(W - eps * B**2 * LW * RW) == 0, (Bp, Cp, s, t)


def main():
    count = 0
    for k in range(0, 3):
        for Bp in itertools.combinations(range(1, V + 1), k):
            for Cp in itertools.combinations(range(0, V + 1), k):
                for s in range(0, V + 1):
                    for t in range(0, V + 1):
                        if s in Bp or t in Cp:
                            continue
                        if not (V in Bp or s == V) or not (0 in Cp or t == 0):
                            continue
                        Bl, Cl = list(Bp), list(Cp)
                        if k and Matrix(k, k, lambda i, j: h(Bl[i] - Cl[j])).det() == 0:
                            continue
                        run(Bl, Cl, s, t)
                        count += 1
    assert count > 20
    print(f'{count} cases PASS')


if __name__ == '__main__':
    main()
