"""For the coequal, non-half-turn pairs of at most 11 cells (the pairs of check_coarse_H.py), is the
all-J cutoff-two family allJ_2 of the pair nonzero, and are H_1, H_2 nonzero?  Evaluated at generic
points (R_0 = 1, all other letters random mod 2^61 - 1) and at points of e = 0.
Here J_2 is the family of Endpoints/AllJ.lean, -sum_{k>=2} sum_j dA(j,k) R_{j-k+1}, whose sum
includes the letter R_0.  It is NOT the Lean cutoff-two current of a landing (`jacobiForm ... 2`,
`currentPoly`), which multiplies by the returned letters R_l, l >= 1, only: `LandingFirstSplice L mu`
forces that current, not allJ_2, to be nonzero (`landing_J2_ne_zero_of_firstSplice`), and
`check_nonhalf_first_splice.py` shows it holds on the four pairs below with allJ_2 = 0.
`LandingHNonzero` needs only some H_a != 0."""
import sys
src = open(__file__.replace("check_firstsplice_nonhalf.py", "check_coarse_H.py")).read()
head = src.split("bad = []")[0]
sys.argv = ["x", "11"]
exec(head)


def fam(a, b, M, R, L, aa):
    xa, za = beta(list(a[0]), list(a[1]))
    xb, zb = beta(list(b[0]), list(b[1]))
    ma, mb = cmat(xa, za, R), cmat(xb, zb, R)
    tot = 0
    for k in range(aa, M + 1):
        for j in range(0, M + 1):
            d = (absadj(xa, za, ma, j, k) - absadj(xb, zb, mb, j, k)) % P
            idx = j - k + aa - 1
            if d and idx >= 0:
                tot += d * L[idx]
    return (-tot) % P


nonhalf = [(a, b) for a, b in pairs if b != half(a)]
j2zero = []
for a, b in nonhalf:
    M = beta(list(a[0]), list(a[1]))[0][0]
    res = {}
    for name, mk in (("generic", None), ("e0", 1)):
        vals = {"J2": 0, "H1": 0, "H2": 0}
        for _ in range(3):
            if mk is None:
                R = [1] + [random.randrange(1, P) for _ in range(3 * M)]
            else:
                R = point_on_e0(*beta(list(a[0]), list(a[1])), M)
                R[0] = R[0]
            U = [inv(R[0])]
            for n in range(1, 3 * M):
                U.append(-inv(R[0]) * sum(R[i] * U[n - i] for i in range(1, n + 1)) % P)
            vals["J2"] |= fam(a, b, M, R, R, 2)
            vals["H1"] |= fam(a, b, M, R, U, 1)
            vals["H2"] |= fam(a, b, M, R, U, 2)
        res[name] = {k: bool(v) for k, v in vals.items()}
    if not res["generic"]["J2"] or not res["e0"]["J2"]:
        j2zero.append((a, b, res))
    assert res["e0"]["H1"] or res["e0"]["H2"], (a, b)
print("non-half pairs:", len(nonhalf))
print("non-half pairs with J_2 = 0 (generic or on e=0):", len(j2zero))
for a, b, res in j2zero:
    print(a, b, res)
