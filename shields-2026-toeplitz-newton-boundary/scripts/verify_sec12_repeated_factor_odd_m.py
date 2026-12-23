"""Check the odd-m rank-(m-1) clause of Theorem \\ref{thm:repeated-factor}.

The text asserts that for even m the rank-1 and rank-(m-1) profiles agree, while
for odd m the rank-(m-1) profile is Phi_m(-lambda/K_+), so its zeros sit at
lambda = -K_+ w_{m,j} < 0.  Both halves are checked directly from the Hankel form
of \\eqref{eq:Jk-Newton} at K_+ = 1, for one odd and one even m.
"""
import mpmath as mp

mp.mp.dps = 50
NTERMS = 300
FAILURES = []


def check(name, ok, detail=""):
    print(("PASS  " if ok else "FAIL  ") + name + ("" if ok else f"   {detail}"))
    if not ok:
        FAILURES.append(name)


def L(m, j, lam):
    """(1/2 pi i) oint z^j e^z / (z^m + lam) dz, by the descending expansion."""
    return mp.fsum([(-mp.mpf(lam)) ** i * mp.rgamma(m * (i + 1) - j)
                    for i in range(NTERMS)])


def Jk(m, k, lam):
    return mp.det(mp.matrix([[L(m, s + t, lam) for t in range(k)]
                             for s in range(k)]))


def prof(m, k, lam):
    return Jk(m, k, lam) / Jk(m, k, mp.mpf(0))


def Phi(m, u):
    return mp.gamma(m) * mp.fsum(
        [(-mp.mpf(u)) ** i * mp.rgamma(m * i + m) for i in range(NTERMS)])


for m, sign in ((3, -1), (5, -1), (4, +1), (6, +1)):
    print(f"\nm = {m}   (-1)^m = {sign:+d}")
    bad = []
    for lam in ["0.5", "3", "12", "40"]:
        got = prof(m, m - 1, mp.mpf(lam))
        want = Phi(m, sign * mp.mpf(lam))
        if abs(got - want) > mp.mpf("1e-25"):
            bad.append(f"lam={lam}: J_{m-1}={mp.nstr(got, 10)} vs "
                       f"Phi_{m}({sign * mp.mpf(lam)})={mp.nstr(want, 10)}")
    check(f"  J_{{{m-1}}} = Phi_{m}({'-' if sign < 0 else ''}lambda)", not bad,
          "; ".join(bad[:2]))

# odd m: no zero of the rank-(m-1) profile at positive lambda, and one at the
# reflection of w_{m,1}
for m in (3, 5):
    w1 = mp.findroot(lambda u: Phi(m, u), mp.mpf(m) ** m * 3)
    check(f"  m={m}: w_{{{m},1}} = {mp.nstr(w1, 8)} > 0", w1 > 0)
    check(f"  m={m}: J_{{{m-1}}} vanishes at lambda = -w_{{{m},1}} < 0",
          abs(prof(m, m - 1, -w1)) < mp.mpf("1e-25"),
          f"value {mp.nstr(prof(m, m - 1, -w1), 6)}")
    pos = [prof(m, m - 1, mp.mpf(i) * w1 / 8) for i in range(1, 9)]
    check(f"  m={m}: J_{{{m-1}}} stays positive on 0 < lambda <= w_{{{m},1}}",
          all(v > 0 for v in pos), f"{[mp.nstr(v, 6) for v in pos]}")

print()
if FAILURES:
    print(f"{len(FAILURES)} FAILURE(S): {FAILURES}")
    raise SystemExit(1)
print("ALL CHECKS PASS")
