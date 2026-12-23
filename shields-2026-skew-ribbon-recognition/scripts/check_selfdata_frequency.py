"""SelfData L s t asks for betaX(J*) = betaX(J), betaY(J*) = betaY(J), s + t = v, for the finer J.
For the profile (xi, zeta) of J with span N, the half-turn has xi* = {N - z}, zeta* = {N - x}.
Enumerate connected profiles and count those with xi* = xi and zeta* = zeta (J equal to J*).
Asserts that both self-reflecting and non-self-reflecting connected finers exist, so SelfData is
a condition on J, not a consequence of any hypothesis that does not mention J's symmetry."""
import itertools

def profiles(n, N):
    for xr in itertools.combinations(range(N - 1, 0, -1), n - 1):
        xi = (N,) + xr
        for zr in itertools.combinations(range(N - 1, 0, -1), n - 1):
            ze = zr + (0,)
            if all(xi[i] > ze[i] for i in range(n)) and all(ze[i] <= xi[i + 1] for i in range(n - 1)):
                yield xi, ze

tot = selfn = 0
ex_non = ex_self = None
for n in (2, 3, 4):
    for N in range(3, 11):
        for xi, ze in profiles(n, N):
            tot += 1
            xs = tuple(sorted((N - z for z in ze), reverse=True))
            zs = tuple(sorted((N - x for x in xi), reverse=True))
            if xs == xi and zs == ze:
                selfn += 1
                ex_self = ex_self or (xi, ze)
            else:
                ex_non = ex_non or (xi, ze)
print("connected profiles:", tot, "self-reflecting:", selfn)
print("self example:", ex_self, "non-self example:", ex_non)
assert ex_self is not None and ex_non is not None and selfn < tot
