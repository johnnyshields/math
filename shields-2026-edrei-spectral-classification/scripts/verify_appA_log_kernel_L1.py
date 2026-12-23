#!/usr/bin/env python3
"""Lemma lem:app-log-kernel and eq:app-potential-L1, through the imaginary-slice bound.

The manuscript proves the lemma from local integrability of log|z| and L^1 translation
continuity.  Both follow from a single pointwise inequality that trades the two-dimensional
logarithmic singularity for a one-dimensional one along the imaginary axis:

    |log|z - p||  <=  |log(Im z - Im p)| + |log R|        whenever |z - p| <= R, Im z != Im p.

The parameter runs along the real axis, so Im p = 0 and the right-hand side does not mention p:
one dominating function serves the whole of [0,1].  That is what turns the continuity of
p -> log|. - p| into L^1(Q) into dominated convergence, and eq:app-potential-L1 into dominated
convergence in z rather than a Bochner integral of an L^1(Q)-valued curve.

Checked here:

  1. the slice bound on a sweep of (z, p, R), and that its conclusion fails once the hypothesis
     |z - p| <= R is dropped, so the hypothesis is load-bearing;
  2. that the dominating function is uniform in p over [0,1] at every point of a compact Q
     straddling the segment;
  3. finiteness of the dominating integral over Q, by two routes;
  4. the closed form of the uniform-measure potential, against quadrature of its defining
     integral;
  5. the first assertion of lem:app-log-kernel, as decay of the L^1(Q) distance between kernels
     at nearby parameters;
  6. eq:app-potential-L1, as decay of the L^1(Q) distance between the potential of the empirical
     measure of m equally spaced points and the potential of their weak limit, on a Q that meets
     the segment where both potentials are unbounded.

Numerical work is mpmath at 25 digits.  Plane integrals use an offset midpoint rule whose nodes
miss both the real axis and the atoms of the empirical measures.
"""

from mpmath import mp

mp.dps = 25

# The compact set Q of the lemma, straddling [0,1] so that the potentials are unbounded on it.
QX = (mp.mpf(-1) / 2, mp.mpf(3) / 2)
QY = (mp.mpf(-1) / 2, mp.mpf(1) / 2)

# Every z in Q and every p in [0,1] satisfy |z - p| <= R_Q.
R_Q = mp.sqrt((QX[1] + 1) ** 2 + QY[1] ** 2)

# Cell-fraction of the quadrature node inside its cell.  Not 1/2, so that an x-node never lands
# on an atom (2j+1)/(2m) of an empirical measure and no y-node lands on the real axis.
OFFSET = mp.mpf(137) / 1000

NX, NY = 120, 60


def grid(nx=NX, ny=NY):
    """Offset midpoint nodes of Q, with the common cell area."""
    hx = (QX[1] - QX[0]) / nx
    hy = (QY[1] - QY[0]) / ny
    xs = [QX[0] + (i + OFFSET) * hx for i in range(nx)]
    ys = [QY[0] + (j + OFFSET) * hy for j in range(ny)]
    return xs, ys, hx * hy


def plane_integral(f, nx=NX, ny=NY):
    xs, ys, cell = grid(nx, ny)
    return cell * mp.fsum(f(mp.mpc(x, y)) for x in xs for y in ys)


def slice_bound(z, p, R):
    return abs(mp.log(abs(z.imag - p.imag))) + abs(mp.log(R))


def check_slice_bound():
    """(1) The inequality, and the necessity of its hypothesis."""
    zs = [mp.mpc(x, y)
          for x in (mp.mpf(k) / 4 for k in range(-8, 9))
          for y in (mp.mpf(k) / 8 for k in range(-8, 9)) if y != 0]
    ps = [mp.mpc(mp.mpf(k) / 8, 0) for k in range(-4, 13)]
    tol = mp.mpf(10) ** (-20)

    tested = 0
    for z in zs:
        for p in ps:
            d = abs(z - p)
            if d == 0:
                continue
            for R in (d, d * 2, mp.mpf(1), mp.mpf(10)):
                if d > R:
                    continue
                assert abs(mp.log(d)) <= slice_bound(z, p, R) + tol, (z, p, R)
                tested += 1
    print(f"  holds at {tested} admissible (z, p, R) triples")

    # Drop |z - p| <= R and the upper half of the bound fails: log|z - p| exceeds log R, and the
    # sum on the right is smaller than the left.
    z, p, R = mp.mpc(5, mp.mpf(1) / 2), mp.mpc(0, 0), mp.mpf(10) ** (-3)
    assert abs(z - p) > R
    assert mp.log(abs(z - p)) > mp.log(R)
    z2, p2, R2 = mp.mpc(10 ** 6, mp.mpf(1) / 2), mp.mpc(0, 0), mp.mpf(1)
    assert abs(mp.log(abs(z2 - p2))) > slice_bound(z2, p2, R2), "expected the bound to fail"
    print("  and fails without it: |log|z-p|| > |log Im z| + |log R| at |z| = 1e6, R = 1")


def check_uniform_in_p():
    """(2) One dominating function for every parameter in [0,1]."""
    xs, ys, _ = grid(24, 16)
    ps = [mp.mpf(k) / 16 for k in range(17)]
    tol = mp.mpf(10) ** (-20)
    worst = -mp.inf
    for x in xs:
        for y in ys:
            z = mp.mpc(x, y)
            dom = abs(mp.log(abs(y))) + abs(mp.log(R_Q))
            for p in ps:
                lhs = abs(mp.log(abs(z - p)))
                assert lhs <= dom + tol, (z, p, lhs, dom)
                worst = max(worst, lhs - dom)
    print(f"  uniform over {len(ps)} parameters at {len(xs) * len(ys)} points of Q "
          f"(largest lhs - rhs = {mp.nstr(worst, 6)})")


def check_dominating_integral():
    """(3) Finiteness of the dominating integral over Q, two routes."""
    A = QY[1]
    width = QX[1] - QX[0]
    # int_{-A}^{A} |log|y|| dy = 2(A - A log A) for A <= 1.
    closed = width * 2 * (A - A * mp.log(A))
    quad = width * mp.quad(lambda y: abs(mp.log(abs(y))), [-A, 0, A])
    rel = abs(closed - quad) / closed
    print(f"  int_Q |log|Im z|| dA = {mp.nstr(closed, 12)} (closed form), "
          f"{mp.nstr(quad, 12)} (quadrature), rel. gap {mp.nstr(rel, 3)}")
    assert rel < mp.mpf(10) ** (-15), rel
    assert closed < mp.inf


def uniform_potential(z):
    """int_0^1 log|z - p| dp = Re(z log z - (z-1) log(z-1)) - 1."""
    return mp.re(z * mp.log(z) - (z - 1) * mp.log(z - 1)) - 1


def check_uniform_potential():
    """(4) The closed form against quadrature of the defining integral."""
    pts = [mp.mpc(2, 0), mp.mpc(mp.mpf(1) / 2, mp.mpf(1) / 4),
           mp.mpc(mp.mpf(-1) / 3, mp.mpf(-1) / 5), mp.mpc(mp.mpf(3) / 2, mp.mpf(1) / 100)]
    for z in pts:
        split = [0, mp.re(z), 1] if 0 < mp.re(z) < 1 else [0, 1]
        direct = mp.quad(lambda p: mp.log(abs(z - p)), split)
        closed = uniform_potential(z)
        assert abs(direct - closed) < mp.mpf(10) ** (-15), (z, direct, closed)
    print(f"  closed form agrees with quadrature at {len(pts)} points")


def empirical_potential(z, m):
    """(1/m) sum_j log|z - p_j| for the midpoint sample p_j = (2j+1)/(2m) of [0,1]."""
    prod = mp.mpc(1, 0)
    for j in range(m):
        prod *= z - (mp.mpf(2 * j + 1) / (2 * m))
    return mp.log(abs(prod)) / m


def check_kernel_L1_continuity():
    """(5) Continuity of p -> log|. - p| into L^1(Q)."""
    p0 = mp.mpf(1) / 2
    prev = None
    print("         h      int_Q |log|z-p0-h| - log|z-p0|| dA")
    for k in range(1, 7):
        h = mp.mpf(2) ** (-k)
        val = plane_integral(lambda z: abs(mp.log(abs(z - (p0 + h))) - mp.log(abs(z - p0))))
        print(f"    {mp.nstr(h, 6):>10}      {mp.nstr(val, 8)}")
        assert prev is None or val < prev, (h, val, prev)
        prev = val
    assert prev < mp.mpf(1) / 10, prev


def check_potential_L1_convergence():
    """(6) eq:app-potential-L1 on the equally spaced sample."""
    prev = None
    print("         m      int_Q |U_m - U| dA")
    for m in (2, 4, 8, 16, 32):
        val = plane_integral(lambda z: abs(empirical_potential(z, m) - uniform_potential(z)))
        print(f"    {m:>10}      {mp.nstr(val, 8)}")
        assert prev is None or val < prev, (m, val, prev)
        prev = val
    assert prev < mp.mpf(1) / 20, prev


def main():
    print("1. slice bound |log|z-p|| <= |log(Im z - Im p)| + |log R| for |z-p| <= R")
    check_slice_bound()
    print("2. the dominating function does not depend on the parameter")
    check_uniform_in_p()
    print("3. the dominating integral over Q is finite")
    check_dominating_integral()
    print("4. uniform-measure potential in closed form")
    check_uniform_potential()
    print("5. lem:app-log-kernel: p -> log|. - p| is continuous into L^1(Q)")
    check_kernel_L1_continuity()
    print("6. eq:app-potential-L1: the potentials converge in L^1(Q)")
    check_potential_L1_convergence()
    print("PASS verify_appA_log_kernel_L1")


if __name__ == "__main__":
    main()
