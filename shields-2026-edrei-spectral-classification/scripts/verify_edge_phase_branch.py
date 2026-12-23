r"""Paper \S9, `lem:edge-normal-form`: which branch of \(\arg A\) the edge phase \(\delta\) is.

The lemma states "\(\delta=\arg A\) is odd".  Taken as the principal argument that is false
on half the parameter range.  From the proof's own construction,

    A(theta) = i theta * W(p) g(t_+) / (p f'(t_+)),      f'(t_+) = i theta tau f''(tau) Phi(theta),

so the \(i\theta\) cancels and

    A(0) = W(p_*) g(tau) / (p_* tau f''(tau)),

which is REAL --- \(W\), \(g(\tau)\), \(p_*\) and \(\tau\) all being real, as the proof says.
Its SIGN is not constant.  At the lower edge the paper records (proof of `thm:principal-pair`)
that \(\tau_{k,-}\) is an interior maximum with \(f''(\tau_{k,-})<0\), and \(\tau_{k,-}<0\)
since it lies in \((-y_{k+1},-y_k)\); with \(g(\tau)=\tau^{-k}\prod(\tau-t_\nu)^2\) of sign
\((-1)^k\) there, \(A(0)\) carries the sign \(\operatorname{sgn}W\cdot(-1)^k\).  So \(A(0)<0\)
occurs, and there \(\arg A(0)=\pi\ne0\), violating oddness.  The sharper failure is that the
principal branch is DISCONTINUOUS at the origin: \(A\) crosses the cut, \(\arg\) jumps from
\(+\pi\) to \(-\pi\), and \(\delta'(0)\) --- the one thing \eqref{eq:beta-shift} is about ---
does not exist.  Note that testing "is \(\arg A\) odd" does not detect this: the same wrapping
makes \(\arg A(\theta)+\arg A(-\theta)=0\) hold vacuously.  Continuity is the test.

What is true, and what the corrected statement says:

  (1) A(0) is real and nonzero, so any continuous branch has delta(0) in {0, pi};
  (2) delta - delta(0) is odd, from A(-theta) = conj(A(theta)) for real p;
  (3) delta(0) in pi*Z, so the zero condition  n theta - delta(theta) in pi*Z  of the
      microscopic limit is UNCHANGED by the constant -- which is why nothing downstream
      moves, exactly as the paper's own n*Theta_* is absorbed.

Checked here on concrete amplitudes of the proof's shape, at both signs of A(0).
"""
import mpmath as mp

mp.mp.dps = 40

# (tau, f2 = f''(tau), f3 = f'''(tau), g(tau), g'(tau), W0, W1, p0, p2)
# One upper edge (tau > 0, f'' > 0) and two lower ones (tau < 0, f'' < 0).  The sign of
# A(0) is not determined by the edge alone -- it also carries sgn W and the (-1)^k of
# g(tau) -- so it is computed below rather than predicted, and the run asserts that both
# signs occur among the cases.
CASES = [
    ("upper", "1.3", "0.7", "2.1", "0.9", "-1.4", "1.7", "0.3", "0.42", "-0.6"),
    ("lower", "-0.8", "-1.1", "-3.3", "2.2", "0.75", "0.6", "-1.1", "0.31", "0.9"),
    ("lower", "-1.5", "-0.9", "1.2", "-1.4", "0.5", "1.1", "0.2", "0.55", "-0.3"),
]


def amplitude(tv, f2v, f3v, gtv, gpv, w0v, w1v, q0v, q2v):
    """A(theta) built exactly as the proof builds it, with the i*theta already canceled."""
    av = tv * f3v / (6 * f2v)
    j = mp.mpc(0, 1)

    def T(x):
        return tv + j * tv * x + av * tv * x ** 2

    def Phi(x):
        # f'(t_+)/(i theta tau f'') as a polynomial: no removable singularity
        base = j + av * x
        return (f2v * tv * base + f3v * tv ** 2 * x * base ** 2 / 2) / (j * tv * f2v)

    def A(x):
        p = q0v + q2v * x ** 2          # p is even in theta
        W = w0v + w1v * (p - q0v)       # W depends on p alone, hence even
        g = gtv + gpv * (T(x) - tv)
        return W * g / (p * tv * f2v * Phi(x))

    return A


print("%-10s %-14s %-12s %-10s %s" % ("edge", "A(0)", "Im A(0)", "delta(0)", "delta(0)/pi"))
print("-" * 72)
sawneg = sawpos = False
for name, *row in CASES:
    vals = [mp.mpf(x) for x in row]
    A = amplitude(*vals)
    a0 = A(0)

    # (1) A(0) is real and nonzero
    assert abs(mp.im(a0)) < mp.mpf(10) ** (-30), ("A(0) not real", name, a0)
    assert abs(a0) > mp.mpf(10) ** (-12), ("A(0) vanishes", name)
    d0 = mp.arg(a0)
    ratio = d0 / mp.pi
    assert abs(ratio - mp.nint(ratio)) < mp.mpf(10) ** (-30), ("delta(0) not in pi Z", name, d0)
    print("%-10s %-14s %-12s %-10s %s"
          % (name, mp.nstr(mp.re(a0), 6), mp.nstr(mp.im(a0), 3),
             mp.nstr(d0, 6), mp.nstr(ratio, 3)))
    # (2) delta - delta(0) is odd, on a continuous branch
    delta = lambda x: mp.im(mp.log(A(mp.mpf(x)) / a0))
    for x0 in ["0.02", "0.05", "0.11", "0.23"]:
        x0 = mp.mpf(x0)
        assert abs(delta(x0) + delta(-x0)) < mp.mpf(10) ** (-25), \
            ("delta - delta(0) not odd", name, x0, delta(x0), delta(-x0))

    # ... whereas the PRINCIPAL argument JUMPS by 2 pi across theta = 0 when A(0) < 0.
    # (Testing "is arg A odd" is the wrong test and passes vacuously: the cut sends
    # arg from +pi to -pi, so arg A(x) + arg A(-x) = 0 holds by the wrapping itself.
    # What fails is continuity, and with it delta'(0).)
    eps = mp.mpf("1e-8")
    jump = mp.arg(A(eps)) - mp.arg(A(-eps))
    if mp.re(a0) < 0:
        assert abs(abs(jump) - 2 * mp.pi) < mp.mpf(10) ** (-6), \
            ("expected a 2 pi jump at the cut", name, jump)
        # so the principal branch has no derivative at 0: the quotient blows up
        assert abs(jump / (2 * eps)) > mp.mpf(10) ** 7, ("quotient should blow up", name)
        sawneg = True
    else:
        assert abs(jump) < mp.mpf(10) ** (-6), ("unexpected jump", name, jump)
        sawpos = True

    # (3) the constant lies in pi Z, so the zero condition is unchanged
    n = 400
    for x0 in ["0.017", "0.043"]:
        x0 = mp.mpf(x0)
        lhs = n * x0 - delta(x0)              # normalized (odd) phase
        rhs = n * x0 - (delta(x0) + d0)       # branch carrying the constant
        gap = (lhs - rhs) / mp.pi
        assert abs(gap - mp.nint(gap)) < mp.mpf(10) ** (-25), ("constant not in pi Z", name)

assert sawneg and sawpos, "need both signs of A(0) among the cases to make the point"
print("\n(1) A(0) is real and nonzero, and delta(0) in {0, pi}:            OK")
print("(2) delta - delta(0) is odd, while the PRINCIPAL branch jumps by 2 pi across")
print("    theta = 0 whenever A(0) < 0, so it has no derivative there at all --")
print("    which is why 'delta = arg A is odd' fails as written:           OK")
print("(3) delta(0) in pi Z, so  n theta - delta(theta) in pi Z  is unmoved")
print("    by the constant -- no zero location, and no downstream claim, shifts: OK")

print("\nALL PASS")
