"""Figure 4: the exterior Newton-face profiles J_k at the quartic packet.

Paper section: 3 (`sec:profiles`), Theorem \ref{thm:repeated-factor} and
\eqref{eq:repeated-exterior}.

Checks every claim the figure makes about the face P_lambda(z) = z^4 + lambda
with numerator face H = 1, and every coordinate hard-coded into the tikzpicture:

  (1) J_k is evaluated by the Hankel/moment form of Lemma
      \ref{lem:appNF-effective-rank}, J_k = det[L(z^{s+t})]_{s,t<k} with
      L(z^j) = (1/2 pi i) oint z^j e^z / P_lambda(z) dz.  Expanding
      1/(z^m + lambda) in descending powers gives the stable series
      L(z^j) = sum_i (-lambda)^i / Gamma(m(i+1) - j), whose terms vanish
      identically once m(i+1) <= j.  The residue-sum form is NOT used: it is
      singular as the four roots collide at lambda -> 0, which is exactly the
      collision Lemma \ref{lem:appNF-collision} removes by keeping the contour
      fixed, and evaluating it there loses ~120 digits.

  (2) \eqref{eq:repeated-exterior} at m = 4: J_1 and J_{m-1} = J_3 both reduce
      to the scalar profile Phi_4, and J_m = J_4 is constant in lambda.

  (3) The middle rank k = 2 admits no such reduction: it is bounded away from
      both Phi_4 and the constant over the plotted window.

  (4) The zero of J_1 inside the window sits at lambda = w_{4,1}, the first zero
      of Phi_4, which \eqref{eq:ML-zero-asymptotic} places near 951.

  (5) Every plotted coordinate in the figure matches to 4 decimals.
"""

import pathlib
import re

import mpmath as mp

mp.mp.dps = 50

M = 4
NTERMS = 260
FAILURES = []


def check(name, ok, detail=""):
    if ok:
        print(f"PASS  {name}")
    else:
        print(f"FAIL  {name}   {detail}")
        FAILURES.append(name)


def L(j, lam):
    """(1/2 pi i) oint z^j e^z / (z^M + lam) dz, by the descending expansion."""
    return mp.fsum([(-mp.mpf(lam)) ** i * mp.rgamma(M * (i + 1) - j)
                    for i in range(NTERMS)])


def Jk(k, lam):
    return mp.det(mp.matrix([[L(s + t, lam) for t in range(k)] for s in range(k)]))


def Phi(m, u):
    return mp.gamma(m) * mp.fsum(
        [(-mp.mpf(u)) ** i * mp.rgamma(m * i + m) for i in range(NTERMS)])


NORM = [Jk(k, mp.mpf(0)) for k in range(1, M + 1)]


def prof(k, s):
    return Jk(k, mp.mpf(s) ** M) / NORM[k - 1]


# ---------------------------------------------------------------- (1) stability
print("CHECK 1  the Hankel form is regular through the lambda -> 0 collision\n")
vals0 = [prof(k, 0) for k in range(1, M + 1)]
check("all four profiles equal 1 at lambda = 0",
      all(abs(v - 1) < mp.mpf("1e-30") for v in vals0),
      f"{[mp.nstr(v, 8) for v in vals0]}")
check("no profile exceeds 1e3 anywhere on the plotted window",
      all(abs(prof(k, mp.mpf(i) / 4)) < 1000
          for k in range(1, M + 1) for i in range(25)))

# ------------------------------------------------- (2) eq:repeated-exterior
print("\nCHECK 2  eq:repeated-exterior at m = 4\n")
for s in ["1", "3", "5", "6"]:
    lam = mp.mpf(s) ** M
    check(f"  J_1/J_1(0) = Phi_4  at s = {s}",
          abs(prof(1, s) - Phi(M, lam)) < mp.mpf("1e-25"),
          f"{mp.nstr(prof(1, s), 10)} vs {mp.nstr(Phi(M, lam), 10)}")
    check(f"  J_3/J_3(0) = Phi_4  at s = {s}   (m even, so (-1)^m = +1)",
          abs(prof(3, s) - Phi(M, lam)) < mp.mpf("1e-25"))
    check(f"  J_4 constant           at s = {s}",
          abs(prof(4, s) - 1) < mp.mpf("1e-25"),
          f"{mp.nstr(prof(4, s), 12)}")

# ------------------------------------------------- (3) the middle rank differs
print("\nCHECK 3  the middle rank k = 2 admits no scalar reduction\n")
gap_phi = min(abs(prof(2, mp.mpf(i) / 4) - prof(1, mp.mpf(i) / 4))
              for i in range(16, 25))
gap_one = min(abs(prof(2, mp.mpf(i) / 4) - 1) for i in range(16, 25))
check("  J_2 separated from Phi_4 on s in [4,6]", gap_phi > mp.mpf("0.5"),
      f"min gap {mp.nstr(gap_phi, 6)}")
check("  J_2 separated from the constant on s in [4,6]", gap_one > mp.mpf("0.5"),
      f"min gap {mp.nstr(gap_one, 6)}")

# ------------------------------------------------- (4) the crossing is w_{4,1}
print("\nCHECK 4  the zero of J_1 in the window is the first zero of Phi_4\n")
root_s = mp.findroot(lambda s: Jk(1, mp.mpf(s) ** M), mp.mpf("5.5"))
w41 = mp.findroot(lambda u: Phi(M, u), mp.mpf(950))
check("  J_1 vanishes at s = w_{4,1}^{1/4}",
      abs(root_s ** M - w41) < mp.mpf("1e-20"),
      f"s^4 = {mp.nstr(root_s ** M, 12)}, w_41 = {mp.nstr(w41, 12)}")
check("  and eq:ML-zero-asymptotic puts it near 951",
      abs(w41 - 951) < 1, f"w_41 = {mp.nstr(w41, 10)}")

# ------------------------------------------------- (5) the plotted coordinates
print("\nCHECK 5  every coordinate plotted in the figure, read from the .tex\n")

# The coordinates are READ OUT OF THE MANUSCRIPT rather than restated here.  A
# second copy in this file would drift the moment the float was edited, and the
# drift would be invisible: the figure would still compile and this script would
# still pass, each against its own stale numbers.
PAPER = pathlib.Path(__file__).resolve().parent.parent / \
    "shields-2026-toeplitz-newton-boundary.tex"


def plotted_series(tex_path, label):
    """Return {rank: [(x, y), ...]} for the \\addplot curves of one figure.

    Curves are taken in document order and keyed 1, 2, ...; a reference line of
    fewer than three points (the constant J_4 guide) is skipped rather than
    counted as a profile.
    """
    text = tex_path.read_text(encoding="utf-8")
    figs = re.findall(r"\\begin\{figure\}.*?\\end\{figure\}", text, re.S)
    hits = [f for f in figs if label in f]
    if len(hits) != 1:
        raise SystemExit(
            f"FAIL: expected exactly one figure carrying {label}, found {len(hits)}")
    out, rank = {}, 0
    for block in re.findall(r"\\addplot\b[^\n]*coordinates\s*\{(.*?)\}", hits[0], re.S):
        pts = [(mp.mpf(a), mp.mpf(b))
               for a, b in re.findall(r"\(\s*(-?[\d.]+)\s*,\s*(-?[\d.]+)\s*\)", block)]
        if len(pts) < 3:
            continue
        rank += 1
        out[rank] = pts
    return out


series = plotted_series(PAPER, "fig:exterior-profiles")
check("  the figure yields exactly two profile curves", len(series) == 2,
      f"found {len(series)}")

# Comparing only the points that are present would pass a figure that had
# silently lost one, so the sampling grid is asserted before the values are:
# both curves must carry the same abscissas, uniformly spaced, spanning the
# window the caption claims.
GRID = [mp.mpf(i) / 4 for i in range(25)]          # s = 0, 0.25, ..., 6
for k, pts in sorted(series.items()):
    xs = [s for s, _ in pts]
    check(f"  J_{k} is sampled on the full 25-point grid s = 0(0.25)6",
          len(xs) == len(GRID) and all(abs(a - b) < mp.mpf("1e-9")
                                       for a, b in zip(xs, GRID)),
          f"{len(xs)} points, first {mp.nstr(xs[0], 4) if xs else '-'}, "
          f"last {mp.nstr(xs[-1], 4) if xs else '-'}")

for k, pts in sorted(series.items()):
    bad = []
    for s, want in pts:
        got = prof(k, s)
        if abs(got - want) > mp.mpf("5e-5"):
            bad.append(f"s={mp.nstr(s, 4)}: {mp.nstr(got, 8)} vs {want}")
    check(f"  all {len(pts)} plotted J_{k} coordinates match to 4 decimals",
          not bad, "; ".join(bad[:3]))

print()
if FAILURES:
    print(f"{len(FAILURES)} FAILURE(S): {FAILURES}")
    raise SystemExit(1)
print("ALL CHECKS PASS")
