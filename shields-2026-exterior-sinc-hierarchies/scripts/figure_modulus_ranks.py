#!/usr/bin/env python3
r"""
Data + verification for the three-panel modulus-rank figure (paper Figure 2).

All three panels use the classical Bessel model  f(t) = J_0(2 sqrt t) = 0F1(;1;-t)
(a = 1) at exterior rank k = 3 (r = 2).  That model is chosen over the neutral
cosine of Figure 1 for a computable reason, asserted below: the cosine has
m_r = -1 and p_r = 1/2 at EVERY odd rank, so its inner and boundary collisions
coincide at a single parameter and both root pairs go complex together, which
makes the rank-crossing indistinguishable.  The Bessel model separates them.

Model constants (paper section 11, a = 1):
    x_nu    = j_{0,nu}^2/4                zeros of f
    tau_j   = j_{1,j}^2/4                 critical points
    tau_1   = 3.67049266,  m_1 = -0.40275940,  p_1 = 0.71288063   internal, ranks 1|2
    tau_3   = 25.87486347, m_3 = -0.24970488,  p_2 = 0.80018892   boundary, ranks 3|4

The script's p1, p2 are the paper's p_{1,1} and p_{1,2}: section 11 carries the model
label a as the first subscript, so both figure labels must be double-subscripted.  Both
values agree to all printed digits with the a=1 table of section 11 (0.712881, 0.800189),
which is computed by a different route in scripts/figure_sinc_hierarchy.py.

Panels:
  (a) the critical level f(t) = m_{1,2} on the real axis: two transversal
      crossings eta_1, eta_2 in the first negative lobe and the tangency at
      tau_hat_{1,2} in the second (paper Thm. level-count, Thm. modulus-ranks);
  (b) the four smallest-modulus solutions of f(t) = 1 - 1/p at p above, at and
      below p_{1,2}, against the critical circle |t| = tau_hat_{1,2};
  (c) the ordered moduli s_1..s_4 against p, with the rank-3|4 gap shaded: it is
      open on (p_2,1), closes at p_2 and is identically zero on (0,p_2), while
      the inner pair's own collision at p_1 stays wholly below it.

Panel (c) is also where the harness covers Remark 35 (section 9, numbered but
carrying no \label): with s_1 <= s_2 <= ... the moduli of the solutions of
1-f(t)=1/z, one has s_k(z) = s_{k+1}(z) exactly on (0,p_r], so the support [0,p_r]
is the closure of the equal-modulus locus, and at p_r the two branches coalesce
into the double root tau_hat_r.  The per-sample assertions below check equality
below p_2, a strict gap above it, and the coalescence at p_2 itself, for k=3.

Everything is arbitrary precision (mpmath); floats appear only when writing plot
coordinates.  Every law the figure displays is checked with assert on the emitted
series, not merely on spot samples.  The complex branches are continued from the
previous sample rather than seeded from a closed-form guess: a guess lets Muller
wander onto a root from another lobe, which silently yields a panel (c) in which
s_1 and s_2 diverge below p_1.  The continuation below, plus the per-sample
assertions, is what rules that out.
"""

import os
import mpmath as mp

mp.mp.dps = 30
f = lambda t: mp.hyp0f1(1, -t)

x = [mp.besseljzero(0, n) ** 2 / 4 for n in range(1, 7)]
tau = [mp.besseljzero(1, n) ** 2 / 4 for n in range(1, 5)]
tau1, tau3 = tau[0], tau[2]
m1, m3 = f(tau1), f(tau3)
p1, p2 = 1 / (1 - m1), 1 / (1 - m3)

assert abs(mp.diff(f, tau1)) < mp.mpf(10) ** -20, "tau_1 must be critical"
assert abs(mp.diff(f, tau3)) < mp.mpf(10) ** -20, "tau_3 must be critical"
assert m1 < 0 and m3 < 0, "both selected critical values are negative"
assert p1 < p2, "internal collision must sit at a strictly smaller p than the boundary one"


def real_pair(c, lo, mid, hi):
    """The two real solutions of f = c on (lo,hi), separated by the critical point mid."""
    a = mp.findroot(lambda t: f(t) - c, (lo, mid), solver="bisect", tol=mp.mpf(10) ** -24)
    b = mp.findroot(lambda t: f(t) - c, (mid, hi), solver="bisect", tol=mp.mpf(10) ** -24)
    return a, b


def complex_pair(c, seed):
    """The conjugate solution pair of f = c continued from seed (Muller, not Newton:
    the derivative vanishes at coalescence and Newton stalls there)."""
    for s in (seed, seed * mp.mpf("1.05"), seed * mp.mpf("0.95")):
        try:
            z = mp.findroot(lambda t: f(t) - c,
                            (s, s * mp.mpf("1.01"), s * mp.mpf("1.02")),
                            solver="muller", maxsteps=300, tol=mp.mpf(10) ** -22)
            if abs(mp.im(z)) > mp.mpf(10) ** -9 and abs(f(z) - c) < mp.mpf(10) ** -16:
                return (z, mp.conj(z)) if mp.im(z) > 0 else (mp.conj(z), z)
        except Exception:
            continue
    raise RuntimeError("no conjugate pair found near %s" % seed)


def four_roots(p):
    """The four smallest-modulus solutions of f(t) = 1 - 1/p."""
    c = 1 - 1 / p
    eps = mp.mpf(10) ** -18
    inner = (tau1, tau1) if abs(p - p1) < eps else (
        real_pair(c, x[0], tau1, x[1]) if p > p1
        else complex_pair(c, tau1 + mp.mpc(0, mp.sqrt(float(p1 - p)) * 6)))
    outer = (tau3, tau3) if abs(p - p2) < eps else (
        real_pair(c, x[2], tau3, x[3]) if p > p2
        else complex_pair(c, tau3 + mp.mpc(0, mp.sqrt(float(p2 - p)) * 18)))
    return [mp.mpc(v) for v in inner] + [mp.mpc(v) for v in outer]


def co(pairs, fmt="(%.4f,%.5f)"):
    return " ".join(fmt % (float(a), float(b)) for a, b in pairs)


# --- why not the neutral cosine: its two collisions coincide -----------------
cosf = lambda t: mp.hyp0f1(mp.mpf(1) / 2, -t)
ctau = [(n * mp.pi / 2) ** 2 for n in (1, 3)]
assert all(abs(cosf(v) + 1) < mp.mpf(10) ** -20 for v in ctau), \
    "cosine model attains -1 at every odd critical point"
assert abs((1 / (1 - cosf(ctau[0]))) - (1 / (1 - cosf(ctau[1])))) < mp.mpf(10) ** -20, \
    "cosine model: internal and boundary collisions share one parameter p_r = 1/2"

# --- panel (a) ---------------------------------------------------------------
curve = []
t = mp.mpf(0)
while t <= 36.0001:
    curve.append((t, f(t)))
    t += mp.mpf("0.2")
e1, e2 = real_pair(m3, x[0], tau1, x[1])
assert x[0] < e1 < e2 < x[1], "both level crossings lie in the first negative lobe"
assert x[2] < tau3 < x[3], "the tangency lies in the second negative lobe"

# --- panel (b) ---------------------------------------------------------------
r_above, r_at, r_below = four_roots(mp.mpf("0.86")), four_roots(p2), four_roots(mp.mpf("0.74"))
assert all(abs(mp.im(z)) < mp.mpf(10) ** -12 for z in r_above), "all four real above p_2"
assert abs(r_at[2] - tau3) < mp.mpf(10) ** -18 and abs(r_at[3] - tau3) < mp.mpf(10) ** -18, \
    "the rank 3,4 roots coincide at tau_hat when p = p_2"
assert abs(mp.im(r_below[2])) > mp.mpf("1e-3"), "the boundary pair is complex below p_2"
assert abs(abs(r_below[2]) - abs(r_below[3])) < mp.mpf(10) ** -18, "and of equal modulus"
assert max(abs(z) for z in r_at[:2]) < tau3, "the inner packet lies strictly inside the circle"
circle = [(tau3 * mp.cos(2 * mp.pi * i / 180), tau3 * mp.sin(2 * mp.pi * i / 180))
          for i in range(181)]

# Panel (b) must be the same box as its siblings AND keep the critical circle round.
# `axis equal image` gives roundness by shrinking the box, which left (b) 8% narrower
# than (a) and (c); instead the box is fixed by `scale only axis` and the x-range is
# derived so the data aspect equals the box aspect.  Roundness is then a computation,
# not a pgfplots side effect.
PANEL_W, PANEL_H = mp.mpf("5.9"), mp.mpf("5.2")          # cm, as set on the groupplot
BY = mp.mpf(30)                                          # y-range is -BY .. BY
bx_half = BY * PANEL_W / PANEL_H
bxmin, bxmax = -bx_half, bx_half
assert abs((bxmax - bxmin) / (2 * BY) - PANEL_W / PANEL_H) < mp.mpf(10) ** -20, \
    "panel (b) data aspect must equal the box aspect or the circle is an ellipse"
assert bxmax > max(abs(mp.re(z)) for z in r_above + r_at + r_below) and bxmax > tau3, \
    "panel (b) x-range must contain every plotted root and the circle"

# --- panel (c); also Remark 35 (sec:bulk-clock): the equal-modulus locus ------
# s_k(z) = s_{k+1}(z) exactly on (0,p_r], strict gap above, coalescence at p_r.
# Both pairs leave their collision like |p-p_c|^{1/2}, so a grid uniform in p
# resolves that turn into a few long facets however fine it is made.  The grid is
# uniform in p away from the collisions and uniform in sqrt(|p-p_c|) near them,
# which makes the steps in s_j rather than in p the equal ones.  The collision
# parameter is carried exactly, where the pair is the double root; the refinement
# resumes at DMIN, near enough that the first segment moves s_j by under 0.4 of
# the panel's 36.
PLO, PHI, STEP = mp.mpf("0.32"), mp.mpf("0.975"), mp.mpf("0.002")
DMIN, DWIN, MREF = mp.mpf("1e-4"), mp.mpf("0.03"), 60

_raw, _nb = [], int((PHI - PLO) / STEP)
for i in range(_nb + 1):
    _raw.append(PLO + (PHI - PLO) * i / _nb)
for pc in (p1, p2):
    _raw.append(pc)
    _lo, _hi = mp.sqrt(DMIN), mp.sqrt(DWIN)
    for i in range(MREF):
        d = (_lo + (_hi - _lo) * i / (MREF - 1)) ** 2
        _raw += [pc - d, pc + d]
GRID = []
for p in sorted((v for v in _raw if PLO <= v <= PHI), reverse=True):
    if not GRID or abs(GRID[-1] - p) > mp.mpf("1e-12"):
        GRID.append(p)

S = {1: [], 2: [], 3: [], 4: []}
prev_in = prev_out = None
for p in GRID:                       # swept downward so each step seeds the next
    c = 1 - 1 / p
    if abs(p - p1) < mp.mpf(10) ** -18:
        inner = (tau1, tau1)             # the collision itself: a single double root
    elif p > p1:
        inner = real_pair(c, x[0], tau1, x[1])
    else:
        # continuation wherever a complex predecessor exists, else the local
        # square-root model, which is what the first sample below a collision needs
        seed = prev_in if (prev_in is not None and abs(mp.im(prev_in)) > mp.mpf("1e-9")) \
            else tau1 + mp.mpc(0, mp.sqrt(float(p1 - p)) * 6)
        inner = complex_pair(c, seed)
    if abs(p - p2) < mp.mpf(10) ** -18:
        outer = (tau3, tau3)
    elif p > p2:
        outer = real_pair(c, x[2], tau3, x[3])
    else:
        seed = prev_out if (prev_out is not None and abs(mp.im(prev_out)) > mp.mpf("1e-9")) \
            else tau3 + mp.mpc(0, mp.sqrt(float(p2 - p)) * 18)
        outer = complex_pair(c, seed)
    prev_in, prev_out = mp.mpc(inner[0]), mp.mpc(outer[0])
    for j, v in enumerate(sorted(abs(mp.mpc(w)) for w in list(inner) + list(outer))):
        S[j + 1].append((p, v))
for j in (1, 2, 3, 4):
    S[j].reverse()                   # emit left to right

for i, p in enumerate(pt[0] for pt in S[1]):
    s = [S[j][i][1] for j in (1, 2, 3, 4)]
    if p > p2:
        assert s[3] - s[2] > mp.mpf("0.05"), "rank 3|4 gap open above p_2 (p=%s)" % p
    else:
        assert abs(s[3] - s[2]) < mp.mpf("1e-10"), "s_3 = s_4 below p_2 (p=%s)" % p
    if p > p1:
        assert s[1] - s[0] > mp.mpf("0.02"), "inner pair split above p_1 (p=%s)" % p
    else:
        assert abs(s[1] - s[0]) < mp.mpf("1e-10"), "s_1 = s_2 below p_1 (p=%s)" % p
    assert s[1] < s[2], "inner packet stays modulus-selected (p=%s)" % p

# The refinement claim itself: just above each collision the gap obeys the
# square-root law of a quadratic critical point, gap = K sqrt(p-p_c) with K fixed
# by f''.  That law is what makes a grid uniform in sqrt(p-p_c) the right one, and
# the check fails loudly if a sample is continued onto a root from another lobe.
for pc, tc, jlo, jhi in ((p1, tau1, 1, 2), (p2, tau3, 3, 4)):
    K = 2 * mp.sqrt(2 / (pc ** 2 * mp.diff(f, tc, 2)))
    checked = 0
    for i, p in enumerate(pt[0] for pt in S[1]):
        d = p - pc
        if mp.mpf("1e-4") <= d <= mp.mpf("1e-2"):
            ratio = (S[jhi][i][1] - S[jlo][i][1]) / (K * mp.sqrt(d))
            assert abs(ratio - 1) < mp.mpf("0.05"), \
                "square-root branching at p_c=%.6f: gap/(K sqrt d)=%.4f at d=%.2e" \
                % (float(pc), float(ratio), float(d))
            checked += 1
    assert checked >= 20, \
        "too few refined samples above p_c=%.6f to check the law" % float(pc)

band = [pt for pt in S[4]] + [pt for pt in reversed(S[3])]

TEX = r"""\begin{figure}[t]
\centering
\resizebox{\textwidth}{!}{%
\begin{tikzpicture}
\begin{groupplot}[
    group style={group size=3 by 1, horizontal sep=1.65cm},
    width=5.9cm, height=5.2cm, scale only axis,
    tick label style={font=\normalsize},
    label style={font=\large},
    title style={font=\large, yshift=-1pt},
    ylabel near ticks,
    every axis plot/.append style={line width=0.8pt},
]
%% (a) the critical level on the real axis
\nextgroupplot[
    title={(a) \(f(t)\) and the critical level \(m_{1,2}\)},
    xlabel={\(t\)}, ylabel={\(f(t)\)}, ylabel style={yshift=-8pt},
    xmin=0, xmax=36, ymin=-0.60, ymax=1.06,
    xtick={0,10,20,30}, ytick={-0.5,0,0.5,1},
    axis on top,
]
\addplot[cgreen, dashed, line width=0.6pt, forget plot] coordinates {(0,0) (36,0)};
\addplot[cred, dashed, line width=0.7pt] coordinates {(0,LEVEL) (36,LEVEL)};
\addplot[cblue] coordinates {CURVE};
\addplot[cgreen, mark=|, only marks, mark size=3.2pt, line width=1.0pt] coordinates {ZEROS};
\addplot[cred, mark=*, only marks, mark size=1.6pt] coordinates {ETAS};
\addplot[cblue, mark=*, only marks, mark size=2.1pt] coordinates {TANG};
\node[cred, font=\normalsize, anchor=north, xshift=-2em] at (axis cs:18,LEVEL) {\(m_{1,2}\)};
\node[cred, font=\normalsize, anchor=north, xshift=-0.4em] at (axis cs:2.205,ETAY) {\(\eta_1\)};
\node[cred, font=\normalsize, anchor=north, xshift=0.4em] at (axis cs:5.685,ETAY) {\(\eta_2\)};
\node[font=\normalsize, anchor=north] at (axis cs:25.87,-0.285) {\(\widehat\tau_{1,2}\)};
%% (b) the level solutions in the t-plane
\nextgroupplot[
    title={(b) solutions of \(f(t)=1-1/p\)},
    xlabel={\(\Re t\)}, ylabel={\(\Im t\)}, ylabel style={yshift=-8pt},
    xmin=BXMIN, xmax=BXMAX, ymin=-30, ymax=30,
    xtick={-20,0,20}, ytick={-20,0,20},
    legend style={font=\normalsize, draw=none, fill=white,
                  at={(0.02,0.02)}, anchor=south west, legend columns=1},
    axis on top,
]
\addplot[cgreen, dashed, line width=0.6pt, forget plot] coordinates {(BXMIN,0) (BXMAX,0)};
\addplot[cgreen, dashed, line width=0.7pt, forget plot] coordinates {CIRCLE};
\addplot[cblue, mark=o, only marks, mark size=1.7pt] coordinates {BABOVE};
\addlegendentry{\(p=0.86\)}
\addplot[cred, mark=square*, only marks, mark size=1.7pt] coordinates {BAT};
\addlegendentry{\(p=p_{1,2}\)}
\addplot[cblue, mark=triangle*, only marks, mark size=2.1pt] coordinates {BBELOW};
\addlegendentry{\(p=0.74\)}
\addplot[cgreen, mark=*, only marks, mark size=1.8pt, forget plot] coordinates {BINNER};
\node[cgreen, font=\normalsize, anchor=south] at (axis cs:8,2.6) {\(E_2\)};
\node[cgreen, font=\normalsize, anchor=north] at (axis cs:0,24.4) {\(|t|=\widehat\tau_{1,2}\)};
%% (c) the ordered moduli and the rank-3|4 gap
\nextgroupplot[
    title={(c) ordered moduli \(s_1,\dots,s_4\)},
    xlabel={\(p\)}, ylabel={\(s_j(p)\)}, ylabel style={yshift=-3pt},
    xmin=0.32, xmax=0.975, ymin=0, ymax=36,
    xtick={0.4,0.6,0.8}, ytick={0,10,20,30},
    axis on top, clip=false,
]
\addplot[fill=cgreen!22, draw=none, forget plot] coordinates {BAND} \closedcycle;
\addplot[cgreen, dashed, line width=0.6pt, forget plot] coordinates {(P1,0) (P1,36)};
\addplot[cgreen, dashed, line width=0.6pt, forget plot] coordinates {(P2,0) (P2,36)};
\addplot[cblue] coordinates {S1};
\addplot[cblue] coordinates {S2};
\addplot[cred] coordinates {S3};
\addplot[cred] coordinates {S4};
\node[font=\normalsize, anchor=east] at (axis cs:P1,10.4) {\(p_{1,1}\)};
\node[font=\normalsize, anchor=west] at (axis cs:P2,10.4) {\(p_{1,2}\)};
\node[cgreen, font=\normalsize] at (axis cs:0.900,26.5) {\(s_4-s_3\)};
\node[cblue, font=\normalsize, anchor=west, xshift=1pt] at (axis cs:0.975,SEND1) {\(s_1\)};
\node[cblue, font=\normalsize, anchor=west, xshift=1pt] at (axis cs:0.975,SEND2) {\(s_2\)};
\node[cred, font=\normalsize, anchor=west, xshift=1pt, yshift=-2pt] at (axis cs:0.975,SEND3) {\(s_3\)};
\node[cred, font=\normalsize, anchor=west, xshift=1pt] at (axis cs:0.975,SEND4) {\(s_4\)};
\end{groupplot}
\end{tikzpicture}%
}
\caption{Modulus-rank selection at exterior rank \(k=3\) for the Bessel model
\(f(t)=J_0(2\sqrt t)\), with \(\widehat\tau_{1,2}=25.8749\) and
\(p_{1,2}=0.800189\) (Section~\ref{sec:0f1}).
(a) The critical level \(f(t)=m_{1,2}\) meets the graph transversally at
\(\eta_1,\eta_2\) in the first negative lobe and tangentially at
\(\widehat\tau_{1,2}\) in the second; the double point occupies modulus ranks
\(3\) and \(4\) (Theorem~\ref{thm:modulus-ranks}), the ticks marking the zeros
\(x_1,\dots,x_4\).
(b) The roots of modulus ranks \(3\) and \(4\) at \(p=0.86\), \(p=p_{1,2}\) and
\(p=0.74\), with the inner cluster \(E_2\) of ranks \(1,2\) drawn in gray at the
critical parameter, where it lies strictly inside \(|t|=\widehat\tau_{1,2}\).
As \(p\) decreases through \(p_{1,2}\) the two real roots coalesce at
\(\widehat\tau_{1,2}\) and continue as a conjugate pair of equal modulus.
(c) The ordered moduli against \(p\), the rank-\(3\mid4\) gap
shaded.  The collision at \(p_{1,1}=0.712881\) is interior to the selected
cluster and is regularized by the squared Vandermonde; the collision at
\(p_{1,2}\) closes the gap, and \(s_3=s_4\) on \((0,p_{1,2}]\).}
\label{fig:modulus-ranks}
\end{figure}
"""

rep = [
    ("CURVE", co(curve)),
    ("ZEROS", co([(v, 0) for v in x[:4]])),
    ("ETAS", co([(e1, m3), (e2, m3)])),
    ("TANG", co([(tau3, m3)])),
    ("LEVEL", "%.6f" % float(m3)),
    # eta labels hang just under the level line, between the marked points and the
    # curve's minimum, rather than down at the axis floor
    ("ETAY", "%.4f" % float(m3 - mp.mpf("0.035"))),
    ("CIRCLE", co(circle)),
    ("BABOVE", co([(mp.re(z), mp.im(z)) for z in r_above[2:]])),
    ("BAT", co([(mp.re(z), mp.im(z)) for z in r_at[2:]])),
    ("BBELOW", co([(mp.re(z), mp.im(z)) for z in r_below[2:]])),
    ("BINNER", co([(mp.re(z), mp.im(z)) for z in r_at[:2]])),
    ("BAND", co(band)),
    ("S1", co(S[1])), ("S2", co(S[2])), ("S3", co(S[3])), ("S4", co(S[4])),
    ("P1", "%.5f" % float(p1)), ("P2", "%.5f" % float(p2)),
    ("BXMIN", "%.3f" % float(bxmin)), ("BXMAX", "%.3f" % float(bxmax)),
    # the four branch labels sit at the right axis line, at each series' final value
    ("SEND1", "%.4f" % float(S[1][-1][1])),
    ("SEND2", "%.4f" % float(S[2][-1][1])),
    ("SEND3", "%.4f" % float(S[3][-1][1])),
    ("SEND4", "%.4f" % float(S[4][-1][1])),
]
# the four branches must stay strictly ordered and inside the axis at the right edge,
# since the panel identifies them by position rather than by label
_ends = [S[j][-1][1] for j in (1, 2, 3, 4)]
# the four labels are stacked at the right edge, so they must not only be ordered but
# far enough apart to set as separate lines at footnotesize
assert all(_ends[i + 1] - _ends[i] > mp.mpf("2.0") for i in range(3)), \
    "branch labels would overlap at the right edge: %s" % \
    ["%.3f" % float(v) for v in _ends]
assert all(_ends[i + 1] > _ends[i] for i in range(3)), \
    "branches must be strictly ordered at the right edge: %s" % \
    ["%.3f" % float(v) for v in _ends]
assert _ends[3] < mp.mpf("36"), "s_4 would fall outside ymax=36"
for k, v in rep:
    TEX = TEX.replace(k, v)

out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fig_modulus_ranks.tex")
with open(out, "w") as fh:
    fh.write(TEX)

print("all assertions passed")
print("Bessel a=1:  tau_1 = %.8f  m_1 = %.8f  p_1 = %.8f   (internal, ranks 1|2)"
      % (float(tau1), float(m1), float(p1)))
print("             tau_3 = %.8f  m_3 = %.8f  p_2 = %.8f   (boundary, ranks 3|4)"
      % (float(tau3), float(m3), float(p2)))
print("             separation p_2 - p_1 = %.6f" % float(p2 - p1))
print("panel (a): level crossings eta_1 = %.6f, eta_2 = %.6f in (x_1,x_2) = (%.4f,%.4f)"
      % (float(e1), float(e2), float(x[0]), float(x[1])))
print("panel (b): s(0.86) = %s" % ["%.4f" % float(abs(z)) for z in r_above])
print("           s(0.74) = %s" % ["%.4f" % float(abs(z)) for z in r_below])
print("panel (c): %d samples per series, gap open on (p_2,1), identically zero below"
      % len(S[1]))
print("cosine model rejected: p_r = 1/2 at every odd rank, so both collisions coincide")
print("wrote %s" % out)
print("ALL PASS: figure_modulus_ranks")
