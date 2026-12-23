#!/usr/bin/env python3
"""
Data + verification for the three-panel exterior-inverse / sinc-edge figure.

All three panels use the neutral cosine model  f(t) = cos(2 sqrt t)  (a = 1/2),
exterior rank k = 1 (r = 1), whose limiting zero measure has a CLOSED-FORM
density (paper eq. neutral-staircase-density), so panel (b) is exact rather than
a numerically reconstructed measure.

Model constants (paper Cor. neutral-staircase-global, r = 1):
    a_1  = pi/2,   p_c = 1/2,   tau_1 = a_1^2 = pi^2/4,   C1 = pi^2 a_1^2/8 = pi^4/32.

Panels:
  (a) real zeros of P_{n,1}(p) = B_n(p)/p for consecutive n, climbing to p_c = 1/2;
  (b) closed-form limiting density on (0,1/2) with its (1/2 - p)^{-1/2} edge spike;
  (c) B_n(p_c - lam/n^2)/B_n(p_c) collapsing onto sinc(pi sqrt(lam/C1)).

Everything is arbitrary precision (mpmath); floats appear only when writing
plot coordinates.  Every claimed law is checked with assert.  A separate block
re-derives the classical Bessel table values (a = 1) as an independent check of
the numbers that remain in section 11.
"""

import os
import mpmath as mp

mp.mp.dps = 50

OUT = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------------------
# Neutral cosine model  f(t) = cos(2 sqrt t) = sum_j g[j] t^j.
# ---------------------------------------------------------------------------
def gcoef(j):
    # [t^j] cos(2 sqrt t) = (-1)^j 4^j / (2j)!
    return (-1)**j * mp.mpf(4)**j / mp.factorial(2 * j)

a1 = mp.pi / 2
p_c = mp.mpf(1) / 2
tau1 = a1**2
C1 = mp.pi**4 / 32
assert abs(C1 - mp.pi**2 * a1**2 / 8) < mp.mpf(10)**(-40)

# ---------------------------------------------------------------------------
# B_n(p) as a numeric value via the exact reciprocal recurrence
#     B_0 = 1,  B_n = -p sum_{j=1}^n g[j] B_{n-j}.
# ---------------------------------------------------------------------------
def Bn_value(n, p, g):
    B = [mp.mpf(1)]
    for m in range(1, n + 1):
        s = mp.mpf(0)
        for j in range(1, m + 1):
            s += g[j] * B[m - j]
        B.append(-p * s)
    return B[n]

# ---------------------------------------------------------------------------
# Real zeros of P_{n,1} = B_n/p on (0, p_c): sign-change scan + bisection.
# (Theorem guarantees n-1 simple real zeros there.)  sign(B_n) = sign(P) for p>0.
# ---------------------------------------------------------------------------
def zeros_Pn1(n, g, grid=6000):
    f = lambda p: Bn_value(n, p, g)
    lo, hi = mp.mpf(10)**(-9), p_c - mp.mpf(10)**(-12)
    xs = [lo + (hi - lo) * mp.mpf(i) / grid for i in range(grid + 1)]
    vals = [f(x) for x in xs]
    roots = []
    for i in range(grid):
        if vals[i] == 0:
            roots.append(xs[i])
        elif mp.sign(vals[i]) != mp.sign(vals[i + 1]):
            roots.append(mp.findroot(f, (xs[i], xs[i + 1]), solver='bisect',
                                     tol=mp.mpf(10)**(-30)))
    return sorted(roots)

GMAX = 130
g = [gcoef(j) for j in range(GMAX + 1)]

# ===========================================================================
# PANEL (a): zeros for consecutive n, and the climbing largest root.
# ===========================================================================
n_rows = [5, 6, 7, 8, 9, 10]
panel_a = {}
prev = None
for n in n_rows:
    r = zeros_Pn1(n, g)
    assert len(r) == n - 1, f"n={n}: expected {n-1} zeros, got {len(r)}"
    assert all(mp.mpf(0) < z < p_c for z in r), f"n={n}: zero outside (0,1/2)"
    if prev is not None:
        # strict interlacing of consecutive degrees: each gap of the smaller set
        # contains exactly one zero of the larger set.
        for i in range(len(prev) - 1):
            between = [z for z in r if prev[i] < z < prev[i + 1]]
            assert len(between) == 1, f"interlacing fails n={n} gap {i}"
    panel_a[n] = r
    prev = r

# largest root climbs toward p_c
larg = [panel_a[n][-1] for n in n_rows]
assert all(larg[i] < larg[i + 1] for i in range(len(larg) - 1)), "largest not increasing"
assert p_c - larg[-1] < p_c - larg[0], "largest not approaching edge"

with open(os.path.join(OUT, "panel_a.dat"), "w") as fh:
    for n in n_rows:
        for z in panel_a[n]:
            fh.write(f"{float(z):.10f} {n}\n")
with open(os.path.join(OUT, "panel_a_largest.dat"), "w") as fh:
    for n in n_rows:
        fh.write(f"{float(panel_a[n][-1]):.10f} {n}\n")

# ===========================================================================
# PANEL (b): closed-form density + edge asymptotic; verified against tail,
# total mass, and an independent empirical measure from the zeros.
# ===========================================================================
def yfun(p):
    return mp.acosh(1 / mp.sqrt(2 * p))

def density(p):                       # eq. neutral-staircase-density, r = 1
    y = yfun(p)
    return a1 / (mp.pi * p * mp.tanh(y) * (a1**2 + y**2))

def tail(p):                          # eq. neutral-staircase-tail, mu([p,1/2])
    return (2 / mp.pi) * mp.atan(yfun(p) / a1)

# total mass = 1, approached from the left endpoint at rate (1-tail) ~ 2/log(1/p).
# (The density is bathtub-shaped: it diverges slowly at p->0 as well as at the
# hard right edge, so a finite lower cutoff in a quadrature loses ~0.1 of mass;
# the exact tail  mu([p,1/2]) = (2/pi) arctan(y/a1) -> 1  is the mass statement.)
for e in (30, 60, 120):
    pp = mp.mpf(10)**(-e)
    rate = (1 - tail(pp)) * mp.log(1 / pp)
    assert abs(rate - 2) < mp.mpf("0.1"), f"mass rate {rate} at 1e-{e}"
mass_hi = tail(mp.mpf(10)**(-120))
assert mass_hi > mp.mpf("0.98") and mass_hi < 1, f"tail limit {mass_hi}"

# density = -d/dp tail  (two independent closed forms agree)
for pp in [mp.mpf("0.1"), mp.mpf("0.3"), mp.mpf("0.45")]:
    d_num = -mp.diff(tail, pp)
    assert abs(d_num - density(pp)) < mp.mpf("1e-20"), f"tail'/density mismatch at {pp}"

# edge coefficient:  density(p) * sqrt(1/2 - p) -> 1/(2 sqrt(C1))
edge_pred = 1 / (2 * mp.sqrt(C1))
edge_num = density(p_c - mp.mpf("1e-6")) * mp.sqrt(p_c - (p_c - mp.mpf("1e-6")))
assert abs(edge_num - edge_pred) < mp.mpf("1e-2"), f"edge coeff {edge_num} vs {edge_pred}"

# independent route: empirical tail of the n-zeros approaches the closed-form tail
n_emp = 26
zr = zeros_Pn1(n_emp, g)
for pp in [mp.mpf("0.15"), mp.mpf("0.3"), mp.mpf("0.42")]:
    emp = mp.mpf(sum(1 for z in zr if z >= pp)) / (n_emp - 1)
    assert abs(emp - tail(pp)) < mp.mpf("0.06"), f"empirical tail {emp} vs {tail(pp)} at {pp}"

DCAP = mp.mpf(8)
# density curve (bathtub: diverges at both ends; cap for display)
with open(os.path.join(OUT, "panel_b_density.dat"), "w") as fh:
    N = 200
    for i in range(N + 1):
        p = mp.mpf("1e-3") + (p_c - mp.mpf("1e-3") - mp.mpf("1e-4")) * mp.mpf(i) / N
        d = density(p)
        if d < DCAP:
            fh.write(f"{float(p):.8f} {float(d):.8f}\n")
# right-edge inverse-square-root asymptotic (near the hard edge only)
with open(os.path.join(OUT, "panel_b_edge.dat"), "w") as fh:
    N = 60
    for i in range(N + 1):
        p = mp.mpf("0.30") + (p_c - mp.mpf("0.30") - mp.mpf("1e-3")) * mp.mpf(i) / N
        d = edge_pred / mp.sqrt(p_c - p)
        if d < DCAP:
            fh.write(f"{float(p):.8f} {float(d):.8f}\n")

# ===========================================================================
# PANEL (c): sinc collapse.  Two n values show convergence; curve is the limit.
# ===========================================================================
def sinc(x):
    return 1 if x == 0 else mp.sin(x) / x

def ratio(n, lam, g):
    p = p_c - lam / n**2
    return Bn_value(n, p, g) / Bn_value(n, p_c, g)

lam_max = mp.mpf(40)
# convergence + first-zero checks
for n in (30, 60):
    err = mp.mpf(0)
    for k in range(0, 81):
        lam = lam_max * k / 80
        err = max(err, abs(ratio(n, lam, g) - sinc(mp.pi * mp.sqrt(lam / C1))))
    if n == 30:
        err30 = err
    else:
        err60 = err
assert err60 < err30, f"sinc error not shrinking: {err30} -> {err60}"
assert err60 < mp.mpf("0.05"), f"sinc error too large at n=60: {err60}"
# first sinc zero at lam = C1
assert abs(sinc(mp.pi * mp.sqrt(C1 / C1))) < mp.mpf("1e-40")

# limit curve
with open(os.path.join(OUT, "panel_c_sinc.dat"), "w") as fh:
    N = 150
    for i in range(N + 1):
        lam = lam_max * mp.mpf(i) / N
        fh.write(f"{float(lam):.6f} {float(sinc(mp.pi * mp.sqrt(lam / C1))):.8f}\n")
# marker series for two n
for n in (20, 60):
    with open(os.path.join(OUT, f"panel_c_n{n}.dat"), "w") as fh:
        N = 40
        for i in range(N + 1):
            lam = lam_max * mp.mpf(i) / N
            fh.write(f"{float(lam):.6f} {float(ratio(n, lam, g)):.8f}\n")

# ===========================================================================
# Independent check of the classical BESSEL table (a = 1) kept in section 11.
# ===========================================================================
bessel_expect = {1: (mp.mpf("0.712881"), mp.mpf("3.70743")),
                 2: (mp.mpf("0.800189"), mp.mpf("20.4155")),
                 3: (mp.mpf("0.835795"), mp.mpf("45.9321"))}
for r, (p_exp, C_exp) in bessel_expect.items():
    jz = mp.besseljzero(1, 2 * r - 1)      # tau_{1,r} = j_{1,2r-1}^2 / 4
    tau = jz**2 / 4
    m = mp.besselj(0, jz)                   # phi_1(tau) = J_0(j_{1,2r-1})
    p_r = 1 / (1 - m)
    C_r = (mp.pi**2 / 2) * p_r**2 * (-m) * tau
    assert abs(p_r - p_exp) < mp.mpf("5e-6"), f"Bessel p_{{1,{r}}}: {p_r} vs {p_exp}"
    assert abs(C_r - C_exp) < mp.mpf("5e-4"), f"Bessel C_{{1,{r}}}: {C_r} vs {C_exp}"

# ---------------------------------------------------------------------------
# Emit the inlined figure body (tikzpicture) for pasting into the paper.
# ---------------------------------------------------------------------------
def coords(fname):
    pts = []
    with open(os.path.join(OUT, fname)) as fh:
        for line in fh:
            x, y = line.split()
            pts.append(f"({x},{y})")
    return " ".join(pts)

fig = r"""\begin{figure}[t]
\centering
\resizebox{\textwidth}{!}{%
\begin{tikzpicture}
\begin{groupplot}[
    group style={group size=3 by 1, horizontal sep=1.65cm},
    width=5.9cm, height=5.2cm, scale only axis,
    tick label style={font=\normalsize},
    label style={font=\large},
    title style={font=\large, yshift=-1pt},
    ylabel near ticks, ylabel style={yshift=-3pt},
    every axis plot/.append style={line width=0.8pt},
]
%% (a) zeros climbing to the edge
\nextgroupplot[
    title={(a) zeros of \(P_{n,1}(p)\)},
    xlabel={\(p\)}, ylabel={\(n\)},
    xmin=0, xmax=0.53, ymin=4.4, ymax=10.6,
    ytick={5,6,7,8,9,10}, xtick={0,0.1,0.2,0.3,0.4,0.5},
    axis on top,
]
\addplot[cgreen, dashed, line width=0.7pt] coordinates {(0.5,4.4) (0.5,10.6)};
\node[cgreen, font=\normalsize, anchor=east, align=right] at (axis cs:0.497,5.3) {\(p_1\)\\\(=\tfrac12\)};
\addplot[cblue, mark=*, only marks, mark size=1.3pt] coordinates {%%A%%};
\addplot[cred, line width=0.7pt] coordinates {%%ALARG%%};
%% (b) limiting density with hard right edge
\nextgroupplot[
    title={(b) limiting density \(\mu_{f,1}'\)},
    xlabel={\(p\)}, ylabel={density},
    xmin=0, xmax=0.53, ymin=0, ymax=8,
    xtick={0,0.1,0.2,0.3,0.4,0.5},
    axis on top,
]
\addplot[cgreen, dashed, line width=0.7pt] coordinates {(0.5,0) (0.5,8)};
\addplot[cred, dashed, line width=1.0pt] coordinates {%%BEDGE%%};
\addplot[cblue] coordinates {%%BDENS%%};
\node[cred, font=\normalsize, anchor=east] at (axis cs:0.47,3.0) {\(\sim(p_1-p)^{-1/2}\)};
%% (c) sinc edge collapse
\nextgroupplot[
    title={(c) \(D_{n,1}(p_1-\lambda/n^2)/D_{n,1}(p_1)\)},
    xlabel={\(\lambda\)},
    xmin=0, xmax=40, ymin=-0.32, ymax=1.08,
    xtick={0,10,20,30,40},
    legend style={font=\normalsize, draw=none, fill=none, at={(0.97,0.97)}, anchor=north east},
    legend cell align=left,
    axis on top,
]
\addplot[cgreen, dashed, line width=0.6pt, forget plot] coordinates {(0,0) (40,0)};
\addplot[cblue, line width=1.0pt] coordinates {%%CSINC%%};
\addlegendentry{\(\sinc(\pi\sqrt{\lambda/\mathcal{C}_1})\)}
\addplot[cred, mark=o, only marks, mark size=1.4pt] coordinates {%%CN20%%};
\addlegendentry{\(n=20\)}
\addplot[cblue, mark=*, only marks, mark size=1.2pt] coordinates {%%CN60%%};
\addlegendentry{\(n=60\)}
\end{groupplot}
\end{tikzpicture}%
}
\caption{The exterior hierarchy at rank \(k=1\) for the neutral model \(f(t)=\cos(2\sqrt t)\), whose limiting measure is explicit (Corollary~\ref{cor:neutral-staircase-global}).  (a) The \(n-1\) real zeros of \(P_{n,1}\) for \(n=5,\dots,10\); consecutive degrees interlace and the largest zero increases to the endpoint \(p_1=\tfrac12\).  (b) The limiting density, diverging as \((p_1-p)^{-1/2}\) at the right hard edge (dashed curve); it also diverges as \(p\to0\).  (c) The edge ratio \(D_{n,1}(p_1-\lambda/n^2)/D_{n,1}(p_1)\) at \(n=20,60\) against its limit \(\sinc(\pi\sqrt{\lambda/\mathcal C_1})\), here with \(\mathcal C_1=\pi^4/32\).  The classical Bessel constants are listed in Section~\ref{sec:0f1}.}
\label{fig:sinc-hierarchy}
\end{figure}
"""
repl = {"%%A%%": "panel_a.dat", "%%ALARG%%": "panel_a_largest.dat",
        "%%BEDGE%%": "panel_b_edge.dat", "%%BDENS%%": "panel_b_density.dat",
        "%%CSINC%%": "panel_c_sinc.dat", "%%CN20%%": "panel_c_n20.dat",
        "%%CN60%%": "panel_c_n60.dat"}
for key, fname in repl.items():
    fig = fig.replace(key, coords(fname))
with open(os.path.join(OUT, "fig_plot.tex"), "w") as fh:
    fh.write(fig)

print("all assertions passed")
print(f"cosine model r=1:  p_c = 1/2,  C1 = pi^4/32 = {float(C1):.6f}")
print(f"panel (a): zeros for n in {n_rows}; largest {float(larg[0]):.5f} -> {float(larg[-1]):.5f} (edge 0.5)")
print(f"panel (b): tail(1e-120) = {float(mass_hi):.6f} -> 1; edge coeff 1/(2 sqrt C1) = {float(edge_pred):.6f}")
print(f"panel (c): sup|ratio - sinc|  n=30: {float(err30):.4f}   n=60: {float(err60):.4f}")
print("Bessel table (a=1) r=1,2,3 reproduced within tolerance")
print("ALL PASS: figure_sinc_hierarchy")
