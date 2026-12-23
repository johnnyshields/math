#!/usr/bin/env python3
r"""Paper section 11 (Cross-rank increments and ordered subclasses) -- sec:increments.

thm:q-rank-order: outward band nesting eq:q-band-order, the stationary
band, and the rate eq:q-rate.
High-precision mpmath (dps=50).  Everything an assert; exit 1 on failure.

Model:   D_q(z) = (-z;q)_inf/(z;q)_inf = prod_{m>=0} (1+q^m z)/(1-q^m z),  0<q<1.
         f_q(t) = D_q(-t) = prod_{m>=0} (1-q^m t)/(1+q^m t).

Parametrization (odd k):  f_q(q^{-k} s) = -Phi_{q,k}(s),
   Phi_{q,k}(s) = [(q/s;q)_k / (-q/s;q)_k] * [(s;q)_inf / (-s;q)_inf].
   M_{q,k} = max_{q<s<1} Phi_{q,k}(s),   P_{q,k} = 1/(1+M_{q,k}),  band I_k=[1-P,P].

L-representation (s=sqrt(q) e^u, q=e^{-a}, A_m=a(m+1/2), ell(x)=log tanh(x/2)):
   L_k(u) = sum_{m=0}^{k-1} ell(A_m+u) + sum_{m=0}^inf ell(A_m-u) = log Phi_{q,k}(sqrt q e^u).

Claims:
 (a) M_{q,k+2} < M_{q,k}  =>  P_{q,k} increasing  =>  I_1 ( I_3 ( I_5 ( ...
 (b) P_{q,k} -> P_q = 1/(1+M_q),  M_q = ((sqrt q;q)_inf/(-sqrt q;q)_inf)^2 = lim M_{q,k}.
 (c) P_q - P_{q,k} = C_q q^{k+1/2} + O(q^{2k+1}),  C_q = 2 M_q/((1-q)(1+M_q)^2).
 concavity: ell'(x)=1/sinh x>0, ell''(x)=-cosh x/sinh^2 x<0 on x>0.
"""
import sys
import mpmath as mp

mp.mp.dps = 50
FAIL = []
def check(name, cond, detail=""):
    print(f"  [{'ok' if cond else 'FAIL'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not cond: FAIL.append(name)

def fmt(x, d=12):
    return mp.nstr(x, d)

# --------------------------------------------------------------------------
# ell and derivatives
def ell(x):    return mp.log(mp.tanh(x/2))
def ellp(x):   return 1/mp.sinh(x)                 # d/dx log tanh(x/2)
def ellpp(x):  return -mp.cosh(x)/mp.sinh(x)**2

# infinite-sum truncation: term ~ 2 q^{m+1/2}, cut when negligible
def _Ntrunc(q):
    return int(mp.mpf(mp.mp.dps + 20) / (-mp.log10(q))) + 20

def Am(a, m): return a*(m + mp.mpf(1)/2)

def Lk(u, q, k):
    a = -mp.log(q); N = _Ntrunc(q)
    s1 = mp.fsum(ell(Am(a, m) + u) for m in range(k))
    s2 = mp.fsum(ell(Am(a, m) - u) for m in range(N))
    return s1 + s2

def Lkp(u, q, k):
    a = -mp.log(q); N = _Ntrunc(q)
    s1 = mp.fsum(ellp(Am(a, m) + u) for m in range(k))
    s2 = mp.fsum(ellp(Am(a, m) - u) for m in range(N))
    return s1 - s2

def Linf_pp0(q):        # L_inf''(0) = 2 sum ell''(A_m)
    a = -mp.log(q); N = _Ntrunc(q)
    return 2*mp.fsum(ellpp(Am(a, m)) for m in range(N))

# Phi via q-Pochhammer (independent route)
def Phi_qp(q, k, s):
    num = mp.qp(q/s, q, k) / mp.qp(-q/s, q, k)
    tail = mp.qp(s, q) / mp.qp(-s, q)
    return num * tail

# Phi via L-representation
def Phi_L(q, k, s):
    u = mp.log(s/mp.sqrt(q))
    return mp.exp(Lk(u, q, k))

# f_q via truncated product (ground truth)
def fq(q, t, N):
    return mp.fprod((1 - q**m*t)/(1 + q**m*t) for m in range(N))

# maximizer of L_k  (root of L_k')
def maximize(q, k):
    a = -mp.log(q); Aq = -Linf_pp0(q)
    u0 = -2*q**(k+mp.mpf(1)/2)/((1-q)*Aq)      # asymptotic guess
    if not (-a/2 < u0 < a/2):
        u0 = mp.mpf('-0.01')
    ustar = mp.findroot(lambda u: Lkp(u, q, k), u0)
    return ustar

def M_qk(q, k):
    return mp.exp(Lk(maximize(q, k), q, k))

def M_q_closed(q):
    return (mp.qp(mp.sqrt(q), q) / mp.qp(-mp.sqrt(q), q))**2

def M_q_Linf(q):        # exact stationary value via tanh-product: exp(L_inf(0)) = exp(2 sum ell(A_m))
    a = -mp.log(q); N = _Ntrunc(q)
    return mp.exp(2*mp.fsum(ell(Am(a, m)) for m in range(N)))

# --------------------------------------------------------------------------
print("="*78)
print("Geometric q-Edrei rank ordering -- thm:q-rank-order")
print("="*78)

QS = [mp.mpf('0.3'), mp.mpf('0.5'), mp.mpf('0.7')]

# ---- concavity of ell ----
print("\n-- concavity input: ell(x)=log tanh(x/2) --")
import sympy as sp
xx = sp.symbols('xx', positive=True)
ell_sym = sp.log(sp.tanh(xx/2))
d1 = sp.diff(ell_sym, xx)
d2 = sp.diff(ell_sym, xx, 2)
e1 = sp.simplify((d1 - 1/sp.sinh(xx)).rewrite(sp.exp))
e2 = sp.simplify((d2 + sp.cosh(xx)/sp.sinh(xx)**2).rewrite(sp.exp))
check("ell'(x) == 1/sinh(x) (sympy)", e1 == 0, f"ell'={sp.simplify(d1)}")
check("ell''(x) == -cosh/sinh^2 (sympy)", e2 == 0)
# independent high-precision numeric confirmation of ell''
num_ok = all(abs(mp.diff(ell, mp.mpf(g), 2) - ellpp(mp.mpf(g))) < mp.mpf(10)**(-30)
             for g in [0.1, 0.5, 1, 2, 5])
check("ell''(x) == -cosh/sinh^2 (mpmath, 30-digit)", num_ok)
grid_ok = all(ellp(mp.mpf(g)) > 0 and ellpp(mp.mpf(g)) < 0
              for g in [0.01, 0.1, 0.5, 1, 2, 5, 10])
check("ell'>0 and ell''<0 on grid x in (0,10]", grid_ok)

# ---- Phi identity: independent routes + ground-truth f_q ----
print("\n-- Phi routes agree and f_q(q^{-k}s) = -Phi_{q,k}(s) (odd k) --")
for q in QS:
    all_ok = True
    n_sampled = 0
    for k in [1, 3, 5]:
        for s in [q + (1-q)*mp.mpf(r) for r in ('0.2','0.5','0.8')]:
            p1 = Phi_qp(q, k, s)
            p2 = Phi_L(q, k, s)
            t = q**(-k)*s
            gt = fq(q, t, _Ntrunc(q))            # = -Phi for odd k
            ok = (abs(p1-p2) < mp.mpf(10)**(-40) and
                  abs(gt + p1) < mp.mpf(10)**(-30))
            n_sampled += 1
            if not ok:
                all_ok = False
                check(f"q={fmt(q,3)} k={k} s={fmt(s,4)}: Phi_qp==Phi_L==-f_q", ok,
                      f"qp={fmt(p1)} L={fmt(p2)} -f_q={fmt(-gt)}")
    # accumulate the actual outcome, not a literal True
    check(f"q={fmt(q,3)}: Phi_qp==Phi_L==-f_q at all {n_sampled} sampled (k,s)",
          all_ok and n_sampled > 0)

# ---- (a) nesting: M_{q,k} strictly decreasing in odd k ----
print("\n-- (a) nesting of odd-rank bands --")
Ptab = {}
for q in QS:
    Ms = {}
    for k in [1, 3, 5, 7]:
        Ms[k] = M_qk(q, k)
    dec = all(Ms[k+2] < Ms[k] for k in [1, 3, 5])
    check(f"q={fmt(q,3)}: M_{{q,k+2}} < M_{{q,k}} (k=1,3,5)", dec,
          "  ".join(f"M{k}={fmt(Ms[k],10)}" for k in [1,3,5,7]))
    Ps = {k: 1/(1+Ms[k]) for k in Ms}
    inc = all(Ps[k+2] > Ps[k] for k in [1, 3, 5])
    check(f"q={fmt(q,3)}: P_{{q,k}} strictly increasing => I_1(I_3(I_5(I_7", inc,
          "  ".join(f"P{k}={fmt(Ps[k],12)}" for k in [1,3,5,7]))
    # band nesting explicitly: [1-P_k, P_k] strictly inside [1-P_{k+2}, P_{k+2}]
    nested = all(Ps[k+2] > Ps[k] and (1-Ps[k+2]) < (1-Ps[k]) for k in [1,3,5])
    check(f"q={fmt(q,3)}: I_k=[1-P_k,P_k] strictly nested outward", nested)
    Ptab[q] = Ps

# ---- (b) stationary band and M_q closed form ----
print("\n-- (b) stationary band P_q and M_q closed form --")
for q in QS:
    Mq_closed = M_q_closed(q)
    # exact stationary value via independent tanh-product route (=exp L_inf(0))
    Mq_Linf = M_q_Linf(q)
    check(f"q={fmt(q,3)}: M_q closed form == exp(L_inf(0)) [independent routes, 40-digit]",
          abs(Mq_closed - Mq_Linf) < mp.mpf(10)**(-40),
          f"qp-closed={fmt(Mq_closed,16)}  tanh-prod={fmt(Mq_Linf,16)}")
    # and M_{q,k} converges to it as k grows (rate ~ q^{k+1/2})
    diffs = [abs(M_qk(q, k) - Mq_closed) for k in [5, 15, 25, 35]]
    check(f"q={fmt(q,3)}: M_{{q,k}} -> M_q monotonically (converges to stationary)",
          all(diffs[i+1] < diffs[i] for i in range(len(diffs)-1)),
          "|M_qk - M_q|=" + " ".join(fmt(d,4) for d in diffs))
    Pq = 1/(1+Mq_closed)
    # P_{q,k} increases to P_q
    conv = all(Ptab[q][k] < Pq for k in [1,3,5,7]) and (Pq - Ptab[q][7] > 0)
    check(f"q={fmt(q,3)}: P_{{q,k}} < P_q for all k, and -> P_q", conv,
          f"P_q={fmt(Pq,14)}  P_7={fmt(Ptab[q][7],14)}")

# ---- (c) THE RATE: P_q - P_{q,k} = C_q q^{k+1/2} + O(q^{2k+1}) ----
print("\n-- (c) rate constant fit  C_q = 2 M_q/((1-q)(1+M_q)^2) --")
print("     report: fitted (P_q-P_{q,k}) q^{-(k+1/2)} vs formula C_q")
for q in QS:
    Mq = M_q_closed(q)
    Pq = 1/(1+Mq)
    Cq = 2*Mq/((1-q)*(1+Mq)**2)
    Aq = -Linf_pp0(q)
    ks = [1, 3, 5, 7, 9, 11]
    print(f"\n  q = {fmt(q,4)} :  C_q (formula) = {fmt(Cq,20)}   M_q={fmt(Mq,12)}  A_q={fmt(Aq,10)}")
    fitted = {}
    for k in ks:
        Pk = 1/(1 + M_qk(q, k))
        fitted[k] = (Pq - Pk) * q**(-(k + mp.mpf(1)/2))
        print(f"     k={k:2d}:  P_q-P_qk = {fmt(Pq-Pk,10):>16}   ratio/q^(k+1/2) = {fmt(fitted[k],16)}")
    # convergence of fitted constant to Cq (monotone toward Cq; use largest k)
    err_big = abs(fitted[11] - Cq)
    check(f"q={fmt(q,3)}: fitted constant (k=11) -> C_q", err_big < mp.mpf('1e-4'),
          f"fit={fmt(fitted[11],16)}  C_q={fmt(Cq,16)}  |err|={fmt(err_big,6)}")
    # error should shrink as k grows: |fit_k - Cq| ~ q^k
    errs = [abs(fitted[k] - Cq) for k in ks]
    monotone = all(errs[i+1] < errs[i] for i in range(len(errs)-1))
    check(f"q={fmt(q,3)}: |fit_k - C_q| strictly decreasing in k (O(q^k) correction)",
          monotone, "errs=" + " ".join(fmt(e,4) for e in errs))
    # quantitative: ratio of successive errors ~ q^2 (since k steps by 2)
    ratio = errs[-1]/errs[-2]
    check(f"q={fmt(q,3)}: successive error ratio ~ q^2 = {fmt(q**2,6)} (correction O(q^{{2k+1}}))",
          abs(ratio - q**2) < q,   # loose: within O(q) of q^2
          f"ratio(k11/k9)={fmt(ratio,8)}  q^2={fmt(q**2,8)}")
    # cross-check u_k asymptotic:  u_k ~ -2 q^{k+1/2}/((1-q)A_q)
    for k in [7, 9, 11]:
        uk = maximize(q, k)
        uk_as = -2*q**(k+mp.mpf(1)/2)/((1-q)*Aq)
        rel = abs(uk - uk_as)/abs(uk_as)
        if k == 11:
            check(f"q={fmt(q,3)}: u_k asymptotic (k=11) matches to O(q^k)", rel < mp.mpf('0.05'),
                  f"u_11={fmt(uk,10)} approx={fmt(uk_as,10)} rel={fmt(rel,4)}")

# --------------------------------------------------------------------------
print("\n"+"="*78)
if FAIL:
    print(f"FAILURES ({len(FAIL)}): " + "; ".join(FAIL)); sys.exit(1)
else:
    print("ALL CHECKS PASSED")
