r"""Paper appendix A (Spectral-image Schur tests) -- app:spectral-tests.
"""
import sympy as sp
e = sp.symbols('e0:12')
def dget(k):
    if k<0: return sp.Integer(0)
    if k==0: return sp.Integer(1)      # dhat_0 = 1 (Toeplitz convention, per paper)
    return e[k] if k<len(e) else 0
def schur(lam):
    r=len(lam); M=sp.zeros(r,r)
    for i in range(1,r+1):
        for j in range(1,r+1):
            M[i-1,j-1]=dget(lam[i-1]-i+j)
    return sp.expand(M.det())
def R(r,k):
    if r==0 or k==0: return sp.Integer(1)
    return schur([k]*r)
fails=[]
for r in range(1,5):
    for k in range(1,5):
        lhs=sp.expand(R(r,k)**2)
        rhs=sp.expand(R(r,k-1)*R(r,k+1)+R(r-1,k)*R(r+1,k))
        ok=sp.simplify(lhs-rhs)==0
        print(f"  [{'ok ' if ok else 'FAIL'}] T-system (r,k)=({r},{k})")
        if not ok: fails.append((r,k))
if fails:
    raise SystemExit(f"T-system FAILS at (r,k) = {fails}")
print("T-SYSTEM OK")
