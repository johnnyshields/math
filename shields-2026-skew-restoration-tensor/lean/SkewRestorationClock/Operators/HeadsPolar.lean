/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPolar.lean (prime occurrences)
import SkewRestorationClock.Operators.HeadsEnter

/-!
# The first entry of the entering derivative

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, proof of `lem:enter`, the paragraph before `eq:polar`).

For one reading with `N = B - A = e f + ε X`, `e_0^T B = f` (the first row of `B` is `f`) and
`e_0^T X = 0`, the entering derivative on input `x` is `Q(x) = (B M_x - M_{Bx}) N - [B, M_{Nx}]`
(`entering`).  Its first entry on input `u` is `ε (f(x·Xu) - f(u·Xx))` (`first_entry`), where
`f(g) = f · coeffVec g` and `x·Xu` is the product of the series `x` and the series of the vector
`X u`.  Equivalently, the paper's expression `f(ux) - f(uAx) - f(xBu)` equals
`f(ux) + f(u)f(x) - f(uBx + xBu) + ε f(uXx)` (`first_entry_paper`), the identity used there.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- `f(g) = f · coeffVec g`. -/
noncomputable def fapp (f : Fin (w + 1) → K) (g : K⟦X⟧) : K := f ⬝ᵥ coeffVec w g

theorem mulMat_mulVec_zero (g : K⟦X⟧) (y : Fin (w + 1) → K) :
    (mulMat w g *ᵥ y) 0 = constantCoeff g * y 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulMat_apply, Fin.sum_univ_zero,
    Finset.sum_eq_single (0 : Fin (w + 1))]

theorem mulVec_N (f : Fin (w + 1) → K) (ε : K) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (v : Fin (w + 1) → K) :
    (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f + ε • X) *ᵥ v =
      (f ⬝ᵥ v) • coeffVec w (1 : K⟦X⟧) + ε • (X *ᵥ v) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  simp

theorem act_N (f : Fin (w + 1) → K) (ε : K) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (x : K⟦X⟧) :
    act (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f + ε • X) x =
      fapp f x • (1 : K⟦X⟧) + ε • act X x := by
  ext n
  by_cases h : n < w + 1
  · simp only [act, coeff_ofVec_of_lt _ h]
    rw [mulVec_N]
    simp [coeffVec_one_eq_single, coeff_one, fapp, Pi.single_apply]
    left
    rw [coeff_ofVec_of_lt _ h]
  · have hn : n ≠ 0 := by omega
    simp [act, coeff_ofVec_of_not_lt _ h, coeff_one, hn]

/-- **The first entry of the entering derivative** (proof of `lem:enter`): with `N = e f + ε X`,
`e_0^T B = f` and `e_0^T X = 0`, the entering derivative `Q(x)` of `entering` satisfies
`(Q(x) u)_0 = ε (f(x·Xu) - f(u·Xx))`. -/
theorem first_entry (B X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (f : Fin (w + 1) → K) (ε : K)
    (hB : ∀ j, B 0 j = f j) (hX : ∀ j, X 0 j = 0) (u x : K⟦X⟧) :
    (entering B (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f + ε • X) x *ᵥ coeffVec w u) 0 =
      ε * (fapp f (x * act X u) - fapp f (u * act X x)) := by
  have hBv : ∀ v, (B *ᵥ v) 0 = f ⬝ᵥ v := fun v => by
    simp [Matrix.mulVec, dotProduct, hB]
  have hXv : ∀ v, (X *ᵥ v) 0 = 0 := fun v => by
    simp [Matrix.mulVec, dotProduct, hX]
  set N := Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f + ε • X with hN
  have hXx : constantCoeff (act X x) = 0 := by
    have := hXv (coeffVec w x)
    simpa [act, ← coeff_zero_eq_constantCoeff_apply, coeff_ofVec_of_lt _ (Nat.succ_pos w)] using this
  have hNx : constantCoeff (act N x) = fapp f x := by
    rw [hN, act_N]
    simp [fapp, hXx]
  have hXu : (X *ᵥ coeffVec w u) 0 = 0 := hXv _
  unfold entering
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  have e1 : (B * mulMat w x - mulMat w (act B x)) *ᵥ (N *ᵥ coeffVec w u) =
      ε • ((B * mulMat w x - mulMat w (act B x)) *ᵥ (X *ᵥ coeffVec w u)) := by
    rw [hN, mulVec_N, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      mulMat_act_mulVec_one, smul_zero, zero_add]
  rw [e1]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, hBv]
  have e2 : mulMat w x *ᵥ (X *ᵥ coeffVec w u) = coeffVec w (x * act X u) := by
    rw [← coeffVec_act X u, mulMat_mulVec]
  have e3 : mulMat w (act N x) *ᵥ coeffVec w u = coeffVec w (act N x * u) := mulMat_mulVec _ _
  have e4 : (mulMat w (act B x) *ᵥ (X *ᵥ coeffVec w u)) 0 = 0 := by
    rw [mulMat_mulVec_zero, hXu, mul_zero]
  have e5 : (mulMat w (act N x) *ᵥ (B *ᵥ coeffVec w u)) 0 = fapp f x * (f ⬝ᵥ coeffVec w u) := by
    rw [mulMat_mulVec_zero, hNx, hBv]
  have e6 : f ⬝ᵥ coeffVec w (act N x * u) =
      fapp f x * (f ⬝ᵥ coeffVec w u) + ε * fapp f (u * act X x) := by
    rw [hN, act_N]
    have : (fapp f x • (1 : K⟦X⟧) + ε • act X x) * u =
        fapp f x • u + ε • (u * act X x) := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_comm (act X x) u]
    rw [this]
    have h1 : coeffVec w (fapp f x • u + ε • (u * act X x)) =
        fapp f x • coeffVec w u + ε • coeffVec w (u * act X x) := by
      ext i; simp [coeffVec]
    rw [h1, dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp [fapp]
  rw [← Matrix.mulVec_mulVec, hBv, e2, e4, e3, e5, e6]
  simp only [fapp]
  ring

theorem fapp_add (f : Fin (w + 1) → K) (g h : K⟦X⟧) : fapp f (g + h) = fapp f g + fapp f h := by
  simp only [fapp]
  rw [show coeffVec w (g + h) = coeffVec w g + coeffVec w h by ext i; simp [coeffVec], dotProduct_add]

theorem fapp_sub (f : Fin (w + 1) → K) (g h : K⟦X⟧) : fapp f (g - h) = fapp f g - fapp f h := by
  simp only [fapp]
  rw [show coeffVec w (g - h) = coeffVec w g - coeffVec w h by ext i; simp [coeffVec], dotProduct_sub]

theorem fapp_smul (f : Fin (w + 1) → K) (c : K) (g : K⟦X⟧) : fapp f (c • g) = c * fapp f g := by
  simp only [fapp]
  rw [show coeffVec w (c • g) = c • coeffVec w g by ext i; simp [coeffVec], dotProduct_smul]
  simp

theorem fapp_zero (f : Fin (w + 1) → K) : fapp f (0 : K⟦X⟧) = 0 := by
  have : coeffVec w (0 : K⟦X⟧) = 0 := by ext i; simp [coeffVec]
  simp [fapp, this]

theorem fapp_one (f : Fin (w + 1) → K) (g : K⟦X⟧) : fapp f (g * 1) = fapp f g := by
  rw [mul_one]

/-- **The first entry in the paper's form**: for `A = B - e f - ε X`,
`f(ux) - f(u·Ax) - f(x·Bu) = f(ux) + f(u)f(x) - f(u·Bx + x·Bu) + ε f(u·Xx)`. -/
theorem first_entry_paper (B A X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (f : Fin (w + 1) → K)
    (ε : K) (hA : A = B - (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f + ε • X)) (u x : K⟦X⟧) :
    fapp f (u * x) - fapp f (u * act A x) - fapp f (x * act B u) =
      fapp f (u * x) + fapp f u * fapp f x -
        (fapp f (u * act B x) + fapp f (x * act B u)) + ε * fapp f (u * act X x) := by
  rw [hA, act_sub, act_N, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_one, fapp_sub,
    fapp_add, fapp_smul, fapp_smul]
  ring

/-- The polarized energy of one reading at `(u, x)` for a head with difference `N = B - A` and
driver `B`: `tr(M_u N M_x N) - tr(M_u M_{Bx} N) - tr(M_x M_{Bu} N)`.  This is the symmetric bilinear
form of `eq:energy` with `T = M_u` and the moving multiplier `Z = M_{Bu}` of the self derivative
(`Z = M_{B_d u}` for full heads). -/
noncomputable def polarEnergy (B N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u x : K⟦X⟧) : K :=
  Matrix.trace (mulMat w u * N * mulMat w x * N) -
    Matrix.trace (mulMat w u * mulMat w (act B x) * N) -
    Matrix.trace (mulMat w x * mulMat w (act B u) * N)

theorem trace_mul_e_f (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (f : Fin (w + 1) → K) :
    Matrix.trace (Y * Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f) =
      f ⬝ᵥ (Y *ᵥ coeffVec w (1 : K⟦X⟧)) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem trace_e_f_mul (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (f : Fin (w + 1) → K) :
    Matrix.trace (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f * Y) =
      (f ᵥ* Y) ⬝ᵥ coeffVec w (1 : K⟦X⟧) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm]

/-- **Expansion of the polarized energy**: the terms involving `f` are `f(u)f(x) - f(uBx + xBu)`
plus the mixed term `ε f(xXu + uXx)`; the rest is quadratic and linear in `X`. -/
theorem polarEnergy_split (B X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (f : Fin (w + 1) → K)
    (ε : K) (u x : K⟦X⟧) :
    polarEnergy B (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f + ε • X) u x =
      fapp f u * fapp f x + ε * (fapp f (x * act X u) + fapp f (u * act X x)) +
        ε ^ 2 * Matrix.trace (mulMat w u * X * mulMat w x * X) -
        fapp f (u * act B x) - fapp f (x * act B u) -
        ε * (Matrix.trace (mulMat w u * mulMat w (act B x) * X) +
          Matrix.trace (mulMat w x * mulMat w (act B u) * X)) := by
  set E := Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) f with hE
  have hMe : ∀ g : K⟦X⟧, mulMat w g *ᵥ coeffVec w (1 : K⟦X⟧) = coeffVec w g := fun g => by
    rw [mulMat_mulVec, mul_one]
  have hME : ∀ g : K⟦X⟧, mulMat w g * E = Matrix.vecMulVec (coeffVec w g) f := fun g => by
    rw [hE, Matrix.mul_vecMulVec, hMe]
  have hfe : ∀ (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (g : K⟦X⟧),
      Matrix.trace (Y * mulMat w g * E) = f ⬝ᵥ (Y *ᵥ coeffVec w g) := fun Y g => by
    rw [Matrix.mul_assoc, hME, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  unfold polarEnergy
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  have hop : ∀ (c : K) (v : Fin (w + 1) → K), MulOpposite.op c • v = c • v := fun c v => by
    ext i; simp [mul_comm]
  have a1 : Matrix.trace (mulMat w u * E * mulMat w x * E) = fapp f u * fapp f x := by
    rw [hfe, ← Matrix.mulVec_mulVec, hE, Matrix.vecMulVec_mulVec, hop,
      Matrix.mulVec_smul, hMe, dotProduct_smul]
    simp only [fapp, smul_eq_mul]
    ring
  have a2 : Matrix.trace (mulMat w u * X * mulMat w x * E) = fapp f (u * act X x) := by
    rw [hfe, ← Matrix.mulVec_mulVec, ← coeffVec_act X x, mulMat_mulVec]
    rfl
  have a3 : Matrix.trace (mulMat w u * E * mulMat w x * X) = fapp f (x * act X u) := by
    have : Matrix.trace (mulMat w u * E * mulMat w x * X) =
        Matrix.trace (mulMat w x * X * mulMat w u * E) := by
      rw [Matrix.mul_assoc (mulMat w u * E), Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this, hfe, ← Matrix.mulVec_mulVec, ← coeffVec_act X u, mulMat_mulVec]
    rfl
  have a4 : ∀ g : K⟦X⟧, Matrix.trace (mulMat w u * mulMat w g * E) = fapp f (u * g) := fun g => by
    rw [hfe, mulMat_mulVec]; rfl
  have a5 : ∀ g : K⟦X⟧, Matrix.trace (mulMat w x * mulMat w g * E) = fapp f (x * g) := fun g => by
    rw [hfe, mulMat_mulVec]; rfl
  rw [a1, a2, a3, a4, a5]
  ring

/-- **`eq:polar`.**  Let the mate have heads `B^±`, initial heads `A^± = B^± - (e f_± ± X)` and the
source heads `B^{s±}`, `A^{s±} = B^{s±} - e f^s_±` (`X = 0` on the source).  Assume the three
observed common values: the polarized energy sum, the sum of the first entries
`f(ux) - f(uAx) - f(xBu)`, and the sum of `f(ux)`, each equal on the mate and on the source
(`hE`, `hF`, `hf`; supplied by `lem:paired` and `eq:energy`).  Then, with `D = B^+ - B^-`,
`r = f_+ - f_-`:
`2 tr(M_u X M_x X) = tr((M_x M_{Du} + M_u M_{Dx}) X) - r(x·Xu)`. -/
theorem eq_polar (Bp Bm Ap Am Bsp Bsm Asp Asm X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (fp fm fsp fsm : Fin (w + 1) → K)
    (hAp : Ap = Bp - (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fp + (1 : K) • X))
    (hAm : Am = Bm - (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fm + (-1 : K) • X))
    (hAsp : Asp = Bsp - (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fsp + (1 : K) • 0))
    (hAsm : Asm = Bsm - (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fsm + (-1 : K) • 0))
    (u x : K⟦X⟧)
    (hE : polarEnergy Bp (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fp + (1 : K) • X) u x +
        polarEnergy Bm (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fm + (-1 : K) • X) u x =
      polarEnergy Bsp (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fsp + (1 : K) • 0) u x +
        polarEnergy Bsm (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fsm + (-1 : K) • 0) u x)
    (hF : (fapp fp (u * x) - fapp fp (u * act Ap x) - fapp fp (x * act Bp u)) +
        (fapp fm (u * x) - fapp fm (u * act Am x) - fapp fm (x * act Bm u)) =
      (fapp fsp (u * x) - fapp fsp (u * act Asp x) - fapp fsp (x * act Bsp u)) +
        (fapp fsm (u * x) - fapp fsm (u * act Asm x) - fapp fsm (x * act Bsm u)))
    (hf : fapp fp (u * x) + fapp fm (u * x) = fapp fsp (u * x) + fapp fsm (u * x)) :
    2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
      Matrix.trace ((mulMat w x * mulMat w (act (Bp - Bm) u) +
          mulMat w u * mulMat w (act (Bp - Bm) x)) * X) -
        fapp (fp - fm) (x * act X u) := by
  have e1 := first_entry_paper Bp Ap X fp (1 : K) hAp u x
  have e2 := first_entry_paper Bm Am X fm (-1 : K) hAm u x
  have e3 := first_entry_paper Bsp Asp 0 fsp (1 : K) hAsp u x
  have e4 := first_entry_paper Bsm Asm 0 fsm (-1 : K) hAsm u x
  rw [polarEnergy_split, polarEnergy_split, polarEnergy_split, polarEnergy_split] at hE
  have h0 : ∀ y : K⟦X⟧, act (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) y = 0 := fun y => by
    ext n; by_cases h : n < w + 1 <;> simp [act, coeff_ofVec_of_lt, h, coeff_ofVec_of_not_lt]
  have hl : Matrix.trace ((mulMat w x * mulMat w (act (Bp - Bm) u) +
      mulMat w u * mulMat w (act (Bp - Bm) x)) * X) =
      (Matrix.trace (mulMat w u * mulMat w (act Bp x) * X) +
        Matrix.trace (mulMat w x * mulMat w (act Bp u) * X)) -
      (Matrix.trace (mulMat w u * mulMat w (act Bm x) * X) +
        Matrix.trace (mulMat w x * mulMat w (act Bm u) * X)) := by
    simp only [act_sub, mulMat_sub, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add,
      Matrix.trace_sub]
    ring
  have hr : fapp (fp - fm) (x * act X u) = fapp fp (x * act X u) - fapp fm (x * act X u) := by
    simp [fapp, sub_dotProduct]
  simp only [h0, mul_zero, fapp_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero] at hE e3 e4
  rw [hl, hr]
  linear_combination hE + e1 + e2 - e3 - e4 - hF + hf

/-- **`lem:enter`.**  Under the paired hypotheses (the vanishing of `Q^+ + Q^-` for every input, and
the observed common values of the polarized energy, of the first entries and of `f(ux)` against the
source heads), the decomposition `B^± - A^± = e f_± ± X`, `e_0^T X = 0`, `eq:comm` and `eq:polar`
hold. -/
theorem lem_enter (Bp Bm Ap Am Bsp Bsm Asp Asm : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (fsp fsm : Fin (w + 1) → K)
    (hAp0 : ∀ j, Ap 0 j = 0) (hAm0 : ∀ j, Am 0 j = 0)
    (hopp : ∀ i, i ≠ 0 → ∀ j, (Bp - Ap) i j + (Bm - Am) i j = 0)
    (hpair : ∀ u : K⟦X⟧, entering Bp (Bp - Ap) u + entering Bm (Bm - Am) u = 0)
    (hAsp : Asp = Bsp - (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fsp + (1 : K) • 0))
    (hAsm : Asm = Bsm - (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fsm + (-1 : K) • 0))
    (hE : ∀ (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u x : K⟦X⟧),
      Bp - Ap = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0) + (1 : K) • X →
      Bm - Am = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bm 0) + (-1 : K) • X →
      polarEnergy Bp (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0) + (1 : K) • X) u x +
        polarEnergy Bm (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bm 0) + (-1 : K) • X) u x =
      polarEnergy Bsp (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fsp + (1 : K) • 0) u x +
        polarEnergy Bsm (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) fsm + (-1 : K) • 0) u x)
    (hF : ∀ (u x : K⟦X⟧),
      (fapp (Bp 0) (u * x) - fapp (Bp 0) (u * act Ap x) - fapp (Bp 0) (x * act Bp u)) +
        (fapp (Bm 0) (u * x) - fapp (Bm 0) (u * act Am x) - fapp (Bm 0) (x * act Bm u)) =
      (fapp fsp (u * x) - fapp fsp (u * act Asp x) - fapp fsp (x * act Bsp u)) +
        (fapp fsm (u * x) - fapp fsm (u * act Asm x) - fapp fsm (x * act Bsm u)))
    (hf : ∀ u x : K⟦X⟧, fapp (Bp 0) (u * x) + fapp (Bm 0) (u * x) =
      fapp fsp (u * x) + fapp fsm (u * x)) :
    ∃ X : Matrix (Fin (w + 1)) (Fin (w + 1)) K, (∀ j, X 0 j = 0) ∧
      Bp - Ap = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0) + (1 : K) • X ∧
      Bm - Am = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bm 0) + (-1 : K) • X ∧
      (∀ u x : K⟦X⟧,
        ((Bp - Bm) * mulMat w (act X x) - mulMat w (act X x) * (Bp - Bm)) *ᵥ coeffVec w u =
          ((Bp - Bm) * mulMat w (act X u) - mulMat w (act X u) * (Bp - Bm)) *ᵥ coeffVec w x) ∧
      ∀ u x : K⟦X⟧, 2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
        Matrix.trace ((mulMat w x * mulMat w (act (Bp - Bm) u) +
          mulMat w u * mulMat w (act (Bp - Bm) x)) * X) -
          fapp (Bp 0 - Bm 0) (x * act X u) := by
  obtain ⟨X, hX0, hp, hm, hc⟩ := lem_enter_comm Bp Bm Ap Am hAp0 hAm0 hopp hpair
  refine ⟨X, hX0, hp, hm, hc, fun u x => ?_⟩
  exact eq_polar Bp Bm Ap Am Bsp Bsm Asp Asm X (Bp 0) (Bm 0) fsp fsm
    (by rw [← hp]; abel) (by rw [← hm]; abel) hAsp hAsm u x (hE X u x hp hm) (hF u x) (hf u x)

end SkewRestorationClock.Operators
