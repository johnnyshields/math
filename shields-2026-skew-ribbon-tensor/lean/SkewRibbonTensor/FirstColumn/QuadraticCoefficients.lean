/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.PrefixOps

/-!
# First-column switch coefficients

The linear and polarized quadratic switch identities (`eq:switch-quadratic`) and
the mixed quadratic coefficient used in `subsec:shortening`.
-/

open scoped Matrix

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor Finset MvPolynomial

/-! ### Linear and polarized quadratic switch equations (`eq:switch-quadratic`) -/

section SwitchQuadratic

/-- Direct-side diagonal difference `φ_i = B_i(1 + A_i) - b(1 + a)` (`subsec:switches`). -/
def phi {m : ℕ} (A B : Fin m → ℤ) (i : Fin m) : ℤ :=
  B i * (1 + A i) - B ⟨0, i.pos⟩ * (1 + A ⟨0, i.pos⟩)

/-- Reflected-side diagonal difference `ψ_i = A_i(1 + B_i) - a(1 + b)` (`subsec:switches`). -/
def psi {m : ℕ} (A B : Fin m → ℤ) (i : Fin m) : ℤ :=
  A i * (1 + B i) - A ⟨0, i.pos⟩ * (1 + B ⟨0, i.pos⟩)

/-- Quadratic switch expression `ρ_i` (`subsec:switches`), with `ρ_0 = 0`. -/
def rho {m : ℕ} (P Pb A B : Fin m → ℤ) (i : Fin m) : ℤ :=
  if i.val = 0 then 0 else
    (1 + B ⟨0, i.pos⟩) * (B i - B ⟨0, i.pos⟩) -
      A ⟨0, i.pos⟩ * (A i - A ⟨0, i.pos⟩) + P i * phi A B i - Pb i * psi A B i

/-- Column discrepancy `ω_i = 1 - B_i + A_i` (`subsec:switches`). -/
def omega {m : ℕ} (A B : Fin m → ℤ) (i : Fin m) : ℤ := 1 - B i + A i

/-- Jump `d_i = B_i - b` at switches and `0` elsewhere (`subsec:switches`). -/
def d {m : ℕ} (P Q _A B : Fin m → ℤ) (i : Fin m) : ℤ :=
  if Q i ≠ P i then B i - B ⟨0, i.pos⟩ else 0

/-- Signed quadratic variable `ζ_i = (1 - 2 a) ρ_i` for equal heads (`subsec:switches`). -/
def zeta {m : ℕ} (P Pb A B : Fin m → ℤ) (i : Fin m) : ℤ :=
  (1 - 2 * A ⟨0, i.pos⟩) * rho P Pb A B i

lemma phi_sub_psi {m : ℕ} (A B : Fin m → ℤ) (i : Fin m) :
    phi A B i - psi A B i = (B i - B ⟨0, i.pos⟩) - (A i - A ⟨0, i.pos⟩) := by
  unfold phi psi; ring

lemma rho_zero {m : ℕ} (P Pb A B : Fin m → ℤ) (hm : 0 < m) :
    rho P Pb A B ⟨0, hm⟩ = 0 := by simp [rho]

lemma zeta_zero {m : ℕ} (P Pb A B : Fin m → ℤ) (hm : 0 < m) :
    zeta P Pb A B ⟨0, hm⟩ = 0 := by simp [zeta, rho_zero]

private lemma basis1_add {m i : ℕ} (f0 fu g0 gu : ℚ) :
    basis1 m i f0 fu + basis1 m i g0 gu = basis1 m i (f0 + g0) (fu + gu) := by
  funext r; simp only [basis1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
  ring

private lemma basis2_add {m i j k : ℕ} (f0 fu fv fuv g0 gu gv guv : ℚ) :
    basis2 m i j k f0 fu fv fuv + basis2 m i j k g0 gu gv guv =
      basis2 m i j k (f0 + g0) (fu + gu) (fv + gv) (fuv + guv) := by
  funext r; simp only [basis2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
  ring

private lemma basis1_sub {m i : ℕ} (f0 fu g0 gu : ℚ) :
    basis1 m i f0 fu - basis1 m i g0 gu = basis1 m i (f0 - g0) (fu - gu) := by
  funext r; simp only [basis1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub]
  ring

private lemma basis2_sub {m i j k : ℕ} (f0 fu fv fuv g0 gu gv guv : ℚ) :
    basis2 m i j k f0 fu fv fuv - basis2 m i j k g0 gu gv guv =
      basis2 m i j k (f0 - g0) (fu - gu) (fv - gv) (fuv - guv) := by
  funext r; simp only [basis2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub]
  ring

private lemma basis1_opPhi {m i : ℕ} (hi0 : 0 < i) (hi : i < m) (hm : 0 < m)
    (Cmask A B : Fin m → ℤ) (hC0 : Cmask ⟨0, hm⟩ = 1) :
    let y1 := basis1 m i 0 1
    let a : ℚ := A ⟨0, hm⟩; let b : ℚ := B ⟨0, hm⟩
    let Ai : ℚ := A ⟨i, hi⟩; let Bi : ℚ := B ⟨i, hi⟩; let Ci : ℚ := Cmask ⟨i, hi⟩
    TruncCongrBox 1 0
      (tMul (opPhi y1 (fun r => (C (A r : ℚ) : R2)) (fun r => (C (B r : ℚ) : R2)) *ᵥ
          prefixU y1 (fun r => (C (Cmask r : ℚ) : R2)))
        (tInv (prefixU y1 (fun r => (C (Cmask r : ℚ) : R2))) 1))
      (basis1 m i (b * (1 + a))
        (Bi * (Ci + 1 + Ai * (Ci + a) + b * (1 + a)) - b * (1 + a) * Ci)) := by
  set y1 := basis1 m i 0 1
  have hy0 : ∀ h0 : 0 < m, y1 ⟨0, h0⟩ = 0 := fun h0 => by simp [y1, basis1, basisVec, hi0.ne]
  have hU : TruncCongrBox 1 0 (prefixU y1 (fun r => (C (Cmask r : ℚ) : R2)))
      (basis1 m i 1 (Cmask ⟨i, hi⟩)) := by
    have h1 := basis1_opD hi0 hi Cmask (TruncCongrBox.refl (basis1 m i 1 0))
    have ht : basis1 m i 1 0 = tOne := by funext r; simp [basis1, basisVec, tOne]
    rw [ht] at h1; simpa [prefixU, hC0, y1] using h1
  have hU0 : ∀ h0 : 0 < m, prefixU y1 (fun r => (C (Cmask r : ℚ) : R2)) ⟨0, h0⟩ = 1 :=
    fun h0 => prefixU_zero hy0 _ (by simp [hC0])
  have hX := basis1_opX hi0 hi hU
  have hA := basis1_opD hi0 hi A hU
  have hXA := TruncCongrBox.add hX hA
  rw [basis1_add] at hXA
  have hB := basis1_opD hi0 hi B hXA
  have hB' : TruncCongrBox 1 0 (opPhi y1 (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) *ᵥ
      prefixU y1 (fun r => C (Cmask r : ℚ)))
      (basis1 m i (B ⟨0, hm⟩ * (1 + A ⟨0, hm⟩))
        (B ⟨i, hi⟩ * (Cmask ⟨i, hi⟩ + 1 + A ⟨i, hi⟩ * (Cmask ⟨i, hi⟩ + A ⟨0, hm⟩) +
          B ⟨0, hm⟩ * (1 + A ⟨0, hm⟩)))) := by
    rw [opPhi, ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
    simpa only [mul_one] using hB
  have hinv := basis1_tInv hi0 hi hU0 hU
  have hmul := TruncCongrBox.trans (TruncCongrBox.tMul hB' hinv)
    (basis1_tMul hi _ _ 1 (-(Cmask ⟨i, hi⟩ : ℚ)))
  convert hmul using 1
  funext r; simp only [basis1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub, map_mul,
    map_one, map_neg]; ring

private lemma basis1_opPsi {m i : ℕ} (hi0 : 0 < i) (hi : i < m) (hm : 0 < m)
    (Cmask A B : Fin m → ℤ) (hC0 : Cmask ⟨0, hm⟩ = 1) :
    let y1 := basis1 m i 0 1
    let a : ℚ := A ⟨0, hm⟩; let b : ℚ := B ⟨0, hm⟩
    let Ai : ℚ := A ⟨i, hi⟩; let Bi : ℚ := B ⟨i, hi⟩; let Ci : ℚ := Cmask ⟨i, hi⟩
    TruncCongrBox 1 0
      (tMul (opPsi y1 (fun r => (C (A r : ℚ) : R2)) (fun r => (C (B r : ℚ) : R2)) *ᵥ
          prefixU y1 (fun r => (C (Cmask r : ℚ) : R2)))
        (tInv (prefixU y1 (fun r => (C (Cmask r : ℚ) : R2))) 1))
      (basis1 m i (a * (1 + b))
        (Ai * (Ci + a) + a + Bi * (Ai * (Ci + a) + b * a) - a * (1 + b) * Ci)) := by
  set y1 := basis1 m i 0 1
  have hy0 : ∀ h0 : 0 < m, y1 ⟨0, h0⟩ = 0 := fun h0 => by simp [y1, basis1, basisVec, hi0.ne]
  have hU : TruncCongrBox 1 0 (prefixU y1 (fun r => (C (Cmask r : ℚ) : R2)))
      (basis1 m i 1 (Cmask ⟨i, hi⟩)) := by
    have h1 := basis1_opD hi0 hi Cmask (TruncCongrBox.refl (basis1 m i 1 0))
    have ht : basis1 m i 1 0 = tOne := by funext r; simp [basis1, basisVec, tOne]
    rw [ht] at h1; simpa [prefixU, hC0, y1] using h1
  have hU0 : ∀ h0 : 0 < m, prefixU y1 (fun r => (C (Cmask r : ℚ) : R2)) ⟨0, h0⟩ = 1 :=
    fun h0 => prefixU_zero hy0 _ (by simp [hC0])
  have hA := basis1_opD hi0 hi A hU; have hX := basis1_opX hi0 hi hA
  have hB := basis1_opD hi0 hi B hA; have hinv := basis1_tInv hi0 hi hU0 hU
  have hXB : TruncCongrBox 1 0 (opPsi y1 (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) *ᵥ
      prefixU y1 (fun r => C (Cmask r : ℚ)))
      (basis1 m i (A ⟨0, hm⟩ * 1 + B ⟨0, hm⟩ * (A ⟨0, hm⟩ * 1))
        (A ⟨i, hi⟩ * (Cmask ⟨i, hi⟩ + A ⟨0, hm⟩ * 1) + A ⟨0, hm⟩ * 1 +
          B ⟨i, hi⟩ * (A ⟨i, hi⟩ * (Cmask ⟨i, hi⟩ + A ⟨0, hm⟩ * 1) +
            B ⟨0, hm⟩ * (A ⟨0, hm⟩ * 1)))) := by
    rw [opPsi, ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
    simpa only [basis1_add] using TruncCongrBox.add hX hB
  have hmul := TruncCongrBox.trans (TruncCongrBox.tMul hXB hinv)
    (basis1_tMul hi _ _ 1 (-(Cmask ⟨i, hi⟩ : ℚ)))
  convert hmul using 1
  funext r; simp only [basis1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub, map_mul,
    map_one, map_neg]; ring

private lemma coeff_eval1Hom_single (i : ℕ) (p : GridRing) :
    (eval1Hom i p).coeff (Finsupp.single 0 1) = p.coeff (Finsupp.single i 1) := by
  let f : Unit → ℕ := fun _ => i
  let g : Unit → Fin 2 := fun _ => 0
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  have hg : Function.Injective g := fun _ _ _ => Subsingleton.elim _ _
  let kill : GridRing →ₐ[ℚ] MvPolynomial Unit ℚ := MvPolynomial.killCompl hf
  let ren : MvPolynomial Unit ℚ →ₐ[ℚ] R2 := MvPolynomial.rename g
  have heval : eval1Hom i = ren.toRingHom.comp kill.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun j => ?_)
    · change eval1Hom i (C q) = MvPolynomial.rename g (MvPolynomial.killCompl hf (C q))
      rw [MvPolynomial.killCompl_C, MvPolynomial.rename_C]
      exact MvPolynomial.eval₂_C _ _ q
    · change eval1Hom i (X j) = MvPolynomial.rename g (MvPolynomial.killCompl hf (X j))
      rw [eval1Hom, MvPolynomial.eval₂Hom_X']
      by_cases h : j = i
      · subst j
        have hk : kill (X i) = X () := by
          change MvPolynomial.killCompl hf (X (f ())) = X ()
          rw [← MvPolynomial.rename_X f (), MvPolynomial.killCompl_rename_app]
        rw [show MvPolynomial.killCompl hf (X i) = X () from hk,
          MvPolynomial.rename_X, ite_eq_left rfl]
      · have hout : j ∉ Set.range f := fun ⟨_, h'⟩ => h h'.symm
        rw [MvPolynomial.killCompl, MvPolynomial.aeval_X, dite_eq_right hout, map_zero,
          ite_eq_right h]
  rw [heval]
  change (MvPolynomial.rename g (MvPolynomial.killCompl hf p)).coeff _ = _
  have h := MvPolynomial.coeff_rename_mapDomain g hg (MvPolynomial.killCompl hf p)
    (Finsupp.single () 1)
  rw [MvPolynomial.coeff_killCompl, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h
  exact h

/-- Raw linear coefficient in `eq:prefix-test`, before any vanishing assumption. -/
theorem linear_prefix_coeff {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (hm : 0 < m) (hP0 : P ⟨0, hm⟩ = 1) (hQ0 : Q ⟨0, hm⟩ = 1)
    (hPb0 : Pb ⟨0, hm⟩ = 1) (hQb0 : Qb ⟨0, hm⟩ = 1)
    (i : Fin m) (hi0 : 0 < i.val) (hpair : Q i - P i = Qb i - Pb i) :
    (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb) (intMask Qb)
      (intMask A) (intMask B) i).coeff (Finsupp.single i.val 1) =
        (sigma P Q i.val : ℚ) * ((phi A B i : ℚ) - (psi A B i : ℚ)) := by
  have hi : i.val < m := i.isLt
  set y1 := basis1 m i.val 0 1
  have hgrid0 : ∀ hm : 0 < m, gridSeries m ⟨0, hm⟩ = 0 := fun hm => by simp [gridSeries]
  have heval : (fun r => eval1Hom i.val (prefixDiff (gridSeries m) (intMask P) (intMask Q)
      (intMask Pb) (intMask Qb) (intMask A) (intMask B) r)) =
      prefixDiff y1 (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
        (fun r => C (Pb r : ℚ)) (fun r => C (Qb r : ℚ))
        (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) := by
    rw [map_prefixDiff (eval1Hom i.val) hgrid0
      (fun _ => by simp [intMask, hP0]) (fun _ => by simp [intMask, hQ0])
      (fun _ => by simp [intMask, hPb0]) (fun _ => by simp [intMask, hQb0])]
    rw [eval1Hom_gridSeries hi0 hi]; simp [intMask, y1]
  have hQ := basis1_opPhi hi0 hi hm Q A B hQ0
  have hP := basis1_opPhi hi0 hi hm P A B hP0
  have hQb := basis1_opPsi hi0 hi hm Qb A B hQb0
  have hPb := basis1_opPsi hi0 hi hm Pb A B hPb0
  have hdiff := TruncCongrBox.sub (TruncCongrBox.sub hQ hP) (TruncCongrBox.sub hQb hPb)
  rw [basis1_sub, basis1_sub, basis1_sub] at hdiff
  have hsub := (hdiff i) (Finsupp.single 0 1) (by simp) (by simp)
  change ((prefixDiff y1 (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
    (fun r => C (Pb r : ℚ)) (fun r => C (Qb r : ℚ))
    (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ))) i - _).coeff _ = 0 at hsub
  rw [coeff_sub, basis1_coeff_u hi0 hi] at hsub
  have hpair' : (Qb i : ℚ) - Pb i = Q i - P i := by exact_mod_cast hpair.symm
  have hsig : (sigma P Q i.val : ℚ) = Q i - P i := by
    rw [sigma_of_lt hi]; simp only [Fin.eta]; push_cast; rfl
  have hphi : (phi A B i : ℚ) = B i * (1 + A i) - B ⟨0, hm⟩ * (1 + A ⟨0, hm⟩) := by
    unfold phi; push_cast; rfl
  have hpsi : (psi A B i : ℚ) = A i * (1 + B i) - A ⟨0, hm⟩ * (1 + B ⟨0, hm⟩) := by
    unfold psi; push_cast; rfl
  rw [← coeff_eval1Hom_single, congrFun heval i, hsig, hphi, hpsi]
  simp only [Fin.eta] at hsub
  linear_combination hsub - (A i * (1 + B i) - A ⟨0, hm⟩ * (1 + B ⟨0, hm⟩)) * hpair'

theorem switch_linear {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (i : Fin m) (hi0 : 0 < i.val) :
    sigma P Q i.val * (phi A B i - psi A B i) = 0 := by
  have h := linear_prefix_coeff (A := A) (B := B) H.hm H.hP0 H.hQ0 H.hPb0 H.hQb0 i hi0 (H.hpair i)
  rw [H.h_deg1 i (Finsupp.single i.val 1) (by simp)] at h
  exact_mod_cast h.symm

lemma switch_eq_at {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {i : Fin m} (hi0 : 0 < i.val)
    (hsw : sigma P Q i.val ≠ 0) :
    phi A B i = psi A B i ∧ B i - B ⟨0, H.hm⟩ = A i - A ⟨0, H.hm⟩ := by
  have h1 := switch_linear H i hi0
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact absurd h0 hsw
  · have h2 : phi A B i = psi A B i := sub_eq_zero.mp h0
    refine ⟨h2, ?_⟩
    have := phi_sub_psi A B i; omega

private def b2Mul (x y : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1, x.1 * y.2.2.1 + x.2.2.1 * y.1,
    x.1 * y.2.2.2 + x.2.2.2 * y.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1)

private def b2OpX (x : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (x.1, x.2.1 + x.1, x.2.2.1 + x.1, x.2.2.2 + x.2.1 + x.2.2.1 + 2 * x.1)

private def b2OpD (D0 Di Dj Dk : ℚ) (x : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (D0 * x.1, Di * (x.2.1 + D0 * x.1), Dj * (x.2.2.1 + D0 * x.1),
    Dk * (x.2.2.2 + Di * x.2.1 + Dj * x.2.2.1 + D0 * (Di + Dj) * x.1))

private def b2Inv (x : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (1, -x.2.1, -x.2.2.1, -x.2.2.2 + 2 * x.2.1 * x.2.2.1)

private def b2Add (x y : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

private noncomputable abbrev b2Basis (m i j k : ℕ) (x : ℚ × ℚ × ℚ × ℚ) : Trunc m R2 :=
  basis2 m i j k x.1 x.2.1 x.2.2.1 x.2.2.2

private lemma b2_add_congr {m i j k : ℕ} {f g : Trunc m R2} (x y : ℚ × ℚ × ℚ × ℚ)
    (hf : TruncCongrBox 1 1 f (b2Basis m i j k x)) (hg : TruncCongrBox 1 1 g (b2Basis m i j k y)) :
    TruncCongrBox 1 1 (f + g) (b2Basis m i j k (b2Add x y)) := by
  simpa only [b2Basis, b2Add, basis2_add] using TruncCongrBox.add hf hg

private lemma b2_mul_congr {m i j k : ℕ} {f g : Trunc m R2} (hk : k < m) (hk_eq : k = i + j)
    (x y : ℚ × ℚ × ℚ × ℚ) (hf : TruncCongrBox 1 1 f (b2Basis m i j k x))
    (hg : TruncCongrBox 1 1 g (b2Basis m i j k y)) :
    TruncCongrBox 1 1 (tMul f g) (b2Basis m i j k (b2Mul x y)) :=
  TruncCongrBox.trans (TruncCongrBox.tMul hf hg)
    (basis2_tMul hk hk_eq x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2)

private lemma basis2_U {m i j k : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (hk : k < m)
    (hk_eq : k = i + j) (hm : 0 < m) (D : Fin m → ℤ) (hD0 : D ⟨0, hm⟩ = 1) :
    TruncCongrBox 1 1 (prefixU (basis2 m i j k 0 1 1 0) (fun r => (C (D r : ℚ) : R2)))
      (b2Basis m i j k (b2OpD 1 (D ⟨i, by omega⟩) (D ⟨j, by omega⟩) (D ⟨k, hk⟩) (1, 0, 0, 0))) := by
  have h := basis2_opD hi0 hj0 hk hk_eq D (TruncCongrBox.refl (basis2 m i j k 1 0 0 0))
  have ht : basis2 m i j k 1 0 0 0 = tOne := by funext r; simp [basis2, basisVec, tOne]
  rw [ht] at h
  simpa [prefixU, hD0, b2Basis, b2OpD] using h

private lemma basis2_opPhi_term {m i j k : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (hk : k < m)
    (hk_eq : k = i + j) (hm : 0 < m) (Cmask A B : Fin m → ℤ) (hC0 : Cmask ⟨0, hm⟩ = 1) :
    let y2 := basis2 m i j k 0 1 1 0
    let a : ℚ := A ⟨0, hm⟩; let b : ℚ := B ⟨0, hm⟩
    let Ai : ℚ := A ⟨i, by omega⟩; let Aj : ℚ := A ⟨j, by omega⟩; let Ak : ℚ := A ⟨k, hk⟩
    let Bi : ℚ := B ⟨i, by omega⟩; let Bj : ℚ := B ⟨j, by omega⟩; let Bk : ℚ := B ⟨k, hk⟩
    let Ci : ℚ := Cmask ⟨i, by omega⟩; let Cj : ℚ := Cmask ⟨j, by omega⟩
    let Ck : ℚ := Cmask ⟨k, hk⟩
    let U := b2OpD 1 Ci Cj Ck (1, 0, 0, 0)
    let V := b2OpD b Bi Bj Bk (b2Add (b2OpX U) (b2OpD a Ai Aj Ak U))
    let T := b2Mul V (b2Inv U)
    TruncCongrBox 1 1
      (tMul (opPhi y2 (fun r => (C (A r : ℚ) : R2)) (fun r => (C (B r : ℚ) : R2)) *ᵥ
          prefixU y2 (fun r => (C (Cmask r : ℚ) : R2)))
        (tInv (prefixU y2 (fun r => (C (Cmask r : ℚ) : R2))) 1))
      (basis2 m i j k T.1 T.2.1 T.2.2.1 T.2.2.2) := by
  intro y2 a b Ai Aj Ak Bi Bj Bk Ci Cj Ck U V T
  let u := prefixU y2 (fun r => (C (Cmask r : ℚ) : R2))
  have hy0 : ∀ h0 : 0 < m, y2 ⟨0, h0⟩ = 0 := fun h0 => by
    simp [y2, basis2, basisVec, hi0.ne, hj0.ne]
  have hU : TruncCongrBox 1 1 u (b2Basis m i j k U) :=
    basis2_U hi0 hj0 hk hk_eq hm Cmask hC0
  have hU0 : ∀ h0 : 0 < m, u ⟨0, h0⟩ = 1 := fun h0 =>
    prefixU_zero hy0 _ (by simp [hC0])
  let DA := b2OpD a Ai Aj Ak U
  let W := b2Add (b2OpX U) DA
  have hX : TruncCongrBox 1 1 (opX y2 *ᵥ u) (b2Basis m i j k (b2OpX U)) :=
    basis2_opX hi0 hj0 hk hk_eq hU
  have hA : TruncCongrBox 1 1 (opD y2 (fun r => C (A r : ℚ)) *ᵥ u) (b2Basis m i j k DA) :=
    basis2_opD hi0 hj0 hk hk_eq A hU
  have hXA : TruncCongrBox 1 1 ((opX y2 + opD y2 (fun r => C (A r : ℚ))) *ᵥ u)
      (b2Basis m i j k W) := by
    rw [Matrix.add_mulVec]
    exact b2_add_congr (b2OpX U) DA hX hA
  have hV : TruncCongrBox 1 1 (opPhi y2 (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) *ᵥ u)
      (b2Basis m i j k V) := by
    rw [opPhi, ← Matrix.mulVec_mulVec]
    exact basis2_opD hi0 hj0 hk hk_eq B hXA
  have hU1 : U.1 = 1 := by change (1 : ℚ) * 1 = 1; exact mul_one 1
  have hU' : TruncCongrBox 1 1 u (basis2 m i j k 1 U.2.1 U.2.2.1 U.2.2.2) := by
    simpa only [b2Basis, hU1] using hU
  have hInv : TruncCongrBox 1 1 (tInv u 1) (b2Basis m i j k (b2Inv U)) :=
    basis2_tInv hi0 hj0 hk hk_eq hU0 hU'
  exact b2_mul_congr hk hk_eq V (b2Inv U) hV hInv

private lemma basis2_opPsi_term {m i j k : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (hk : k < m)
    (hk_eq : k = i + j) (hm : 0 < m) (Cmask A B : Fin m → ℤ) (hC0 : Cmask ⟨0, hm⟩ = 1) :
    let y2 := basis2 m i j k 0 1 1 0
    let a : ℚ := A ⟨0, hm⟩; let b : ℚ := B ⟨0, hm⟩
    let Ai : ℚ := A ⟨i, by omega⟩; let Aj : ℚ := A ⟨j, by omega⟩; let Ak : ℚ := A ⟨k, hk⟩
    let Bi : ℚ := B ⟨i, by omega⟩; let Bj : ℚ := B ⟨j, by omega⟩; let Bk : ℚ := B ⟨k, hk⟩
    let Ci : ℚ := Cmask ⟨i, by omega⟩; let Cj : ℚ := Cmask ⟨j, by omega⟩
    let Ck : ℚ := Cmask ⟨k, hk⟩
    let U := b2OpD 1 Ci Cj Ck (1, 0, 0, 0)
    let DA := b2OpD a Ai Aj Ak U
    let V := b2Add (b2OpX DA) (b2OpD b Bi Bj Bk DA)
    let T := b2Mul V (b2Inv U)
    TruncCongrBox 1 1
      (tMul (opPsi y2 (fun r => (C (A r : ℚ) : R2)) (fun r => (C (B r : ℚ) : R2)) *ᵥ
          prefixU y2 (fun r => (C (Cmask r : ℚ) : R2)))
        (tInv (prefixU y2 (fun r => (C (Cmask r : ℚ) : R2))) 1))
      (basis2 m i j k T.1 T.2.1 T.2.2.1 T.2.2.2) := by
  intro y2 a b Ai Aj Ak Bi Bj Bk Ci Cj Ck U DA V T
  let u := prefixU y2 (fun r => (C (Cmask r : ℚ) : R2))
  let au := opD y2 (fun r => C (A r : ℚ)) *ᵥ u
  have hy0 : ∀ h0 : 0 < m, y2 ⟨0, h0⟩ = 0 := fun h0 => by
    simp [y2, basis2, basisVec, hi0.ne, hj0.ne]
  have hU : TruncCongrBox 1 1 u (b2Basis m i j k U) :=
    basis2_U hi0 hj0 hk hk_eq hm Cmask hC0
  have hU0 : ∀ h0 : 0 < m, u ⟨0, h0⟩ = 1 := fun h0 =>
    prefixU_zero hy0 _ (by simp [hC0])
  have hA : TruncCongrBox 1 1 au (b2Basis m i j k DA) :=
    basis2_opD hi0 hj0 hk hk_eq A hU
  have hX : TruncCongrBox 1 1 (opX y2 *ᵥ au) (b2Basis m i j k (b2OpX DA)) :=
    basis2_opX hi0 hj0 hk hk_eq hA
  have hB : TruncCongrBox 1 1 (opD y2 (fun r => C (B r : ℚ)) *ᵥ au)
      (b2Basis m i j k (b2OpD b Bi Bj Bk DA)) :=
    basis2_opD hi0 hj0 hk hk_eq B hA
  have hV : TruncCongrBox 1 1 (opPsi y2 (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) *ᵥ u)
      (b2Basis m i j k V) := by
    rw [opPsi, ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
    exact b2_add_congr (b2OpX DA) (b2OpD b Bi Bj Bk DA) hX hB
  have hU1 : U.1 = 1 := by change (1 : ℚ) * 1 = 1; exact mul_one 1
  have hU' : TruncCongrBox 1 1 u (basis2 m i j k 1 U.2.1 U.2.2.1 U.2.2.2) := by
    simpa only [b2Basis, hU1] using hU
  have hInv : TruncCongrBox 1 1 (tInv u 1) (b2Basis m i j k (b2Inv U)) :=
    basis2_tInv hi0 hj0 hk hk_eq hU0 hU'
  exact b2_mul_congr hk hk_eq V (b2Inv U) hV hInv

/-- Polarized quadratic switch equation `eq:switch-quadratic` (`subsec:switches`). -/
theorem switch_quadratic {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {i j k : Fin m}
    (hi0 : 0 < i.val) (hj0 : 0 < j.val) (hk_eq : k.val = i.val + j.val) :
    (sigma P Q i.val + sigma P Q j.val) * rho P Pb A B k -
      sigma P Q i.val * rho P Pb A B j - sigma P Q j.val * rho P Pb A B i =
      (sigma P Q i.val * d P Q A B i + sigma P Q j.val * d P Q A B j) * omega A B k +
        (sigma P Q k.val * psi A B k - sigma P Q i.val * psi A B i) * tau P Pb j.val +
        (sigma P Q k.val * psi A B k - sigma P Q j.val * psi A B j) * tau P Pb i.val := by
  have hk : k.val < m := k.isLt
  set y2 := basis2 m i.val j.val k.val 0 1 1 0
  have hgrid0 : ∀ hm : 0 < m, gridSeries m ⟨0, hm⟩ = 0 := fun hm => by simp [gridSeries]
  have heval : (fun r => eval2Hom i.val j.val (prefixDiff (gridSeries m) (intMask P) (intMask Q)
      (intMask Pb) (intMask Qb) (intMask A) (intMask B) r)) =
      prefixDiff y2 (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
        (fun r => C (Pb r : ℚ)) (fun r => C (Qb r : ℚ))
        (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) := by
    rw [map_prefixDiff (eval2Hom i.val j.val) hgrid0
      (fun hm => by simp [intMask, H.hP0]) (fun hm => by simp [intMask, H.hQ0])
      (fun hm => by simp [intMask, H.hPb0]) (fun hm => by simp [intMask, H.hQb0])]
    rw [eval2Hom_gridSeries hi0 hj0 hk hk_eq]; simp [intMask, y2]
  have hQ := basis2_opPhi_term hi0 hj0 hk hk_eq H.hm Q A B H.hQ0
  have hP := basis2_opPhi_term hi0 hj0 hk hk_eq H.hm P A B H.hP0
  have hQb := basis2_opPsi_term hi0 hj0 hk hk_eq H.hm Qb A B H.hQb0
  have hPb := basis2_opPsi_term hi0 hj0 hk hk_eq H.hm Pb A B H.hPb0
  have hdiff := TruncCongrBox.sub (TruncCongrBox.sub hQ hP) (TruncCongrBox.sub hQb hPb)
  rw [basis2_sub, basis2_sub, basis2_sub] at hdiff
  have hcoeff_zero := eval2Hom_prefixDiff_vanish (i := i.val) (j := j.val) H k
    (ν := Finsupp.single 0 1 + Finsupp.single 1 1)
    (fun h => by have := congrArg (fun t : Fin 2 →₀ ℕ => t 0) h; simp at this)
    (by simp) (by simp)
  rw [congrFun heval k] at hcoeff_zero
  have hbox := (hdiff k) (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp) (by simp)
  change ((prefixDiff y2 (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
    (fun r => C (Pb r : ℚ)) (fun r => C (Qb r : ℚ))
    (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ))) k - _).coeff _ = 0 at hbox
  simp only [coeff_sub, hcoeff_zero, zero_sub, neg_eq_zero] at hbox
  rw [basis2_coeff_uv hi0 hj0 hk hk_eq] at hbox
  have hlin (r : Fin m) (hr : 0 < r.val) :
      ((Q r : ℚ) - P r) * ((A r - A ⟨0, H.hm⟩) - (B r - B ⟨0, H.hm⟩)) = 0 := by
    have h := switch_linear H r hr
    rw [sigma_of_lt r.isLt, phi_sub_psi] at h
    simp only [Fin.eta] at h
    have hz : (Q r - P r) * ((A r - A ⟨0, H.hm⟩) - (B r - B ⟨0, H.hm⟩)) = 0 := by
      linear_combination -h
    exact_mod_cast hz
  have hp_i : (Qb i : ℚ) = Q i + Pb i - P i := by
    exact_mod_cast (by have := H.hpair i; omega : Qb i = Q i + Pb i - P i)
  have hp_j : (Qb j : ℚ) = Q j + Pb j - P j := by
    exact_mod_cast (by have := H.hpair j; omega : Qb j = Q j + Pb j - P j)
  have hp_k : (Qb k : ℚ) = Q k + Pb k - P k := by
    exact_mod_cast (by have := H.hpair k; omega : Qb k = Q k + Pb k - P k)
  have hsig_i : (sigma P Q i.val : ℚ) = Q i - P i := by
    rw [sigma_of_lt i.isLt]; simp only [Fin.eta]; push_cast; rfl
  have hsig_j : (sigma P Q j.val : ℚ) = Q j - P j := by
    rw [sigma_of_lt j.isLt]; simp only [Fin.eta]; push_cast; rfl
  have hsig_k : (sigma P Q k.val : ℚ) = Q k - P k := by
    rw [sigma_of_lt hk]; simp only [Fin.eta]; push_cast; rfl
  have htau_i : (tau P Pb i.val : ℚ) = Pb i - P i := by
    rw [tau_of_lt i.isLt]; simp only [Fin.eta]; push_cast; rfl
  have htau_j : (tau P Pb j.val : ℚ) = Pb j - P j := by
    rw [tau_of_lt j.isLt]; simp only [Fin.eta]; push_cast; rfl
  have hrho_i : (rho P Pb A B i : ℚ) = (1 + B ⟨0, H.hm⟩) * (B i - B ⟨0, H.hm⟩) -
      A ⟨0, H.hm⟩ * (A i - A ⟨0, H.hm⟩) +
      P i * (B i * (1 + A i) - B ⟨0, H.hm⟩ * (1 + A ⟨0, H.hm⟩)) -
      Pb i * (A i * (1 + B i) - A ⟨0, H.hm⟩ * (1 + B ⟨0, H.hm⟩)) := by
    unfold rho phi psi; rw [ite_eq_right hi0.ne']; push_cast; rfl
  have hrho_j : (rho P Pb A B j : ℚ) = (1 + B ⟨0, H.hm⟩) * (B j - B ⟨0, H.hm⟩) -
      A ⟨0, H.hm⟩ * (A j - A ⟨0, H.hm⟩) +
      P j * (B j * (1 + A j) - B ⟨0, H.hm⟩ * (1 + A ⟨0, H.hm⟩)) -
      Pb j * (A j * (1 + B j) - A ⟨0, H.hm⟩ * (1 + B ⟨0, H.hm⟩)) := by
    unfold rho phi psi; rw [ite_eq_right hj0.ne']; push_cast; rfl
  have hrho_k : (rho P Pb A B k : ℚ) = (1 + B ⟨0, H.hm⟩) * (B k - B ⟨0, H.hm⟩) -
      A ⟨0, H.hm⟩ * (A k - A ⟨0, H.hm⟩) +
      P k * (B k * (1 + A k) - B ⟨0, H.hm⟩ * (1 + A ⟨0, H.hm⟩)) -
      Pb k * (A k * (1 + B k) - A ⟨0, H.hm⟩ * (1 + B ⟨0, H.hm⟩)) := by
    unfold rho phi psi; rw [ite_eq_right (by omega : k.val ≠ 0)]; push_cast; rfl
  have hpsi_i : (psi A B i : ℚ) = A i * (1 + B i) - A ⟨0, H.hm⟩ * (1 + B ⟨0, H.hm⟩) := by
    unfold psi; push_cast; rfl
  have hpsi_j : (psi A B j : ℚ) = A j * (1 + B j) - A ⟨0, H.hm⟩ * (1 + B ⟨0, H.hm⟩) := by
    unfold psi; push_cast; rfl
  have hpsi_k : (psi A B k : ℚ) = A k * (1 + B k) - A ⟨0, H.hm⟩ * (1 + B ⟨0, H.hm⟩) := by
    unfold psi; push_cast; rfl
  have hom_k : (omega A B k : ℚ) = 1 - B k + A k := by unfold omega; push_cast; rfl
  have hq : ((sigma P Q i.val + sigma P Q j.val) * rho P Pb A B k -
      sigma P Q i.val * rho P Pb A B j - sigma P Q j.val * rho P Pb A B i : ℚ) =
      (((sigma P Q i.val * d P Q A B i + sigma P Q j.val * d P Q A B j) * omega A B k +
        (sigma P Q k.val * psi A B k - sigma P Q i.val * psi A B i) * tau P Pb j.val +
        (sigma P Q k.val * psi A B k - sigma P Q j.val * psi A B j) * tau P Pb i.val : ℤ) : ℚ) := by
    push_cast
    rw [hsig_i, hsig_j, hsig_k, htau_i, htau_j, hrho_i, hrho_j, hrho_k, hpsi_i, hpsi_j, hpsi_k,
      hom_k]
    have hd (r : Fin m) : ((Q r : ℚ) - P r) * (d P Q A B r : ℚ) =
        (Q r - P r) * (B r - B ⟨0, H.hm⟩) := by
      by_cases h : Q r = P r <;> simp [d, h, Int.cast_sub]
    rw [hd i, hd j]
    simp only [b2Mul, b2OpX, b2OpD, b2Inv, b2Add, Fin.eta, hp_i, hp_j, hp_k] at hbox
    linear_combination hbox + (A k - Q j + 1) * hlin i hi0 +
      (A k - Q i + 1) * hlin j hj0 + (Q i + Q j) * hlin k (by omega)
  exact_mod_cast hq

/-- Combined linear and polarized quadratic consequences of degree-1 and degree-2 vanishing. -/
theorem switch_linear_and_quadratic {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) :
    (∀ i : Fin m, 0 < i.val →
      sigma P Q i.val * (phi A B i - psi A B i) = 0 ∧
        (sigma P Q i.val ≠ 0 → phi A B i = psi A B i ∧ B i - B ⟨0, H.hm⟩ = A i - A ⟨0, H.hm⟩)) ∧
    (∀ i j k : Fin m, 0 < i.val → 0 < j.val → k.val = i.val + j.val →
      (sigma P Q i.val + sigma P Q j.val) * rho P Pb A B k -
        sigma P Q i.val * rho P Pb A B j - sigma P Q j.val * rho P Pb A B i =
        (sigma P Q i.val * d P Q A B i + sigma P Q j.val * d P Q A B j) * omega A B k +
          (sigma P Q k.val * psi A B k - sigma P Q i.val * psi A B i) * tau P Pb j.val +
          (sigma P Q k.val * psi A B k - sigma P Q j.val * psi A B j) * tau P Pb i.val) :=
  ⟨fun i hi0 => ⟨switch_linear H i hi0, fun hsw => switch_eq_at H hi0 hsw⟩,
   fun _ _ _ hi0 hj0 hk_eq => switch_quadratic H hi0 hj0 hk_eq⟩

private lemma coeff_eval2Hom_mixed {i j : ℕ} (hij : i ≠ j) (p : GridRing) :
    (eval2Hom i j p).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) =
      p.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  classical
  let f : Fin 2 → ℕ := fun n => if n = 0 then i else j
  have hf : Function.Injective f := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all [f]
  have hkill (n : Fin 2) :
      (MvPolynomial.killCompl hf : GridRing →ₐ[ℚ] R2) (X (f n)) = X n := by
    rw [← MvPolynomial.rename_X f n, MvPolynomial.killCompl_rename_app]
  have hhom : eval2Hom i j = (MvPolynomial.killCompl hf : GridRing →ₐ[ℚ] R2).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun t => ?_)
    · change eval2Hom i j (C q) = MvPolynomial.killCompl hf (C q)
      exact (MvPolynomial.eval₂_C _ _ q).trans (MvPolynomial.killCompl_C hf q).symm
    · change eval2Hom i j (X t) = MvPolynomial.killCompl hf (X t)
      rw [eval2Hom, MvPolynomial.eval₂Hom_X']
      by_cases hti : t = i
      · subst t
        simpa [f, hij] using (hkill 0).symm
      · by_cases htj : t = j
        · subst t
          simpa [f, hij.symm] using (hkill 1).symm
        · have hout : t ∉ Set.range f := by
            rintro ⟨n, rfl⟩
            fin_cases n
            · exact hti rfl
            · exact htj rfl
          rw [MvPolynomial.killCompl, MvPolynomial.aeval_X, dite_eq_right hout]
          simp only [ite_eq_right hti, ite_eq_right htj, zero_add]
  rw [hhom]
  change (MvPolynomial.killCompl hf p).coeff _ = _
  rw [MvPolynomial.coeff_killCompl]
  simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single, f]

/-- The raw mixed quadratic coefficient for shortening: `j` is a nonswitch and the
two target columns agree along the step `j`, from `0` and from `i`. No vanishing
hypothesis is used. -/
theorem mixed_prefix_coeff_period_shift {m : ℕ} {P Q A B : Fin m → ℤ}
    (hm : 0 < m) (hP0 : P ⟨0, hm⟩ = 1) (hQ0 : Q ⟨0, hm⟩ = 1)
    (hA : IsBinaryMask A) (hB : IsBinaryMask B) {i j k : Fin m}
    (hi0 : 0 < i.val) (hj0 : 0 < j.val) (hk_eq : k.val = i.val + j.val) (hij : i.val ≠ j.val)
    (hjmask : Q j = P j) (hAj : A j = A ⟨0, hm⟩) (hBj : B j = B ⟨0, hm⟩)
    (hAk : A k = A i) (hBk : B k = B i) :
    (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask P) (intMask Q)
        (intMask A) (intMask B) k).coeff (Finsupp.single i.val 1 + Finsupp.single j.val 1) =
      ((2 + (P k : ℚ) - P j) * (Q i - P i) + (Q i + P j) * (Q k - P k)) *
        ((B i - B ⟨0, hm⟩) - (A i - A ⟨0, hm⟩)) := by
  let y := basis2 m i.val j.val k.val 0 1 1 0
  have hgrid0 : ∀ h : 0 < m, gridSeries m ⟨0, h⟩ = 0 := fun h => by simp [gridSeries]
  have heval : (fun r => eval2Hom i.val j.val
      (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask P) (intMask Q)
        (intMask A) (intMask B) r)) =
      prefixDiff y (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
        (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
        (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) := by
    rw [map_prefixDiff (eval2Hom i.val j.val) hgrid0
      (fun _ => by simp [intMask, hP0]) (fun _ => by simp [intMask, hQ0])
      (fun _ => by simp [intMask, hP0]) (fun _ => by simp [intMask, hQ0])]
    rw [eval2Hom_gridSeries hi0 hj0 k.isLt hk_eq]
    simp [intMask, y]
  rw [← coeff_eval2Hom_mixed hij, congrFun heval k]
  have hQΦ := basis2_opPhi_term hi0 hj0 k.isLt hk_eq hm Q A B hQ0
  have hPΦ := basis2_opPhi_term hi0 hj0 k.isLt hk_eq hm P A B hP0
  have hQΨ := basis2_opPsi_term hi0 hj0 k.isLt hk_eq hm Q A B hQ0
  have hPΨ := basis2_opPsi_term hi0 hj0 k.isLt hk_eq hm P A B hP0
  have hd := TruncCongrBox.sub (TruncCongrBox.sub hQΦ hPΦ) (TruncCongrBox.sub hQΨ hPΨ)
  rw [basis2_sub, basis2_sub, basis2_sub] at hd
  have hc := hd k (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp) (by simp)
  rw [coeff_sub, basis2_coeff_uv hi0 hj0 k.isLt hk_eq] at hc
  change (prefixDiff y (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ)) (fun r => C (P r : ℚ))
    (fun r => C (Q r : ℚ)) (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) k).coeff _ - _ = 0 at hc
  rw [sub_eq_zero.mp hc]
  simp only [b2Mul, b2OpX, b2OpD, b2Inv, b2Add, Fin.eta, hjmask, hAj, hBj, hAk, hBk]
  have sq (x : ℤ) (hx : x = 0 ∨ x = 1) : (x : ℚ) ^ 2 = x := by
    rcases hx with rfl | rfl <;> norm_num
  linear_combination (Q i - P i) *
    (sq (B i) (hB i) - sq (A i) (hA i) +
      sq (A ⟨0, hm⟩) (hA ⟨0, hm⟩) - sq (B ⟨0, hm⟩) (hB ⟨0, hm⟩))

end SwitchQuadratic

/-! ### Weighted row support -/

private def rowWeight (μ : ℕ →₀ ℕ) : ℕ := μ.sum fun i e => i * e

private lemma rowWeight_add (μ ν : ℕ →₀ ℕ) : rowWeight (μ + ν) = rowWeight μ + rowWeight ν := by
  exact Finsupp.sum_add_index (fun i _ => mul_zero i) (fun i _ a b => mul_add i a b)

private def AtWeight (n : ℕ) (p : GridRing) : Prop := ∀ μ, rowWeight μ ≠ n → p.coeff μ = 0

private abbrev Weighted {m : ℕ} (f : Trunc m GridRing) : Prop := ∀ i, AtWeight i.val (f i)

private lemma atWeight_zero (n : ℕ) : AtWeight n 0 := fun _ _ => by simp

private lemma atWeight_C (q : ℚ) : AtWeight 0 (C q) := by
  intro μ h
  have hμ : μ ≠ 0 := fun hμ => h (by simp [rowWeight, hμ])
  simp [coeff_C, Ne.symm hμ]

private lemma AtWeight.add {n : ℕ} {p q : GridRing} (hp : AtWeight n p) (hq : AtWeight n q) :
    AtWeight n (p + q) := fun μ h => by simp [hp μ h, hq μ h]

private lemma AtWeight.sub {n : ℕ} {p q : GridRing} (hp : AtWeight n p) (hq : AtWeight n q) :
    AtWeight n (p - q) := fun μ h => by simp [hp μ h, hq μ h]

private lemma AtWeight.neg {n : ℕ} {p : GridRing} (hp : AtWeight n p) :
    AtWeight n (-p) := fun μ h => by simp [hp μ h]

private lemma AtWeight.const_mul {n : ℕ} {p : GridRing} (hp : AtWeight n p) (q : ℚ) :
    AtWeight n (C q * p) := fun μ h => by rw [coeff_C_mul, hp μ h, mul_zero]

private lemma AtWeight.mul {a b : ℕ} {p q : GridRing} (hp : AtWeight a p) (hq : AtWeight b q) :
    AtWeight (a + b) (p * q) := by
  intro μ h
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ν hν => ?_
  have hsum : rowWeight ν.1 + rowWeight ν.2 = rowWeight μ :=
    (rowWeight_add ν.1 ν.2).symm.trans
      (congrArg rowWeight (Finset.HasAntidiagonal.mem_antidiagonal.mp hν))
  by_cases ha : rowWeight ν.1 = a
  · rw [hq _ (by omega), mul_zero]
  · rw [hp _ ha, zero_mul]

private lemma weighted_gridSeries (m : ℕ) : Weighted (gridSeries m) := by
  intro i μ h
  by_cases hi : i.val = 0
  · simp [gridSeries, hi]
  · have hμ : μ ≠ Finsupp.single i.val 1 := by
      intro hμ
      apply h
      rw [hμ, rowWeight, Finsupp.sum_single_index (mul_zero _), mul_one]
    simp [gridSeries, hi, MvPolynomial.X, coeff_monomial, Ne.symm hμ]

private lemma weighted_tOne (m : ℕ) : Weighted (tOne : Trunc m GridRing) := by
  intro i
  by_cases hi : i.val = 0
  · rw [tOne, ite_eq_left hi, hi]
    simpa only [map_one] using atWeight_C 1
  · rw [tOne, ite_eq_right hi]
    exact atWeight_zero _

private lemma weighted_tMul {m : ℕ} {f g : Trunc m GridRing}
    (hf : Weighted f) (hg : Weighted g) : Weighted (tMul f g) := by
  intro i μ h
  simp only [tMul, coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj
  · have hs : i.val - j.val + j.val = i.val := Nat.sub_add_cancel hj
    apply (hf ⟨i.val - j.val, by omega⟩).mul (hg j)
    simpa only [hs] using h
  · simp

private lemma weighted_tInv {m : ℕ} {f : Trunc m GridRing}
    (hf : Weighted f) : Weighted (tInv f 1) := by
  have hrec (k : ℕ) (hk : k < m) : AtWeight k (tInvAux f 1 k hk) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa only [tInvAux, map_one] using atWeight_C 1
      | succ k =>
        rw [tInvAux, neg_one_mul]
        apply AtWeight.neg
        intro μ h
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : j.val < k + 1 := Finset.mem_range.mp j.property
        have hmul := (hf ⟨k + 1 - j.val, by omega⟩).mul (ih j.val hj (hj.trans hk))
        apply hmul
        simpa only [Nat.sub_add_cancel hj.le] using h
  intro i
  exact hrec i.val i.isLt

private lemma weighted_opD {m : ℕ} {y f : Trunc m GridRing} (D : Fin m → ℤ)
    (hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0) (hy : Weighted y) (hf : Weighted f) :
    Weighted (opD y (intMask D) *ᵥ f) := by
  let g := opD y (intMask D) *ᵥ f
  have hrec (i : Fin m) : g i = C (D i : ℚ) * (f i + tMul y g i) := by
    have hv := congrArg (· *ᵥ f) (opD_recurrence hy0 (intMask D))
    rw [← Matrix.mulVec_mulVec] at hv
    change (1 - Matrix.diagonal (intMask D) * mulMat y) *ᵥ g =
      Matrix.diagonal (intMask D) *ᵥ f at hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec,
      sub_eq_iff_eq_add] at hv
    simpa only [Pi.add_apply, Matrix.mulVec_diagonal, intMask, map_intCast, mul_add, add_comm]
      using congrFun hv i
  have hgraded (n : ℕ) (i : Fin m) (hi : i.val = n) : AtWeight i.val (g i) := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      have ht : AtWeight i.val (tMul y g i) := by
        intro μ h
        simp only [tMul, coeff_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hj
        · by_cases hji : j.val = i.val
          · have hz : (⟨i.val - j.val, by omega⟩ : Fin m) = ⟨0, i.pos⟩ :=
              Fin.ext (by simp [hji])
            rw [hz, hy0 i.pos, zero_mul]
            simp
          · have hjn : j.val < n := by omega
            have hm := (hy ⟨i.val - j.val, by omega⟩).mul (ih j.val hjn j rfl)
            apply hm
            simpa only [Nat.sub_add_cancel hj] using h
        · simp
      rw [hrec]
      exact ((hf i).add ht).const_mul _
  intro i
  exact hgraded i.val i rfl

/-- A monomial in the grid prefix test contributes only to the row whose index is its weight. -/
theorem prefixDiff_coeff_ne_rowWeight {m : ℕ} (P Q Pb Qb A B : Fin m → ℤ)
    (r : Fin m) (μ : ℕ →₀ ℕ) (h : (μ.sum fun i e => i * e) ≠ r.val) :
    (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb) (intMask Qb)
      (intMask A) (intMask B) r).coeff μ = 0 := by
  let y := gridSeries m
  have hy : Weighted y := weighted_gridSeries m
  have hy0 : ∀ hm : 0 < m, y ⟨0, hm⟩ = 0 := fun _ => by simp [y, gridSeries]
  have hU (D : Fin m → ℤ) : Weighted (prefixU y (intMask D)) :=
    weighted_opD D hy0 hy (weighted_tOne m)
  have hX {f : Trunc m GridRing} (hf : Weighted f) : Weighted (opX y *ᵥ f) := by
    rw [opX_eq_mulMat_tInv hy0, mulMat_mulVec]
    exact weighted_tMul (weighted_tInv (fun i => (weighted_tOne m i).sub (hy i))) hf
  have hPhi {f : Trunc m GridRing} (hf : Weighted f) :
      Weighted (opPhi y (intMask A) (intMask B) *ᵥ f) := by
    rw [opPhi, ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
    exact weighted_opD B hy0 hy (fun i => (hX hf i).add (weighted_opD A hy0 hy hf i))
  have hPsi {f : Trunc m GridRing} (hf : Weighted f) :
      Weighted (opPsi y (intMask A) (intMask B) *ᵥ f) := by
    rw [opPsi, ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
    have hA := weighted_opD A hy0 hy hf
    exact fun i => (hX hA i).add (weighted_opD B hy0 hy hA i)
  have hQ := weighted_tMul (hPhi (hU Q)) (weighted_tInv (hU Q))
  have hP := weighted_tMul (hPhi (hU P)) (weighted_tInv (hU P))
  have hQb := weighted_tMul (hPsi (hU Qb)) (weighted_tInv (hU Qb))
  have hPb := weighted_tMul (hPsi (hU Pb)) (weighted_tInv (hU Pb))
  exact (((hQ r).sub (hP r)).sub ((hQb r).sub (hPb r))) μ h

private lemma coeff_X_add_square :
    (((X 0 : R2) + X 1) ^ 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 2 := by
  have hxy : (X 0 : R2) * X 1 = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, one_mul]
  have hx : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h
    have h' := congrArg (fun μ : Fin 2 →₀ ℕ => μ 1) h
    simp at h'
  have hy : (Finsupp.single 1 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h
    have h' := congrArg (fun μ : Fin 2 →₀ ℕ => μ 0) h
    simp at h'
  have hsq : ((X 0 : R2) + X 1) ^ 2 = X 0 ^ 2 + C 2 * (X 0 * X 1) + X 1 ^ 2 := by
    simp only [map_ofNat]
    ring
  rw [hsq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, hxy]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_monomial,
    ite_eq_right hx, ite_eq_right hy, ite_true, mul_one, zero_add, add_zero]

private lemma eval2Hom_same_X (i j : ℕ) :
    eval2Hom i i (X j) = if j = i then (X 0 + X 1 : R2) else 0 := by
  rw [eval2Hom, MvPolynomial.eval₂Hom_X']
  split_ifs <;> simp

private lemma eval2Hom_same_monomial_other (i j : ℕ) (μ : ℕ →₀ ℕ) (a : ℚ)
    (hj : j ∈ μ.support) (hne : j ≠ i) : eval2Hom i i (monomial μ a) = 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  apply mul_eq_zero_of_right
  refine Finset.prod_eq_zero hj ?_
  rw [map_pow, eval2Hom_same_X, ite_eq_right hne, zero_pow (Finsupp.mem_support_iff.mp hj)]

private lemma singleton_of_weight_double {i : ℕ} (hi : 0 < i) (μ : ℕ →₀ ℕ)
    (hw : rowWeight μ = i + i) (h : ∀ j ∈ μ.support, j = i) : μ = Finsupp.single i 2 := by
  have hs : μ = Finsupp.single i (μ i) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · have hz := Finsupp.notMem_support_iff.mp (fun hj' => hj (h j hj'))
      simp only [hz, Finsupp.single_apply, ite_eq_right (Ne.symm hj)]
  have hwt : rowWeight μ = i * μ i := by
    have heq := congrArg rowWeight hs
    simpa only [rowWeight, Finsupp.sum_single_index (mul_zero i)] using heq
  have hmul : i * μ i = i * 2 := hwt.symm.trans (hw.trans (Nat.mul_two i).symm)
  exact hs.trans (congrArg (Finsupp.single i) (Nat.eq_of_mul_eq_mul_left hi hmul))

private lemma coeff_eval2Hom_square (i : ℕ) (hi : 0 < i) (p : GridRing)
    (hp : AtWeight (i + i) p) :
    (eval2Hom i i p).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) =
      2 * p.coeff (Finsupp.single i 2) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single (Finsupp.single i 2)]
  · rw [← MvPolynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, eval2Hom_same_X, ite_eq_left rfl]
    have hC : eval2Hom i i (C (p.coeff (Finsupp.single i 2))) = C (p.coeff (Finsupp.single i 2)) :=
      MvPolynomial.eval₂_C _ _ _
    rw [hC, coeff_C_mul, coeff_X_add_square]
    exact mul_comm _ _
  · intro μ _ hne
    by_cases hw : rowWeight μ = i + i
    · have hother : ∃ j ∈ μ.support, j ≠ i := by
        by_contra hother
        exact hne (singleton_of_weight_double hi μ hw (fun j hj => by
          by_contra hji
          exact hother ⟨j, hj, hji⟩))
      obtain ⟨j, hj, hji⟩ := hother
      simp [eval2Hom_same_monomial_other i j μ (p.coeff μ) hj hji]
    · simp [hp μ hw]
  · intro hnot
    have hz : p.coeff (Finsupp.single i 2) = 0 := by
      by_contra hn
      exact hnot (MvPolynomial.mem_support_iff.mpr hn)
    simp [hz]

/-- The pure square coefficient in a row `2i` vanishes when the two comparison masks agree
at `0`, `i`, and `2i`. The polarized `xY` coefficient counts the two placements of the markers. -/
theorem square_prefix_coeff_same_mask {m : ℕ} {P Q A B : Fin m → ℤ}
    (hm : 0 < m) (hP0 : P ⟨0, hm⟩ = 1) (hQ0 : Q ⟨0, hm⟩ = 1)
    {i k : Fin m} (hi0 : 0 < i.val) (hk_eq : k.val = i.val + i.val)
    (hi : Q i = P i) (hk : Q k = P k) :
    (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask P) (intMask Q)
      (intMask A) (intMask B) k).coeff (Finsupp.single i.val 2) = 0 := by
  let p := prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask P) (intMask Q)
    (intMask A) (intMask B) k
  have hp : AtWeight (i.val + i.val) p := fun μ h =>
    prefixDiff_coeff_ne_rowWeight P Q P Q A B k μ (by rwa [hk_eq])
  have hv : (eval2Hom i.val i.val p).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
    let y := basis2 m i.val i.val k.val 0 1 1 0
    have hgrid0 : ∀ h : 0 < m, gridSeries m ⟨0, h⟩ = 0 := fun _ => by simp [gridSeries]
    have heval : (fun r => eval2Hom i.val i.val
        (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask P) (intMask Q)
          (intMask A) (intMask B) r)) =
        prefixDiff y (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
          (fun r => C (P r : ℚ)) (fun r => C (Q r : ℚ))
          (fun r => C (A r : ℚ)) (fun r => C (B r : ℚ)) := by
      rw [map_prefixDiff (eval2Hom i.val i.val) hgrid0
        (fun _ => by simp [intMask, hP0]) (fun _ => by simp [intMask, hQ0])
        (fun _ => by simp [intMask, hP0]) (fun _ => by simp [intMask, hQ0])]
      rw [eval2Hom_gridSeries hi0 hi0 k.isLt hk_eq]
      simp [intMask, y]
    change (eval2Hom i.val i.val (prefixDiff (gridSeries m) (intMask P) (intMask Q)
      (intMask P) (intMask Q) (intMask A) (intMask B) k)).coeff _ = _
    rw [congrFun heval k]
    have hQΦ := basis2_opPhi_term hi0 hi0 k.isLt hk_eq hm Q A B hQ0
    have hPΦ := basis2_opPhi_term hi0 hi0 k.isLt hk_eq hm P A B hP0
    have hQΨ := basis2_opPsi_term hi0 hi0 k.isLt hk_eq hm Q A B hQ0
    have hPΨ := basis2_opPsi_term hi0 hi0 k.isLt hk_eq hm P A B hP0
    have hd := TruncCongrBox.sub (TruncCongrBox.sub hQΦ hPΦ) (TruncCongrBox.sub hQΨ hPΨ)
    rw [basis2_sub, basis2_sub, basis2_sub] at hd
    have hc := hd k (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp) (by simp)
    rw [coeff_sub, basis2_coeff_uv hi0 hi0 k.isLt hk_eq] at hc
    simpa only [Fin.eta, hi, hk, sub_self, sub_zero, prefixDiff, Pi.sub_apply, y] using hc
  rw [coeff_eval2Hom_square i.val hi0 p hp] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by decide)

end SkewRibbonTensor.FirstColumn
