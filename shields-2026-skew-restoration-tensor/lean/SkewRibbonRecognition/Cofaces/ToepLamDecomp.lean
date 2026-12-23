-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepLamDecomp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepLamDecomp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepLamDecomp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepLamRow
import SkewRibbonRecognition.Cofaces.CofaceDecompProof
import SkewRibbonRecognition.Cofaces.CofaceP

/-!
# The uniqueness half of the column equation over `Frac Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix` ("uniqueness of the complete
left coframe"): for any row `lam` supported on `X_E` with nonzero top coefficient that annihilates
every column `y ≠ t` of `Y_E`, `∑_x lam_x hΛ(x - d) = lam_N Q_{N-d} + (∑_x lam_x hΛ(x - t)) Z_d`,
with `Q_A = cofaceP P.rotate A`, over the generic letters of `Frac Λ`.

* `cofaceDecompΛ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.LamPort

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open scoped Matrix

/-- The correction coefficient `Z_d` over `Frac Λ`. -/
noncomputable def cofaceZΛ {n : ℕ} (J : Profile n) (t d : ℤ) : FractionRing Lambda := by
  classical
  exact if h : ∃ j : Fin n, properCols J j = t then
    ∑ i, ((jtG hΛ (properRows J) (properCols J))⁻¹ h.choose i) * hΛ (properRows J i - d)
  else 0

theorem cofaceP_eq_G {n : ℕ} (P : Profile n) (a : ℤ) :
    cofaceP P a = hΛ a - rowVecG hΛ (properCols P) a ⬝ᵥ
      ((jtG hΛ (properRows P) (properCols P))⁻¹ *ᵥ zeroColG hΛ (properRows P)) := by
  unfold cofaceP
  rw [← jtK_hΛ_eq_jtF]
  rfl

/-- **The uniqueness half of the column equation, over `Frac Λ`.** -/
def CofaceDecompΛ : Prop :=
  ∀ (E : Diagram), IsConnectedSkew E → ∀ (lam : ℤ → FractionRing Lambda) (t : ℤ),
    (∀ x, lam x ≠ 0 → x ∈ betaX E) → lam (span E) ≠ 0 → t ∈ betaY E →
    (∀ y ∈ betaY E, y ≠ t → ∑ x ∈ betaX E, lam x * hΛ (x - y) = 0) →
    ∀ d : ℤ, 0 < d → d < (span E : ℤ) →
      ∑ x ∈ betaX E, lam x * hΛ (x - d) =
        lam (span E) * cofaceP (cellProfile E).2.rotate ((span E : ℤ) - d) +
          (∑ x ∈ betaX E, lam x * hΛ (x - t)) * cofaceZΛ (cellProfile E).2 t d

theorem proper_det_ne_zeroΛ {n : ℕ} (P : Profile n) :
    (jtG hΛ (properRows P) (properCols P)).det ≠ 0 :=
  det_jtG_hΛ_ne_zero (properRows_strictAnti P) (properCols_strictAnti P)
    (properCols_le_rows P)

/-- **Left numerator coefficient through the proper matrix.**  Rotation transposes the proper
matrix and reverses both index lists. -/
theorem coface_bridge {n : ℕ} (P : Profile n) (d : ℤ) :
    cofaceP P.rotate (P.xi 0 - d) = hΛ (P.xi 0 - d) -
      (fun j => hΛ (P.xi 0 - properCols P j)) ⬝ᵥ
        ((jtG hΛ (properRows P) (properCols P))⁻¹ *ᵥ
          (fun i => hΛ (properRows P i - d))) := by
  classical
  set T := jtG hΛ (properRows P) (properCols P) with hT
  set b : Fin n → FractionRing Lambda := fun j => hΛ (P.xi 0 - properCols P j) with hb
  set a : Fin n → FractionRing Lambda := fun i => hΛ (properRows P i - d) with ha
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr (proper_det_ne_zeroΛ P)
  have hrows : ∀ i, properRows P.rotate i = P.xi 0 - properCols P i.rev := by
    intro i; simp only [properRows, properCols, Profile.xi_rotate, Fin.rev_succ]
  have hcols : ∀ j, properCols P.rotate j = P.xi 0 - properRows P j.rev := by
    intro j; simp only [properRows, properCols, Profile.zeta_rotate, Fin.rev_castSucc]
  set Tr := jtG hΛ (properRows P.rotate) (properCols P.rotate) with hTr
  have hTrT : ∀ i j, Tr i j = T j.rev i.rev := by
    intro i j
    simp only [hTr, hT, jtG, Matrix.of_apply, hrows, hcols]
    congr 1; ring
  have hTru : IsUnit Tr.det := isUnit_iff_ne_zero.mpr (proper_det_ne_zeroΛ P.rotate)
  set z : Fin n → FractionRing Lambda := b ᵥ* T⁻¹ with hz
  have hzT : z ᵥ* T = b := by
    rw [hz, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hTu, Matrix.vecMul_one]
  set x : Fin n → FractionRing Lambda := fun j => z j.rev with hx
  have hxeq : Tr *ᵥ x = zeroColG hΛ (properRows P.rotate) := by
    funext i
    have h1 : ∑ j : Fin n, T (Fin.rev j) (Fin.rev i) * z (Fin.rev j) =
        ∑ k : Fin n, T k (Fin.rev i) * z k :=
      Equiv.sum_comp Fin.revPerm (fun k => T k i.rev * z k)
    have h2 : (z ᵥ* T) (Fin.rev i) = ∑ k : Fin n, z k * T k (Fin.rev i) := rfl
    simp only [Matrix.mulVec, dotProduct, hTrT, hx, zeroColG, hrows]
    rw [h1]
    have h3 := congrFun hzT i.rev
    rw [h2] at h3
    simp only [hb] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hinv : Tr⁻¹ *ᵥ zeroColG hΛ (properRows P.rotate) = x := by
    rw [← hxeq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTru, Matrix.one_mulVec]
  rw [cofaceP_eq_G, hinv]
  have h4 : rowVecG hΛ (properCols P.rotate) (P.xi 0 - d) ⬝ᵥ x = a ⬝ᵥ z := by
    unfold dotProduct
    rw [← Equiv.sum_comp Fin.revPerm (fun k => a k * z k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rowVecG, hcols, hx, ha, Fin.revPerm_apply]
    congr 2; ring
  rw [h4, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- **The uniqueness half of the column equation** (`ph:zero-matrix`). -/
theorem cofaceDecompΛ : CofaceDecompΛ := by
  classical
  intro E hE lam t _ _ ht hker d hd0 hdN
  set P := (cellProfile E).2 with hP
  have hspan : (span E : ℤ) = P.xi 0 := span_eq_xi_zero hE
  have hsumX : ∀ f : ℤ → FractionRing Lambda, ∑ x ∈ betaX E, f x = ∑ i, f (P.xi i) := by
    intro f
    exact Finset.sum_image fun i _ j _ h => P.xi_strictAnti.injective h
  have hsplit : ∀ f : ℤ → FractionRing Lambda, ∑ x ∈ betaX E, f x =
      f (P.xi 0) + ∑ i : Fin _, f (properRows P i) := by
    intro f
    rw [hsumX, Fin.sum_univ_succ]
    rfl
  set T := jtG hΛ (properRows P) (properCols P) with hT
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr (proper_det_ne_zeroΛ P)
  set ℓ := lam (P.xi 0) with hℓ
  set v : Fin _ → FractionRing Lambda := fun i => lam (properRows P i) with hv
  set r := ∑ x ∈ betaX E, lam x * hΛ (x - t) with hr
  set a : Fin _ → FractionRing Lambda := fun i => hΛ (properRows P i - d) with ha
  set b : Fin _ → FractionRing Lambda := fun j => hΛ (P.xi 0 - properCols P j) with hb
  have hcol : ∀ j, (v ᵥ* T) j =
      -ℓ * b j + (if properCols P j = t then r else 0) := by
    intro j
    have hy : ∑ x ∈ betaX E, lam x * hΛ (x - properCols P j) =
        ℓ * b j + (v ᵥ* T) j := by
      rw [hsplit]
      rfl
    by_cases hj : properCols P j = t
    · rw [if_pos hj]
      have : r = ∑ x ∈ betaX E, lam x * hΛ (x - properCols P j) := by rw [hr, hj]
      rw [this, hy]; ring
    · rw [if_neg hj]
      have hmem : properCols P j ∈ betaY E :=
        Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, rfl⟩
      have := hker _ hmem hj
      rw [hy] at this
      linear_combination this
  have hvT : v = (v ᵥ* T) ᵥ* T⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hTu, Matrix.vecMul_one]
  set y := T⁻¹ *ᵥ a with hy
  have hva : v ⬝ᵥ a = -ℓ * (b ⬝ᵥ y) + ∑ j, (if properCols P j = t then r else 0) * y j := by
    have : v ⬝ᵥ a = (v ᵥ* T) ⬝ᵥ y := by
      conv_lhs => rw [hvT]
      rw [hy, Matrix.dotProduct_mulVec]
    rw [this]
    unfold dotProduct
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcol j]; ring
  have hZ : ∑ j, (if properCols P j = t then r else 0) * y j = r * cofaceZΛ P t d := by
    unfold cofaceZΛ
    by_cases h : ∃ j : Fin _, properCols P j = t
    · rw [dif_pos h]
      have hc := h.choose_spec
      rw [Finset.sum_eq_single h.choose]
      · rw [if_pos hc, hy]
        simp only [Matrix.mulVec, dotProduct, ha, hT]
      · intro j _ hj
        have : properCols P j ≠ t := fun e =>
          hj ((properCols_strictAnti P).injective (e.trans hc.symm))
        rw [if_neg this]; ring
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · rw [dif_neg h]
      have : ∀ j, properCols P j ≠ t := fun j e => h ⟨j, e⟩
      simp [this]
  have hQ := coface_bridge P d
  have hlhs : ∑ x ∈ betaX E, lam x * hΛ (x - d) = ℓ * hΛ (P.xi 0 - d) + v ⬝ᵥ a :=
    hsplit (fun x => lam x * hΛ (x - d))
  rw [hspan, hlhs, hQ, hva, hZ]
  simp only [hb, hy, hT, ha]
  ring

end SkewRibbonRecognition.LamPort
