-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TwoCopyPort.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TwoCopyPort.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TwoCopyPort.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TwoCopyCoframes

/-!
# The right coframe at a column off the support of the compensator row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the statement of
`coframe_twoCopy_records` for the right coframe holds at every column `x` of the bordered matrix
whose compensator entry `K_{x, τ}` vanishes, in particular at the returned port column, where
`(v₀)_x = 1`.

* `coframe_twoCopy_right_any`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

section Records

variable {L : Type*} [Field L] {N : ℕ} {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k]

theorem coframe_twoCopy_right_any (h : ℕ → L) (D : BetaDiagram (N + 1))
    (hF : IsUnit (fullMatrixOf h D).det) (hT : IsUnit (properMatrixOf h D).det)
    (D₀ D₁ : Matrix n n L) (E₂ E₁ : Matrix k n L) (K₀ : Matrix k k L)
    (h₀ : IsUnit D₀.det) (hK : IsUnit K₀.det) (b c : (n ⊕ n) ⊕ k → L) (d : L)
    (er ec : ((n ⊕ n) ⊕ k) ⊕ Unit ≃ Fin (N + 1))
    (hM : (fullMatrixOf h D).submatrix er ec = bordered (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b c d)
    (o τ : ((n ⊕ n) ⊕ k) ⊕ Unit) (ho : ec o = Fin.last N) (hτ : er τ = 0)
    (ho' : o = Sum.inr () ∨ ∃ a, o = Sum.inl (Sum.inl (Sum.inl a)))
    (hτ' : τ = Sum.inr () ∨ ∃ e, τ = Sum.inl (Sum.inr e))
    (x : ((n ⊕ n) ⊕ k) ⊕ Unit) (hKx : borderInv (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) x τ = 0)
    (j : Fin N) (hx : ec x = j.castSucc) :
    coframeVecOf h D j =
      borderRight (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b x /
        borderRight (twoCopyBlocks D₀ D₁ E₂ E₁ K₀) b o := by
  set D₂ := twoCopyBlocks D₀ D₁ E₂ E₁ K₀ with hD₂def
  set F := fullMatrixOf h D
  have hD₂ : IsUnit D₂.det := by
    rw [hD₂def, det_two_copy_blocks]; exact (h₀.pow 2).mul hK
  obtain ⟨hMu, hadjM⟩ := inv_submatrix_adjugate F hF er ec
  rw [hM] at hMu hadjM
  set M := bordered D₂ b c d
  set v := borderRight D₂ b
  set w := borderLeft D₂ c
  set R := borderScalar D₂ b c d
  set K := borderInv D₂ with hKdef
  have hadj := adjugate_bordered D₂ hD₂ b c d
  have entry : ∀ x y, adjugate M x y = D₂.det * (v x * w y + R * K x y) := fun x y => by
    rw [hadj, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      smul_eq_mul]
  -- the vanishing compensator entries
  have hKxτ : ∀ x' : n ⊕ n, K (Sum.inl (Sum.inl x')) τ = 0 := by
    intro x'
    rcases hτ' with rfl | ⟨e, rfl⟩
    · exact borderInv_inl_inr _ _ _
    · rw [hKdef, borderInv_inl_inl]
      exact inv_two_copy_blocks_last_col D₀ D₁ E₂ E₁ K₀ h₀ hK e x'
  have hKoτ : K o τ = 0 := by
    rcases ho' with rfl | ⟨a, rfl⟩
    · exact borderInv_inr _ _ _
    · exact hKxτ (Sum.inl a)
  have hnorm := (coframeVecOf_eq_inv h D hF hT).1
  have hAoτ : adjugate M o τ ≠ 0 := by
    rw [hadjM, ho, hτ]; exact mul_ne_zero (isUnit_iff_ne_zero.mp hMu) hnorm
  have hprod : D₂.det * (v o * w τ) ≠ 0 := by
    have := hAoτ; rw [entry, hKoτ, mul_zero, add_zero] at this; exact this
  have hΔ : D₂.det ≠ 0 := left_ne_zero_of_mul hprod
  have hvo : v o ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hprod)
  have hwτ : w τ ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hprod)
  have hdetM := isUnit_iff_ne_zero.mp hMu
  -- the coframes as ratios of the adjugate
  have ratio : ∀ x y x' y', F⁻¹ (ec x) (er y) / F⁻¹ (ec x') (er y') =
      adjugate M x y / adjugate M x' y' := fun x y x' y' => by
    rw [hadjM, hadjM, mul_div_mul_left _ _ hdetM]
  rw [(coframeVecOf_eq_inv h D hF hT).2 j, ← hx, ← ho, ← hτ, ratio, entry, entry,
    hKx, hKoτ]
  simp only [mul_zero, add_zero]
  rw [mul_div_mul_left _ _ hΔ, mul_div_mul_right _ _ hwτ]

end Records

end SkewRibbonRecognition
