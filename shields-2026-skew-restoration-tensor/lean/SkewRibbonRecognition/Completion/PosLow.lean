-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosLow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosLow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosLow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosIndep
import SkewRibbonRecognition.Completion.SelfEmptyLow
import SkewRibbonRecognition.Completion.SourceReductionJTBlocks
import SkewRibbonRecognition.Completion.SourceReductionEndInverse

/-!
# The native low block of a positive finer is onto

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the low matrix `K(0) = (h_{b-c})_{b ∈ B₀, c ∈ C₀}` is a Jacobi--Trudi matrix with
nonzero determinant, so the native row equations are solvable (`lowOnto_of_jtDet`); with `B₀ = B₊ ∪ B₋`,
`C₀ = C₊ ∪ C₋` its determinant is `jtDet(B₊, C₊) jtDet(B₋, C₋)` (`jtDet_low_union`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

theorem lowOnto_of_jtDet {F : Type} [Field F] (h : ℕ → F) (hl : ℤ → F)
    (hl_nat : ∀ n : ℕ, hl n = h n) (hl_neg : ∀ n : ℤ, n < 0 → hl n = 0) {I C : Finset ℤ} {k : ℕ}
    (hI : I.card = k) (hC : C.card = k) (hI0 : ∀ x ∈ I, 0 ≤ x) (hC0 : ∀ y ∈ C, 0 ≤ y)
    (hdet : jtDet hl I C ≠ 0) (b : ℕ → F) :
    ∃ x : ℕ → F, ∀ i ∈ I.image Int.toNat, chartLow (C.image Int.toNat) h x i = b i := by
  classical
  have hρ : ∀ a, (((I.orderEmbOfFin hI a).toNat : ℕ) : ℤ) = I.orderEmbOfFin hI a := fun a =>
    Int.toNat_of_nonneg (hI0 _ (I.orderEmbOfFin_mem hI a))
  have hκ : ∀ a, (((C.orderEmbOfFin hC a).toNat : ℕ) : ℤ) = C.orderEmbOfFin hC a := fun a =>
    Int.toNat_of_nonneg (hC0 _ (C.orderEmbOfFin_mem hC a))
  have hκinj : Function.Injective fun a : Fin k => (C.orderEmbOfFin hC a).toNat := by
    intro a b hab
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only [hκ] at this
    exact (C.orderEmbOfFin hC).injective this
  have hdet' : (Matrix.of fun a b : Fin k =>
      hl (((I.orderEmbOfFin hI a).toNat : ℕ) - (((C.orderEmbOfFin hC b).toNat : ℕ) : ℤ))).det ≠ 0 := by
    have : (Matrix.of fun a b : Fin k =>
        hl (((I.orderEmbOfFin hI a).toNat : ℕ) - (((C.orderEmbOfFin hC b).toNat : ℕ) : ℤ))) =
        jtMat hl I C hI hC := by
      ext a b; simp only [Matrix.of_apply, jtMat, hρ, hκ]
    rw [this, det_jtMat]; exact hdet
  obtain ⟨x, hx⟩ := chartLow_onto h hl hl_nat hl_neg (fun a => (I.orderEmbOfFin hI a).toNat)
    (fun a => (C.orderEmbOfFin hC a).toNat) hκinj hdet' b
  refine ⟨x, fun i hi => ?_⟩
  have himgC : Finset.univ.image (fun a : Fin k => (C.orderEmbOfFin hC a).toNat) =
      C.image Int.toNat := by
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ C hC]
    rw [Finset.image_image]; rfl
  have himgI : Finset.univ.image (fun a : Fin k => (I.orderEmbOfFin hI a).toNat) =
      I.image Int.toNat := by
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ I hI]
    rw [Finset.image_image]; rfl
  rw [← himgC]
  exact hx i (by rw [himgI]; exact hi)

/-- **The determinant of the low block** of two separated blocks. -/
theorem jtDet_low_union {R : Type*} [CommRing R] (h : ℤ → R) {Bp Bm Cp Cm : Finset ℤ}
    (hB : ∀ x ∈ Bp, ∀ y ∈ Bm, x < y) (hC : ∀ x ∈ Cp, ∀ y ∈ Cm, x < y)
    (h1 : Bp.card = Cp.card) (h2 : Bm.card = Cm.card)
    (hz : ∀ x ∈ Bp, ∀ y ∈ Cm, h (x - y) = 0) :
    jtDet h (Bp ∪ Bm) (Cp ∪ Cm) = jtDet h Bp Cp * jtDet h Bm Cm :=
  jtDet_union h hB hC h1 h2 hz

end SkewRibbonRecognition
