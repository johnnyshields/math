-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinBlockCount.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinBlockCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinBlockCount.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBridgeESets
import SkewRibbonRecognition.Completion.SelfEmptyPsi
import SkewRibbonRecognition.Cofaces.TwoCopyOrdinary

/-!
# The numbers of high columns and high rows of an ordinary finer agree

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: for an ordinary finer with
period `r`, `#(Y ∩ [r, N]) = #(X ∩ [r, N) )`.  This is the count equality behind the block-triangular
structure of the proper block of the rotation.  It follows from `hwd(r - 1) = 1` and
`#X = #Y`.

* `card_high_cols_eq_rows`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem card_high_cols_eq_rows {μ : MarkedInner} {s t : ℤ} (hl : μ.IsLegal)
    (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t) :
    ((betaY μ.E).filter (fun y => (μ.period : ℤ) ≤ y)).card =
      ((betaX μ.E).filter (fun x => (μ.period : ℤ) ≤ x ∧ x ≠ (span μ.E : ℤ))).card := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, -, -, -, hhr, -⟩ :=
    ordWords hl hW hca hph
  have hcard : (betaX μ.E).card = (betaY μ.E).card := by
    rw [card_betaX_succ, card_betaY_succ]
  have hX := Finset.card_filter_add_card_filter_not (s := betaX μ.E) (fun x => x ≤ (μ.period : ℤ) - 1)
  have hY := Finset.card_filter_add_card_filter_not (s := betaY μ.E) (fun x => x ≤ (μ.period : ℤ) - 1)
  have e := hwd_eq_card hJ (k := (μ.period : ℤ) - 1) (by omega) (by omega)
  rw [hhr] at e
  have hN : (span μ.E : ℤ) ∈ betaX μ.E := by
    rw [mem_betaX_iff_Xw hJ]
    exact ⟨by omega, le_rfl, Xw_span (by omega)⟩
  have hX2 : ((betaX μ.E).filter (fun x => (μ.period : ℤ) ≤ x ∧ x ≠ (span μ.E : ℤ))).card + 1 =
      ((betaX μ.E).filter (fun x => ¬ x ≤ (μ.period : ℤ) - 1)).card := by
    have : (betaX μ.E).filter (fun x => ¬ x ≤ (μ.period : ℤ) - 1) =
        insert (span μ.E : ℤ) ((betaX μ.E).filter (fun x => (μ.period : ℤ) ≤ x ∧ x ≠ (span μ.E : ℤ))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hx2⟩
        by_cases hxN : x = (span μ.E : ℤ)
        · exact Or.inl hxN
        · exact Or.inr ⟨hx, by omega, hxN⟩
      · rintro (rfl | ⟨hx, hx2, hx3⟩)
        · exact ⟨hN, by omega⟩
        · exact ⟨hx, by omega⟩
    rw [this, Finset.card_insert_of_notMem]
    simp
  have hY2 : ((betaY μ.E).filter (fun y => (μ.period : ℤ) ≤ y)).card =
      ((betaY μ.E).filter (fun x => ¬ x ≤ (μ.period : ℤ) - 1)).card := by
    congr 1; ext y; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨h1, by omega⟩
  omega

end SkewRibbonRecognition
