/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkDecomp
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailWindows

/-!
# Flag data of one cut window

A window of the normalized physical inverse that has cuts at both ends is the gauge
conjugate of the embedded inverse of its own flag board.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast rowSet colSet)

section WindowData

variable {n : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)

private theorem link_embedding_positions (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    (i : Fin (cellProfile D).1) :
    (wholeProperRows (cellProfile D).2 hD i).val = rowPos (profileBetaDiagram (cellProfile D).2) i ∧
    (wholeProperCols (cellProfile D).2 hD i).val =
      colPos (profileBetaDiagram (cellProfile D).2) i := by
  let P := (cellProfile D).2
  let B := profileBetaDiagram P
  have hr := rowPos_cast B i
  have hc := colPos_cast B i
  change (rowPos B i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  change (colPos B i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  exact ⟨by exact_mod_cast (whole_proper_row_int P hD i).trans hr.symm,
    by exact_mod_cast (whole_proper_col_int P hD i).trans hc.symm⟩

private theorem link_square_embeddings (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    {x : ℕ} (hc : HasPhysicalSquareCutBefore D x) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hD i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hD i).val) x := by
  intro i
  obtain ⟨hr, hc'⟩ := link_embedding_positions D hD i
  change (wholeProperRows (cellProfile D).2 hD i).val < x ↔
    (wholeProperCols (cellProfile D).2 hD i).val < x
  rw [hr, hc']
  exact hc i

/-- The flag data of one window with cuts at both ends. -/
theorem link_window_data (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top) {t d : ℕ}
    (ht : t + d ≤ n + 1) (hl : HasPhysicalSquareCutBefore D t)
    (hr : HasPhysicalSquareCutBefore D (t + d)) :
    let P := (cellProfile D).2
    let g := wholeCreationCoefficients P hD
    ∃ hg : g 0 = 1,
      ∃ (s : Finset (Fin (cellProfile D).1)) (r c : ↥s ↪ Fin d) (V : Matrix ↥s ↥s CohField),
        (physicalRawMatrix d).submatrix r c * V = 1 ∧
        V * (physicalRawMatrix d).submatrix r c = 1 ∧
        (∀ x, x ∈ Set.range r ↔ strideWindow ht x ∈
          Set.range (wholeProperRows (cellProfile D).2 hD)) ∧
        (∀ x, x ∈ Set.range c ↔ strideWindow ht x ∈
          Set.range (wholeProperCols (cellProfile D).2 hD)) ∧
        (emptyRibbonPhysicalQ D hD).submatrix (strideWindow ht) (strideWindow ht) =
          normalizedInverse (toeplitzGaugeUnit d hg) (embeddedNegativeInverse r c V) := by
  intro P g
  let rows := wholeProperRows P hD
  let cols := wholeProperCols P hD
  let B := wholeProperInverse P
  have hg : g 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hD)
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P hD
  have hl' := link_square_embeddings D hD hl
  have hr' := link_square_embeddings D hD hr
  obtain ⟨s, r, c, V, iAB, iBA, hR, hC, hV⟩ :=
    empty_window_native ht rows cols B hAB hBA hl' hr'
  refine ⟨hg, s, r, c, V, iAB, iBA, hR, hC, ?_⟩
  change (normalizedInverse (toeplitzGaugeUnit (n + 1) hg)
    (embeddedNegativeInverse rows cols B)).submatrix _ _ = _
  rw [ordinary_normalized_window _ ht g hg
    (ordinary_raw_cut_of_square_flags rows cols B hBA _ hl')
    (ordinary_raw_cut_of_square_flags rows cols B hBA _ hr')]
  exact congrArg (normalizedInverse (toeplitzGaugeUnit d hg)) hV

end WindowData

end SkewRestorationBash
