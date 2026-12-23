-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/RibbonWordSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/RibbonWordSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/RibbonWordSplit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.CoprimeCutsCommon
import SkewRibbonPeriod.Empty.ExitRows
import SkewRibbonPeriod.Empty.SeamSplit
import SkewRibbonPeriod.Aligned.RibbonImage.Cuts

/-!
# A ribbon whose vertical steps sit at multiples of `B` is a line or a split outer

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, "the row orientation gives `B₀`-divisibility of every actual row length, and the
column orientation gives its genuine column version").

`outerLineSplit_of_word`: a ribbon of span divisible by `B ≥ 2` whose word `A_t` (`1` at a
vertical step, `0` at a horizontal one) vanishes off the multiples of `B` is a row or splits as
`T ∘_∅ V_B`.  `outerLineSplit_of_word_col` is the column version, by antitransposition.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewJacobiNegative Finset

/-- A cut of a ribbon is a vertical step: its word is `1` there. -/
theorem wordA_eq_one_of_mem_ribbonCuts {R : Diagram} (hR : IsConnectedSkew R)
    (hI : interior R = ∅) {k : ℕ} (hk : k ∈ ribbonCuts R) : wordA R k = 1 := by
  have hRib := isRibbon_of_interior hR hI
  obtain ⟨⟨hk0, hk1⟩, hno⟩ := mem_ribbonCuts.mp hk
  rw [IsRibbon.card_eq_span hRib] at hk1
  rcases (words_bits hR (k := (k : ℤ)) (by exact_mod_cast hk0) (by exact_mod_cast hk1)).1 with h0 | h1
  · exfalso
    apply hno
    have hdiag := isConnectedSkew_iff_diagonal.mp hR
    have hspan := span_eq_of_isConnectedSkew hR
    unfold wordA bitA at h0
    set c := minContent R + (k : ℤ) with hc
    have hc1 : c - 1 ∈ contents R := by
      rw [hdiag.mem_contents_iff]; omega
    have hc2 : c ∈ contents R := by
      rw [hdiag.mem_contents_iff]; omega
    refine ⟨(diagLo R (c - 1), diagLo R (c - 1) + (c - 1)), diagLo_mem hc1, ?_, ?_⟩
    · simp only [content]; omega
    · have := diagLo_mem hc2
      have e : diagLo R (c - 1) = diagLo R c := by omega
      convert this using 1
      ext
      · simp [e]
      · simp [e]; ring
  · exact h1

/-- **A ribbon whose vertical steps sit at multiples of `B` is a row or a split outer.** -/
theorem outerLineSplit_of_word {R : Diagram} (hR : IsConnectedSkew R) (hI : interior R = ∅)
    {B : ℕ} (hB : 2 ≤ B) (hBm : B ∣ span R)
    (hw : ∀ t : ℕ, 1 ≤ t → t < span R → wordA R t = 1 → B ∣ t) :
    IsLine R ∨ OuterLineSplit R B := by
  have hRib := isRibbon_of_interior hR hI
  obtain ⟨n, P, v, hv, hgz, hn⟩ := IsRibbon.exists_gap_zero hRib
  subst hv
  set R := translate v P.cells with hRdef
  have hcp := cellProfile_translate_cells P v
  have hcardR := IsRibbon.card_eq_span hRib
  by_cases hn0 : n = 0
  · left
    left
    exact isRowDiagram_of_numRows_eq_one (by omega)
  right
  have hspR : (span R : ℤ) = P.xi 0 := by
    rw [hRdef, span_translate]; exact SkewGluing.Profile.span_cells _
  have hcard : P.cells.card = (P.xi 0).toNat := by
    have : R.card = (P.xi 0).toNat := by omega
    rw [hRdef, card_translate'] at this
    exact this
  have hne : P.cells.Nonempty := ⟨_, SkewGluing.Profile.mem_cells_top P⟩
  have hcuts : ribbonCuts (translate v P.cells) = ribbonCuts P.cells :=
    ribbonCuts_translate hne v
  have hcutsP := ribbonCuts_cells P hgz hcard
  -- every boundary `ξ_i`, `1 ≤ i ≤ n`, is divisible by `B`
  have hxi : ∀ i : Fin (n + 1), (B : ℤ) ∣ P.xi i := by
    intro i
    by_cases hi : (i : ℕ) = 0
    · have : i = 0 := Fin.ext hi
      subst this
      rw [← hspR]
      exact_mod_cast hBm
    · have hmem : (P.xi i).toNat ∈ ribbonCuts R := by
        rw [hcuts, hcutsP, Finset.mem_image]
        refine ⟨n + 1 - (i : ℕ), Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
        have h1 : n + 1 - (i : ℕ) ≠ 0 := by omega
        have h2 : n + 1 - (i : ℕ) ≤ n + 1 := by omega
        simp only [ribbonBoundary, h1, h2, dite_true, dite_false]
        congr 2
        exact Fin.ext (by simp only; omega)
      have hw1 := wordA_eq_one_of_mem_ribbonCuts hR hI hmem
      obtain ⟨⟨hk0, hk1⟩, -⟩ := mem_ribbonCuts.mp hmem
      rw [IsRibbon.card_eq_span hRib] at hk1
      have hdv := hw _ hk0 hk1 hw1
      have hpos := P.xi_pos i
      have : (((P.xi i).toNat : ℕ) : ℤ) = P.xi i := Int.toNat_of_nonneg hpos.le
      rw [← this]
      exact_mod_cast hdv
  refine outerLineSplit_of_rows hR hI hB (Or.inl ⟨n, P, hcp, by omega, fun i => ?_⟩)
  have hri : (P.r i : ℤ) = P.xi i - P.zeta i := (P.xi_sub_zeta i).symm
  have : (B : ℤ) ∣ (P.r i : ℤ) := by
    rw [hri]
    refine dvd_sub (hxi i) ?_
    by_cases hl : i = Fin.last n
    · subst hl; rw [P.zeta_last]; exact dvd_zero _
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.castSucc := by
        refine ⟨⟨i, ?_⟩, rfl⟩
        have := i.isLt
        have : (i : ℕ) ≠ n := fun h => hl (Fin.ext (by simpa using h))
        omega
      have e := P.xi_succ_sub_zeta_castSucc j
      rw [hgz j] at e
      have : P.zeta j.castSucc = P.xi j.succ := by omega
      rw [this]
      exact hxi _
  exact_mod_cast this

/-- **The column version**: a ribbon whose horizontal steps sit at multiples of `B` is a column or
a split outer. -/
theorem outerLineSplit_of_word_col {R : Diagram} (hR : IsConnectedSkew R) (hI : interior R = ∅)
    {B : ℕ} (hB : 2 ≤ B) (hBm : B ∣ span R)
    (hw : ∀ t : ℕ, 1 ≤ t → t < span R → wordA R t = 0 → B ∣ t) :
    IsLine R ∨ OuterLineSplit R B := by
  have hRa := isConnectedSkew_antitranspose hR
  have hIa := (interior_antitranspose_eq_empty hR.1).2 hI
  rcases outerLineSplit_of_word hRa hIa hB (by rw [span_antitranspose]; exact hBm)
    (fun t h1 h2 h3 => by
      rw [span_antitranspose] at h2
      rw [wordA_anti_ribbon hR hI h1 h2] at h3
      exact hw t h1 h2 (by omega)) with hl | hs
  · have := isLine_antitranspose hl
    rw [antitranspose_antitranspose] at this
    exact Or.inl this
  · exact Or.inr (OuterLineSplit.of_antitranspose (D := R) hs)

end SkewRibbonPeriod
