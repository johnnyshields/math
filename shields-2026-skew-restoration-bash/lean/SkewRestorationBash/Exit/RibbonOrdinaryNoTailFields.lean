/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailSeam

/-!
# The fixed word fields of the live ordinary no-tail mate

The fixed rows and columns at the marked grid, the first cap row and the last cap column of the
specified mate, for a source with a live site on a non-row ribbon outer.  A flag in one reading
is the complementary flag of the half-turn, which carries each fixed column to a fixed row.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowSet colSet)

private theorem fields_beta_span (S : Diagram) (hS : IsConnectedSkew S) :
    SkewCoframeRigidity.Coframe.span (profileBetaDiagram (cellProfile S).2) = span S := by
  obtain ⟨v, hv⟩ := hS.exists_translate_cells
  rw [SkewAreaInduction.profileBetaDiagram_span]
  exact ((congrArg span hv).trans (span_translate v)).symm

/-- A column flag at \(y\) is a row flag of the half-turn at \(N-y\). -/
theorem rowSet_rotate_of_colSet (S : Diagram) (hS : IsConnectedSkew S) {y : ℕ}
    (hy : y ∈ colSet (profileBetaDiagram (cellProfile S).2)) :
    span S - y ∈ rowSet (profileBetaDiagram (cellProfile (rotate S)).2) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
  rw [cellProfile_rotate hS]
  change span S - y ∈ rowSet (profileBetaDiagram (cellProfile S).2.rotate)
  rw [SkewAreaInduction.profileBetaDiagram_rotate]
  refine Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, ?_⟩
  have he := SkewCoframeRigidity.Coframe.rowPos_rotation_add
    (profileBetaDiagram (cellProfile S).2) i.rev
  rw [Fin.rev_rev, fields_beta_span S hS] at he
  have hi' : colPos (profileBetaDiagram (cellProfile S).2) i = y := hi
  show rowPos _ i.rev = _
  omega

/-- A row flag at \(x\) is a column flag of the half-turn at \(N-x\). -/
theorem colSet_rotate_of_rowSet (S : Diagram) (hS : IsConnectedSkew S) {x : ℕ}
    (hx : x ∈ rowSet (profileBetaDiagram (cellProfile S).2)) :
    span S - x ∈ colSet (profileBetaDiagram (cellProfile (rotate S)).2) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  rw [cellProfile_rotate hS]
  change span S - x ∈ colSet (profileBetaDiagram (cellProfile S).2.rotate)
  rw [SkewAreaInduction.profileBetaDiagram_rotate]
  refine Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, ?_⟩
  have he := SkewCoframeRigidity.Coframe.colPos_rotation_add
    (profileBetaDiagram (cellProfile S).2) i.rev
  rw [Fin.rev_rev, fields_beta_span S hS] at he
  have hi' : rowPos (profileBetaDiagram (cellProfile S).2) i = x := hi
  show colPos _ i.rev = _
  omega

/-- The fixed rows, fixed columns, first cap row and last cap column of the mate. -/
theorem ribbon_hh_no_tail_live_fixed_words {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card) (hrow : ¬ IsRowDiagram D)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H) :
    let M := span D
    let p := ω.period.toNat
    let w := ω.width
    (∀ j : ℤ, 0 ≤ j → j ≤ (M : ℤ) → Xw H (j * (p : ℤ)) = 0) ∧
      (∀ j : ℤ, 0 ≤ j → j ≤ (M : ℤ) → Yw H (j * (p : ℤ) + (w : ℤ)) = 0) ∧
      Xw H (w : ℤ) = 0 ∧ Yw H ((M : ℤ) * (p : ℤ)) = 0 := by
  intro M p w
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, _⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < w := by
    have := hω.width_pos
    have h : (0 : ℤ) < (w : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hp₀ : 0 < p := by omega
  have hM : 2 ≤ M := two_le_span_of_two_le_card hD hD₂
  have hspanH : span H = M * p + w :=
    (span_eq_of_cellSchur_eq hF hH hWhole).symm.trans hspan
  have hpos : 0 < M * p := Nat.mul_pos (by omega) hp₀
  have hTopH : (cellProfile H).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hH]; congr 1; omega
  have hTopR : (cellProfile (rotate H)).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hH), span_rotate]; congr 1; omega
  obtain ⟨⟨hvH, _, _⟩, ⟨hvR, _, _⟩⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hWhole
  have seam (j : ℕ) (hj : 0 < j) (hjM : j < M) (σ : Bool) :
      j * p ∉ rowSet (profileBetaDiagram (cellProfile (if σ then rotate H else H)).2) :=
    ribbon_hh_no_tail_no_row_flag_at_seam hω ha hp hph hD hI hD₂ hrow hH hWhole hj hjM σ
  have seamF (j : ℕ) (hj : 0 < j) (hjM : j < M) :
      j * p ∉ rowSet (profileBetaDiagram (cellProfile H).2) := by
    simpa using seam j hj hjM false
  have seamT (j : ℕ) (hj : 0 < j) (hjM : j < M) :
      j * p ∉ rowSet (profileBetaDiagram (cellProfile (rotate H)).2) := by
    simpa using seam j hj hjM true
  have hHspan : span (rotate H) = span H := span_rotate
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj hjM
    obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hj₀ : j₀ ≤ M := by exact_mod_cast hjM
    by_cases h0 : j₀ = 0
    · simp [h0, Xw_zero]
    · rcases lt_or_eq_of_le hj₀ with hlt | heq
      · have := rib_xw_zero_of_not_rowSet H hH hTopH (x := j₀ * p)
          (Nat.mul_pos (Nat.pos_of_ne_zero h0) hp₀) (by
            have := Nat.mul_lt_mul_of_pos_right hlt hp₀; omega)
          (seamF j₀ (Nat.pos_of_ne_zero h0) hlt)
        exact_mod_cast this
      · subst heq
        have := rib_xw_zero_of_not_rowSet H hH hTopH (x := M * p) hpos (by omega) (by
          intro hmem
          have h2 := colSet_rotate_of_rowSet H hH hmem
          have : span H - M * p = w := by omega
          rw [this] at h2
          exact hvR.2 h2)
        exact_mod_cast this
  · intro j hj hjM
    obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hj₀ : j₀ ≤ M := by exact_mod_cast hjM
    rcases lt_or_eq_of_le hj₀ with hlt | heq
    · by_cases h0 : j₀ = 0
      · subst h0
        have := rib_yw_zero_of_not_colSet H hH hTopH (x := w) hw (by omega) hvH.2
        simpa using this
      · have := rib_yw_zero_of_not_colSet H hH hTopH (x := j₀ * p + w) (by omega) (by
            have := Nat.mul_lt_mul_of_pos_right hlt hp₀; omega) (by
          intro hmem
          have h2 := rowSet_rotate_of_colSet H hH hmem
          have hq : span H - (j₀ * p + w) = (M - j₀) * p := by
            rw [Nat.sub_mul]; omega
          rw [hq] at h2
          exact seamT (M - j₀) (by omega) (by omega) h2)
        exact_mod_cast this
    · subst heq
      rw [← show (span H : ℤ) = (M : ℤ) * (p : ℤ) + (w : ℤ) by exact_mod_cast hspanH]
      exact Yw_span (span_pos hH)
  · exact (ribbon_hh_no_tail_first_cap_words hω ha hp hph hD hD₂ hI hH hWhole).1
  · have := rib_yw_zero_of_not_colSet H hH hTopH (x := M * p) hpos (by omega) (by
      intro hmem
      have h2 := rowSet_rotate_of_colSet H hH hmem
      have : span H - M * p = w := by omega
      rw [this] at h2
      exact hvR.1 h2)
    exact_mod_cast this

end SkewRestorationBash
