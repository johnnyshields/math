/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailWords
import SkewRestorationBash.OrdinaryNoTailsWords

/-!
# Vacant coordinates and the first cap row of the live mate

At an original coordinate where both proper flags are absent, both closed words vanish.
Applied to the true cap coordinate \(w\), this gives the first cap row of the mate.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast rowSet colSet)
open SkewRibbonPeriod (betaX betaY)
open SkewAreaInduction (profileBetaDiagram native_beta_words)

section PhysicalWords

variable {n : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)

private theorem rib_no_tail_proper_words (D : Diagram) (hD : IsConnectedSkew D)
    (ht : (cellProfile D).2.xi 0 = Top) (x : Fin (n + 1)) (hx : 0 < x.val) :
    (x ∈ Set.range (wholeProperRows (cellProfile D).2 ht) ↔ Xw D x.val = 1) ∧
      (x ∈ Set.range (wholeProperCols (cellProfile D).2 ht) ↔ Yw D x.val = 1) := by
  let P := (cellProfile D).2
  have hspan : (span D : ℤ) = Top := (SkewRibbonPeriod.span_eq_xi_zero hD).trans ht
  have hxN : (x.val : ℤ) < span D := by rw [hspan]; exact_mod_cast x.isLt
  have hx₀ : (0 : ℤ) < x.val := by exact_mod_cast hx
  have h := native_beta_words hD hx₀.le hxN.le
  have hr : x ∈ Set.range (wholeProperRows P ht) ↔ (x.val : ℤ) ∈ betaX D := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, (whole_proper_row_int P ht i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.cases ?_ (fun j hj => ?_) i
      · intro hi
        change P.xi 0 = (x.val : ℤ) at hi
        rw [ht] at hi
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_row_int P ht j).trans hj)⟩
  have hc : x ∈ Set.range (wholeProperCols P ht) ↔ (x.val : ℤ) ∈ betaY D := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, (whole_proper_col_int P ht i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.lastCases ?_ (fun j hj => ?_) i
      · intro hi
        change P.zeta (Fin.last _) = (x.val : ℤ) at hi
        rw [P.zeta_last] at hi
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_col_int P ht j).trans hj)⟩
  exact ⟨hr.trans h.1, hc.trans h.2⟩

private theorem rib_no_tail_vacant_words (D : Diagram) (hD : IsConnectedSkew D)
    (hTop : (cellProfile D).2.xi 0 = Top) {x : ℕ} (hx : 0 < x) (hxN : x < n + 1)
    (hv : NoTailVacant D x) : Xw D x = 0 ∧ Yw D x = 0 := by
  let X : Fin (n + 1) := ⟨x, hxN⟩
  have hn : (span D : ℤ) = Top := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hTop
  have hx' : (x : ℤ) ≤ span D := by rw [hn]; exact_mod_cast hxN.le
  obtain ⟨hR, hC⟩ := rib_no_tail_proper_words D hD hTop X hx
  have hr (i : Fin (cellProfile D).1) :
      ((wholeProperRows (cellProfile D).2 hTop i).val : ℤ) =
        rowPos (profileBetaDiagram (cellProfile D).2) i := by
    have h := rowPos_cast (profileBetaDiagram (cellProfile D).2) i
    change (rowPos (profileBetaDiagram (cellProfile D).2) i : ℤ) =
      wholeProperRowFlags (cellProfile D).2 i - (cellProfile D).2.zeta (Fin.last _) at h
    rw [(cellProfile D).2.zeta_last, sub_zero] at h
    exact (whole_proper_row_int (cellProfile D).2 hTop i).trans h.symm
  have hc (i : Fin (cellProfile D).1) :
      ((wholeProperCols (cellProfile D).2 hTop i).val : ℤ) =
        colPos (profileBetaDiagram (cellProfile D).2) i := by
    have h := colPos_cast (profileBetaDiagram (cellProfile D).2) i
    change (colPos (profileBetaDiagram (cellProfile D).2) i : ℤ) =
      wholeProperColFlags (cellProfile D).2 i - (cellProfile D).2.zeta (Fin.last _) at h
    rw [(cellProfile D).2.zeta_last, sub_zero] at h
    exact (whole_proper_col_int (cellProfile D).2 hTop i).trans h.symm
  constructor
  · rcases Xw_bit hD (by positivity : (0 : ℤ) ≤ (x : ℤ)) hx' with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hR.mpr h
      have he := (hr i).symm.trans (congrArg (fun z : Fin (n + 1) => (z.val : ℤ)) hi)
      exact (hv.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by exact_mod_cast he⟩)).elim
  · rcases Yw_bit hD (by positivity : (0 : ℤ) ≤ (x : ℤ)) hx' with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hC.mpr h
      have he := (hc i).symm.trans (congrArg (fun z : Fin (n + 1) => (z.val : ℤ)) hi)
      exact (hv.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by exact_mod_cast he⟩)).elim

/-- No row flag at a proper coordinate gives a vanishing row word there. -/
theorem rib_xw_zero_of_not_rowSet (D : Diagram) (hD : IsConnectedSkew D)
    (hTop : (cellProfile D).2.xi 0 = Top) {x : ℕ} (hx : 0 < x) (hxN : x < n + 1)
    (hv : x ∉ rowSet (profileBetaDiagram (cellProfile D).2)) : Xw D x = 0 := by
  let X : Fin (n + 1) := ⟨x, hxN⟩
  have hn : (span D : ℤ) = Top := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hTop
  have hx' : (x : ℤ) ≤ span D := by rw [hn]; exact_mod_cast hxN.le
  obtain ⟨hR, _⟩ := rib_no_tail_proper_words D hD hTop X hx
  have hr (i : Fin (cellProfile D).1) :
      ((wholeProperRows (cellProfile D).2 hTop i).val : ℤ) =
        rowPos (profileBetaDiagram (cellProfile D).2) i := by
    have h := rowPos_cast (profileBetaDiagram (cellProfile D).2) i
    change (rowPos (profileBetaDiagram (cellProfile D).2) i : ℤ) =
      wholeProperRowFlags (cellProfile D).2 i - (cellProfile D).2.zeta (Fin.last _) at h
    rw [(cellProfile D).2.zeta_last, sub_zero] at h
    exact (whole_proper_row_int (cellProfile D).2 hTop i).trans h.symm
  rcases Xw_bit hD (by positivity : (0 : ℤ) ≤ (x : ℤ)) hx' with h | h
  · exact h
  · obtain ⟨i, hi⟩ := hR.mpr h
    have he := (hr i).symm.trans (congrArg (fun z : Fin (n + 1) => (z.val : ℤ)) hi)
    exact (hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by exact_mod_cast he⟩)).elim

/-- No column flag at a proper coordinate gives a vanishing column word there. -/
theorem rib_yw_zero_of_not_colSet (D : Diagram) (hD : IsConnectedSkew D)
    (hTop : (cellProfile D).2.xi 0 = Top) {x : ℕ} (hx : 0 < x) (hxN : x < n + 1)
    (hv : x ∉ colSet (profileBetaDiagram (cellProfile D).2)) : Yw D x = 0 := by
  let X : Fin (n + 1) := ⟨x, hxN⟩
  have hn : (span D : ℤ) = Top := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hTop
  have hx' : (x : ℤ) ≤ span D := by rw [hn]; exact_mod_cast hxN.le
  obtain ⟨_, hC⟩ := rib_no_tail_proper_words D hD hTop X hx
  have hc (i : Fin (cellProfile D).1) :
      ((wholeProperCols (cellProfile D).2 hTop i).val : ℤ) =
        colPos (profileBetaDiagram (cellProfile D).2) i := by
    have h := colPos_cast (profileBetaDiagram (cellProfile D).2) i
    change (colPos (profileBetaDiagram (cellProfile D).2) i : ℤ) =
      wholeProperColFlags (cellProfile D).2 i - (cellProfile D).2.zeta (Fin.last _) at h
    rw [(cellProfile D).2.zeta_last, sub_zero] at h
    exact (whole_proper_col_int (cellProfile D).2 hTop i).trans h.symm
  rcases Yw_bit hD (by positivity : (0 : ℤ) ≤ (x : ℤ)) hx' with h | h
  · exact h
  · obtain ⟨i, hi⟩ := hC.mpr h
    have he := (hc i).symm.trans (congrArg (fun z : Fin (n + 1) => (z.val : ℤ)) hi)
    exact (hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by exact_mod_cast he⟩)).elim

/-- The closed row word is one exactly at the retained whole proper rows. -/
theorem rib_xw_eq_one_iff (D : Diagram) (hD : IsConnectedSkew D)
    (hTop : (cellProfile D).2.xi 0 = Top) (x : Fin (n + 1)) (hx : 0 < x.val) :
    x ∈ Set.range (wholeProperRows (cellProfile D).2 hTop) ↔ Xw D x.val = 1 :=
  (rib_no_tail_proper_words D hD hTop x hx).1

/-- The closed column word is one exactly at the retained whole proper columns. -/
theorem rib_yw_eq_one_iff (D : Diagram) (hD : IsConnectedSkew D)
    (hTop : (cellProfile D).2.xi 0 = Top) (x : Fin (n + 1)) (hx : 0 < x.val) :
    x ∈ Set.range (wholeProperCols (cellProfile D).2 hTop) ↔ Yw D x.val = 1 :=
  (rib_no_tail_proper_words D hD hTop x hx).2

end PhysicalWords

/-- The first cap row and column of the mate vanish: the true cap coordinate is vacant. -/
theorem ribbon_hh_no_tail_first_cap_words {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hD₂ : 2 ≤ D.card)
    (hI : SkewRibbonPeriod.interior D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (ω.compose D) = cellSchur H) :
    Xw H ω.width = 0 ∧ Yw H ω.width = 0 := by
  obtain ⟨⟨hv, _, _⟩, _⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hwhole
  have hF := hω.1.isConnectedSkew_compose hD
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  obtain ⟨hspan, _⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hM : 2 ≤ span D := two_le_span_of_two_le_card hD hD₂
  have hp₀ : 0 < ω.period.toNat := by omega
  have hspanH : span H = span D * ω.period.toNat + ω.width :=
    (span_eq_of_cellSchur_eq hF hH hwhole).symm.trans hspan
  have hlt : ω.width < span H := by
    have : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) hp₀
    omega
  have hTop : (cellProfile H).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hH]
    congr 1
    omega
  exact rib_no_tail_vacant_words H hH hTop hw (by omega) hv

end SkewRestorationBash
