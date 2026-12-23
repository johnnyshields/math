/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailFields
import SkewRestorationBash.OrdinaryNoTailsOriginalMarkedEnergy

/-!
# Words of the live marked windows

The energy theorem writes each marked window of a reading of the mate as a regular part plus
the same pole tensor at every live window, with the regular part stationary above the
diagonal.  Two live windows therefore agree on and above the diagonal, and the recognition of
whole windows returns the equal closed words of the two windows.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast rowSet colSet)

local notation "Kphys" => PhysicalCoframeField

section Vacancy

private theorem win_vacant_of_closed_words {D : Diagram} (hD : IsConnectedSkew D)
    {x : ℕ} (hx₀ : 0 < x) (hxN : x < span D)
    (hX : Xw D (x : ℤ) = 0) (hY : Yw D (x : ℤ) = 0) :
    x ∉ rowSet (profileBetaDiagram (cellProfile D).2) ∧
      x ∉ colSet (profileBetaDiagram (cellProfile D).2) := by
  let P := (cellProfile D).2
  let B := profileBetaDiagram P
  have hN : (x : ℤ) < span D := by exact_mod_cast hxN
  have hx : (1 : ℤ) ≤ x := by exact_mod_cast hx₀
  have hX' := Xw_of_mem (P := D) hx hN
  have hY' := Yw_of_mem (P := D) hx hN
  refine ⟨?_, ?_⟩
  · intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    have hw := rowPos_cast B i
    change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hw
    rw [P.zeta_last, sub_zero, hi] at hw
    have hmem := (SkewRibbonPeriod.mem_xi_iff_word hD (x : ℤ)).mp
      (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, hw.symm⟩)
    rcases hmem with he | ⟨_, _, he⟩ <;> omega
  · intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    have hw := colPos_cast B i
    change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hw
    rw [P.zeta_last, sub_zero, hi] at hw
    have hmem := (SkewRibbonPeriod.mem_zeta_iff_word hD (x : ℤ)).mp
      (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, hw.symm⟩)
    rcases hmem with he | ⟨_, _, he⟩ <;> omega

private theorem win_cut_iff_of_vacant (D : Diagram) (x : ℕ)
    (hr : x ∉ rowSet (profileBetaDiagram (cellProfile D).2))
    (hc : x ∉ colSet (profileBetaDiagram (cellProfile D).2)) :
    HasPhysicalSquareCutBefore D x ↔ HasPhysicalSquareCutBefore D (x + 1) := by
  let B := profileBetaDiagram (cellProfile D).2
  have hl (i : Fin (cellProfile D).1) : rowPos B i ≠ x :=
    fun hi => hr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hr' (i : Fin (cellProfile D).1) : colPos B i ≠ x :=
    fun hi => hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have he₁ (i : Fin (cellProfile D).1) : rowPos B i < x ↔ rowPos B i < x + 1 := by
    have := hl i; omega
  have he₂ (i : Fin (cellProfile D).1) : colPos B i < x ↔ colPos B i < x + 1 := by
    have := hr' i; omega
  constructor
  · intro h i
    exact (he₁ i).symm.trans ((h i).trans (he₂ i))
  · intro h i
    exact (he₁ i).trans ((h i).trans (he₂ i).symm)

end Vacancy

/-- Two live windows of one reading of the mate have the same closed words. -/
theorem ribbon_hh_no_tail_live_windows_words {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card) (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2)
    (σ : Bool) {j j' : ℕ} (hj : 0 < j) (hjM : j < span D) (hj' : 0 < j') (hjM' : j' < span D)
    (hlive : oneTailBand (oneTailOriginalRead H hH hNH σ) ω.period.toNat ω.width j 0
      (Fin.last ω.width) ≠ 0)
    (hlive' : oneTailBand (oneTailOriginalRead H hH hNH σ) ω.period.toNat ω.width j' 0
      (Fin.last ω.width) ≠ 0) :
    ∀ i : ℕ, i ≤ ω.width →
      Xw (oneTailOriginalRead H hH hNH σ).diagram ((j * ω.period.toNat + i : ℕ) : ℤ) =
        Xw (oneTailOriginalRead H hH hNH σ).diagram ((j' * ω.period.toNat + i : ℕ) : ℤ) ∧
      Yw (oneTailOriginalRead H hH hNH σ).diagram ((j * ω.period.toNat + i : ℕ) : ℤ) =
        Yw (oneTailOriginalRead H hH hNH σ).diagram ((j' * ω.period.toNat + i : ℕ) : ℤ) := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  obtain ⟨B, hQ, -, -, hup⟩ := ordinary_no_tail_original_marked_energy hω ha hp hph hD hI hD₂ hH
    hWhole hNF hNH hN P hα
  set R := oneTailOriginalRead H hH hNH σ with hR
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (Nat.succ_le_of_lt hjM)
    rw [Nat.succ_mul] at this; omega
  have hjb' : j' * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right ω.period.toNat (Nat.succ_le_of_lt hjM')
    rw [Nat.succ_mul] at this; omega
  have hcutL (jj : ℕ) (h0 : 0 < jj) (hM : jj < span D) :
      HasPhysicalSquareCutBefore R.diagram (jj * ω.period.toNat) := by
    cases σ
    · exact cH.1 jj h0 hM.le
    · exact cHr.1 jj h0 hM.le
  have hcutR (jj : ℕ) (hM : jj < span D) :
      HasPhysicalSquareCutBefore R.diagram (jj * ω.period.toNat + (ω.width + 1)) := by
    rw [← Nat.add_assoc]
    cases σ
    · exact cH.2 jj hM
    · exact cHr.2 jj hM
  have hconn : IsConnectedSkew R.diagram := by
    cases σ
    · exact hH
    · exact isConnectedSkew_rotate hH
  have e : ∀ jj (hb : jj * ω.period.toNat + (ω.width + 1) ≤ N + 1),
      oneTailBand R ω.period.toNat ω.width jj =
        R.Q.submatrix (strideWindow hb) (strideWindow hb) := fun jj hb => dite_eq_left hb
  have hupper : ∀ i k : Fin (ω.width + 1), i ≤ k →
      emptyRibbonPhysicalQ R.diagram R.top (strideWindow hjb i) (strideWindow hjb k) =
        emptyRibbonPhysicalQ R.diagram R.top (strideWindow hjb' i) (strideWindow hjb' k) := by
    intro i k hik
    have h1 := hQ σ ⟨j, hjM⟩
    have h2 := hQ σ ⟨j', hjM'⟩
    dsimp only at h1 h2
    have hne : ¬ (j = 0 ∨ oneTailBand R ω.period.toNat ω.width j 0 (Fin.last ω.width) = 0) :=
      not_or.mpr ⟨by omega, hlive⟩
    have hne' : ¬ (j' = 0 ∨ oneTailBand R ω.period.toNat ω.width j' 0 (Fin.last ω.width) = 0) :=
      not_or.mpr ⟨by omega, hlive'⟩
    rw [if_neg hne] at h1
    rw [if_neg hne'] at h2
    have b1 := congrFun (congrFun h1 i) k
    have b2 := congrFun (congrFun h2 i) k
    have u1 := hup σ ⟨j, hjM⟩ i k hik
    have u2 := hup σ ⟨j', hjM'⟩ i k hik
    have q1 := congrFun (congrFun (e j hjb) i) k
    have q2 := congrFun (congrFun (e j' hjb') i) k
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.submatrix_apply] at b1 b2 q1 q2
    change R.Q (strideWindow hjb i) (strideWindow hjb k) =
      R.Q (strideWindow hjb' i) (strideWindow hjb' k)
    rw [← q1, ← q2, b1, b2, u1, u2]
  intro i hi
  have hw : ω.width + 1 ≤ ω.width + 1 := le_rfl
  have := ordinary_no_tail_words_of_upper R.diagram hconn R.top (a := j * ω.period.toNat)
    (b := j' * ω.period.toNat) (d := ω.width + 1) hjb hjb'
    (Nat.mul_pos hj (by omega))
    (Nat.mul_pos hj' (by omega))
    (hcutL j hj hjM) (hcutR j hjM) (hcutL j' hj' hjM') (hcutR j' hjM') hupper ⟨i, by omega⟩
  exact this

/-- A nonlive window of the mate has the interior words of the first window. -/
theorem ribbon_hh_no_tail_nonlive_window_words {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card) (hrow : ¬ IsRowDiagram D)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hnon : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0) :
    ∀ r : ℕ, 0 < r → r < ω.width →
      Xw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Xw H (r : ℤ) ∧
        Yw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Yw H (r : ℤ) := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hw : 0 < ω.width := by
    have := hω.width_pos
    have h : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast h
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    have h2 := hω.1.period_toNat_cast
    have : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by rw [h2]; exact h
    exact_mod_cast this
  have hp₀ : 0 < ω.period.toNat := by omega
  have hM : 2 ≤ span D := two_le_span_of_two_le_card hD hD₂
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cf cfr
  obtain ⟨B, hQ, -, -, hup⟩ := ordinary_no_tail_original_marked_energy hω ha hp hph hD hI hD₂ hH
    hWhole hNF hNH hN P hα
  have hreg := ordinary_no_tail_original_regular_windows hω ha hp hph hD hI hH hWhole hNF hNH hN
    P hα j hj hjM false
  dsimp only at hreg
  obtain ⟨-, -, -, -, hz⟩ := hreg
  obtain ⟨hY0, hXw⟩ := hz hnon
  have hspanH : span H = span D * ω.period.toNat + ω.width :=
    (span_eq_of_cellSchur_eq hF hH hWhole).symm.trans hspan
  have hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).symm.trans (by exact_mod_cast hNH)
  have hjp : j * ω.period.toNat + ω.width < N + 1 := by
    have := Nat.mul_lt_mul_of_pos_right hjM hp₀
    omega
  have hpos : 0 < j * ω.period.toNat := Nat.mul_pos hj hp₀
  have seamF : j * ω.period.toNat ∉ rowSet (profileBetaDiagram (cellProfile H).2) := by
    simpa using ribbon_hh_no_tail_no_row_flag_at_seam hω ha hp hph hD hI hD₂ hrow hH hWhole hj hjM
      false
  obtain ⟨-, hfc, -, -⟩ := ribbon_hh_no_tail_live_fixed_words hω ha hp hph hD hI hD₂ hrow hH hWhole
  have hYw : Yw H ((j * ω.period.toNat + ω.width : ℕ) : ℤ) = 0 := by
    have := hfc (j : ℤ) (by positivity) (by exact_mod_cast hjM.le)
    exact_mod_cast this
  have hXjp : Xw H ((j * ω.period.toNat : ℕ) : ℤ) = 0 :=
    rib_xw_zero_of_not_rowSet H hH hTop hpos (by omega) seamF
  have hY0' : Yw H ((j * ω.period.toNat : ℕ) : ℤ) = 0 := hY0
  have hXw' : Xw H ((j * ω.period.toNat + ω.width : ℕ) : ℤ) = 0 := hXw
  have hv1 := win_vacant_of_closed_words hH hpos (by omega) hXjp hY0'
  have hv2 := win_vacant_of_closed_words hH (x := j * ω.period.toNat + ω.width) (by omega)
    (by omega) hXw' hYw
  obtain ⟨⟨-, hcapw, -⟩, -⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hWhole
  have hcut1 : HasPhysicalSquareCutBefore H 1 :=
    nativeCut_of_hwd_pred hH (by decide) (by have := span_pos hH; omega)
      (by simpa only [Nat.cast_one, sub_self] using hwd_zero H)
  have haL : HasPhysicalSquareCutBefore H (j * ω.period.toNat + 1) :=
    (win_cut_iff_of_vacant H _ hv1.1 hv1.2).mp (cH.1 j hj hjM.le)
  have haR : HasPhysicalSquareCutBefore H (j * ω.period.toNat + 1 + (ω.width - 1)) := by
    rw [show j * ω.period.toNat + 1 + (ω.width - 1) = j * ω.period.toNat + ω.width by omega]
    exact (win_cut_iff_of_vacant H _ hv2.1 hv2.2).mpr (cH.2 j hjM)
  have hbR : HasPhysicalSquareCutBefore H (1 + (ω.width - 1)) := by
    rw [show 1 + (ω.width - 1) = ω.width by omega]; exact hcapw
  have hjb : j * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by omega
  have h0b : 0 * ω.period.toNat + (ω.width + 1) ≤ N + 1 := by omega
  have e : ∀ jj (hb : jj * ω.period.toNat + (ω.width + 1) ≤ N + 1),
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width jj =
        (oneTailOriginalRead H hH hNH false).Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun jj hb => dite_eq_left hb
  have hupper : ∀ i k : Fin (ω.width - 1), i ≤ k →
      emptyRibbonPhysicalQ H hTop (strideWindow (a := j * ω.period.toNat + 1) (d := ω.width - 1)
        (by omega) i) (strideWindow (a := j * ω.period.toNat + 1) (d := ω.width - 1)
        (by omega) k) =
        emptyRibbonPhysicalQ H hTop (strideWindow (a := 1) (d := ω.width - 1) (by omega) i)
          (strideWindow (a := 1) (d := ω.width - 1) (by omega) k) := by
    intro i k hik
    have h1 := hQ false ⟨j, hjM⟩
    have h0 := hQ false ⟨0, by omega⟩
    dsimp only at h1 h0
    rw [if_pos (Or.inr hnon)] at h1
    rw [if_pos (Or.inl rfl)] at h0
    let i' : Fin (ω.width + 1) := ⟨i.val + 1, by omega⟩
    let k' : Fin (ω.width + 1) := ⟨k.val + 1, by omega⟩
    have b1 := congrFun (congrFun h1 i') k'
    have b0 := congrFun (congrFun h0 i') k'
    have u := hup false ⟨j, hjM⟩ i' k' (by
      show i.val + 1 ≤ k.val + 1; have : i.val ≤ k.val := hik; omega)
    have q1 := congrFun (congrFun (e j hjb) i') k'
    have q0 := congrFun (congrFun (e 0 h0b) i') k'
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, map_zero, mul_zero, sub_zero] at b1 b0
    simp only [Matrix.submatrix_apply] at q1 q0
    have f1 : strideWindow (a := j * ω.period.toNat + 1) (d := ω.width - 1) (by omega) i =
        strideWindow hjb i' := Fin.ext (by simp [strideWindow, i']; omega)
    have f1' : strideWindow (a := j * ω.period.toNat + 1) (d := ω.width - 1) (by omega) k =
        strideWindow hjb k' := Fin.ext (by simp [strideWindow, k']; omega)
    have f0 : strideWindow (a := 1) (d := ω.width - 1) (by omega) i = strideWindow h0b i' :=
      Fin.ext (by simp [strideWindow, i']; omega)
    have f0' : strideWindow (a := 1) (d := ω.width - 1) (by omega) k = strideWindow h0b k' :=
      Fin.ext (by simp [strideWindow, k']; omega)
    rw [f1, f1', f0, f0']
    change (oneTailOriginalRead H hH hNH false).Q (strideWindow hjb i') (strideWindow hjb k') =
      (oneTailOriginalRead H hH hNH false).Q (strideWindow h0b i') (strideWindow h0b k')
    rw [← q1, ← q0, b1, b0, u]
  intro r hr0 hrw
  have := ordinary_no_tail_words_of_upper H hH hTop (a := j * ω.period.toNat + 1) (b := 1)
    (d := ω.width - 1) (by omega) (by omega) (by omega) (by omega) haL haR hcut1 hbR hupper
    ⟨r - 1, by omega⟩
  have e1 : j * ω.period.toNat + 1 + (r - 1) = j * ω.period.toNat + r := by omega
  have e2 : 1 + (r - 1) = r := by omega
  simp only [e1, e2] at this
  exact this

end SkewRestorationBash
