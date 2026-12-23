/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBridgeWire
import SkewRestorationBash.Exit.StraightHeadNoGapRow
import SkewRestorationBash.Exit.StraightHeadNoGapCol

/-!
# Free-grid head and seam words with no gap between the head and the next period

The head fills the whole period, so every central window is empty.  The straight-row and
straight-column source marks are handled by the central-return budget, which needs no central
board.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

theorem cells_native_data_nogap {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hgap : ¬ (χ.ω.widthZ + 1 < χ.ω.period)) :
    χ.ω.IsLegal ∧ 2 ≤ χ.ω.period ∧ IsConnectedSkew χ.D ∧ 2 ≤ χ.D.card ∧
      HasDiscreteInterior χ.D ∧ (interior χ.D).Nonempty ∧ IsConnectedSkew H ∧
      cellSchur H = cellSchur (χ.ω.compose χ.D) ∧ 2 ≤ span χ.D ∧
      span H = (span H - 1) + 1 ∧
      χ.ω.width + 1 = χ.ω.period.toNat ∧
      (span H - 1) + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width ∧
      χ.ω.width < χ.ω.period.toNat ∧
      (cellProfile H).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) ∧
      (cellProfile (χ.ω.compose χ.D)).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨hproper, ⟨t, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hH; omega
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hwZ : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hspanF : span (χ.ω.compose χ.D) = span H :=
    span_eq_of_cellSchur_eq hF hH hwhole.symm
  have hxiH : (cellProfile H).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) := by
    rw [← hspan, ← SkewRibbonPeriod.span_eq_xi_zero hH]
  have hxiF : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = (((span H - 1) + 1 : ℕ) : ℤ) := by
    rw [← hspan, ← hspanF, ← SkewRibbonPeriod.span_eq_xi_zero hF]
  have hnar : (χ.ω.widthZ : ℤ) < χ.ω.period := hω.2.2.1.2
  refine ⟨hω, hq, hD, hD2, hk.2, hk.1, hH, hwhole, hm, hspan, ?_, ?_, ?_, hxiH, hxiF⟩
  · have : (χ.ω.widthZ : ℤ) + 1 = χ.ω.period := by omega
    omega
  · rw [← hspan]
    have h1 : (span H : ℤ) = span χ.D * χ.ω.period + χ.ω.widthZ := hN
    have : (span H : ℤ) = ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by
      push_cast
      rw [h1, hpZ]
      rfl
    exact_mod_cast this
  · omega

/-- A source mark of case `(a)` whose overlap is a straight row, with no gap in the period. -/
def RowMarkNG (μ : MarkedInner) : Prop :=
  μ.case = .a ∧ 1 ≤ μ.width ∧ μ.W.Nonempty ∧ RowWords μ.W μ.width ∧ ¬ (μ.widthZ + 1 < μ.period)

/-- A source mark of case `(b)` whose overlap is a straight column, with no gap in the period. -/
def ColMarkNG (μ : MarkedInner) : Prop :=
  μ.case = .b ∧ 1 ≤ μ.width ∧ μ.W.Nonempty ∧ ColWords μ.W μ.width ∧ ¬ (μ.widthZ + 1 < μ.period)

open scoped Classical in
theorem cellsHeadsFree_row_nogap {n : ℕ} (hJ : JointPackage n) : CellsHeadsFreeFor RowMarkNG n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos s t hph j hj1 hjM hn1 hn2
  obtain ⟨hcase, hw1, hWne, hRW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, hp, hN, hw, hTH, hTF⟩ := cells_native_data_nogap hJ hset hgap
  obtain ⟨hωl, hper, hwid, Y, hY, hYs, hωE⟩ := hdata
  have hLNχ : χ.ω.IsLegalNonempty := ⟨hη, hWne⟩
  have hLN : ω.IsLegalNonempty := ⟨hωl, carried_W_nonempty hcar hWne⟩
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hη.period_pos.le
  have hfree : j ∈ (Finset.Icc 1 (span χ.D - 1)).filter (fun j =>
      ¬ PlacedPositiveComponent (chartBeta H) (j * χ.ω.period.toNat)
        (j * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) ∧
      ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * χ.ω.period.toNat)
        ((j - 1) * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width))) := by
    have e1 : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
    unfold CellsStartsAt at hn1 hn2
    rw [e1, hwid] at hn1 hn2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hn2, hn1⟩
  have hnat := cells_free_heads_native_row_nogap (η := χ.ω) hη hq hD hD2 hd hne hH hwhole hM hspan hp hN
    hw hTH hTF hWne hcase (w := χ.ω.width) rfl hRW hw1 j hfree
  -- the carried mark's words
  have hcaseω : ω.case = .a := by
    rcases carried_words hLNχ hcar with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, hcase]
    · rw [h, hcase]; rfl
  have hRWω : RowWords ω.W χ.ω.width := by
    intro x hx hx'
    rcases carried_words hLNχ hcar with ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨e1, e2⟩ := h x hx hx'
      rw [e1, e2]; exact hRW x hx hx'
    · obtain ⟨e1, e2⟩ := h x hx hx'
      rw [e1, e2]
      have := hRW ((χ.ω.width : ℤ) - x) (by omega) (by omega)
      rw [this.1, this.2]
      refine ⟨?_, ?_⟩
      · by_cases h1 : x = (χ.ω.width : ℤ)
        · simp [h1]
        · rw [if_neg (by omega), if_neg h1]
      · by_cases h1 : x = 0
        · simp [h1]
        · rw [if_neg (by omega), if_neg h1]
  have hph' : ω.IsPhases s t := by
    rcases hph with ⟨hW0, -, -⟩ | ⟨-, h⟩
    · exact absurd hLN.2 (by rw [hW0]; simp)
    · exact h
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  obtain ⟨hs, ht⟩ := row_phases hLN hcaseω hq' hD hwid hRWω hw1 hph'
  intro r hr0 hrw
  have hwZ : ω.widthZ = (χ.ω.width : ℤ) := by
    change (ω.width : ℤ) = _
    rw [hwid]
  rw [hwZ] at hrw
  have hd2 := terminal_dual_mark_words' hLN hph' (x := r) hr0.le (by rw [hwZ]; exact hrw)
  have hrr := hRWω r hr0.le hrw
  have hXE : Xw ω.E r = 0 := by
    have h1 := hd2.2.1
    simp only [hcaseω, true_or, ite_true, hs] at h1
    rw [hrr.1] at h1
    split_ifs at h1 <;> omega
  have hYE : Yw ω.E r = 0 := by
    have h1 := hd2.2.2
    simp only [hcaseω, reduceCtorEq, or_self, ite_false, sub_zero] at h1
    rw [hrr.2] at h1
    rw [if_neg (by omega)] at h1
    omega
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, r = i := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
  have hidx : (j : ℤ) * ω.period + (i : ℤ) = ((j * χ.ω.period.toNat + i : ℕ) : ℤ) := by
    push_cast; rw [hper, hpZ]
  have hiw : i ≤ χ.ω.width := by exact_mod_cast hrw
  have hnj := hnat
  rw [hidx]
  refine ⟨fun hn => ?_, fun _ => ?_⟩
  · have hne' : (i : ℤ) ≠ χ.ω.width := by
      intro h; apply hn; simp [holesB, hcaseω, hs, h]
    rw [hXE]
    rcases hnj with h | h
    · exact (h i hiw).1
    · have := (h i hiw).1
      rw [if_neg (by exact_mod_cast hne')] at this
      exact this
  · rw [hYE]
    have hi0 : i ≠ 0 := by exact_mod_cast hr0.ne'
    rcases hnj with h | h
    · exact (h i hiw).2
    · have := (h i hiw).2
      rw [if_neg hi0] at this
      exact this


open scoped Classical in
theorem cellsSeamsFree_row_nogap {n : ℕ} (hJ : JointPackage n) : CellsSeamsFreeFor RowMarkNG n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos s t hph j hj1 hjM hn1 hn2
  obtain ⟨hcase, hw1, hWne, hRW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, hp, hN, hw, hTH, hTF⟩ := cells_native_data_nogap hJ hset hgap
  obtain ⟨hωl, hper, hwid, Y, hY, hYs, hωE⟩ := hdata
  have hLNχ : χ.ω.IsLegalNonempty := ⟨hη, hWne⟩
  have hLN : ω.IsLegalNonempty := ⟨hωl, carried_W_nonempty hcar hWne⟩
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hη.period_pos.le
  have hfree : j ∈ (Finset.Icc 1 (span χ.D - 1)).filter (fun j =>
      ¬ PlacedPositiveComponent (chartBeta H) (j * χ.ω.period.toNat)
        (j * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) ∧
      ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * χ.ω.period.toNat)
        ((j - 1) * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width))) := by
    have e1 : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
    unfold CellsStartsAt at hn1 hn2
    rw [e1, hwid] at hn1 hn2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hn2, hn1⟩
  have hnat := cells_free_heads_native_row_nogap (η := χ.ω) hη hq hD hD2 hd hne hH hwhole hM hspan hp hN
    hw hTH hTF hWne hcase (w := χ.ω.width) rfl hRW hw1 j hfree
  -- the carried mark's words
  have hcaseω : ω.case = .a := by
    rcases carried_words hLNχ hcar with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, hcase]
    · rw [h, hcase]; rfl
  have hRWω : RowWords ω.W χ.ω.width := by
    intro x hx hx'
    rcases carried_words hLNχ hcar with ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨e1, e2⟩ := h x hx hx'
      rw [e1, e2]; exact hRW x hx hx'
    · obtain ⟨e1, e2⟩ := h x hx hx'
      rw [e1, e2]
      have := hRW ((χ.ω.width : ℤ) - x) (by omega) (by omega)
      rw [this.1, this.2]
      refine ⟨?_, ?_⟩
      · by_cases h1 : x = (χ.ω.width : ℤ)
        · simp [h1]
        · rw [if_neg (by omega), if_neg h1]
      · by_cases h1 : x = 0
        · simp [h1]
        · rw [if_neg (by omega), if_neg h1]
  have hph' : ω.IsPhases s t := by
    rcases hph with ⟨hW0, -, -⟩ | ⟨-, h⟩
    · exact absurd hLN.2 (by rw [hW0]; simp)
    · exact h
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  obtain ⟨hs, ht⟩ := row_phases hLN hcaseω hq' hD hwid hRWω hw1 hph'
  have hwZ : ω.widthZ = (χ.ω.width : ℤ) := by
    change (ω.width : ℤ) = _
    rw [hwid]
  have hd0 := terminal_dual_mark_words' hLN hph' (x := 0) le_rfl (by rw [hwZ]; omega)
  have hV : ¬ (ω.case = .b ∨ ω.case = .c) := by rw [hcaseω]; simp
  have hXE : Xw ω.E ω.period = 0 := by
    have h1 := hd0.1.1
    simp only [hV, false_and, ite_false, sub_zero, Xw_zero, add_zero] at h1
    omega
  have hidx : (j : ℤ) * ω.period = ((j * χ.ω.period.toNat + 0 : ℕ) : ℤ) := by
    push_cast; rw [hper, hpZ]; ring
  refine ⟨fun _ => ?_, fun hn => ?_⟩
  · rw [hXE, hidx]
    rcases hnat with h | h
    · exact (h 0 (Nat.zero_le _)).1
    · have := (h 0 (Nat.zero_le _)).1
      rw [if_neg (by omega)] at this
      exact this
  · exfalso; apply hn; simp [holesA, hcaseω, ht]

open scoped Classical in
theorem cellsHeadsFree_col_nogap {n : ℕ} (hJ : JointPackage n) : CellsHeadsFreeFor ColMarkNG n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos s t hph j hj1 hjM hn1 hn2
  obtain ⟨hcase, hw1, hWne, hCW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, hp, hN, hw, hTH, hTF⟩ := cells_native_data_nogap hJ hset hgap
  obtain ⟨hωl, hper, hwid, Y, hY, hYs, hωE⟩ := hdata
  have hLNχ : χ.ω.IsLegalNonempty := ⟨hη, hWne⟩
  have hLN : ω.IsLegalNonempty := ⟨hωl, carried_W_nonempty hcar hWne⟩
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hη.period_pos.le
  have hfree : j ∈ (Finset.Icc 1 (span χ.D - 1)).filter (fun j =>
      ¬ PlacedPositiveComponent (chartBeta H) (j * χ.ω.period.toNat)
        (j * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) ∧
      ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * χ.ω.period.toNat)
        ((j - 1) * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width))) := by
    have e1 : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
    unfold CellsStartsAt at hn1 hn2
    rw [e1, hwid] at hn1 hn2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hn2, hn1⟩
  have hCWx : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Xw χ.ω.W x = (if 1 ≤ x then 1 else 0) := fun x h0 h1 => (hCW x h0 h1).1
  have hCWy : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Yw χ.ω.W x = (if x ≤ (χ.ω.width : ℤ) - 1 then 1 else 0) := fun x h0 h1 => (hCW x h0 h1).2
  have hnat := cells_free_heads_native_col_nogap (η := χ.ω) hη hq hD hD2 hd hne hH hwhole hM hspan hp hN
    hw hTH hTF hWne hcase hw1 hCWx hCWy j hfree
  -- the carried mark's words
  have hcaseω : ω.case = .b := by
    rcases carried_words hLNχ hcar with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, hcase]
    · rw [h, hcase]; rfl
  have hCWω : ColWords ω.W χ.ω.width := by
    intro x hx hx'
    rcases carried_words hLNχ hcar with ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨e1, e2⟩ := h x hx hx'
      rw [e1, e2]; exact hCW x hx hx'
    · obtain ⟨e1, e2⟩ := h x hx hx'
      rw [e1, e2]
      have := hCW ((χ.ω.width : ℤ) - x) (by omega) (by omega)
      rw [this.1, this.2]
      refine ⟨?_, ?_⟩
      · by_cases h1 : 1 ≤ x
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_neg h1]
      · by_cases h1 : x ≤ (χ.ω.width : ℤ) - 1
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_neg h1]
  have hph' : ω.IsPhases s t := by
    rcases hph with ⟨hW0, -, -⟩ | ⟨-, h⟩
    · exact absurd hLN.2 (by rw [hW0]; simp)
    · exact h
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hwZ : ω.widthZ = (χ.ω.width : ℤ) := by
    change (ω.width : ℤ) = _
    rw [hwid]
  have hCWx' : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Xw ω.W x = (if 1 ≤ x then 1 else 0) := fun x h0 h1 => (hCWω x h0 h1).1
  have hCWy' : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Yw ω.W x = (if x ≤ (χ.ω.width : ℤ) - 1 then 1 else 0) := fun x h0 h1 => (hCWω x h0 h1).2
  obtain ⟨hs, ht⟩ := col_phases hLN hcaseω hwZ hw1 hCWx' hCWy' hph'
  intro r hr0 hrw
  rw [hwZ] at hrw
  have hd2 := terminal_dual_mark_words' hLN hph' (x := r) hr0.le (by rw [hwZ]; exact hrw)
  have hrr := hCWω r hr0.le hrw
  have hXE : Xw ω.E r = 1 := by
    have h1 := hd2.2.1
    simp only [hcaseω, reduceCtorEq, or_self, ite_false, add_zero] at h1
    rw [hrr.1] at h1
    rw [if_pos (by omega)] at h1
    omega
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, r = i := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
  have hidx : (j : ℤ) * ω.period + (i : ℤ) = ((j * χ.ω.period.toNat + i : ℕ) : ℤ) := by
    push_cast; rw [hper, hpZ]
  have hiw : i ≤ χ.ω.width := by exact_mod_cast hrw
  have hnj := hnat
  rw [hidx]
  have hi1 : 1 ≤ i := by exact_mod_cast hr0
  refine ⟨fun _ => ?_, fun hn => ?_⟩
  · rw [hXE]
    rcases hnj with h | h
    · have := (h i hiw).1
      rw [if_pos hi1] at this
      exact this
    · exact (h i hiw).1
  · have hne' : (i : ℤ) ≠ χ.ω.width := by
      intro h; apply hn; simp [holesA, hcaseω, hs, h]
    have hYE : Yw ω.E i = 1 := by
      have h1 := hd2.2.2
      simp only [hcaseω, true_or, ite_true] at h1
      rw [hrr.2, hs, if_neg hne'] at h1
      rw [if_pos (by omega)] at h1
      omega
    rw [hYE]
    rcases hnj with h | h
    · have := (h i hiw).2
      rw [if_pos (by omega)] at this
      exact this
    · exact (h i hiw).2


open scoped Classical in
theorem cellsSeamsFree_col_nogap {n : ℕ} (hJ : JointPackage n) : CellsSeamsFreeFor ColMarkNG n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos s t hph j hj1 hjM hn1 hn2
  obtain ⟨hcase, hw1, hWne, hCW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, hp, hN, hw, hTH, hTF⟩ := cells_native_data_nogap hJ hset hgap
  obtain ⟨hωl, hper, hwid, Y, hY, hYs, hωE⟩ := hdata
  have hLNχ : χ.ω.IsLegalNonempty := ⟨hη, hWne⟩
  have hLN : ω.IsLegalNonempty := ⟨hωl, carried_W_nonempty hcar hWne⟩
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hη.period_pos.le
  have hfree : j ∈ (Finset.Icc 1 (span χ.D - 1)).filter (fun j =>
      ¬ PlacedPositiveComponent (chartBeta H) (j * χ.ω.period.toNat)
        (j * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width)) ∧
      ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * χ.ω.period.toNat)
        ((j - 1) * χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width))) := by
    have e1 : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
    unfold CellsStartsAt at hn1 hn2
    rw [e1, hwid] at hn1 hn2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hn2, hn1⟩
  have hCWx : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Xw χ.ω.W x = (if 1 ≤ x then 1 else 0) := fun x h0 h1 => (hCW x h0 h1).1
  have hCWy : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Yw χ.ω.W x = (if x ≤ (χ.ω.width : ℤ) - 1 then 1 else 0) := fun x h0 h1 => (hCW x h0 h1).2
  have hnat := cells_free_heads_native_col_nogap (η := χ.ω) hη hq hD hD2 hd hne hH hwhole hM hspan hp hN
    hw hTH hTF hWne hcase hw1 hCWx hCWy j hfree
  -- the carried mark's words
  have hcaseω : ω.case = .b := by
    rcases carried_words hLNχ hcar with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, hcase]
    · rw [h, hcase]; rfl
  have hCWω : ColWords ω.W χ.ω.width := by
    intro x hx hx'
    rcases carried_words hLNχ hcar with ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨e1, e2⟩ := h x hx hx'
      rw [e1, e2]; exact hCW x hx hx'
    · obtain ⟨e1, e2⟩ := h x hx hx'
      rw [e1, e2]
      have := hCW ((χ.ω.width : ℤ) - x) (by omega) (by omega)
      rw [this.1, this.2]
      refine ⟨?_, ?_⟩
      · by_cases h1 : 1 ≤ x
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_neg h1]
      · by_cases h1 : x ≤ (χ.ω.width : ℤ) - 1
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_neg h1]
  have hph' : ω.IsPhases s t := by
    rcases hph with ⟨hW0, -, -⟩ | ⟨-, h⟩
    · exact absurd hLN.2 (by rw [hW0]; simp)
    · exact h
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hwZ : ω.widthZ = (χ.ω.width : ℤ) := by
    change (ω.width : ℤ) = _
    rw [hwid]
  have hCWx' : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Xw ω.W x = (if 1 ≤ x then 1 else 0) := fun x h0 h1 => (hCWω x h0 h1).1
  have hCWy' : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Yw ω.W x = (if x ≤ (χ.ω.width : ℤ) - 1 then 1 else 0) := fun x h0 h1 => (hCWω x h0 h1).2
  obtain ⟨hs, ht⟩ := col_phases hLN hcaseω hwZ hw1 hCWx' hCWy' hph'
  have hd0 := terminal_dual_mark_words' hLN hph' (x := 0) le_rfl (by rw [hwZ]; omega)
  have hV : (ω.case = .b ∨ ω.case = .c) := Or.inl hcaseω
  have hrr := hCWω 0 le_rfl (by omega)
  have hYE : Yw ω.E ω.period = 1 := by
    have h1 := hd0.1.2
    simp only [hV, not_true_eq_false, false_and, ite_false, add_zero] at h1
    rw [hrr.2, if_pos (by omega)] at h1
    omega
  have hidx : (j : ℤ) * ω.period = ((j * χ.ω.period.toNat + 0 : ℕ) : ℤ) := by
    push_cast; rw [hper, hpZ]; ring
  refine ⟨fun hn => ?_, fun _ => ?_⟩
  · exfalso; apply hn; simp [holesB, hcaseω, ht]
  · rw [hYE, hidx]
    rcases hnat with h | h
    · have := (h 0 (Nat.zero_le _)).2
      rw [if_pos (by omega)] at this
      exact this
    · exact (h 0 (Nat.zero_le _)).2

end SkewRestorationBash
