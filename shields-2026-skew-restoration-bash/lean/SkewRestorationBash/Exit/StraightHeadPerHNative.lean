/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadPerH
import SkewRestorationBash.Exit.StraightHeadDecodedClosure

/-!
# The pure-cell exit for one mate whose free heads are native

For a source mark with a straight-row (or straight-column) overlap with a gap, the decoded closure
for one mate `H`: if every free head of `H` carries the words `N_0` or `N_1`, the chart of `H`
exists.  The hypothesis is a statement about this `H` and its free grids only.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

open scoped Classical in
theorem cellsHeadAt_row_of_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hP : RowMark χ.ω) {ω : MarkedInner}
    (hdata : CellsMarkData H χ ω) (hcar : CellsCarried χ ω) (hwpos : 0 < ω.widthZ)
    {s t : ℤ} (hph : ω.HasPhases s t) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hnat : (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 0 ∧
          Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 0) ∨
      (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) =
          (if i = χ.ω.width then 1 else 0) ∧
        Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = (if i = 0 then 1 else 0))) :
    CellsHeadWordsAt H ω s t j := by
  obtain ⟨hcase, hw1, hWne, hRW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, ⟨d, hp⟩, hN, hw, hTH, hTF, hTHr,
    hTFr⟩ := cells_native_data hJ hset hgap
  obtain ⟨hωl, hper, hwid, Y, hY, hYs, hωE⟩ := hdata
  have hLNχ : χ.ω.IsLegalNonempty := ⟨hη, hWne⟩
  have hLN : ω.IsLegalNonempty := ⟨hωl, carried_W_nonempty hcar hWne⟩
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hη.period_pos.le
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
theorem cellsSeamAt_row_of_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hP : RowMark χ.ω) {ω : MarkedInner}
    (hdata : CellsMarkData H χ ω) (hcar : CellsCarried χ ω) (hwpos : 0 < ω.widthZ)
    {s t : ℤ} (hph : ω.HasPhases s t) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hnat : (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 0 ∧
          Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 0) ∨
      (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) =
          (if i = χ.ω.width then 1 else 0) ∧
        Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = (if i = 0 then 1 else 0))) :
    (0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period) := by
  obtain ⟨hcase, hw1, hWne, hRW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, ⟨d, hp⟩, hN, hw, hTH, hTF, hTHr,
    hTFr⟩ := cells_native_data hJ hset hgap
  obtain ⟨hωl, hper, hwid, Y, hY, hYs, hωE⟩ := hdata
  have hLNχ : χ.ω.IsLegalNonempty := ⟨hη, hWne⟩
  have hLN : ω.IsLegalNonempty := ⟨hωl, carried_W_nonempty hcar hWne⟩
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hη.period_pos.le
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

theorem cells_exit_row_of_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hP : RowMark χ.ω) {ω : MarkedInner}
    (hdata : CellsMarkData H χ ω) (hcen : CellsCentralWords H χ ω) (hcar : CellsCarried χ ω)
    {s t : ℤ} (hph : ω.HasPhases s t)
    (hnat : ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
      (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 0 ∧
          Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 0) ∨
      (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) =
          (if i = χ.ω.width then 1 else 0) ∧
        Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = (if i = 0 then 1 else 0))) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  cells_exit_of_free_words hJ hset hdata hcen hph
    (fun hw j hj1 hjM h1 h2 => cellsHeadAt_row_of_words hJ hset hP hdata hcar hw hph hj1 hjM
      (hnat j hj1 hjM h1 h2))
    (fun hw j hj1 hjM h1 h2 => cellsSeamAt_row_of_words hJ hset hP hdata hcar hw hph hj1 hjM
      (hnat j hj1 hjM h1 h2))

open scoped Classical in
theorem cellsHeadAt_col_of_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hP : ColMark χ.ω) {ω : MarkedInner}
    (hdata : CellsMarkData H χ ω) (hcar : CellsCarried χ ω) (hwpos : 0 < ω.widthZ)
    {s t : ℤ} (hph : ω.HasPhases s t) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hnat : (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) =
          (if 1 ≤ i then 1 else 0) ∧
        Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = (if i ≤ χ.ω.width - 1 then 1 else 0)) ∨
      (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 1 ∧
          Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 1)) :
    CellsHeadWordsAt H ω s t j := by
  obtain ⟨hcase, hw1, hWne, hCW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, ⟨d, hp⟩, hN, hw, hTH, hTF, hTHr,
    hTFr⟩ := cells_native_data hJ hset hgap
  obtain ⟨hωl, hper, hwid, Y, hY, hYs, hωE⟩ := hdata
  have hLNχ : χ.ω.IsLegalNonempty := ⟨hη, hWne⟩
  have hLN : ω.IsLegalNonempty := ⟨hωl, carried_W_nonempty hcar hWne⟩
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hη.period_pos.le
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
theorem cellsSeamAt_col_of_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hP : ColMark χ.ω) {ω : MarkedInner}
    (hdata : CellsMarkData H χ ω) (hcar : CellsCarried χ ω) (hwpos : 0 < ω.widthZ)
    {s t : ℤ} (hph : ω.HasPhases s t) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hnat : (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) =
          (if 1 ≤ i then 1 else 0) ∧
        Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = (if i ≤ χ.ω.width - 1 then 1 else 0)) ∨
      (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 1 ∧
          Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 1)) :
    (0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period) := by
  obtain ⟨hcase, hw1, hWne, hCW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, ⟨d, hp⟩, hN, hw, hTH, hTF, hTHr,
    hTFr⟩ := cells_native_data hJ hset hgap
  obtain ⟨hωl, hper, hwid, Y, hY, hYs, hωE⟩ := hdata
  have hLNχ : χ.ω.IsLegalNonempty := ⟨hη, hWne⟩
  have hLN : ω.IsLegalNonempty := ⟨hωl, carried_W_nonempty hcar hWne⟩
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hη.period_pos.le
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

theorem cells_exit_col_of_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hP : ColMark χ.ω) {ω : MarkedInner}
    (hdata : CellsMarkData H χ ω) (hcen : CellsCentralWords H χ ω) (hcar : CellsCarried χ ω)
    {s t : ℤ} (hph : ω.HasPhases s t)
    (hnat : ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
      (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) =
          (if 1 ≤ i then 1 else 0) ∧
        Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = (if i ≤ χ.ω.width - 1 then 1 else 0)) ∨
      (∀ i : ℕ, i ≤ χ.ω.width → Xw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 1 ∧
          Yw H ((j * χ.ω.period.toNat + i : ℕ) : ℤ) = 1)) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  cells_exit_of_free_words hJ hset hdata hcen hph
    (fun hw j hj1 hjM h1 h2 => cellsHeadAt_col_of_words hJ hset hP hdata hcar hw hph hj1 hjM
      (hnat j hj1 hjM h1 h2))
    (fun hw j hj1 hjM h1 h2 => cellsSeamAt_col_of_words hJ hset hP hdata hcar hw hph hj1 hjM
      (hnat j hj1 hjM h1 h2))

end SkewRestorationBash
