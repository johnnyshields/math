/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCarried
import SkewRestorationBash.Exit.StraightHeadRowMain

/-!
# Free-grid head words for source marks with a straight-row overlap

`CellsHeadsFreeFor` for the source marks of attachment case `(a)` whose overlap is a straight row of
length `w ≥ 1` with a gap between the head and the next period.  The carried mark has the row's
words, or their half-turn, which is again a row.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner

/-- A source mark of case `(a)` whose overlap is a straight row, with a gap in the period. -/
def RowMark (μ : MarkedInner) : Prop :=
  μ.case = .a ∧ 1 ≤ μ.width ∧ μ.W.Nonempty ∧ RowWords μ.W μ.width ∧ μ.widthZ + 1 < μ.period

open scoped Classical in
theorem cellsHeadsFree_row {n : ℕ} (hJ : JointPackage n) : CellsHeadsFreeFor RowMark n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos s t hph j hj1 hjM hn1 hn2
  obtain ⟨hcase, hw1, hWne, hRW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, ⟨d, hp⟩, hN, hw, hTH, hTF, hTHr,
    hTFr⟩ := cells_native_data hJ hset hgap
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
  have hnat := cells_free_heads_native_row (η := χ.ω) hη hq hD hD2 hd hne hH hwhole hM hspan hp hN
    hw hTH hTF hTHr hTFr hWne hcase (w := χ.ω.width) rfl hRW hw1 j hfree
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
theorem cellsSeamsFree_row {n : ℕ} (hJ : JointPackage n) : CellsSeamsFreeFor RowMark n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos s t hph j hj1 hjM hn1 hn2
  obtain ⟨hcase, hw1, hWne, hRW, hgap⟩ := hP
  obtain ⟨hη, hq, hD, hD2, hd, hne, hH, hwhole, hM, hspan, ⟨d, hp⟩, hN, hw, hTH, hTF, hTHr,
    hTFr⟩ := cells_native_data hJ hset hgap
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
  have hnat := cells_free_heads_native_row (η := χ.ω) hη hq hD hD2 hd hne hH hwhole hM hspan hp hN
    hw hTH hTF hTHr hTFr hWne hcase (w := χ.ω.width) rfl hRW hw1 j hfree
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

end SkewRestorationBash
