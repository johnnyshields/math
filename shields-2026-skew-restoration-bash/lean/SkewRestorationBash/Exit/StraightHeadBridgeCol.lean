/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadCarried
import SkewRestorationBash.Exit.StraightHeadColumnMain

/-!
# Free-grid head words for source marks with a straight-column overlap

`CellsHeadsFreeFor` for the source marks of attachment case `(b)` whose overlap has the native lists
`R = {1..w}`, `C = {0..w-1}` with a gap between the head and the next period.  The half-turn of such
an overlap has the same lists.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner

/-- The closed words of a straight column of length `w` on `[0, w]`. -/
def ColWords (W : Diagram) (w : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x ≤ (w : ℤ) →
    Xw W x = (if 1 ≤ x then 1 else 0) ∧ Yw W x = (if x ≤ (w : ℤ) - 1 then 1 else 0)

/-- A source mark of case `(b)` whose overlap is a straight column, with a gap in the period. -/
def ColMark (μ : MarkedInner) : Prop :=
  μ.case = .b ∧ 1 ≤ μ.width ∧ μ.W.Nonempty ∧ ColWords μ.W μ.width ∧ μ.widthZ + 1 < μ.period

open scoped Classical in
theorem cellsHeadsFree_col {n : ℕ} (hJ : JointPackage n) : CellsHeadsFreeFor ColMark n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos s t hph j hj1 hjM hn1 hn2
  obtain ⟨hcase, hw1, hWne, hCW, hgap⟩ := hP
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
  have hCWx : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Xw χ.ω.W x = (if 1 ≤ x then 1 else 0) := fun x h0 h1 => (hCW x h0 h1).1
  have hCWy : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Yw χ.ω.W x = (if x ≤ (χ.ω.width : ℤ) - 1 then 1 else 0) := fun x h0 h1 => (hCW x h0 h1).2
  have hnat := cells_free_heads_native_col (η := χ.ω) hη hq hD hD2 hd hne hH hwhole hM hspan hp hN
    hw hTH hTF hTHr hTFr hWne hcase hw1 hCWx hCWy j hfree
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
theorem cellsSeamsFree_col {n : ℕ} (hJ : JointPackage n) : CellsSeamsFreeFor ColMark n := by
  intro F H χ hset hP ω hdata hcen hcar hwpos s t hph j hj1 hjM hn1 hn2
  obtain ⟨hcase, hw1, hWne, hCW, hgap⟩ := hP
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
  have hCWx : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Xw χ.ω.W x = (if 1 ≤ x then 1 else 0) := fun x h0 h1 => (hCW x h0 h1).1
  have hCWy : ∀ x : ℤ, 0 ≤ x → x ≤ (χ.ω.width : ℤ) →
      Yw χ.ω.W x = (if x ≤ (χ.ω.width : ℤ) - 1 then 1 else 0) := fun x h0 h1 => (hCW x h0 h1).2
  have hnat := cells_free_heads_native_col (η := χ.ω) hη hq hD hD2 hd hne hH hwhole hM hspan hp hN
    hw hTH hTF hTHr hTFr hWne hcase hw1 hCWx hCWy j hfree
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
