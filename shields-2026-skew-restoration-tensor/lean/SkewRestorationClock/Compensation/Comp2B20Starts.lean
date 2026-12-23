/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2B20Starts.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N17Unique

/-!
# The start indicators of a head whose columns are all starts

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

A board whose columns are all starts has one column in each component, so a color opens at a
column exactly when the determinant `h_{e c - c}` of its `1 x 1` block is an associate of the color
(`colorStart_iff_single`).  A head with columns `{0, 1}` and rows `{0, 2}` pairs `0 -> 0`
(`h_0 = 1`, a unit) and `1 -> 2` (`h_1`); a head with column `{1}` and row `{2}` pairs `1 -> 2`.
Both open exactly the color of `h_1`, at the local position `1` (`start_window_three`,
`start_window_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Matrix PowerSeries

section Singleton

variable {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I)

theorem compIdx_lt_of_start {c c' : C}
    (hlt : ((c : Fin (m + 1)) : ℕ) < ((c' : Fin (m + 1)) : ℕ)) (hs : IsStart e c') :
    compIdx e c < compIdx e c' := by
  classical
  unfold compIdx
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c', ?_, ?_⟩
    · simp [hs]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro h
      omega
  · intro s hs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
    exact ⟨le_trans hs'.1 hlt.le, hs'.2⟩

theorem compIdx_injective_of_starts (h : ∀ c : C, IsStart e c) :
    Function.Injective (compIdx e) := by
  intro a b hab
  by_contra hne
  have hne' : ((a : Fin (m + 1)) : ℕ) ≠ ((b : Fin (m + 1)) : ℕ) := fun h' =>
    hne (Subtype.ext (Fin.ext h'))
  rcases lt_or_gt_of_ne hne' with hl | hl
  · exact absurd hab (compIdx_lt_of_start e hl (h b)).ne
  · exact absurd hab (compIdx_lt_of_start e hl (h a)).ne'

/-- The determinant of a one-column block is the entry. -/
theorem bdet_single (c : C) (h : ∀ c' : C, compIdx e c' = compIdx e c → c' = c) :
    bdet e (compIdx e c) =
      hh ((((e c : Fin (m + 1)) : ℕ) : ℤ) - (((c : Fin (m + 1)) : ℕ) : ℤ)) := by
  haveI : Unique {a : C // compIdx e a = compIdx e c} :=
    ⟨⟨⟨c, rfl⟩⟩, fun a => Subtype.ext (h a.1 a.2)⟩
  unfold bdet
  rw [Matrix.det_unique]
  simp only [Matrix.toSquareBlock_def, Matrix.submatrix_apply, matΛ_apply]
  have e1 : (default : {a : C // compIdx e a = compIdx e c}).1 = c :=
    h _ (default : {a : C // compIdx e a = compIdx e c}).2
  simp only [Matrix.of_apply, e1]

/-- **The starts of a board whose columns are all starts.** -/
theorem colorStart_iff_single
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hall : ∀ c : C, IsStart e c) {s : Lambda} (hs : Irreducible s) (x : ℕ) :
    ColorStart e s x ↔ ∃ c : C, ((c : Fin (m + 1)) : ℕ) = x ∧
      Associated s (hh ((((e c : Fin (m + 1)) : ℕ) : ℤ) - (((c : Fin (m + 1)) : ℕ) : ℤ))) := by
  rw [colorStart_iff_mem he hweak hs x, mem_startsColor]
  have hinj := compIdx_injective_of_starts e hall
  constructor
  · rintro ⟨c, ⟨-, ha⟩, rfl⟩
    refine ⟨c, rfl, ?_⟩
    rwa [bdet_single e c (fun c' h => hinj h)] at ha
  · rintro ⟨c, rfl, ha⟩
    exact ⟨c, ⟨hall c, by rwa [bdet_single e c (fun c' h => hinj h)]⟩, rfl⟩

end Singleton

theorem headBoard_start_eq_one_iff {w : ℕ} (H : HeadBoard w) (s : Lambda) (x : ℕ) :
    H.start s x = 1 ↔ ColorStart H.e s x := by
  classical
  unfold HeadBoard.start
  split_ifs with h <;> simp [h]

/-- **The head with columns `{0, 1}` and rows `{0, 2}`** opens the color of `h_1` at the local
position `1` and nowhere else. -/
theorem start_window_three (H : HeadBoard 2)
    (hC : ∀ j : Fin 3, j ∈ H.C ↔ (j : ℕ) = 0 ∨ (j : ℕ) = 1)
    (hI : ∀ j : Fin 3, j ∈ H.I ↔ (j : ℕ) = 0 ∨ (j : ℕ) = 2) {s : Lambda} (hs : Irreducible s)
    (x : ℕ) : H.start s x = 1 ↔ x = 1 ∧ Associated s (hh 1) := by
  rw [headBoard_start_eq_one_iff]
  set c0 : H.C := ⟨0, (hC 0).2 (Or.inl rfl)⟩ with hc0
  set c1 : H.C := ⟨1, (hC 1).2 (Or.inr rfl)⟩ with hc1
  have hlt := H.he c0 c1 (by simp [hc0, hc1])
  have h1w := H.hweak c1
  have m0 := (hI _).1 (H.e c0).2
  have m1 := (hI _).1 (H.e c1).2
  have hlt' : (((H.e c0 : H.I) : Fin 3) : ℕ) < (((H.e c1 : H.I) : Fin 3) : ℕ) := hlt
  have h1w' : 1 ≤ (((H.e c1 : H.I) : Fin 3) : ℕ) := h1w
  have v0 : (((H.e c0 : H.I) : Fin 3) : ℕ) = 0 := by omega
  have v1 : (((H.e c1 : H.I) : Fin 3) : ℕ) = 2 := by omega
  have ev0 : ∀ c : H.C, ((c : Fin 3) : ℕ) = 0 → (((H.e c : H.I) : Fin 3) : ℕ) = 0 := by
    intro c hc
    have : c = c0 := Subtype.ext (Fin.ext (by simpa [hc0] using hc))
    rw [this]; exact v0
  have ev1 : ∀ c : H.C, ((c : Fin 3) : ℕ) = 1 → (((H.e c : H.I) : Fin 3) : ℕ) = 2 := by
    intro c hc
    have : c = c1 := Subtype.ext (Fin.ext (by simpa [hc1] using hc))
    rw [this]; exact v1
  have hval : ∀ c : H.C, ((c : Fin 3) : ℕ) = 0 ∨ ((c : Fin 3) : ℕ) = 1 := fun c => (hC _).1 c.2
  have hall : ∀ c : H.C, IsStart H.e c := by
    intro c c' hc'
    rcases hval c with h | h
    · omega
    · have : ((c' : Fin 3) : ℕ) = 0 := by
        rcases hval c' with h' | h' <;> omega
      rw [ev0 c' this]; omega
  rw [colorStart_iff_single H.e H.he H.hweak hall hs]
  constructor
  · rintro ⟨c, rfl, ha⟩
    rcases hval c with h | h
    · rw [ev0 c h, h] at ha
      simp only [Nat.cast_zero, sub_self, hh_zero] at ha
      exact absurd (associated_one_iff_isUnit.mp ha) hs.not_isUnit
    · rw [ev1 c h, h] at ha
      refine ⟨h, ?_⟩
      simpa using ha
  · rintro ⟨rfl, ha⟩
    refine ⟨c1, rfl, ?_⟩
    have e1 : ((c1 : Fin 3) : ℕ) = 1 := rfl
    rw [v1, e1]
    simpa using ha

/-- **The head with column `{1}` and row `{2}`** opens the color of `h_1` at the local position
`1`. -/
theorem start_window_zero (H : HeadBoard 2)
    (hC : ∀ j : Fin 3, j ∈ H.C ↔ (j : ℕ) = 1)
    (hI : ∀ j : Fin 3, j ∈ H.I ↔ (j : ℕ) = 2) {s : Lambda} (hs : Irreducible s)
    (x : ℕ) : H.start s x = 1 ↔ x = 1 ∧ Associated s (hh 1) := by
  rw [headBoard_start_eq_one_iff]
  have hval : ∀ c : H.C, ((c : Fin 3) : ℕ) = 1 := fun c => (hC _).1 c.2
  have ev : ∀ c : H.C, (((H.e c : H.I) : Fin 3) : ℕ) = 2 := fun c => (hI _).1 (H.e c).2
  have hall : ∀ c : H.C, IsStart H.e c := by
    intro c c' hc'
    have := hval c; have := hval c'
    omega
  have hex : ∃ c : H.C, True := ⟨⟨1, (hC 1).2 rfl⟩, trivial⟩
  rw [colorStart_iff_single H.e H.he H.hweak hall hs]
  constructor
  · rintro ⟨c, rfl, ha⟩
    rw [ev c, hval c] at ha
    exact ⟨hval c, by simpa using ha⟩
  · rintro ⟨rfl, ha⟩
    refine ⟨⟨1, (hC 1).2 rfl⟩, rfl, ?_⟩
    rw [ev]
    have e1 : ((⟨1, (hC 1).2 rfl⟩ : H.C) : Fin 3).val = 1 := rfl
    rw [e1]
    simpa using ha

end SkewRestorationClock.Cell
