/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellNativeHead

/-!
# Closed native head words and contact inclusions

Both end comparisons use the complete original port compiler. The initial
proper board excludes only the exterior input column zero from its closed
column word; the terminal proper board excludes only the exterior row.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- Row word at an original full marked head, in its native physical phases. -/
def nativeGridRowWord (ω : MarkedInner) (s t x a b : ℤ) : ℤ :=
  match ω.case with
  | .a => if x = s then a else Xw ω.W x
  | .b => if x = t then 1 - b else Xw ω.W x
  | .c => if x = s then a else if x = t then 1 - b else Xw ω.W x
  | .d => Xw ω.W x

/-- Column word at an original full marked head, retaining the two different
mixed column ports and their signs. -/
def nativeGridColWord (ω : MarkedInner) (s t x a b : ℤ) : ℤ :=
  match ω.case with
  | .a => if x = t then b else Yw ω.W x
  | .b => if x = s then 1 - a else Yw ω.W x
  | .c => Yw ω.W x
  | .d => if x = s then 1 - a else if x = t then b else Yw ω.W x

/-- The original closed compiler, not just its two contact observations, in
all four nonempty cases and at both physical endpoints. -/
theorem native_grid_all_closed_words {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {s t : ℤ} (hphase : ω.IsPhases s t) (hp : 2 ≤ ω.period)
    {D : Diagram} (hD : IsConnectedSkew D) {j x : ℤ}
    (hj : 0 ≤ j) (hj' : j ≤ (SkewGluing.span D : ℤ)) (hx : 0 ≤ x) (hx' : x ≤ ω.widthZ) :
    Xw (ω.compose D) (j * ω.period + x) = nativeGridRowWord ω s t x (Xw D j) (Yw D j) ∧
      Yw (ω.compose D) (j * ω.period + x) = nativeGridColWord ω s t x (Xw D j) (Yw D j) := by
  cases hc : ω.case
  · simpa only [nativeGridRowWord, nativeGridColWord, hc] using
      terminal_ordinary_native_band_words hω hc hphase hp hD hj hj' hx hx'
  · have h := hω.ports_b hD hc hphase j hj hj'
    simp only [hc, portDecode, Prod.mk.injEq] at h
    have hn := terminal_native_word_nonport hω hphase hp hD hj hj' hx hx'
    simp only [nativeGridRowWord, nativeGridColWord, hc]
    constructor
    · by_cases ht : x = t
      · subst x
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right ht]
        exact hn.1 (by simp [hc, holesB, ht])
    · by_cases hs : x = s
      · subst x
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right hs]
        exact hn.2 (by simp [hc, holesA, hs])
  · have h := hω.ports_c hD hc hphase j hj hj'
    simp only [hc, portDecode, Prod.mk.injEq] at h
    have hn := terminal_native_word_nonport hω hphase hp hD hj hj' hx hx'
    simp only [nativeGridRowWord, nativeGridColWord, hc]
    constructor
    · by_cases hs : x = s
      · subst x
        rw [ite_eq_left rfl]
        exact h.1
      · rw [ite_eq_right hs]
        by_cases ht : x = t
        · subst x
          rw [ite_eq_left rfl]
          omega
        · rw [ite_eq_right ht]
          exact hn.1 (by simp [hc, holesB, hs, ht])
    · exact hn.2 (by simp [hc, holesA])
  · simpa only [nativeGridRowWord, nativeGridColWord, hc] using
      terminal_mixed_native_band_words hω hc hphase hp hD hj hj' hx hx'

/-- The two native choices lie between the actual initial and terminal
closed lists, in the correct row and column directions. This compares full
words and does not use rank arithmetic or an auxiliary outer diagram. -/
theorem native_grid_closed_contact_inclusions (ω : MarkedInner) (s t x ε : ℤ) :
    (nativeGridRowWord ω s t x 0 1 = 1 → nativeGridRowWord ω s t x ε ε = 1) ∧
    (nativeGridColWord ω s t x ε ε = 1 → nativeGridColWord ω s t x 0 1 = 1) ∧
    (nativeGridRowWord ω s t x ε ε = 1 → nativeGridRowWord ω s t x 1 0 = 1) ∧
    (nativeGridColWord ω s t x 1 0 = 1 → nativeGridColWord ω s t x ε ε = 1) := by
  cases hc : ω.case <;> simp only [nativeGridRowWord, nativeGridColWord, hc] <;>
    split_ifs <;> omega

/-- Convert the exact closed words to the flag inclusions for both contact
corrections. The proper caps lose only their actual bordering flag, not
any additional native port or any genuine unit. -/
theorem native_grid_proper_contact_inclusions {K : Type*} [Field K] {w : ℕ}
    {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (I T N : OrdinaryGapBoard H)
    (ω : MarkedInner) (s t ε : ℤ)
    (hIrow : ∀ i, i ∈ I.rows ↔ nativeGridRowWord ω s t i.val 0 1 = 1)
    (hIcol : ∀ i, i ∈ I.cols ↔ i ≠ 0 ∧ nativeGridColWord ω s t i.val 0 1 = 1)
    (hTrow : ∀ i, i ∈ T.rows ↔ i ≠ Fin.last w ∧ nativeGridRowWord ω s t i.val 1 0 = 1)
    (hTcol : ∀ i, i ∈ T.cols ↔ nativeGridColWord ω s t i.val 1 0 = 1)
    (hNrow : ∀ i, i ∈ N.rows ↔ nativeGridRowWord ω s t i.val ε ε = 1)
    (hNcol : ∀ i, i ∈ N.cols ↔ nativeGridColWord ω s t i.val ε ε = 1) :
    0 ∉ I.cols ∧ I.rows ⊆ N.rows ∧ N.cols ⊆ insert 0 I.cols ∧
      N.rows ⊆ insert (Fin.last w) T.rows ∧ T.cols ⊆ N.cols := by
  refine ⟨fun h => ((hIcol 0).mp h).1 rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (hNrow i).mpr ((native_grid_closed_contact_inclusions ω s t i.val ε).1 ((hIrow i).mp hi))
  · intro i hi
    by_cases he : i = 0
    · exact Finset.mem_insert.mpr (Or.inl he)
    · refine Finset.mem_insert_of_mem ((hIcol i).mpr ⟨he, ?_⟩)
      exact (native_grid_closed_contact_inclusions ω s t i.val ε).2.1 ((hNcol i).mp hi)
  · intro i hi
    by_cases he : i = Fin.last w
    · exact Finset.mem_insert.mpr (Or.inl he)
    · refine Finset.mem_insert_of_mem ((hTrow i).mpr ⟨he, ?_⟩)
      exact (native_grid_closed_contact_inclusions ω s t i.val ε).2.2.1 ((hNrow i).mp hi)
  · intro i hi
    exact (hNcol i).mpr ((native_grid_closed_contact_inclusions ω s t i.val ε).2.2.2
      ((hTcol i).mp hi))

end SkewRestorationBash
