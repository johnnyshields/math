/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsRotateWords

/-!
# The literal caps from the native words

For an ordinary mark (case (a) or (b)) the zero table, the one table and the pin-zero window of the
whole proper board (ports `(0, 1)`) have flags related by one row and one column: the three are
the literal cap structure of the ordinary exit.  In case (a) the live board is the one table; in
case (b) the live board is the zero table.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The pin-zero window board has the native words at ports `(0, 1)`, with position zero omitted
from the columns. -/
def CapWindowFlags (ω : MarkedInner) (s t : ℤ) {w : ℕ}
    (C : OrdinaryGapBoard (physicalRawMatrix (w + 1))) : Prop :=
  (∀ i : Fin (w + 1), i ∈ C.rows ↔ nativeGridRowWord ω s t i.val 0 1 = 1) ∧
  (∀ i : Fin (w + 1), i ∈ C.cols ↔ i.val ≠ 0 ∧ nativeGridColWord ω s t i.val 0 1 = 1)

theorem literal_cap_case_a {η : MarkedInner} {s t : ℤ} (hc : η.case = .a)
    (sF tF : Fin (η.width + 1)) (hsF : (sF.val : ℤ) = s) (htF : (tF.val : ℤ) = t)
    (N : H8NativeRead η.width) (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N)
    (C : OrdinaryGapBoard (physicalRawMatrix (η.width + 1))) (hC : CapWindowFlags η s t C) :
    C.IsLiteralOrdinaryCap N.one N.zero sF tF := by
  have es : ∀ i : Fin (η.width + 1), (i.val : ℤ) = s ↔ i = sF := fun i => by
    rw [Fin.ext_iff, ← hsF]; exact Nat.cast_inj
  have et : ∀ i : Fin (η.width + 1), (i.val : ℤ) = t ↔ i = tF := fun i => by
    rw [Fin.ext_iff, ← htF]; exact Nat.cast_inj
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    rw [Finset.mem_erase, hC.1 i, (hO i).1]
    unfold nativeGridRowWord; rw [hc]
    by_cases h : i = sF <;> simp [h, es]
  · ext i
    rw [Finset.mem_erase, hC.2 i, (hO i).2]
    unfold nativeGridColWord; rw [hc]
    by_cases h0 : i = 0
    · simp [h0]
    · have : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      simp [h0, this]
  · ext i
    rw [Finset.mem_erase, (hZ i).1, (hO i).1]
    unfold nativeGridRowWord; rw [hc]
    by_cases h : i = sF <;> simp [h, es]
  · ext i
    rw [Finset.mem_erase, (hZ i).2, (hO i).2]
    unfold nativeGridColWord; rw [hc]
    by_cases h : i = tF <;> simp [h, et]

theorem literal_cap_case_b {η : MarkedInner} {s t : ℤ} (hc : η.case = .b)
    (sF tF : Fin (η.width + 1)) (hsF : (sF.val : ℤ) = s) (htF : (tF.val : ℤ) = t)
    (N : H8NativeRead η.width) (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N)
    (C : OrdinaryGapBoard (physicalRawMatrix (η.width + 1))) (hC : CapWindowFlags η s t C) :
    C.IsLiteralOrdinaryCap N.zero N.one tF sF := by
  have es : ∀ i : Fin (η.width + 1), (i.val : ℤ) = s ↔ i = sF := fun i => by
    rw [Fin.ext_iff, ← hsF]; exact Nat.cast_inj
  have et : ∀ i : Fin (η.width + 1), (i.val : ℤ) = t ↔ i = tF := fun i => by
    rw [Fin.ext_iff, ← htF]; exact Nat.cast_inj
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    rw [Finset.mem_erase, hC.1 i, (hZ i).1]
    unfold nativeGridRowWord; rw [hc]
    by_cases h : i = tF <;> simp [h, et]
  · ext i
    rw [Finset.mem_erase, hC.2 i, (hZ i).2]
    unfold nativeGridColWord; rw [hc]
    by_cases h0 : i = 0
    · simp [h0]
    · have : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      simp [h0, this]
  · ext i
    rw [Finset.mem_erase, (hO i).1, (hZ i).1]
    unfold nativeGridRowWord; rw [hc]
    by_cases h : i = tF <;> simp [h, et]
  · ext i
    rw [Finset.mem_erase, (hO i).2, (hZ i).2]
    unfold nativeGridColWord; rw [hc]
    by_cases h : i = sF <;> simp [h, es]

/-- In every attachment case the cap board contains no column at position zero, its rows lie in
both the zero table and the one table, and the columns of both tables lie in the cap columns
together with position zero. -/
theorem cap_inclusions_of_words {η : MarkedInner} {s t : ℤ} {w : ℕ} (hw : η.width = w)
    (N : H8NativeRead w) (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N)
    (C : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (hC : CapWindowFlags η s t C) :
    (0 : Fin (w + 1)) ∉ C.cols ∧ C.rows ⊆ N.one.rows ∧ C.rows ⊆ N.zero.rows ∧
      N.one.cols ⊆ insert 0 C.cols ∧ N.zero.cols ⊆ insert 0 C.cols := by
  subst hw
  refine ⟨fun h => ((hC.2 0).mp h).1 rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h := (hC.1 i).mp hi
    refine (hO i).1.mpr ?_
    unfold nativeGridRowWord at h ⊢
    cases hc : η.case <;> simp only [hc] at h ⊢ <;>
      rcases eq_or_ne (i.val : ℤ) s with hs | hs <;> rcases eq_or_ne (i.val : ℤ) t with ht | ht <;>
      (try simp [hs, ht] at h ⊢) <;> omega
  · intro i hi
    have h := (hC.1 i).mp hi
    refine (hZ i).1.mpr ?_
    unfold nativeGridRowWord at h ⊢
    cases hc : η.case <;> simp only [hc] at h ⊢ <;>
      rcases eq_or_ne (i.val : ℤ) s with hs | hs <;> rcases eq_or_ne (i.val : ℤ) t with ht | ht <;>
      (try simp [hs, ht] at h ⊢) <;> omega
  · intro i hi
    have h := (hO i).2.mp hi
    by_cases h0 : i = 0
    · exact Finset.mem_insert.mpr (Or.inl h0)
    refine Finset.mem_insert_of_mem ((hC.2 i).mpr ⟨fun h' => h0 (Fin.ext h'), ?_⟩)
    unfold nativeGridColWord at h ⊢
    cases hc : η.case <;> simp only [hc] at h ⊢ <;>
      rcases eq_or_ne (i.val : ℤ) s with hs | hs <;> rcases eq_or_ne (i.val : ℤ) t with ht | ht <;>
      (try simp [hs, ht] at h ⊢) <;> omega
  · intro i hi
    have h := (hZ i).2.mp hi
    by_cases h0 : i = 0
    · exact Finset.mem_insert.mpr (Or.inl h0)
    refine Finset.mem_insert_of_mem ((hC.2 i).mpr ⟨fun h' => h0 (Fin.ext h'), ?_⟩)
    unfold nativeGridColWord at h ⊢
    cases hc : η.case <;> simp only [hc] at h ⊢ <;>
      rcases eq_or_ne (i.val : ℤ) s with hs | hs <;> rcases eq_or_ne (i.val : ℤ) t with ht | ht <;>
      (try simp [hs, ht] at h ⊢) <;> omega

end SkewRestorationBash
