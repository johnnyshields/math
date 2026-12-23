/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedUnitBirth

/-!
# The reflection of the first private windows from the translation of the unit pattern

For a source of span `M p + w` the reflection of the first private window of the unit starts of
`rotate F` about `p + w` is the unit pattern of the last private window of `F` read backwards
(`mixedUnitStarts_rotate`).  So the `priv` field of `SourceStartLists` for the unit starts
(`mixed_unit_source_lists`) is exactly the statement that the unit pattern of the first private
window `[w + 1, p - 1]` of `F` is that of the last window `[w + 1 + (M - 1) p, M p - 1]`
(`unit_priv_of_translate`).  What remains of `priv` is that translation statement, which concerns
only the source `F`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **The reflection of the first private windows, from the translation of the unit pattern.** -/
theorem unit_priv_of_translate {F : Diagram} (hF : IsConnectedSkew F) {M p w : ℕ}
    (hS : span F = M * p + w) (hM : 1 ≤ M)
    (htr : ∀ y : ℤ, (w : ℤ) + 1 ≤ y → y < (p : ℤ) →
      (y ∈ mixedUnitStarts F ↔ y + (((M - 1) * p : ℕ) : ℤ) ∈ mixedUnitStarts F)) :
    (mixedUnitStarts F).filter (fun x => decide ((w : ℤ) + 1 ≤ x ∧ x < (p : ℤ))) =
      mixedBirthReflect ((p : ℤ) + w - 0)
        ((mixedUnitStarts (rotate F)).filter
          (fun x => decide ((w : ℤ) + 1 ≤ x ∧ x < (p : ℤ)))) := by
  apply list_eq_of_mem_iff
    (((Finset.sortedLT_sort _).pairwise).filter _)
  · exact mixedBirthReflect_pairwise
      (((Finset.sortedLT_sort _).pairwise).filter _)
  · intro y
    rw [mem_mixedBirthReflect, mixedUnitStarts_rotate hF, List.mem_filter, List.mem_filter,
      mem_mixedBirthReflect, decide_eq_true_eq, decide_eq_true_eq]
    have hMp : (((M - 1) * p : ℕ) : ℤ) + p = (M : ℤ) * p := by
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      push_cast [Nat.add_sub_cancel]
      ring
    have hSz : (span F : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hS
    constructor
    · rintro ⟨hy, hlo, hhi⟩
      have h1 := (htr y hlo hhi).mp hy
      refine ⟨?_, by omega, by omega⟩
      have e : (span F : ℤ) - ((p : ℤ) + w - 0 - y) = y + (((M - 1) * p : ℕ) : ℤ) := by
        rw [hSz]; omega
      rw [e]
      exact h1
    · rintro ⟨hy, hlo, hhi⟩
      have e : (span F : ℤ) - ((p : ℤ) + w - 0 - y) = y + (((M - 1) * p : ℕ) : ℤ) := by
        rw [hSz]; omega
      rw [e] at hy
      exact ⟨(htr y (by omega) (by omega)).mpr hy, by omega, by omega⟩

end SkewRestorationBash
