/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjIncl.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.SourceResidue

/-!
# The inclusions of `lem:include` for the conjugate selection

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the rows half of the support inclusion is the columns half for the
conjugate selection.

`natSet S` is a selection as a set of natural numbers, so that selections in different `Fin (m + 1)`
are compared by value.  A selection `(C, I)` has the conjugate selection `(Cc, Ic)`, where `Cc` is
the set of unselected rows and `Ic` the set of unselected columns, both inside `[1, m - 1]`.
`Incl w a C I` (`I_0 ⊆ I_a` and `C_a ⊆ C_0 ∪ {0}`) passes from `(C, I)` to `(Cc, Ic)` for a window
`[a, a + w]` inside `[1, m - 1]` and the initial window `[0, w]`: the two parts exchange
(`incl_conj`).  The turn `S ↦ S.map rev` of a selection has `natSet` the reflection
(`mem_natSet_map_rev`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

/-- A selection as a set of natural numbers. -/
def natSet {k : ℕ} (S : Finset (Fin (k + 1))) : Finset ℕ :=
  Finset.image (fun x : Fin (k + 1) => (x : ℕ)) S

theorem mem_natSet {k : ℕ} (S : Finset (Fin (k + 1))) (y : ℕ) :
    y ∈ natSet S ↔ ∃ x ∈ S, (x : ℕ) = y := by
  simp [natSet]

theorem mem_natSet_iff {k : ℕ} (S : Finset (Fin (k + 1))) (x : Fin (k + 1)) :
    (x : ℕ) ∈ natSet S ↔ x ∈ S := by
  rw [mem_natSet]
  constructor
  · rintro ⟨x', hx', h⟩
    have : x' = x := Fin.ext h
    rwa [← this]
  · intro h; exact ⟨x, h, rfl⟩

theorem natSet_subset {k : ℕ} (S : Finset (Fin (k + 1))) {y : ℕ} (h : y ∈ natSet S) : y ≤ k := by
  obtain ⟨x, -, rfl⟩ := (mem_natSet S y).mp h
  have := x.2
  omega

theorem mem_natSet_map_rev {k : ℕ} (S : Finset (Fin (k + 1))) (y : ℕ) :
    y ∈ natSet (S.map Fin.revPerm.toEmbedding) ↔ y ≤ k ∧ k - y ∈ natSet S := by
  rw [mem_natSet, mem_natSet]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    have h1 := x'.2
    simp only [Fin.revPerm_apply, Equiv.coe_toEmbedding, Fin.val_rev]
    refine ⟨by omega, ⟨x', hx', by omega⟩⟩
  · rintro ⟨hy, x, hx, hxy⟩
    refine ⟨Fin.rev x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    simp only [Fin.val_rev]
    omega

theorem mem_winSel_iff {m a w : ℕ} (hb : a + (w + 1) ≤ m + 1) (S : Finset (Fin (m + 1)))
    (x : Fin (w + 1)) : x ∈ winSel a w hb S ↔ a + (x : ℕ) ∈ natSet S := by
  rw [show a + (x : ℕ) = ((winEmb a w hb x : Fin (m + 1)) : ℕ) from rfl, mem_natSet_iff]
  simp [winSel]

/-- `Incl` in terms of the values of the selections. -/
theorem incl_iff {m w a : ℕ} (hw0 : 0 + (w + 1) ≤ m + 1) (hb : a + (w + 1) ≤ m + 1)
    (C I : Finset (Fin (m + 1))) :
    Incl w a hw0 hb C I ↔
      ((∀ x : Fin (w + 1), (x : ℕ) ∈ natSet I → a + (x : ℕ) ∈ natSet I) ∧
        (∀ x : Fin (w + 1), a + (x : ℕ) ∈ natSet C → (x : ℕ) = 0 ∨ (x : ℕ) ∈ natSet C)) := by
  unfold Incl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := h1 ((mem_winSel_iff hw0 I x).mpr (by simpa using hx))
      exact (mem_winSel_iff hb I x).mp this
    · have := h2 ((mem_winSel_iff hb C x).mpr hx)
      rcases Finset.mem_insert.mp this with h | h
      · exact Or.inl (by simp [h])
      · right
        simpa using (mem_winSel_iff hw0 C x).mp h
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact (mem_winSel_iff hb I x).mpr (h1 x (by simpa using (mem_winSel_iff hw0 I x).mp hx))
    · rcases h2 x ((mem_winSel_iff hb C x).mp hx) with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by simpa using h)))
      · exact Finset.mem_insert_of_mem ((mem_winSel_iff hw0 C x).mpr (by simpa using h))

/-- **The inclusion of `lem:include` passes to the conjugate selection.**  The selections are
compared by value: `C`, `I` in `Fin (m + 1)` and `Cc`, `Ic` in `Fin (m' + 1)`. -/
theorem incl_conj {m m' w a : ℕ} (hw0 : 0 + (w + 1) ≤ m + 1) (hb : a + (w + 1) ≤ m + 1)
    (hw0' : 0 + (w + 1) ≤ m' + 1) (hb' : a + (w + 1) ≤ m' + 1)
    (hbm : a + (w + 1) ≤ m) {C I : Finset (Fin (m + 1))} {Cc Ic : Finset (Fin (m' + 1))}
    (hCc : ∀ y : ℕ, y ∈ natSet Cc ↔ 1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet I)
    (hIc : ∀ y : ℕ, y ∈ natSet Ic ↔ 1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet C)
    (h : Incl w a hw0 hb C I) : Incl w a hw0' hb' Cc Ic := by
  rw [incl_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro x hx
    obtain ⟨hx1, hx2, hx3⟩ := (hIc _).mp hx
    refine (hIc _).mpr ⟨by omega, ?_, ?_⟩
    · have := x.2; omega
    · intro hc
      rcases h2 x hc with h0 | h0
      · omega
      · exact hx3 h0
  · intro x hx
    obtain ⟨hx1, hx2, hx3⟩ := (hCc _).mp hx
    by_cases h0 : (x : ℕ) = 0
    · exact Or.inl h0
    · right
      refine (hCc _).mpr ⟨by omega, ?_, ?_⟩
      · have := x.2; omega
      · intro hi
        exact hx3 (h1 x hi)

end SkewRestorationClock.Operators
