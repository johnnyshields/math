/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailPairWiring

/-!
# Paired support of the mate last columns, with both source caps possibly occupied

`pair_support_below` asks the second source cap to have a vanishing last column everywhere below
\(w\).  Here it only has to vanish below \(c\), the start of the first source cap's last component.
Taking \(c\) the smaller of the two starts of a mixed source, the mate's last columns vanish below
it.

Sorry-free.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewGluing SkewAreaInduction

namespace BlockCorner

variable {D : Diagram} {w : ℕ}

/-- **Paired support of the mate last columns.**  Below a start \(c\) of the source forward cap's
last component, with the other source cap vanishing there, the normalized last columns of both
mate caps vanish. -/
theorem pair_support_below_of_vanish (hw : 0 < w) {DF₁ DF₂ DH₁ DH₂ : Diagram}
    (F₁ : OneTailActualCap DF₁ w) (F₂ : OneTailActualCap DF₂ w)
    (H₁ : OneTailActualCap DH₁ w) (H₂ : OneTailActualCap DH₂ w)
    (hPair : liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero +
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero =
      liveCapNormalized F₁.physicalBoard.inverse F₁.no_zero +
        liveCapNormalized F₂.physicalBoard.inverse F₂.no_zero)
    {c : Fin (w + 1)} (hF₁ : ReaderStart F₁ c) (hF₂ : ∀ a : Fin (w + 1), a.val < c.val →
      liveCapNormalized F₂.physicalBoard.inverse F₂.no_zero a (Fin.last w) = 0) :
    ∀ a : Fin (w + 1), a.val < c.val →
      liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero a (Fin.last w) = 0 ∧
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero a (Fin.last w) = 0 := by
  classical
  have hid : ∀ a : Fin (w + 1), a.val < c.val →
      liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero a (Fin.last w) +
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero a (Fin.last w) = 0 := by
    intro a ha
    have := congrFun (congrFun hPair a) (Fin.last w)
    simp only [Matrix.add_apply] at this
    rw [this, (hF₁.column hw).1 a ha, hF₂ a ha, add_zero]
  have hcw := hF₁.lt
  -- the start of each mate reader is not below `c`
  have key : ∀ {c₁ c₂ : Fin (w + 1)}, ReaderStart H₁ c₁ →
      (ZeroBelowTop H₂ ∨ ReaderStart H₂ c₂) → c.val ≤ c₁.val := by
    intro c₁ c₂ hs₁ hH₂
    by_contra hlt
    have hlt : c₁.val < c.val := by omega
    obtain ⟨hz₁, α₁, hα₁, he₁⟩ := hs₁.column hw
    have hi := hid c₁ hlt
    rcases hH₂ with hn₂ | hs₂
    · rw [hn₂ c₁ (by omega), add_zero, he₁] at hi
      exact poleEntry_ne_zero hs₁.pos hs₁.lt hα₁ hi
    · obtain ⟨hz₂, α₂, hα₂, he₂⟩ := hs₂.column hw
      rcases lt_trichotomy c₁.val c₂.val with h | h | h
      · rw [hz₂ c₁ h, add_zero, he₁] at hi
        exact poleEntry_ne_zero hs₁.pos hs₁.lt hα₁ hi
      · have hc : c₂ = c₁ := Fin.ext h.symm
        subst hc
        rw [he₁, he₂] at hi
        exact poleEntry_add_ne_zero hs₁.pos hs₁.lt hα₁ hα₂ hi
      · have hi2 := hid c₂ (by omega)
        rw [hz₁ c₂ h, zero_add, he₂] at hi2
        exact poleEntry_ne_zero hs₂.pos hs₂.lt hα₂ hi2
  have key2 : ∀ {c₁ c₂ : Fin (w + 1)}, ReaderStart H₂ c₂ →
      (ZeroBelowTop H₁ ∨ ReaderStart H₁ c₁) → c.val ≤ c₂.val := by
    intro c₁ c₂ hs₂ hH₁
    by_contra hlt
    have hlt : c₂.val < c.val := by omega
    obtain ⟨hz₂, α₂, hα₂, he₂⟩ := hs₂.column hw
    have hi := hid c₂ hlt
    rcases hH₁ with hn₁ | hs₁
    · rw [hn₁ c₂ (by omega), zero_add, he₂] at hi
      exact poleEntry_ne_zero hs₂.pos hs₂.lt hα₂ hi
    · obtain ⟨hz₁, α₁, hα₁, he₁⟩ := hs₁.column hw
      rcases lt_trichotomy c₂.val c₁.val with h | h | h
      · rw [hz₁ c₂ h, zero_add, he₂] at hi
        exact poleEntry_ne_zero hs₂.pos hs₂.lt hα₂ hi
      · have hc : c₁ = c₂ := Fin.ext h.symm
        subst hc
        rw [he₁, he₂] at hi
        exact poleEntry_add_ne_zero hs₂.pos hs₂.lt hα₁ hα₂ hi
      · have hi2 := hid c₁ (by omega)
        rw [hz₂ c₁ h, add_zero, he₁] at hi2
        exact poleEntry_ne_zero hs₁.pos hs₁.lt hα₁ hi2
  intro a ha
  have hz1 : ∀ (c₂ : Fin (w + 1)), (ZeroBelowTop H₂ ∨ ReaderStart H₂ c₂) →
      liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero a (Fin.last w) = 0 := by
    intro c₂ hH₂
    rcases zeroBelowTop_or_readerStart H₁ hw with h | ⟨c₁, hs₁⟩
    · exact h a (by omega)
    · exact (hs₁.column hw).1 a (by have := key hs₁ hH₂; omega)
  have hz2 : ∀ (c₁ : Fin (w + 1)), (ZeroBelowTop H₁ ∨ ReaderStart H₁ c₁) →
      liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero a (Fin.last w) = 0 := by
    intro c₁ hH₁
    rcases zeroBelowTop_or_readerStart H₂ hw with h | ⟨c₂, hs₂⟩
    · exact h a (by omega)
    · exact (hs₂.column hw).1 a (by have := key2 hs₂ hH₁; omega)
  rcases zeroBelowTop_or_readerStart H₁ hw with h1 | ⟨c₁, hs₁⟩
  · rcases zeroBelowTop_or_readerStart H₂ hw with h2 | ⟨c₂, hs₂⟩
    · exact ⟨h1 a (by omega), h2 a (by omega)⟩
    · exact ⟨hz1 c₂ (Or.inr hs₂), hz2 c₂ (Or.inl h1)⟩
  · rcases zeroBelowTop_or_readerStart H₂ hw with h2 | ⟨c₂, hs₂⟩
    · exact ⟨hz1 c₁ (Or.inl h2), hz2 c₁ (Or.inr hs₁)⟩
    · exact ⟨hz1 c₂ (Or.inr hs₂), hz2 c₁ (Or.inr hs₁)⟩

end BlockCorner

end SkewRestorationBash
