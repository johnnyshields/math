/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.CaseWords

/-!
# The seat kind of a domino chart is determined by its words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`).

`IsInpWords B p`: some varying `(Y, r)` has `Y_r = 1`, `Y_{p+r} ≠ 1` (the restored seat is on the
input side); `IsOutWords B p`: some varying `(X, r)` has `X_{p+r} = 1`, `X_r ≠ 1` (output side).
`domino_kind`: for the diagrams of `domino_word_facts` exactly one of the two holds.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- An input-side exception: a varying `Y` residue whose block-1 value is not `1` while its
block-0 value is `1`. -/
def IsInpWords (B : Diagram) (p : ℕ) : Prop :=
  ∃ r, r < p ∧ Varies (span B) p (wordX B) (wordY B) .Y r ∧ wordY B r = 1 ∧ wordY B (p + r) ≠ 1

/-- An output-side exception: a varying `X` residue whose block-1 value is `1` while its
block-0 value is not. -/
def IsOutWords (B : Diagram) (p : ℕ) : Prop :=
  ∃ r, r < p ∧ Varies (span B) p (wordX B) (wordY B) .X r ∧ wordX B (p + r) = 1 ∧ wordX B r ≠ 1

variable {p w : ℕ}

theorem domino_kind {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hw : w < p)
    (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    (IsInpWords B p ∧ ¬ IsOutWords B p) ∨ (IsOutWords B p ∧ ¬ IsInpWords B p) := by
  obtain ⟨⟨-, -, hHp, -⟩, χ, h1, h2, h3, h4, f1, -, -, -, -, -, hhts, -, s, t, hph, hs, ht, hset,
    hports⟩ := prop_two_slots hB hp le_rfl hw hN hV
  have hD := h1.1
  have hp0 := hports 0 (by omega)
  have hp1 := hports 1 (by omega)
  have hx0 : wordX χ.D 0 = 0 := wordX_zero _
  have hy0 : wordY χ.D 0 = 1 := wordY_zero _
  have hvar : ∀ ℓ r', r' < p → Varies (span B) p (wordX B) (wordY B) ℓ r' →
      (ℓ, r') ∈ portSlots χ.ω.case s t := by
    intro ℓ r' hr hv
    have hmem : (ℓ, r') ∈ diagramVariesSet B p := mem_variesSet.mpr ⟨hr, hv⟩
    rw [hset] at hmem; exact hmem
  have hmem : ∀ ℓ r', r' < p → (ℓ, r') ∈ portSlots χ.ω.case s t →
      Varies (span B) p (wordX B) (wordY B) ℓ r' := by
    intro ℓ r' hr h
    have : (ℓ, r') ∈ diagramVariesSet B p := by rw [hset]; exact h
    exact (mem_variesSet.mp this).2
  rcases outer_bits hD f1 with ⟨hxe, hye⟩ | ⟨hxe, hye⟩ <;>
  cases hcase : χ.ω.case <;> rw [hcase] at hvar hmem hp0 hp1 <;>
  simp only [PortEquations, zero_mul, zero_add, one_mul, hx0, hy0, hxe, hye] at hp0 hp1 <;>
  obtain ⟨hp0a, hp0b⟩ := hp0 <;> obtain ⟨hp1a, hp1b⟩ := hp1 <;>
  first
  | (refine Or.inl ⟨⟨t, ?_, ?_, ?_, ?_⟩, ?_⟩
     · omega
     · apply hmem Label.Y t (by omega)
       simp [portSlots]
     · omega
     · omega
     · rintro ⟨r, hr, hv, h1, h2⟩
       apply h2
       revert r
       slotX)
  | (refine Or.inl ⟨⟨s, ?_, ?_, ?_, ?_⟩, ?_⟩
     · omega
     · apply hmem Label.Y s (by omega)
       simp [portSlots]
     · omega
     · omega
     · rintro ⟨r, hr, hv, h1, h2⟩
       apply h2
       revert r
       slotX)
  | (refine Or.inr ⟨⟨s, ?_, ?_, ?_, ?_⟩, ?_⟩
     · omega
     · apply hmem Label.X s (by omega)
       simp [portSlots]
     · omega
     · omega
     · rintro ⟨r, hr, hv, h1, h2⟩
       apply h2
       revert r
       slotY)
  | (refine Or.inr ⟨⟨t, ?_, ?_, ?_, ?_⟩, ?_⟩
     · omega
     · apply hmem Label.X t (by omega)
       simp [portSlots]
     · omega
     · omega
     · rintro ⟨r, hr, hv, h1, h2⟩
       apply h2
       revert r
       slotY)

end SkewRestorationClock.Domino
