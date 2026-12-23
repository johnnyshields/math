/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.ThickenedWords
import SkewRibbonCoarsenings.CompositionProduct

/-!
# Class assembly at a specified boundary

Formalizes the final reduction in the proof of `thm:threshold` of
`shields-2026-skew-ribbon-thickening.tex`. The two local inputs are explicit:
list alignment at zero width and literal fixed-inner injectivity at the
boundary. The latter is not a conclusion of this module. Sorry-free.
-/

namespace SkewRibbonThickening

open SkewRibbonCoarsenings

@[simp] theorem reverseWord_composeWord (α ρ : RibbonWord) :
    reverseWord (composeWord α ρ) = composeWord (reverseWord α) (reverseWord ρ) := by
  apply Subtype.ext
  exact compose_reverse α.property.1 ρ.property.1

/-- If the zero-width class is already a reflection orbit, it remains exactly that orbit. -/
theorem survivingWords_eq_orbit_of_zero {α : RibbonWord} (w : ℕ)
    (h₀ : survivingWords 0 α = {α, reverseWord α}) :
    survivingWords w α = {α, reverseWord α} := by
  apply Set.Subset.antisymm
  · intro β hβ
    have he : wordSchur 0 β = wordSchur 0 α := wordSchur_eq_at_smaller (Nat.zero_le w) hβ
    rw [← h₀]
    exact he
  · intro β hb
    rcases Set.mem_insert_iff.mp hb with rfl | hr
    · rfl
    · obtain rfl := Set.mem_singleton_iff.mp hr
      exact wordSchur_reverse _ _

/-- Recover the full reflection orbit at and beyond a boundary with a literal fixed-inner inverse.
No comparison is made between two different inner orientations. -/
theorem survivingWords_eq_orbit_of_aligned_inverse {outer ρ : RibbonWord} {a w : ℕ}
    (haw : a ≤ w)
    (hAlign : ∀ β ∈ survivingWords 0 (composeWord outer ρ),
      ∃ μ : RibbonWord, β = composeWord μ ρ ∨ β = composeWord μ (reverseWord ρ))
    (hInv : Function.Injective (fun μ : RibbonWord => wordSchur a (composeWord μ ρ))) :
    survivingWords w (composeWord outer ρ) =
      {composeWord outer ρ, reverseWord (composeWord outer ρ)} := by
  apply Set.Subset.antisymm
  · intro β hβ
    have hzero : β ∈ survivingWords 0 (composeWord outer ρ) :=
      wordSchur_eq_at_smaller (Nat.zero_le w) hβ
    have hb : wordSchur a β = wordSchur a (composeWord outer ρ) :=
      wordSchur_eq_at_smaller haw hβ
    obtain ⟨μ, hμ | hμ⟩ := hAlign β hzero
    · rw [hμ] at hb
      exact Set.mem_insert_iff.mpr (Or.inl
        (hμ.trans (congrArg (fun x => composeWord x ρ) (hInv hb))))
    · have hr : reverseWord β = composeWord (reverseWord μ) ρ := by
        rw [hμ, reverseWord_composeWord, reverseWord_reverseWord]
      have he : wordSchur a (composeWord (reverseWord μ) ρ) =
          wordSchur a (composeWord outer ρ) := by
        rw [← hr, wordSchur_reverse]
        exact hb
      have hrot : reverseWord β = composeWord outer ρ :=
        hr.trans (congrArg (fun x => composeWord x ρ) (hInv he))
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
        (by simpa only [reverseWord_reverseWord] using congrArg reverseWord hrot)))
  · intro β hb
    rcases Set.mem_insert_iff.mp hb with rfl | hr
    · rfl
    · obtain rfl := Set.mem_singleton_iff.mp hr
      exact wordSchur_reverse _ _

/-- At a parameter where every zero-width mate lifts, the ambient word class is exactly the
zero-width ribbon class. This direction never assumes that an arbitrary skew mate is a ribbon. -/
theorem survivingWords_eq_zero_of_lifts {α : RibbonWord} (w : ℕ)
    (hlift : ∀ β ∈ survivingWords 0 α, wordSchur w β = wordSchur w α) :
    survivingWords w α = survivingWords 0 α := by
  apply Set.Subset.antisymm
  · intro β hβ
    exact wordSchur_eq_at_smaller (Nat.zero_le w) hβ
  · exact hlift

end SkewRibbonThickening
