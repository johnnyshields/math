/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.Survival
import SkewRibbonThickening.BoundaryWords
import SkewRibbonThickening.UnequalEnds

/-!
# The threshold for unequal terminal rows

Formalizes the unequal-end case of `thm:aligned-inverse` in
`shields-2026-skew-ribbon-thickening.tex`. Reflection puts the shorter
end first.
-/

namespace SkewRibbonThickening

open SkewGluing SkewRibbonCoarsenings BoundaryBoard

/-- Rotation interchanges the two end parts. -/
theorem endpointWidth_reverse (ρ : RibbonWord) : endpointWidth (reverseWord ρ) = endpointWidth ρ := by
  simp only [endpointWidth, reverseWord, List.headD_eq_head?_getD, List.getLastD_eq_getLast?,
    List.head?_reverse, List.getLast?_reverse, min_comm]

private theorem fixed_inner_unequal_ordered (ρ : RibbonWord)
    (hends : ρ.val.getLastD 0 < ρ.val.headD 0) :
    Function.Injective fun A : RibbonWord => wordSchur (endpointWidth ρ) (composeWord A ρ) := by
  have hl : 2 ≤ ρ.val.reverse.length := by
    rcases ρ with ⟨ρ, hp, hn⟩
    rcases ρ with _ | ⟨x, _ | ⟨y, l⟩⟩
    · exact (hn rfl).elim
    · simp at hends
    · simp
  obtain ⟨r, hr⟩ : ∃ r, ρ.val.reverse.length = r + 2 :=
    ⟨ρ.val.reverse.length - 2, by omega⟩
  let B := periodOfWord ρ hr
  have hBends := periodOfWord_ends ρ hr
  have hs : B.cut (Fin.last r) + B.a < B.d := by
    change B.a = ρ.val.getLastD 0 ∧ B.cut (Fin.last r) + ρ.val.headD 0 = B.d at hBends
    omega
  have hB : B.Valid := periodOfWord_valid ρ hr hs.le
  have he : endpointWidth ρ = B.a := (min_eq_right hends.le).trans hBends.1.symm
  rw [he]
  exact fixed_inner_of_parent_cut_inverse B hB (periodOfWord_represents ρ hr)
    (fun t v => unequal_parent_cut_inverse B hB hs t v)

/-- Literal outer recovery for arbitrary unequal terminal parts, in either orientation. -/
theorem fixed_inner_unequal (ρ : RibbonWord) (hends : ρ.val.headD 0 ≠ ρ.val.getLastD 0) :
    Function.Injective fun A : RibbonWord => wordSchur (endpointWidth ρ) (composeWord A ρ) := by
  rcases lt_or_gt_of_ne hends with hin | hin
  · have hr : (reverseWord ρ).val.getLastD 0 < (reverseWord ρ).val.headD 0 := by
      simpa only [reverseWord, List.getLastD_eq_getLast?, List.headD_eq_head?_getD,
        List.head?_reverse, List.getLast?_reverse] using hin
    have hinv := fixed_inner_unequal_ordered (reverseWord ρ) hr
    intro A A' he
    have he' : wordSchur (endpointWidth (reverseWord ρ))
        (composeWord (reverseWord A) (reverseWord ρ)) =
      wordSchur (endpointWidth (reverseWord ρ)) (composeWord (reverseWord A') (reverseWord ρ)) := by
      rw [endpointWidth_reverse, ← reverseWord_composeWord, ← reverseWord_composeWord,
        wordSchur_reverse, wordSchur_reverse]
      exact he
    simpa only [reverseWord_reverseWord] using congrArg reverseWord (hinv he')
  · exact fixed_inner_unequal_ordered ρ hin

end SkewRibbonThickening
