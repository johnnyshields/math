/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.RibbonPlacement
import SkewRibbonThickening.ThickenedWords

/-!
# Actual marked lifts of the aligned ribbon class

Formalizes the marked equality and geometric reconstruction in `prop:marked-fiber`
of `shields-2026-skew-ribbon-thickening.tex`. The list product and both literal
mark orientations are connected by the checked placement theorem.
-/

namespace SkewRibbonThickening

open SkewGluing SkewRibbonCoarsenings

private theorem wordProfile_rotate_parts {n : ℕ} {ρ : RibbonWord} {P : Profile n}
    (hr : wordProfile ρ = ⟨n, P⟩) : wordProfile (reverseWord ρ) = ⟨n, P.rotate⟩ := by
  rw [wordProfile_reverse, hr]

private theorem gap_of_wordProfile {n : ℕ} {ρ : RibbonWord} {P : Profile n}
    (hr : wordProfile ρ = ⟨n, P⟩) : ∀ j, P.g j = 0 := by
  have hg : (fun Q : (k : ℕ) × Profile k => ∀ j, Q.2.g j = 0) (wordProfile ρ) :=
    wordProfile_g ρ
  rw [hr] at hg
  exact hg

/-- The native horizontal mark acts on a word by literal ribbon composition followed by
uniform thickening. -/
theorem endMark_compose_word {n : ℕ} {ρ : RibbonWord} {P : Profile n}
    (hr : wordProfile ρ = ⟨n, P⟩) (outer : RibbonWord) (w : ℕ) :
    ∃ u : ℤ × ℤ, (endMark P w).compose (wordShape 0 outer) =
      SkewGluing.translate u (wordShape w (composeWord outer ρ)) := by
  have hP := gap_of_wordProfile hr
  have hword : rowWord P = ρ.val := by have h := rowWord_wordProfile ρ; rwa [hr] at h
  obtain ⟨q, Q, u, hQ, hg, he⟩ :=
    ribbon_placement_lift P (wordProfile outer).2 w hP (wordProfile_g outer)
  have hQ' : rowWord Q = (composeWord outer ρ).val := by
    change rowWord Q = SkewRibbonCoarsenings.compose outer.val ρ.val
    simpa only [rowWord_wordProfile, hword] using hQ
  have hp : wordProfile (composeWord outer ρ) = ⟨q, Q⟩ := by
    have hh := wordProfile_rowWord Q hg
    have hw : (⟨rowWord Q, rowWord_pos Q, by simp [rowWord]⟩ : RibbonWord) =
        composeWord outer ρ := Subtype.ext hQ'
    rwa [hw] at hh
  refine ⟨u, ?_⟩
  change (endMark P w).compose (wordProfile outer).2.cells = _
  unfold wordShape
  rw [hp]
  exact he

/-- Reversing the normalized inner word is precisely the transported mark, up to translation. -/
theorem endMark_rotate_compose_word {n : ℕ} {ρ : RibbonWord} {P : Profile n}
    (hr : wordProfile ρ = ⟨n, P⟩) (outer : RibbonWord) (w : ℕ) :
    ∃ u : ℤ × ℤ, (endMark P w).rotate.compose (wordShape 0 outer) =
      SkewGluing.translate u (wordShape w (composeWord outer (reverseWord ρ))) := by
  obtain ⟨u, hu⟩ := endMark_compose_word (wordProfile_rotate_parts hr) outer w
  rw [end_mark_rotate, MarkedInner.compose_translate] at hu
  let t : ℤ × ℤ := (n, P.xi 0 + w + n - 1)
  refine ⟨-t + u, ?_⟩
  have h := congrArg (SkewGluing.translate (-t)) hu
  simpa only [t, translate_translate, neg_add_cancel, translate_zero] using h

/-- Equal ribbon outers give equal thickened product functions in both inner orientations. -/
theorem wordSchur_eq_of_marked_lift {n : ℕ} {ρ : RibbonWord} {P : Profile (n + 1)}
    (hr : wordProfile ρ = ⟨n + 1, P⟩) {w : ℕ} (hw : 0 < w)
    (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0) {outer mate : RibbonWord}
    (he : wordSchur 0 outer = wordSchur 0 mate) :
    wordSchur w (composeWord outer ρ) = wordSchur w (composeWord mate ρ) ∧
    wordSchur w (composeWord outer ρ) = wordSchur w (composeWord mate (reverseWord ρ)) := by
  have hg := gap_of_wordProfile hr
  have hA : IsConnectedSkew (wordShape 0 outer) := (thickening 0 _).isConnectedSkew_cells
  have hA' : IsConnectedSkew (wordShape 0 mate) := (thickening 0 _).isConnectedSkew_cells
  have hm := end_mark_schur_eq P w hw hb ht hg hA hA'
    (by simpa only [cellSchur_wordShape] using he)
  obtain ⟨u, hu⟩ := endMark_compose_word hr outer w
  obtain ⟨v, hv⟩ := endMark_compose_word hr mate w
  obtain ⟨v', hv'⟩ := endMark_rotate_compose_word hr mate w
  simpa only [hu, hv, hv', cellSchur_translate, cellSchur_wordShape] using hm

/-- The whole marked fiber once the canonical alignment of the zero-width ribbon class is
known. The unknown diagram and the marked outer are actual cell sets. -/
theorem marked_fiber_of_aligned {n : ℕ} {ρ : RibbonWord} {P : Profile (n + 1)}
    (hr : wordProfile ρ = ⟨n + 1, P⟩) (outer : RibbonWord) {w : ℕ} (hw : 0 < w)
    (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0)
    (halign : ∀ β ∈ survivingWords 0 (composeWord outer ρ),
      ∃ A : RibbonWord, wordSchur 0 A = wordSchur 0 outer ∧
        (β = composeWord A ρ ∨ β = composeWord A (reverseWord ρ)))
    {D : Diagram} (hD : IsSkew D) :
    cellSchur D = wordSchur w (composeWord outer ρ) ↔
      ∃ A : Diagram, IsConnectedSkew A ∧ cellSchur A = wordSchur 0 outer ∧
        ∃ u : ℤ × ℤ, D = SkewGluing.translate u ((endMark P w).compose A) ∨
          D = SkewGluing.translate u ((endMark P w).rotate.compose A) := by
  constructor
  · intro he
    obtain ⟨β, ⟨hβ, v, hv⟩, _⟩ := existsUnique_word_mate w (composeWord outer ρ) hD he
    obtain ⟨A, hA, hβ | hβ⟩ := halign β hβ
    all_goals
      refine ⟨wordShape 0 A, (thickening 0 _).isConnectedSkew_cells, ?_, ?_⟩
      · simpa only [cellSchur_wordShape] using hA
      rw [hβ] at hv
    · obtain ⟨u, hu⟩ := endMark_compose_word hr A w
      refine ⟨v - u, Or.inl ?_⟩
      rw [hv, hu, translate_translate, sub_add_cancel]
    · obtain ⟨u, hu⟩ := endMark_rotate_compose_word hr A w
      refine ⟨v - u, Or.inr ?_⟩
      rw [hv, hu, translate_translate, sub_add_cancel]
  · rintro ⟨A, hA, hAs, v, hv | hv⟩
    all_goals
      obtain ⟨β, ⟨hβ, u, hu⟩, _⟩ := existsUnique_word_mate 0 outer hA.1 hAs
      have hm := wordSchur_eq_of_marked_lift hr hw hb ht hβ.symm
      have hn : (wordShape 0 β).Nonempty := (thickening 0 _).cells_nonempty
      rw [hv, cellSchur_translate, hu, MarkedInner.compose_translate_outer _ hn,
        cellSchur_translate]
    · obtain ⟨x, hx⟩ := endMark_compose_word hr β w
      rw [hx, cellSchur_translate, cellSchur_wordShape]
      exact hm.1.symm
    · obtain ⟨x, hx⟩ := endMark_rotate_compose_word hr β w
      rw [hx, cellSchur_translate, cellSchur_wordShape]
      exact hm.2.symm

end SkewRibbonThickening
