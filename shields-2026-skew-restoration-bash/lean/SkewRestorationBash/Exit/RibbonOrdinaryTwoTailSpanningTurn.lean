/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningWords
import SkewRestorationBash.OrdinaryOneTailCapReturn

/-!
# The half-turn of a spanning zero board

Sector: the native zero board of the mark spans.  The zero board of the half-turned mark is the
half-turn of the translated zero board; it is connected spanning with the same Schur function, so
its monic quotient is that of the zero board.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

theorem fullRows_translate {W : Diagram} (hW : IsConnectedSkew W) (v : ℤ × ℤ) :
    ordinaryFullRows (translate v W) = ordinaryFullRows W := by
  ext y
  simp only [ordinaryFullRows, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI, span_translate]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, by rwa [wordB_translate hW v h1 h2] at h3⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, by rwa [wordB_translate hW v h1 h2]⟩

theorem fullCols_translate {W : Diagram} (hW : IsConnectedSkew W) (v : ℤ × ℤ) :
    ordinaryFullCols (translate v W) = ordinaryFullCols W := by
  ext y
  simp only [ordinaryFullCols, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC, span_translate]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, by rwa [wordA_translate hW v h1 h2] at h3⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, by rwa [wordA_translate hW v h1 h2]⟩

/-- The half-turn of the translated zero board is a connected spanning realization of the zero
board of the half-turned mark, with the same monic quotient. -/
theorem spanning_turned_board {ω : MarkedInner} (hω : ω.IsLegalNonempty) {Z : Diagram}
    (hZ : IsConnectedSkew Z) (hspan : span Z = span ω.W) {s t : ℤ}
    (hr : ordinaryFullRows Z = (ordinaryFullRows ω.W).erase s)
    (hc : ordinaryFullCols Z = (ordinaryFullCols ω.W).erase t) :
    IsConnectedSkew (rotate (translate ω.v Z)) ∧
      span (rotate (translate ω.v Z)) = span ω.rotate.W ∧
      ordinaryFullRows (rotate (translate ω.v Z)) =
        (ordinaryFullRows ω.rotate.W).erase ((span ω.W : ℤ) - t) ∧
      ordinaryFullCols (rotate (translate ω.v Z)) =
        (ordinaryFullCols ω.rotate.W).erase ((span ω.W : ℤ) - s) ∧
      noTailPanelMonic (cellProfile (rotate (translate ω.v Z))).2 =
        noTailPanelMonic (cellProfile Z).2 := by
  have hW := hω.nonemptyMark.2.1
  have hZt := isConnectedSkew_translate ω.v hZ
  have hWt := isConnectedSkew_translate ω.v hW
  have eW : ω.rotate.W = rotate (translate ω.v ω.W) := rfl
  have hr' : ordinaryFullRows (translate ω.v Z) =
      (ordinaryFullRows (translate ω.v ω.W)).erase s := by
    rw [fullRows_translate hZ, fullRows_translate hW, hr]
  have hc' : ordinaryFullCols (translate ω.v Z) =
      (ordinaryFullCols (translate ω.v ω.W)).erase t := by
    rw [fullCols_translate hZ, fullCols_translate hW, hc]
  have hspan' : span (translate ω.v Z) = span (translate ω.v ω.W) := by
    rw [span_translate, span_translate, hspan]
  have hWs : span (translate ω.v ω.W) = span ω.W := span_translate _
  refine ⟨isConnectedSkew_rotate hZt, ?_, ?_, ?_, ?_⟩
  · rw [eW, span_rotate, span_rotate, hspan']
  · rw [eW]
    ext x
    rw [Finset.mem_erase, fullRows_rotate_iff hZt, hspan', fullRows_rotate_iff hWt, hc',
      Finset.mem_erase, hWs]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rw [eW]
    ext y
    rw [Finset.mem_erase, fullCols_rotate_iff hZt, hspan', fullCols_rotate_iff hWt, hr',
      Finset.mem_erase, hWs]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · apply ordinary_one_tail_monic_of_whole (isConnectedSkew_rotate hZt) hZ
    rw [cellSchur_rotate, cellSchur_translate]

end SkewRestorationBash
