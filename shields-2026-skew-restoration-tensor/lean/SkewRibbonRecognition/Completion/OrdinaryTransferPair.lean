-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdinaryTransferPair.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdinaryTransferPair.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdinaryTransferPair.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OriginalChartsRotSecond

/-!
# From the second original mark to the transfer of the first

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("The fixed-width atlas
permits only the ordinary double; applying its genuine gauge also changes the actual upper
domino").

Given the equality `cellSchur (twoCopy ω₀) = cellSchur (η ∘ DH)` of the readout pairing, where `DH`
is the domino whose readout on `η` matches `Row₂` on `ω₀`, and the transfer `ω₁` of `ω₀` (same
case and overlap), the mark `η` is the transfer or its ordinary double.  In the double the
antitranspose gauge exchanges `Row₂` and `Col₂`, so in every case
`cellSchur (twoCopy ω₀) = cellSchur (twoCopy ω₁)`.

* `compose_domino_hPos`, `compose_domino_elem`: a domino of function `h₂` is `Row₂` up to
  translation, one of function `e₂` is `Col₂`, and compositions are translated accordingly.
* `ordinary_twoCopy_transfer`: the statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewMarkedFactor

theorem row2_eq_rowCells : Comparison.row2 = rowCells 0 2 := by rw [rowTwo_eq]; rfl

theorem domino_of_cellSchur_hPos {D : Diagram} (hD : IsDomino D) (h : cellSchur D = hPos 2) :
    ∃ t, D = translate t (rowCells 0 2) := by
  obtain ⟨t, rfl | rfl⟩ := hD
  · exact ⟨t, rfl⟩
  · exfalso
    rw [cellSchur_translate, cellSchur_antitranspose, cellSchur_rowTwo', schurInvolution_hPos] at h
    exact hPos_two_ne_elem_two h.symm

theorem domino_of_cellSchur_elem {D : Diagram} (hD : IsDomino D) (h : cellSchur D = elem 2) :
    ∃ t, D = translate t (antitranspose (rowCells 0 2)) := by
  obtain ⟨t, rfl | rfl⟩ := hD
  · exfalso
    rw [cellSchur_translate, cellSchur_rowTwo'] at h
    exact hPos_two_ne_elem_two h
  · exact ⟨t, rfl⟩

theorem cellSchur_compose_row {ω : MarkedInner} {D : Diagram} (hD : IsDomino D)
    (h : cellSchur D = hPos 2) : cellSchur (ω.compose D) = cellSchur (Comparison.twoCopy ω) := by
  obtain ⟨t, rfl⟩ := domino_of_cellSchur_hPos hD h
  have hne : (rowCells 0 2).Nonempty := (isConnectedSkew_rowCells (by norm_num)).2.1
  unfold Comparison.twoCopy
  rw [row2_eq_rowCells, MarkedInner.compose_translate_outer t hne, cellSchur_translate]

theorem ordinary_twoCopy_transfer {ω₀ η η' ω₁ : MarkedInner} {DH : Diagram} {u : ℤ × ℤ}
    (hDH : IsDomino DH) (hη' : η' = η.translate u) (hE : η'.E = ω₁.E)
    (hW : ω₁.W.Nonempty) (hη : η.IsLegal) (hω₁ : ω₁.IsLegal) (hWη : η'.W.Nonempty)
    (hw : η'.width = ω₁.width) (hc : ω₁.case = ω₀.case)
    (hs : cellSchur (Comparison.twoCopy ω₀) = cellSchur (η.compose DH))
    (hDHs : cellSchur DH = if η.case = .b then
      schurInvolution (if ω₀.case = .b then schurInvolution (hPos 2) else hPos 2)
      else (if ω₀.case = .b then schurInvolution (hPos 2) else hPos 2)) :
    cellSchur (Comparison.twoCopy ω₀) = cellSchur (Comparison.twoCopy ω₁) := by
  have hη'l : η'.IsLegal := by rw [hη']; exact MarkedInner.isLegal_translate _ hη
  have hhat : cellSchur (η'.compose DH) = cellSchur (η.compose DH) := by
    rw [hη', MarkedInner.compose_translate, cellSchur_translate]
  rw [hs, ← hhat]
  rcases second_mark_eq_transfer hω₁ hη'l hW hWη hE hw with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- η' = ω₁: same case, so the matching domino is Row₂
    rw [h]
    have hcs : η.case = ω₀.case := by
      have : η'.case = η.case := by rw [hη']; rfl
      rw [← this, h, hc]
    rw [hcs] at hDHs
    have hrow : cellSchur DH = hPos 2 := by
      rw [hDHs]
      by_cases hb : ω₀.case = .b
      · simp [hb, schurInvolution_involutive _]
      · simp [hb]
    exact cellSchur_compose_row hDH hrow
  · -- ω₁ is (b), η' is (a)
    have hηa : η.case = .a := by
      have : η'.case = η.case := by rw [hη']; rfl
      rw [← this]; exact h2
    have hω0b : ω₀.case = .b := by rw [← hc]; exact h1
    have helem : cellSchur DH = elem 2 := by
      rw [hDHs]; simp [hηa, hω0b, schurInvolution_hPos]
    obtain ⟨t, rfl⟩ := domino_of_cellSchur_elem hDH helem
    have hne : (antitranspose (rowCells 0 2)).Nonempty := by
      have := (isConnectedSkew_rowCells (show (0 : ℤ) < 2 by norm_num)).2.1
      exact this.image _
    have hg := MarkedInner.compose_antitranspose_gauge (D := translate t (antitranspose (rowCells 0 2)))
      (hne.image _) hE h2 h1 h3
    rw [hg, antitranspose_translate_eq, antitranspose_antitranspose]
    have hne2 : (rowCells 0 2).Nonempty := (isConnectedSkew_rowCells (by norm_num)).2.1
    unfold Comparison.twoCopy
    rw [row2_eq_rowCells, MarkedInner.compose_translate_outer _ hne2, cellSchur_translate]
  · -- η' is (b), ω₁ is (a)
    have hηb : η.case = .b := by
      have : η'.case = η.case := by rw [hη']; rfl
      rw [← this]; exact h1
    have hω0a : ω₀.case = .a := by rw [← hc]; exact h2
    have helem : cellSchur DH = elem 2 := by
      rw [hDHs]; simp [hηb, hω0a, schurInvolution_hPos]
    obtain ⟨t, rfl⟩ := domino_of_cellSchur_elem hDH helem
    have hne2 : (rowCells 0 2).Nonempty := (isConnectedSkew_rowCells (by norm_num)).2.1
    have hg := MarkedInner.compose_antitranspose_gauge (D := rowCells 0 2) hne2
      hE.symm h2 h1 h3
    have hne : (antitranspose (rowCells 0 2)).Nonempty := hne2.image _
    rw [MarkedInner.compose_translate_outer _ hne, cellSchur_translate, ← hg]
    unfold Comparison.twoCopy
    rw [row2_eq_rowCells]

end SkewRibbonRecognition
