-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MatrixPowersRowLiteral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MatrixPowersRowLiteral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MatrixPowersRowLiteral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MatrixPowersCoverProfile
import SkewGluing.Lines.Mates
import SkewRibbonRecognition.Cofaces.Transpose

/-!
# A Schur-equal partner of a single row is the same row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, end of the proof: "The
actual numerator support makes `V'` a row; equal rank makes `V` the same row."  If `V'` is a
connected diagram whose profile has no proper row (`k = 0`), it lies in a single row, and every
skew diagram with its function is a translate of it.  In the proof of `ph:matrix-powers` this
translate is the literal pair (`V' = V`), contradicting the hypothesis; only the crossed
assignment at `p = 0` yields `V' = V^*`.

* `isRowDiagram_of_profile_zero`, `eq_translate_of_row_profile`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

theorem isRowDiagram_of_profile_zero {D : Diagram} (hD : IsConnectedSkew D)
    (hk : (cellProfile D).1 = 0) : IsRowDiagram D := by
  have h := (cellProfile_spec hD).1
  rw [hk] at h
  exact isRowDiagram_of_numRows_eq_one (by omega)

/-- **`V'` a row, `V` Schur-equal: `V` is a translate of `V'`.** -/
theorem eq_translate_of_row_profile {V V' : Diagram} (hV' : IsConnectedSkew V')
    (hk : (cellProfile V').1 = 0) (hV : IsSkew V) (hs : cellSchur V = cellSchur V') :
    ∃ t, V = translate t V' :=
  eq_translate_of_cellSchur_eq_of_isRow hV' (isRowDiagram_of_profile_zero hV' hk) hV hs

/-- **The positivity step ends in a literal pair.**  If no integer in `(0, M)`, `M = ξ_0`, is a
row beta value of the connected diagram `V'`, then `V'` is a row, and any Schur-equal skew `V` is
a translate of it. -/
theorem eq_translate_of_no_row {V V' : Diagram} (hV' : IsConnectedSkew V')
    (hno : ∀ m : ℤ, 0 < m → m < (cellProfile V').2.xi 0 → ∀ i, (cellProfile V').2.xi i ≠ m)
    (hV : IsSkew V) (hs : cellSchur V = cellSchur V') : ∃ t, V = translate t V' :=
  eq_translate_of_row_profile hV' (profile_single_row_of_no_row _ hno) hV hs

/-- **The column case** (`p ≤ -1`): if every integer in `(0, S)`, `S = span V'`, is a column beta
value of the connected diagram `V'`, then a Schur-equal skew `V` is a translate of `V'`.  The
antitranspose has no row below its span, so it is a row, and the Schur involution carries the
equality of functions to the antitransposes. -/
theorem eq_translate_of_all_columns {V V' : Diagram} (hV' : IsConnectedSkew V')
    (hall : ∀ m : ℕ, 0 < m → m < span V' → (m : ℤ) ∈ Comparison.betaY V')
    (hV : IsSkew V) (hs : cellSchur V = cellSchur V') : ∃ t, V = translate t V' := by
  classical
  have hA' := isConnectedSkew_antitranspose hV'
  have hspan : span (antitranspose V') = span V' := span_antitranspose
  have hN := Comparison.span_eq_xi_zero hA'
  have hno : ∀ m : ℤ, 0 < m → m < (cellProfile (antitranspose V')).2.xi 0 →
      ∀ i, (cellProfile (antitranspose V')).2.xi i ≠ m := by
    intro m hm0 hm1 i hi
    have hmem : m ∈ Comparison.betaX (antitranspose V') := Endpoints.mem_betaX_iff.mpr ⟨i, hi⟩
    have hm1' : m < (span V' : ℤ) := by rw [← hspan, hN]; exact hm1
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
    have := (betaX_antitranspose_iff hV' (by exact_mod_cast hm0) hm1').mp hmem
    exact this (hall k (by exact_mod_cast hm0) (by exact_mod_cast hm1'))
  have hs' : cellSchur (antitranspose V) = cellSchur (antitranspose V') := by
    rw [cellSchur_antitranspose, cellSchur_antitranspose, hs]
  obtain ⟨t, ht⟩ := eq_translate_of_no_row hA' hno (isSkew_antitranspose hV) hs'
  refine ⟨atVec t, ?_⟩
  have := congrArg antitranspose ht
  rw [antitranspose_antitranspose, antitranspose_translate, antitranspose_antitranspose] at this
  exact this

end SkewRibbonRecognition
