-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyReader.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyReader.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyReader.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmpty
import SkewRibbonRecognition.Boundary.CofactorRecovery
import SkewRibbonRecognition.Comparison.CurrentDegree

/-!
# The recovery of the outer at an empty upper over a mixed inner

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the end of the proof: the read first-row cofactors
of the outer `V`, together with its row count, recover `V`.

* `MixedEmptyReader` is the reading assertion of the proof: on a type-(d) finer, equal row-domino
  parents of `E = V ∘_μ J` and `U = V' ∘_μ J` give equal first-row cofactors `C_y` of `V` and
  `V'` at every column `y ≤ M - 2`, `M = N_V`.
* `topCof_zero_eq`: Schur-equal profiles with the same top row have the same cofactor at column
  zero, the corner `∂_{h_M} s_V`.
* `mixedEmptyCore_of_reader`: the reading gives `MixedEmptyCore` through the zero-set test
  `profile_eq_of_topCof`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {n : ℕ}

/-- **The cofactor reading of `rt:mixed-empty`.**  On a type-(d) finer, equal row-domino parents
of `E = V ∘_μ J` and `U = V' ∘_μ J` give equal first-row cofactors of `V` and `V'` at every
column `y ≤ N_V - 2`. -/
def MixedEmptyReader : Prop :=
  ∀ L : LandingData, L.μ.case = .d → ¬ LineInner L.μ →
    cellSchur (emptyRow L.E) = cellSchur (emptyRow L.U) →
    ∀ {n : ℕ} {P P' : Profile n}, cellProfile L.V = ⟨n, P⟩ → cellProfile L.V' = ⟨n, P'⟩ →
      ∀ y ≤ P.xi 0 - 2, topCof P y = topCof P' y

/-- The cofactor at column zero is the corner `∂_{h_M} s_V`. -/
theorem topCof_zero (P : Profile n) : topCof P 0 = dh (cornerIdx P) P.schur := by
  rw [kappa_eq_minor, ← P.zeta_last, topCof_zeta, adjugate_top, Fin.val_last]
  congr 2
  ext i j; simp [SkewGluing.jtMatrix, Fin.succAbove_last]

theorem topCof_zero_eq {P P' : Profile n} (hM : P.xi 0 = P'.xi 0) (h : P.schur = P'.schur) :
    topCof P 0 = topCof P' 0 := by
  rw [topCof_zero, topCof_zero, h, cornerIdx_eq hM]

/-- Schur-equal connected diagrams have profiles with the same number of rows. -/
theorem cellProfile_fst_eq {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (h : cellSchur D = cellSchur D') : (cellProfile D).1 = (cellProfile D').1 := by
  have := numRows_eq_of_cellSchur_eq hD hD' h
  have h1 := (cellProfile_spec hD).1
  have h2 := (cellProfile_spec hD').1
  omega

/-- **`rt:mixed-empty`, the recovery.**  The cofactor reading gives `MixedEmptyCore`. -/
theorem mixedEmptyCore_of_reader (hR : MixedEmptyReader) : MixedEmptyCore := by
  intro L hd hline hrow
  rcases hV : cellProfile L.V with ⟨n, P⟩
  rcases hV' : cellProfile L.V' with ⟨n', P'⟩
  have hn : n = n' := by
    have := cellProfile_fst_eq L.connV L.connV' L.schur_eq
    rw [hV, hV'] at this; exact this
  subst hn
  have hM : P.xi 0 = P'.xi 0 := by
    rw [← xi_zero_profile L.connV hV, ← xi_zero_profile L.connV' hV', L.span_eq]
  have hs : P.schur = P'.schur := by
    have := L.schur_eq
    rw [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV', hV,
      hV'] at this
    exact this
  have hread := hR L hd hline hrow hV hV'
  have hPP : P = P' := profile_eq_of_topCof hM (Or.inl rfl) fun c hc => by
    rw [one_mul]; exact hread c hc
  subst hPP
  obtain ⟨t, ht⟩ := exists_translate_of_cellProfile_eq L.connV L.connV' (hV.trans hV'.symm)
  exact L.ne t ht

end SkewRibbonRecognition
