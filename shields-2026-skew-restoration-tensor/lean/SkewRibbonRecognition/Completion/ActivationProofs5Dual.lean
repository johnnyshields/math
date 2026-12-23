-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5Dual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5Dual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5Dual.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs5DualMain
import SkewRibbonRecognition.Completion.WholeAntitranspose

/-!
# `ph:structured-dual` on diagrams

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:structured-dual` (`app:endpoints`).

For a connected source `E` of span `S`, a width `0 < w < S` and `Q = S - w`, if `E` satisfies the open
mate implications at `(w, Q)`, then
`𝒢_Q(AT E) = (-1)^{w+1} ι(𝒢_Q(E))` (`diagramGlobalScalar_antitranspose`).  The mate implications
are the output of `ph:UM` for any legal upper mark (`activation_mates`).

The empty-upper identity `𝒢_S(AT E) = ι(s_E² - 𝒢_S(E))` is not formalized here.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Endpoints

theorem rightCoframe_sigma {A B : AnyProfile} (h : A = B) :
    (rightCoframe fracLetters A.2 : PowerSeries FL) = rightCoframe fracLetters B.2 := by
  subst h; rfl

theorem numerator_sigma {A B : AnyProfile} (h : A = B) :
    (numeratorOfProfile fracLetters A.2 : PowerSeries FL) = numeratorOfProfile fracLetters B.2 := by
  subst h; rfl

theorem diagramGlobalScalar_antitranspose {E : Diagram} (hE : IsConnectedSkew E) (w : ℕ)
    (hw0 : 0 < w) (hwS : (w : ℤ) < span E) (hm : Mates E w ((span E : ℤ) - w)) :
    diagramGlobalScalar (antitranspose E) ((span E : ℤ) - w) =
      (-1) ^ (w + 1) * schurInvolution (diagramGlobalScalar E ((span E : ℤ) - w)) := by
  have hE' := isConnectedSkew_antitranspose hE
  set P := (cellProfile E).2 with hP
  set P' := (cellProfile (antitranspose E)).2 with hP'
  have hsp : (span E : ℤ) = P.xi 0 := span_eq_xi_zero hE
  have hsp' : (span (antitranspose E) : ℤ) = P'.xi 0 := span_eq_xi_zero hE'
  have hS : P'.xi 0 = P.xi 0 := by
    rw [← hsp', ← hsp, span_antitranspose]
  have hsch : P'.schur = schurInvolution P.schur := by
    rw [← cellSchur_of_isConnectedSkew hE', ← cellSchur_of_isConnectedSkew hE,
      cellSchur_antitranspose]
  have hRR := (transpose_coframes hE).1
  -- the rotated transport
  have hrot : cellProfile (antitranspose (SkewGluing.rotate E)) =
      ⟨(cellProfile (antitranspose E)).1, P'.rotate⟩ := by
    rw [antitranspose_rotate]
    exact cellProfile_rotate hE'
  have hrot' : cellProfile (SkewGluing.rotate E) = ⟨(cellProfile E).1, P.rotate⟩ :=
    cellProfile_rotate hE
  have hRRrot := (transpose_coframes (isConnectedSkew_rotate hE)).1
  rw [rightCoframe_sigma hrot, numerator_sigma hrot'] at hRRrot
  have hwS' : (w : ℤ) < P.xi 0 := by rw [← hsp]; exact hwS
  have hX : ∀ k, 0 < P.xi k → P.xi k < w → ∃ k', P.xi k' = (P.xi 0 - w) + P.xi k := by
    intro k h1 h2
    have := hm.1 (P.xi k) (mem_betaX_iff.mpr ⟨k, rfl⟩) h1 h2
    rw [hsp] at this
    obtain ⟨k', hk'⟩ := mem_betaX_iff.mp this
    exact ⟨k', hk'⟩
  have hY : ∀ l, P.xi 0 - w < P.zeta l → ∃ l', P.zeta l' = P.zeta l - (P.xi 0 - w) := by
    intro l h1
    have h2 : P.zeta l < (span E : ℤ) := by
      rw [hsp]
      have h3 := P.xi_sub_zeta 0
      have h4 := P.r_pos 0
      have h5 : P.zeta l ≤ P.zeta 0 := P.zeta_strictAnti.antitone (Fin.zero_le l)
      omega
    have := hm.2 (P.zeta l) (mem_betaY_iff.mpr ⟨l, rfl⟩) (by rw [hsp]; exact h1) h2
    rw [hsp] at this
    obtain ⟨l', hl'⟩ := mem_betaY_iff.mp this
    exact ⟨l', hl'⟩
  have key := globalScalar_dual P P' w hw0 hwS' hS hsch hRR hRRrot hX hY
  unfold diagramGlobalScalar
  rw [hsp]
  exact key

end SkewRibbonRecognition
