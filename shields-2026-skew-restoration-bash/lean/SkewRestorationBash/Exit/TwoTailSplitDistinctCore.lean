/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedOnePinCaps
import SkewRestorationBash.Exit.TwoTailSplitTrailFlags

/-!
# Single occurrences at distinct end primes

A window with the words of a connected `U` is regular at the root of the monic of a connected `V`
with another Schur function: an occupied window has a connected board of its flags with the monic
of `V`, whose cell diagram has the words of the window, hence the beta lists of `U`, hence the
Schur function of `U`, and also that of `V`.  The two end primes of a split zero with distinct end
primes have distinct Schur functions.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

section DistinctCore

/-- **A window with the words of `U` is regular at the root of another prime.** -/
theorem tts_window_regular_of_ne {N a B : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (hB : 0 < B) (ha : 0 < a) (h₀ : 0 + (B + 1) ≤ N + 1) (hh : a + (B + 1) ≤ N + 1)
    (hc : HasPhysicalSquareCutBefore D.diagram (B + 1))
    (hl : HasPhysicalSquareCutBefore D.diagram a)
    (hr : HasPhysicalSquareCutBefore D.diagram (a + (B + 1)))
    (cap : OneTailActualCap D.diagram B) {U V : Diagram} (hU : IsConnectedSkew U)
    (hV : IsConnectedSkew V) (hspan : span U = B)
    (hword : ∀ k : ℕ, k ≤ B → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k)
    (α : markedCapLowerField B)
    (hα : noTailTopEval B (X - C α) = noTailPanelMonic (cellProfile V).2)
    (hne : cellSchur U ≠ cellSchur V) :
    ∃ P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField,
      P.map positiveRawEmbedding = D.Q.submatrix (strideWindow hh) (strideWindow hh) ∧
      HasClearedLiveMatrix (markedCapRawEval B) α P 0 := by
  classical
  obtain ⟨P, V', hP, hV', hdich⟩ := tts_offset_head_read D hB h₀ hh hc hl hr cap α
  rcases hdich with ⟨hV0, -⟩ | ⟨-, -, r, E, hE, ⟨Pole⟩, hmon, -⟩
  · exact ⟨P, hP, hV0 ▸ hV'⟩
  exfalso
  have hn := Pole.normalized
  have hEc := Pole.connected
  obtain ⟨hV0c, hV0w, hV0words, -, -⟩ := mixed_pole_board_words D hD ha hh E hn hEc Pole.width hE
  let V0 := (connectedBetaProfile E hn hEc).cells
  have hmonV : noTailPanelMonic (cellProfile V0).2 = noTailPanelMonic (cellProfile V).2 := by
    rw [SkewGluing.cellProfile_cells]
    exact (hmon hn hEc).trans hα
  have hschV := ordinary_no_tail_same_monic_schur hV0c hV hmonV
  have hX : SkewRibbonPeriod.betaX V0 = SkewRibbonPeriod.betaX U := by
    ext z
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hV0c, SkewRibbonPeriod.mem_betaX_iff_Xw hU, hV0w,
      hspan]
    constructor
    · rintro ⟨h1, h2, h3⟩
      lift z to ℕ using (by omega)
      have hk : z ≤ B := by exact_mod_cast h2
      exact ⟨h1, h2, by rw [← (hword z hk).1, (hV0words z hk).1]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩
      lift z to ℕ using (by omega)
      have hk : z ≤ B := by exact_mod_cast h2
      exact ⟨h1, h2, by rw [← (hV0words z hk).1, (hword z hk).1]; exact h3⟩
  have hY : SkewRibbonPeriod.betaY V0 = SkewRibbonPeriod.betaY U := by
    ext z
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hV0c, SkewRibbonPeriod.mem_betaY_iff_Yw hU, hV0w,
      hspan]
    constructor
    · rintro ⟨h1, h2, h3⟩
      lift z to ℕ using h1
      have hk : z ≤ B := by exact_mod_cast h2.le
      exact ⟨by positivity, h2, by rw [← (hword z hk).2, (hV0words z hk).2]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩
      lift z to ℕ using h1
      have hk : z ≤ B := by exact_mod_cast h2.le
      exact ⟨by positivity, h2, by rw [← (hV0words z hk).2, (hword z hk).2]; exact h3⟩
  exact hne ((cellSchur_eq_of_beta hU hV0c hX.symm hY.symm).trans hschV)

/-- **Distinct end primes have distinct end Schur functions.**  If the two end components `DL` and
`DR` had one Schur function, `DR` and the half-turn of `DL` would be connected diagrams of that
Schur function placed at the corner `(c, w)` of both source reads. -/
theorem tts_schur_ne_of_distinct {χ : Chart} {N : ℕ} {hF : IsConnectedSkew (χ.ω.compose χ.D)}
    {hNF : span (χ.ω.compose χ.D) = N + 1} {c B : ℕ}
    (hD : TtsEndDistinct χ hF hNF c) {DL DR : Diagram} (hDL : IsConnectedSkew DL)
    (hDR : IsConnectedSkew DR) (hspL : span DL = B) (hspR : span DR = B)
    (hcw : c + B = χ.ω.width) (hcN : c < N + 1) (hwN : χ.ω.width < N + 1)
    (cutc : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) c)
    (cutw : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (cutct : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) c)
    (cutwt : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    (wordsF : ∀ k : ℕ, k ≤ B → Xw (χ.ω.compose χ.D) ((c + k : ℕ) : ℤ) = Xw DR k ∧
      Yw (χ.ω.compose χ.D) ((c + k : ℕ) : ℤ) = Yw DR k)
    (wordsT : ∀ k : ℕ, k ≤ B → Xw (rotate (χ.ω.compose χ.D)) ((c + k : ℕ) : ℤ) =
        Xw (rotate DL) k ∧
      Yw (rotate (χ.ω.compose χ.D)) ((c + k : ℕ) : ℤ) = Yw (rotate DL) k) :
    cellSchur DL ≠ cellSchur DR := by
  intro heq
  refine hD DR hcN hwN ⟨DR, hDR, rfl, by simp only [hspR]; omega, cutc, cutw,
    fun k hk => wordsF k (by omega)⟩ ⟨rotate DL, isConnectedSkew_rotate hDL,
    (cellSchur_rotate DL).trans heq, by simp only [span_rotate, hspL]; omega, cutct, cutwt,
    fun k hk => wordsT k (by rw [span_rotate] at hk; omega)⟩

end DistinctCore

end SkewRestorationBash
