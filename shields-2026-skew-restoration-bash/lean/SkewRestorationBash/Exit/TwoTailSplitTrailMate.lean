/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitPoleBoard
import SkewRestorationBash.Exit.TwoTailSplitTrailPolar

/-!
# Both mate heads at a window are occupied when the reference heads are

The two windows of the mate readings at one offset add to the two reference windows of the same
whole.  If the two reference windows are poles at the root `α`, each with residue
`-coframeTensor` of a normalized output and input, then the sum of the two reference residues has
corner `-2`, so the sum of the two mate residues does, and each mate head, whose residue corner is
`0` or `-1`, is occupied.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField)

section TrailMate

variable {B : ℕ}

/-- The corner of the residue tensor of a connected pole is one. -/
theorem tts_pole_tensor_corner {r : ℕ} {D : BetaDiagram (r + 1)}
    {g : (PowerSeries (markedCapLowerField B))ˣ} {α : markedCapLowerField B}
    {A : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := B) D g α A)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (markedCapLowerField B)) = 1) :
    P.tensor 0 (Fin.last B) = 1 := by
  have h1 := tts_column_unit P hg
  have h2 := tts_row_unit P hg
  change coframeTensor B (P.output (w := B)) (P.input (w := B)) 0 (Fin.last B) = 1
  simp only [coframeTensor, Matrix.vecMulVec_apply, h1, h2, mul_one]

/-- **The mate heads at a window are occupied when the reference heads are poles.** -/
theorem tts_trail_mate_poles {N a : ℕ} (hB : 0 < B)
    (h₀ : 0 + (B + 1) ≤ N + 1) (hh : a + (B + 1) ≤ N + 1)
    (rdH : Bool → NoTailRead N)
    (cutsH : ∀ σ, HasPhysicalSquareCutBefore (rdH σ).diagram (B + 1) ∧
      HasPhysicalSquareCutBefore (rdH σ).diagram a ∧
      HasPhysicalSquareCutBefore (rdH σ).diagram (a + (B + 1)))
    (capH : ∀ σ, OneTailActualCap (rdH σ).diagram B) (α : markedCapLowerField B)
    {rS : Bool → ℕ} {ES : ∀ σ, BetaDiagram (rS σ + 1)}
    {gS : Bool → (PowerSeries (markedCapLowerField B))ˣ}
    {AS : Bool → Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (PS' : ∀ σ, ConnectedMarkedPole (w := B) (ES σ) (gS σ) α (AS σ))
    (hgS : ∀ σ, PowerSeries.constantCoeff (gS σ : PowerSeries (markedCapLowerField B)) = 1)
    (hsum : (AS false + AS true).map positiveRawEmbedding =
      (rdH false).Q.submatrix (strideWindow hh) (strideWindow hh) +
        (rdH true).Q.submatrix (strideWindow hh) (strideWindow hh)) :
    ∀ σ, ∃ (P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField) (r : ℕ)
      (E : BetaDiagram (r + 1))
      (Pole : ConnectedMarkedPole (w := B) E
        (liveCapGaugeResidue α (capH σ).lowerInverse (capH σ).no_zero) α P),
      P.map positiveRawEmbedding = (rdH σ).Q.submatrix (strideWindow hh) (strideWindow hh) ∧
      (∀ x : Fin (B + 1),
        (strideWindow hh x ∈ Set.range
            (wholeProperRows (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
          (x.val : ℤ) ∈ Set.range E.row) ∧
        (strideWindow hh x ∈ Set.range
            (wholeProperCols (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
          (x.val : ℤ) ∈ Set.range E.col)) ∧
      noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
        noTailTopEval B (X - C α) := by
  classical
  have he := marked_cap_raw_eval_injective hB
  obtain ⟨Pf, Vf, hPf, hVf, dVf⟩ := tts_offset_head_read (rdH false) hB h₀ hh (cutsH false).1
    (cutsH false).2.1 (cutsH false).2.2 (capH false) α
  obtain ⟨Pt, Vt, hPt, hVt, dVt⟩ := tts_offset_head_read (rdH true) hB h₀ hh (cutsH true).1
    (cutsH true).2.1 (cutsH true).2.2 (capH true) α
  have hPsum : Pf + Pt = AS false + AS true := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change (Pf + Pt).map positiveRawEmbedding = (AS false + AS true).map positiveRawEmbedding
    rw [Matrix.map_add _ (fun a b => map_add _ a b), hPf, hPt, hsum]
  have h1 := cleared_live_matrix_add (markedCapRawEval B) α hVf hVt
  have h2 := cleared_live_matrix_add (markedCapRawEval B) α (PS' false).residue
    (PS' true).residue
  rw [← hPsum] at h2
  have hVsum : Vf + Vt = -(PS' false).tensor + -(PS' true).tensor :=
    cleared_live_matrix_unique (markedCapRawEval B) he α h1 h2
  have hcorner : Vf 0 (Fin.last B) + Vt 0 (Fin.last B) = -2 := by
    have := congrArg (fun A : Matrix (Fin (B + 1)) (Fin (B + 1)) (markedCapLowerField B) =>
      A 0 (Fin.last B)) hVsum
    simp only [Matrix.add_apply, Matrix.neg_apply, tts_pole_tensor_corner _ (hgS false),
      tts_pole_tensor_corner _ (hgS true)] at this
    rw [this]; ring
  have hvf : Vf 0 (Fin.last B) = 0 ∨ Vf 0 (Fin.last B) = -1 :=
    dVf.imp (fun h => by rw [h.1]; rfl) (fun h => h.1)
  have hvt : Vt 0 (Fin.last B) = 0 ∨ Vt 0 (Fin.last B) = -1 :=
    dVt.imp (fun h => by rw [h.1]; rfl) (fun h => h.1)
  have hocc : Vf 0 (Fin.last B) = -1 ∧ Vt 0 (Fin.last B) = -1 := by
    rcases hvf with a | a <;> rcases hvt with b | b
    · exfalso; rw [a, b] at hcorner
      exact absurd (by linear_combination hcorner : (2 : markedCapLowerField B) = 0)
        (by norm_num)
    · exfalso; rw [a, b] at hcorner
      exact absurd (by linear_combination hcorner : (1 : markedCapLowerField B) = 0)
        one_ne_zero
    · exfalso; rw [a, b] at hcorner
      exact absurd (by linear_combination hcorner : (1 : markedCapLowerField B) = 0)
        one_ne_zero
    · exact ⟨a, b⟩
  obtain ⟨-, -, rf, Ef, hEf, ⟨Pole_f⟩, hmf, -⟩ := dVf.resolve_left (fun h => by
    have := hocc.1; rw [h.1] at this
    simp at this)
  obtain ⟨-, -, rt, Et, hEt, ⟨Pole_t⟩, hmt, -⟩ := dVt.resolve_left (fun h => by
    have := hocc.2; rw [h.1] at this
    simp at this)
  intro σ
  cases σ
  · exact ⟨Pf, rf, Ef, Pole_f, hPf, hEf, hmf Pole_f.normalized Pole_f.connected⟩
  · exact ⟨Pt, rt, Et, Pole_t, hPt, hEt, hmt Pole_t.normalized Pole_t.connected⟩

end TrailMate

end SkewRestorationBash
