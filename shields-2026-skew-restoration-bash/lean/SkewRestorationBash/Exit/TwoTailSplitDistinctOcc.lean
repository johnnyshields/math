/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitDistinctCore

/-!
# One occurrence of a root in the sum of the two mate windows

If the sum of two windows of a pair of readings has the cleared residue of one source occurrence
at a root, exactly one reading is occupied there, with a connected board whose pole tensor is the
source tensor, and the other reading has a corner different from the occupied one.  The cap gauge of
the occupied reading is then the right coframe of its board through degree `w`, and a cap whose
creation at the root is that coframe and that has the rank of the board has the flags of the board
with one column inserted.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

section DistinctOcc

/-- **The single-occurrence gauge:** a pole whose tensor is the normalized source tensor has the cap
gauge as right coframe through degree `B`. -/
theorem tts_pole_gauge_of_tensor {B r : ℕ} {D : BetaDiagram (r + 1)}
    {g : (PowerSeries (markedCapLowerField B))ˣ} {α : markedCapLowerField B}
    {A : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := B) D g α A)
    (hg : PowerSeries.constantCoeff (g : PowerSeries (markedCapLowerField B)) = 1)
    (S : PowerSeries (markedCapLowerField B)) (hS : PowerSeries.constantCoeff S = 1)
    (hT : P.tensor = coframeTensor B 1 S) :
    PowerSeries.trunc (B + 1) (g : PowerSeries (markedCapLowerField B)) =
      PowerSeries.trunc (B + 1) P.right := by
  have h1 : PowerSeries.constantCoeff (1 : PowerSeries (markedCapLowerField B)) = 1 := map_one _
  obtain ⟨hout, -⟩ := trunc_factors_of_normalized_coframe_tensor_eq B (tts_output_const P hg)
    (tts_input_const P hg) h1 hS hT
  exact trunc_unit_of_normalized (B + 1) P.right g hout

/-- **The flags of a window against a cap whose creation is the coframe of its pole board.** -/
theorem tts_end_flags_of_pole {N B r : ℕ} {D : NoTailRead N} (cap : OneTailActualCap D.diagram B)
    (β : markedCapLowerField B) {E : BetaDiagram (r + 1)}
    {P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField}
    (Pole : ConnectedMarkedPole (w := B) E
      (liveCapGaugeResidue β cap.lowerInverse cap.no_zero) β P)
    (hgR : PowerSeries.trunc (B + 1) (liveCapGaugeResidue β cap.lowerInverse cap.no_zero :
      PowerSeries (markedCapLowerField B)) = PowerSeries.trunc (B + 1) Pole.right)
    (hcard : cap.cols.card = r + 1) (W : Fin (B + 1) → Fin (N + 1))
    (hE : ∀ x : Fin (B + 1),
      (W x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
      (W x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.col)) :
    ∃ t' : Fin (B + 1), t' ∈ cap.cols ∧ ∀ x : Fin (B + 1),
      (W x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔ x ∈ cap.rows) ∧
      (W x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x = 0 ∨ (x ∈ cap.cols ∧ x ≠ t'))) := by
  have hcf := tts_creation_of_trunc cap β Pole hgR
  obtain ⟨hrows, tf, htf', htfn, hcols⟩ := tts_cap_flags_of_creation cap β Pole.connected
    Pole.width hcf hcard
  exact ⟨tf, htf', tts_window_flags_of_cap Pole.normalized Pole.width cap W hE hrows tf htfn hcols⟩

/-- **Exactly one reading is occupied at a root carried by one source occurrence**, whose residue
tensor `T` has corner one. -/
theorem tts_one_occupied_tensor {N B a : ℕ} (hB : 0 < B) (h₀ : 0 + (B + 1) ≤ N + 1)
    (hh : a + (B + 1) ≤ N + 1) (rdH : Bool → NoTailRead N)
    (cutsH : ∀ σ, HasPhysicalSquareCutBefore (rdH σ).diagram (B + 1) ∧
      HasPhysicalSquareCutBefore (rdH σ).diagram a ∧
      HasPhysicalSquareCutBefore (rdH σ).diagram (a + (B + 1)))
    (capH : ∀ σ, OneTailActualCap (rdH σ).diagram B) (β : markedCapLowerField B)
    (T : Matrix (Fin (B + 1)) (Fin (B + 1)) (markedCapLowerField B))
    (hT00 : T 0 (Fin.last B) = 1)
    (Fs : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField)
    (hFs : HasClearedLiveMatrix (markedCapRawEval B) β Fs (-T))
    (hsum : Fs.map positiveRawEmbedding =
      (rdH false).Q.submatrix (strideWindow hh) (strideWindow hh) +
        (rdH true).Q.submatrix (strideWindow hh) (strideWindow hh)) :
    ∃ (ρ : Bool) (P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField) (r : ℕ)
      (E : BetaDiagram (r + 1))
      (Pole : ConnectedMarkedPole (w := B) E
        (liveCapGaugeResidue β (capH ρ).lowerInverse (capH ρ).no_zero) β P),
      P.map positiveRawEmbedding = (rdH ρ).Q.submatrix (strideWindow hh) (strideWindow hh) ∧
      (∀ x : Fin (B + 1),
        (strideWindow hh x ∈ Set.range
            (wholeProperRows (cellProfile (rdH ρ).diagram).2 (rdH ρ).top) ↔
          (x.val : ℤ) ∈ Set.range E.row) ∧
        (strideWindow hh x ∈ Set.range
            (wholeProperCols (cellProfile (rdH ρ).diagram).2 (rdH ρ).top) ↔
          (x.val : ℤ) ∈ Set.range E.col)) ∧
      noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
        noTailTopEval B (X - C β) ∧
      (rdH ρ).Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last B) =
        -(noTailTopEval B (X - C β))⁻¹ ∧
      Pole.tensor = T ∧
      (rdH (!ρ)).Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last B) ≠
        -(noTailTopEval B (X - C β))⁻¹ := by
  classical
  have hdm : ∀ σ : Bool, ∃ (P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField)
      (V : Matrix (Fin (B + 1)) (Fin (B + 1)) (markedCapLowerField B)),
      P.map positiveRawEmbedding = (rdH σ).Q.submatrix (strideWindow hh) (strideWindow hh) ∧
      HasClearedLiveMatrix (markedCapRawEval B) β P V ∧
      ((V = 0 ∧ (rdH σ).Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last B) ≠
          -(noTailTopEval B (X - C β))⁻¹) ∨
        (V 0 (Fin.last B) = -1 ∧
          (rdH σ).Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last B) =
            -(noTailTopEval B (X - C β))⁻¹ ∧
          ∃ (r : ℕ) (E : BetaDiagram (r + 1))
            (Pole : ConnectedMarkedPole (w := B) E
              (liveCapGaugeResidue β (capH σ).lowerInverse (capH σ).no_zero) β P),
            (∀ x : Fin (B + 1),
              (strideWindow hh x ∈ Set.range
                  (wholeProperRows (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
                (x.val : ℤ) ∈ Set.range E.row) ∧
              (strideWindow hh x ∈ Set.range
                  (wholeProperCols (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
                (x.val : ℤ) ∈ Set.range E.col)) ∧
            noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
              noTailTopEval B (X - C β))) := by
    intro σ
    obtain ⟨P, V, hP, hV, hd⟩ := tts_offset_head_read (rdH σ) hB h₀ hh (cutsH σ).1 (cutsH σ).2.1
      (cutsH σ).2.2 (capH σ) β
    refine ⟨P, V, hP, hV, ?_⟩
    rcases hd with ⟨hV0, hne⟩ | ⟨hV1, hcor, r, E, hE, hPole, hmon, -⟩
    · exact Or.inl ⟨hV0, hne⟩
    · obtain ⟨Pole⟩ := hPole
      exact Or.inr ⟨hV1, hcor, r, E, Pole, hE, hmon Pole.normalized Pole.connected⟩
  choose Pm Vm hPm hVm hdm' using hdm
  have hPsum : Pm false + Pm true = Fs := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change (Pm false + Pm true).map positiveRawEmbedding = Fs.map positiveRawEmbedding
    rw [Matrix.map_add _ (fun a b => map_add _ a b), hPm false, hPm true, hsum]
  have hVsum : Vm false + Vm true = -T := by
    have h1 := cleared_live_matrix_add (markedCapRawEval B) β (hVm false) (hVm true)
    rw [hPsum] at h1
    exact cleared_live_matrix_unique (markedCapRawEval B) (marked_cap_raw_eval_injective hB) β h1
      hFs
  have hcorner : Vm false 0 (Fin.last B) + Vm true 0 (Fin.last B) = -1 := by
    have := congrArg (fun A : Matrix (Fin (B + 1)) (Fin (B + 1)) (markedCapLowerField B) =>
      A 0 (Fin.last B)) hVsum
    simpa only [Matrix.add_apply, Matrix.neg_apply, hT00] using this
  have hocc : ∃ ρ : Bool, Vm ρ 0 (Fin.last B) = -1 ∧ Vm (!ρ) = 0 := by
    rcases hdm' false with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rcases hdm' true with ⟨ht, -⟩ | ⟨ht, -⟩
    · exfalso
      rw [hf, ht] at hcorner
      simp at hcorner
    · exact ⟨true, ht, hf⟩
    · exact ⟨false, hf, ht⟩
    · exfalso
      rw [hf, ht] at hcorner
      have : (1 : markedCapLowerField B) = 0 := by linear_combination -hcorner
      exact one_ne_zero this
  obtain ⟨ρ, hρc, hρ0⟩ := hocc
  have hother := hdm' (!ρ)
  have hocc' := hdm' ρ
  rcases hocc' with ⟨hV0, -⟩ | ⟨-, hcor, r, E, Pole, hE, hmon⟩
  · exfalso
    rw [hV0] at hρc
    simp at hρc
  have hne : (rdH (!ρ)).Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last B) ≠
      -(noTailTopEval B (X - C β))⁻¹ := by
    rcases hother with ⟨-, hne⟩ | ⟨hv, -⟩
    · exact hne
    · exfalso
      rw [hρ0] at hv
      simp at hv
  have hZ : HasClearedLiveMatrix (markedCapRawEval B) β (Pm (!ρ)) 0 := hρ0 ▸ hVm (!ρ)
  have hFs' : HasClearedLiveMatrix (markedCapRawEval B) β Fs (-Pole.tensor) := by
    have h := cleared_live_matrix_add_zero (markedCapRawEval B) β Pole.residue hZ
    have hs : Pm ρ + Pm (!ρ) = Fs := by
      rw [← hPsum]
      cases ρ
      · rfl
      · exact add_comm _ _
    rw [hs] at h
    exact h
  have hT : Pole.tensor = T :=
    neg_injective (cleared_live_matrix_unique (markedCapRawEval B)
      (marked_cap_raw_eval_injective hB) β hFs' hFs)
  exact ⟨ρ, Pm ρ, r, E, Pole, hPm ρ, hE, hmon, hcor, hT, hne⟩


/-- **Exactly one reading is occupied at a root carried by one source occurrence.** -/
theorem tts_one_occupied {N B a : ℕ} (hB : 0 < B) (h₀ : 0 + (B + 1) ≤ N + 1)
    (hh : a + (B + 1) ≤ N + 1) (rdH : Bool → NoTailRead N)
    (cutsH : ∀ σ, HasPhysicalSquareCutBefore (rdH σ).diagram (B + 1) ∧
      HasPhysicalSquareCutBefore (rdH σ).diagram a ∧
      HasPhysicalSquareCutBefore (rdH σ).diagram (a + (B + 1)))
    (capH : ∀ σ, OneTailActualCap (rdH σ).diagram B) (β : markedCapLowerField B)
    (S : PowerSeries (markedCapLowerField B)) (hS0 : PowerSeries.constantCoeff S = 1)
    (Fs : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField)
    (hFs : HasClearedLiveMatrix (markedCapRawEval B) β Fs (-coframeTensor B 1 S))
    (hsum : Fs.map positiveRawEmbedding =
      (rdH false).Q.submatrix (strideWindow hh) (strideWindow hh) +
        (rdH true).Q.submatrix (strideWindow hh) (strideWindow hh)) :
    ∃ (ρ : Bool) (P : Matrix (Fin (B + 1)) (Fin (B + 1)) PhysicalCoframeField) (r : ℕ)
      (E : BetaDiagram (r + 1))
      (Pole : ConnectedMarkedPole (w := B) E
        (liveCapGaugeResidue β (capH ρ).lowerInverse (capH ρ).no_zero) β P),
      P.map positiveRawEmbedding = (rdH ρ).Q.submatrix (strideWindow hh) (strideWindow hh) ∧
      (∀ x : Fin (B + 1),
        (strideWindow hh x ∈ Set.range
            (wholeProperRows (cellProfile (rdH ρ).diagram).2 (rdH ρ).top) ↔
          (x.val : ℤ) ∈ Set.range E.row) ∧
        (strideWindow hh x ∈ Set.range
            (wholeProperCols (cellProfile (rdH ρ).diagram).2 (rdH ρ).top) ↔
          (x.val : ℤ) ∈ Set.range E.col)) ∧
      noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
        noTailTopEval B (X - C β) ∧
      (rdH ρ).Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last B) =
        -(noTailTopEval B (X - C β))⁻¹ ∧
      Pole.tensor = coframeTensor B 1 S ∧
      (rdH (!ρ)).Q.submatrix (strideWindow hh) (strideWindow hh) 0 (Fin.last B) ≠
        -(noTailTopEval B (X - C β))⁻¹ := by
  have hT00 : coframeTensor B (1 : PowerSeries (markedCapLowerField B)) S 0 (Fin.last B) = 1 := by
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
      PowerSeries.coeff_one, hS0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact tts_one_occupied_tensor hB h₀ hh rdH cutsH capH β _ hT00 Fs hFs hsum

end DistinctOcc

end SkewRestorationBash
