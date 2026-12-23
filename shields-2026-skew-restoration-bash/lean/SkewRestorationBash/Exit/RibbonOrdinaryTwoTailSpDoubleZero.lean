/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadRead

/-!
# A double-zero pin returns the head of an asymmetric pin

At a pin where both source heads are occupied at the root of the spanning zero board, the two mate
heads are occupied there too.  At the two asymmetric pins each reading has one occupied head.  The
four occupied heads are connected, in the gauge of the cap of the reading, and the sum of the pair
at the double-zero pin is the sum of the two occupied heads at the asymmetric pins, with the two live
references regular.  The connected-zero clause of the original reading then returns the board of each
mate head at the double-zero pin as that of the occupied head of the same reading at the asymmetric
pin (`ordinary_spanning_zero_heads_of_original_gap`).
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField)

section DoubleZero

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding

/-- **The window of a double-zero pin has the flags of an asymmetric pin.**  The two readings of the
mate and of the source are given with their actual caps.  At the pin `j` both source heads have the
corner of the zero board; at `q₀` the forward mate head and at `q₁` the turned mate head have it, and
the other head of each of these two pins has the live corner.  If the two source sums at `q₀` and
`q₁` agree, and the sum at `j` plus the live references is the sum at `q₀` plus the sum at `q₁`,
then the forward window at `j` has the flags of the forward window at `q₀`. -/
theorem tts_double_zero_core {N M p : ℕ} (rdH rdF : Bool → NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cH : ∀ σ, OrdinaryRibbonGridCuts (rdH σ).diagram M p w)
    (cF : ∀ σ, OrdinaryRibbonGridCuts (rdF σ).diagram M p w)
    (capH : ∀ σ, OneTailActualCap (rdH σ).diagram w) (capF : ∀ σ, OneTailActualCap (rdF σ).diagram w)
    (αZ : Low) (live : CohField)
    (hne : -(noTailTopEval w (X - C αZ))⁻¹ ≠ live)
    (hJ : ∀ k, 0 < k → k < M → k * p + (w + 1) ≤ N + 1)
    (hpair : ∀ k, 0 < k → k < M →
      oneTailBand (rdH false) p w k + oneTailBand (rdH true) p w k =
        oneTailBand (rdF false) p w k + oneTailBand (rdF true) p w k)
    {j q₀ q₁ : ℕ} (hj : 0 < j) (hjM : j < M) (hq₀ : 0 < q₀) (hq₀M : q₀ < M)
    (hq₁ : 0 < q₁) (hq₁M : q₁ < M)
    (hsf : oneTailBand (rdF false) p w j 0 (Fin.last w) = -(noTailTopEval w (X - C αZ))⁻¹)
    (hst : oneTailBand (rdF true) p w j 0 (Fin.last w) = -(noTailTopEval w (X - C αZ))⁻¹)
    (hc₀ : oneTailBand (rdH false) p w q₀ 0 (Fin.last w) = -(noTailTopEval w (X - C αZ))⁻¹)
    (hc₁ : oneTailBand (rdH true) p w q₁ 0 (Fin.last w) = -(noTailTopEval w (X - C αZ))⁻¹)
    (hl₁ : oneTailBand (rdH false) p w q₁ 0 (Fin.last w) = live)
    (hl₀ : oneTailBand (rdH true) p w q₀ 0 (Fin.last w) = live)
    (hE1 : oneTailBand (rdF false) p w q₀ + oneTailBand (rdF true) p w q₀ =
      oneTailBand (rdF false) p w q₁ + oneTailBand (rdF true) p w q₁)
    (hE2 : oneTailBand (rdF false) p w j + oneTailBand (rdF true) p w j +
        (oneTailBand (rdH false) p w q₁ + oneTailBand (rdH true) p w q₀) =
      (oneTailBand (rdF false) p w q₀ + oneTailBand (rdF true) p w q₀) +
        (oneTailBand (rdF false) p w q₁ + oneTailBand (rdF true) p w q₁)) :
    ∀ x : Seat,
      (strideWindow (hJ j hj hjM) x ∈ Set.range
          (wholeProperRows (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
        strideWindow (hJ q₀ hq₀ hq₀M) x ∈ Set.range
          (wholeProperRows (cellProfile (rdH false).diagram).2 (rdH false).top)) ∧
      (strideWindow (hJ j hj hjM) x ∈ Set.range
          (wholeProperCols (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
        strideWindow (hJ q₀ hq₀ hq₀M) x ∈ Set.range
          (wholeProperCols (cellProfile (rdH false).diagram).2 (rdH false).top)) := by
  -- the heads at the double-zero pin, both readings, mate and source
  obtain ⟨Pf, Vf, hPf, hVf, dVf⟩ := tts_head_read (rdH false) hN hw hp (cH false) hj hjM
    (capH false) αZ (hJ j hj hjM)
  obtain ⟨Pt, Vt, hPt, hVt, dVt⟩ := tts_head_read (rdH true) hN hw hp (cH true) hj hjM
    (capH true) αZ (hJ j hj hjM)
  obtain ⟨Sf, Wf, hSf, hWf, dWf⟩ := tts_head_read (rdF false) hN hw hp (cF false) hj hjM
    (capF false) αZ (hJ j hj hjM)
  obtain ⟨St, Wt, hSt, hWt, dWt⟩ := tts_head_read (rdF true) hN hw hp (cF true) hj hjM
    (capF true) αZ (hJ j hj hjM)
  -- the occupied heads at the asymmetric pins and the regular live heads
  obtain ⟨P0, V0, hP0, hV0, d0⟩ := tts_head_read (rdH false) hN hw hp (cH false) hq₀ hq₀M
    (capH false) αZ (hJ q₀ hq₀ hq₀M)
  obtain ⟨P1, V1, hP1, hV1, d1⟩ := tts_head_read (rdH true) hN hw hp (cH true) hq₁ hq₁M
    (capH true) αZ (hJ q₁ hq₁ hq₁M)
  obtain ⟨R1, U1, hR1, hU1, e1⟩ := tts_head_read (rdH false) hN hw hp (cH false) hq₁ hq₁M
    (capH false) αZ (hJ q₁ hq₁ hq₁M)
  obtain ⟨R0, U0, hR0, hU0, e0⟩ := tts_head_read (rdH true) hN hw hp (cH true) hq₀ hq₀M
    (capH true) αZ (hJ q₀ hq₀ hq₀M)
  -- the heads at the double-zero pin are all occupied
  have hsum : Pf + Pt = Sf + St := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change (Pf + Pt).map positiveRawEmbedding = (Sf + St).map positiveRawEmbedding
    rw [Matrix.map_add _ (fun a b => map_add _ a b), Matrix.map_add _ (fun a b => map_add _ a b),
      hPf, hPt, hSf, hSt]
    exact hpair j hj hjM
  have wf_ne : Wf ≠ 0 := by
    rcases dWf with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd hsf h
    · intro hz; rw [hz] at h; simp at h
  have wt_ne : Wt ≠ 0 := by
    rcases dWt with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd hst h
    · intro hz; rw [hz] at h; simp at h
  have cls (V : Matrix Seat Seat Low) (c : CohField) (P : Prop)
      (d : (V = 0 ∧ c ≠ -(noTailTopEval w (X - C αZ))⁻¹) ∨
        (V 0 (Fin.last w) = -1 ∧ c = -(noTailTopEval w (X - C αZ))⁻¹ ∧ P)) :
      V = 0 ∨ V 0 (Fin.last w) = -1 := by
    rcases d with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hcount := tts_occupied_count Vf Vt Wf Wt αZ hw hsum hVf hVt hWf hWt
    (cls _ _ _ dVf) (cls _ _ _ dVt) (cls _ _ _ dWf) (cls _ _ _ dWt)
  simp only [wf_ne, wt_ne, if_false] at hcount
  have hle (V : Matrix Seat Seat Low) : (if V = 0 then 0 else 1 : ℕ) ≤ 1 := by
    split_ifs <;> simp
  have vf_ne : Vf ≠ 0 := fun h => by
    have := hle Vt
    rw [if_pos h] at hcount
    omega
  have vt_ne : Vt ≠ 0 := fun h => by
    have := hle Vf
    rw [if_pos h] at hcount
    omega
  -- connected reads
  obtain ⟨rf, Ef, hEf, ⟨Pole_f⟩⟩ : ∃ (r : ℕ) (E : BetaDiagram (r + 1)),
      (∀ x : Seat, (strideWindow (hJ j hj hjM) x ∈ Set.range
          (wholeProperRows (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
        (strideWindow (hJ j hj hjM) x ∈ Set.range
          (wholeProperCols (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
        (x.val : ℤ) ∈ Set.range E.col)) ∧
      Nonempty (ConnectedMarkedPole (w := w) E
        (liveCapGaugeResidue αZ (capH false).lowerInverse (capH false).no_zero) αZ Pf) := by
    rcases dVf with ⟨h, -⟩ | ⟨-, -, r, E, hE, hP⟩
    · exact absurd h vf_ne
    · exact ⟨r, E, hE, hP⟩
  obtain ⟨rt, Et, hEt, ⟨Pole_t⟩⟩ : ∃ (r : ℕ) (E : BetaDiagram (r + 1)),
      (∀ x : Seat, (strideWindow (hJ j hj hjM) x ∈ Set.range
          (wholeProperRows (cellProfile (rdH true).diagram).2 (rdH true).top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
        (strideWindow (hJ j hj hjM) x ∈ Set.range
          (wholeProperCols (cellProfile (rdH true).diagram).2 (rdH true).top) ↔
        (x.val : ℤ) ∈ Set.range E.col)) ∧
      Nonempty (ConnectedMarkedPole (w := w) E
        (liveCapGaugeResidue αZ (capH true).lowerInverse (capH true).no_zero) αZ Pt) := by
    rcases dVt with ⟨h, -⟩ | ⟨-, -, r, E, hE, hP⟩
    · exact absurd h vt_ne
    · exact ⟨r, E, hE, hP⟩
  obtain ⟨r0, E0, hE0, ⟨Pole_0⟩⟩ : ∃ (r : ℕ) (E : BetaDiagram (r + 1)),
      (∀ x : Seat, (strideWindow (hJ q₀ hq₀ hq₀M) x ∈ Set.range
          (wholeProperRows (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
        (strideWindow (hJ q₀ hq₀ hq₀M) x ∈ Set.range
          (wholeProperCols (cellProfile (rdH false).diagram).2 (rdH false).top) ↔
        (x.val : ℤ) ∈ Set.range E.col)) ∧
      Nonempty (ConnectedMarkedPole (w := w) E
        (liveCapGaugeResidue αZ (capH false).lowerInverse (capH false).no_zero) αZ P0) := by
    rcases d0 with ⟨-, h⟩ | ⟨-, -, r, E, hE, hP⟩
    · exact absurd hc₀ h
    · exact ⟨r, E, hE, hP⟩
  obtain ⟨r1, E1, hE1', ⟨Pole_1⟩⟩ : ∃ (r : ℕ) (E : BetaDiagram (r + 1)),
      (∀ x : Seat, (strideWindow (hJ q₁ hq₁ hq₁M) x ∈ Set.range
          (wholeProperRows (cellProfile (rdH true).diagram).2 (rdH true).top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
        (strideWindow (hJ q₁ hq₁ hq₁M) x ∈ Set.range
          (wholeProperCols (cellProfile (rdH true).diagram).2 (rdH true).top) ↔
        (x.val : ℤ) ∈ Set.range E.col)) ∧
      Nonempty (ConnectedMarkedPole (w := w) E
        (liveCapGaugeResidue αZ (capH true).lowerInverse (capH true).no_zero) αZ P1) := by
    rcases d1 with ⟨-, h⟩ | ⟨-, -, r, E, hE, hP⟩
    · exact absurd hc₁ h
    · exact ⟨r, E, hE, hP⟩
  -- the live references are regular
  have hRreg : HasClearedLiveMatrix (markedCapRawEval w) αZ R1 0 := by
    rcases e1 with ⟨h, -⟩ | ⟨-, h, -⟩
    · rw [h] at hU1; exact hU1
    · exact absurd (hl₁.symm.trans h) (Ne.symm hne)
  have hR0reg : HasClearedLiveMatrix (markedCapRawEval w) αZ R0 0 := by
    rcases e0 with ⟨h, -⟩ | ⟨-, h, -⟩
    · rw [h] at hU0; exact hU0
    · exact absurd (hl₀.symm.trans h) (Ne.symm hne)
  -- the pair and the gap
  have h0 := hpair q₀ hq₀ hq₀M
  have h1 := hpair q₁ hq₁ hq₁M
  have h2 := hpair j hj hjM
  have hPair : Pf + Pt = P0 + P1 := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change (Pf + Pt).map positiveRawEmbedding = (P0 + P1).map positiveRawEmbedding
    rw [Matrix.map_add _ (fun a b => map_add _ a b), Matrix.map_add _ (fun a b => map_add _ a b),
      hPf, hPt, hP0, hP1]
    have h3 := hE2
    rw [← h0, ← h1, ← h2] at h3
    have h4 : oneTailBand (rdH false) p w j + oneTailBand (rdH true) p w j +
        (oneTailBand (rdH false) p w q₁ + oneTailBand (rdH true) p w q₀) =
        (oneTailBand (rdH false) p w q₀ + oneTailBand (rdH true) p w q₁) +
        (oneTailBand (rdH false) p w q₁ + oneTailBand (rdH true) p w q₀) := by
      rw [h3]; abel
    exact add_right_cancel h4
  have hGap : R1 - P0 = R0 - P1 := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change (R1 - P0).map positiveRawEmbedding = (R0 - P1).map positiveRawEmbedding
    rw [Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_sub _ (fun a b => map_sub _ a b),
      hR1, hP0, hR0, hP1]
    have h5 := hE1
    rw [← h0, ← h1] at h5
    rw [sub_eq_sub_iff_add_eq_add]
    rw [add_comm (oneTailBand (rdH true) p w q₀)]
    exact h5.symm
  have hg0 := tts_cap_gauge_one (capH false) αZ
  have hg1 := tts_cap_gauge_one (capH true) αZ
  obtain ⟨⟨hr0, hE0eq⟩, -⟩ := ordinary_spanning_zero_heads_of_original_gap hg0 hg1 Pole_f Pole_t
    Pole_0 Pole_1 hPair hGap hRreg hR0reg hw
  subst hr0
  have hEeq : Ef = E0 := eq_of_heq hE0eq
  intro x
  refine ⟨?_, ?_⟩
  · rw [(hEf x).1, (hE0 x).1, hEeq]
  · rw [(hEf x).2, (hE0 x).2, hEeq]

end DoubleZero

end SkewRestorationBash
