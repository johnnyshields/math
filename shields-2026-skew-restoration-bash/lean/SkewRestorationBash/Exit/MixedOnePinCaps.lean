/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedOneGauge
import SkewRestorationBash.Exit.MixedLiveCapReturn
import SkewRestorationBash.Exit.MixedPinNativeAssembly
import SkewRestorationBash.Exit.MixedAllLivePinData

/-!
# The caps of the mate at a live pin whose reflection is non-live

At a pin `j` whose forward source window is live and whose reflected pin `span D - j` is non-live,
the live root carries a pole in the forward source window only (the turned source window is
regular there), so the sum of the two mate windows has the residue of one occurrence.  Exactly one
reading `ρ` of the mate is occupied at the root, with a connected board `E`; the other reading is
regular.  The other cap is calibrated by the half-turn of `E` (`mixed_live_caps_of_residue` with
the one-occurrence branch).  `MixedLivePinCapsOne` is the pin-level conclusion.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)
open SkewRibbonPeriod (betaX betaY)

section OnePin

/-- The two coframes of the cell diagram of a normalized connected beta diagram. -/
theorem mixed_cells_coframes {r : ℕ} (G : BetaDiagram (r + 1)) (hn : SkewCoframeRigidity.IsNorm G)
    (hc : G.Connected) :
    cellPhysicalCoframe (connectedBetaProfile G hn hc).cells = physicalCoframe G ∧
      cellPhysicalCoframe (rotate (connectedBetaProfile G hn hc).cells) =
        physicalCoframe G.rotation := by
  have hV : IsConnectedSkew (connectedBetaProfile G hn hc).cells :=
    (connectedBetaProfile G hn hc).isConnectedSkew_cells
  refine ⟨?_, ?_⟩
  · unfold cellPhysicalCoframe
    rw [SkewGluing.cellProfile_cells, placed_profile_beta_eq G hn hc]
  · unfold cellPhysicalCoframe
    rw [SkewGluing.cellProfile_rotate hV, SkewGluing.cellProfile_cells]
    change physicalCoframe (profileBetaDiagram (connectedBetaProfile G hn hc).rotate) = _
    rw [profileBetaDiagram_rotate, placed_profile_beta_eq G hn hc]

/-- The half-turn of the half-turn has the coframe of the diagram. -/
theorem mixed_cp_rotate_rotate {V : Diagram} (hV : IsConnectedSkew V) :
    cellPhysicalCoframe (rotate (rotate V)) = cellPhysicalCoframe V := by
  unfold cellPhysicalCoframe
  rw [SkewGluing.cellProfile_rotate (isConnectedSkew_rotate hV), SkewGluing.cellProfile_rotate hV]
  change physicalCoframe (profileBetaDiagram (cellProfile V).2.rotate.rotate) = _
  rw [profileBetaDiagram_rotate, profileBetaDiagram_rotate, BetaDiagram.rotation_rotation]

/-- The root of the monic of a profile is the root of the top quotient of its board. -/
theorem mixed_top_quotient_of_monic {w r : ℕ} (P : Profile r) (α : markedCapLowerField w)
    (h : noTailTopEval w (X - C α) = noTailPanelMonic P) :
    SkewCoframeRigidity.Coframe.topQuotientOf physicalCoframeLetters (profileBetaDiagram P) =
      physicalCoframeLetters w - algebraMap (markedCapLowerField w) PhysicalCoframeField α := by
  apply positiveRawEmbedding.injective
  rw [ordinary_one_tail_original_monic_physical, ← h]
  change positiveRawEmbedding (markedCapRawEval w (X - C α)) = _
  exact congrArg positiveRawEmbedding (by
    rw [map_sub]
    exact (congrArg₂ (· - ·) (Polynomial.aeval_X _) (Polynomial.aeval_C _ _)))

/-- **The words of a window and the dictionary of its pole board.**  A window of a read at the
offset `a > 0` whose flags are those of a normalized connected board `E` of span `B` has the words
of the cell diagram of `E`, and the board has the row and column dictionary of that diagram. -/
theorem mixed_pole_board_words {N a B r : ℕ} (D : NoTailRead N) (hD : IsConnectedSkew D.diagram)
    (ha : 0 < a) (hh : a + (B + 1) ≤ N + 1) (E : BetaDiagram (r + 1))
    (hn : SkewCoframeRigidity.IsNorm E) (hc : E.Connected)
    (hEw : SkewCoframeRigidity.Coframe.span E = B)
    (hE : ∀ x : Fin (B + 1),
      (strideWindow hh x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
      (strideWindow hh x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.col)) :
    IsConnectedSkew (connectedBetaProfile E hn hc).cells ∧
      SkewGluing.span (connectedBetaProfile E hn hc).cells = B ∧
    (∀ k : ℕ, k ≤ B →
      Xw D.diagram ((a + k : ℕ) : ℤ) = Xw (connectedBetaProfile E hn hc).cells (k : ℤ) ∧
        Yw D.diagram ((a + k : ℕ) : ℤ) = Yw (connectedBetaProfile E hn hc).cells (k : ℤ)) ∧
    (∀ x : ℕ, x ∈ insert B (rowSet E) ↔
      (x : ℤ) ∈ betaX (connectedBetaProfile E hn hc).cells) ∧
    (∀ y : ℕ, y ∈ insert 0 (colSet E) ↔
      (y : ℤ) ∈ betaY (connectedBetaProfile E hn hc).cells) := by
  classical
  let Pr := connectedBetaProfile E hn hc
  have hVc : IsConnectedSkew Pr.cells := Pr.isConnectedSkew_cells
  have hPr := placed_profile_beta_eq E hn hc
  have hVspan : SkewGluing.span Pr.cells = B := by
    rw [← profileBetaDiagram_span, hPr]
    exact hEw
  have hPx : Pr.xi = E.row := congrArg BetaDiagram.row hPr
  have hPz : Pr.zeta = E.col := congrArg BetaDiagram.col hPr
  have hbX : ∀ z : ℤ, z ∈ betaX Pr.cells ↔ z ∈ Set.range E.row := by
    intro z
    unfold SkewRibbonPeriod.betaX
    rw [SkewGluing.cellProfile_cells, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, hPx]
    exact Iff.rfl
  have hbY : ∀ z : ℤ, z ∈ betaY Pr.cells ↔ z ∈ Set.range E.col := by
    intro z
    unfold SkewRibbonPeriod.betaY
    rw [SkewGluing.cellProfile_cells, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, hPz]
    exact Iff.rfl
  have hwin : ∀ x : Fin (B + 1),
      (strideWindow hh x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        Xw D.diagram ((a + x.val : ℕ) : ℤ) = 1) ∧
      (strideWindow hh x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        Yw D.diagram ((a + x.val : ℕ) : ℤ) = 1) := fun x =>
    tts_window_word_iff D hD hh x (by omega)
  have hspD : (SkewGluing.span D.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  refine ⟨hVc, hVspan, fun k hk => ?_, fun x => ?_, fun y => ?_⟩
  · let x : Fin (B + 1) := ⟨k, by omega⟩
    have hle : ((a + k : ℕ) : ℤ) ≤ (SkewGluing.span D.diagram : ℤ) := by
      rw [hspD]; push_cast; omega
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
    have hkB : (k : ℤ) ≤ (SkewGluing.span Pr.cells : ℤ) := by rw [hVspan]; exact_mod_cast hk
    refine ⟨tts_wordX_eq hVc hk0 hkB (Xw_bit hD (by positivity) hle) ?_,
      tts_wordY_eq hVc hk0 hkB (Yw_bit hD (by positivity) hle) ?_⟩
    · rw [hbX]
      exact (hwin x).1.symm.trans (hE x).1
    · rw [hbY]
      exact (hwin x).2.symm.trans (hE x).2
  · rw [hbX, SkewCoframeRigidity.Coframe.mem_range_row E hn, Finset.mem_insert, hEw]
    constructor
    · rintro (h | h)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr ⟨x, h, rfl⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by have : x = i := by exact_mod_cast h
                         rw [this]; exact hi)
  · rw [hbY, SkewCoframeRigidity.Coframe.mem_range_col E hn, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr ⟨y, h, rfl⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by have : y = i := by exact_mod_cast h
                         rw [this]; exact hi)

/-- **The pin-level conclusion at a live pin whose reflected pin is non-live.**  Reading `ρ` of the
mate is occupied at the root of the mark at the pin `j`, with a connected board `E ρ` that is the
cell diagram `U` of the mark's Schur function with the words of the window; the board of the
other reading is its half-turn, and the caps have the shape of the live pin. -/
def MixedLivePinCapsOne (W Hf : Diagram) (w p : ℕ) (Cc rc : Bool → Finset ℕ) (j : ℕ) : Prop :=
  ∃ (ρ : Bool) (E : Bool → SkewCofactorIndependence.BetaDiagram ((cellProfile W).1 + 1))
    (U : Diagram), IsConnectedSkew U ∧ SkewGluing.span U = w ∧ cellSchur U = cellSchur W ∧
    (∀ k : ℕ, k ≤ w →
      Xw (if ρ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
        Yw (if ρ then rotate Hf else Hf) ((j * p + k : ℕ) : ℤ) = Yw U (k : ℤ)) ∧
    (∀ σ, (E σ).Connected) ∧ (∀ σ, SkewCoframeRigidity.Coframe.span (E σ) = w) ∧
    E (!ρ) = (E ρ).rotation ∧
    ((∀ x : ℕ, x ∈ insert w (rowSet (E ρ)) ↔ (x : ℤ) ∈ betaX U) ∧
      (∀ y : ℕ, y ∈ insert 0 (colSet (E ρ)) ↔ (y : ℤ) ∈ betaY U)) ∧
    ∃ τ : Bool,
      (Cc τ = colSet (E τ) ∧ ∃ a ∈ insert w (rowSet (E τ)), a ∉ rc τ ∧
        rc τ = (insert w (rowSet (E τ))).erase a) ∧
      (∃ u, u ∉ colSet (E (!τ)) ∧ Cc (!τ) = insert u (colSet (E (!τ))) ∧
        rc (!τ) = insert w (rowSet (E (!τ))))

set_option maxHeartbeats 6400000 in
-- The source residue, both mate heads, the occupied reading and the caps are assembled here.
/-- **The pin-level data at a live pin whose reflected pin is non-live.** -/
theorem mixed_live_pin_caps_one {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hbitr : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = false) :
    MixedLivePinCapsOne χ.ω.W H χ.ω.width χ.ω.period.toNat
      (fun σ => mixedCapCols (mixedCalibratedRead H σ) χ.ω.width)
      (fun σ => mixedCapRows (mixedCalibratedRead H σ) χ.ω.width) j := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := hSF
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hspF
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := tts_band_bound hN' hpw hjM
  have hspW : span χ.ω.W = χ.ω.width := rfl
  have hMpos : 0 < span χ.D := by omega
  have hQ : (cellProfile χ.ω.W).2.xi 0 = (χ.ω.width : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hWc]; rfl
  obtain ⟨α, hα⟩ : ∃ α : markedCapLowerField χ.ω.width,
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 :=
    ⟨_, (ordinary_no_tail_intrinsic_anchor (cellProfile χ.ω.W).2 hQ hw0).2⟩
  have hcapF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hMpos
  have hcapFr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hMpos
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 hMpos
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 hMpos
  have hjc : ∀ (G : Diagram) (cG : OrdinaryRibbonGridCuts G (span χ.D) χ.ω.period.toNat
      χ.ω.width) (hc0 : HasPhysicalSquareCutBefore G (χ.ω.width + 1)),
      TtsPinCuts G χ.ω.period.toNat χ.ω.width j := fun G cG hc0 =>
    ⟨hc0, cG.1 j hj hjM.le, by simpa only [Nat.add_assoc] using cG.2 j hjM⟩
  -- the forward source window at the live pin carries the pole of the mark
  have hbitW : ∀ k : ℕ, k ≤ χ.ω.width → Xw χ.ω.W k = 0 ∨ Xw χ.ω.W k = 1 := fun k hk =>
    Xw_bit hWc (by positivity) (by rw [hspW]; exact_mod_cast hk)
  obtain ⟨β, Ps, r₀, l₀, hβ, hPs, hrl, hress⟩ := tts_source_window_tensor
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) hF hN' hw0 hpw hj hjM
    (hjc _ cF hcapF) (OneTailActualCap.ofCut _ χ.ω.width hcapF) hWc hspW
    (fun k hk => mixed_live_window_words hχ hW hc hI hph hF hspF hj hjM hbit hk)
    (fun x h1 h2 h => by
      have hcw := (mixed_live_cap_words hχ hW hc hph rfl h2).1
      have hww := (mixed_live_window_words hχ hW hc hI hph hF hspF hj hjM hbit h2).1
      change Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1
      change Xw (χ.ω.compose χ.D) (x : ℤ) = 1 at h
      rw [hww]
      rw [hcw] at h
      have hb := hbitW x h2
      by_cases hxs : (x : ℤ) = s
      · rw [ite_eq_left hxs] at h
        omega
      · rw [ite_eq_right hxs] at h
        omega)
    (fun y h1 h2 h => by
      have hcw := (mixed_live_cap_words hχ hW hc hph rfl h2).2
      have hww := (mixed_live_window_words hχ hW hc hI hph hF hspF hj hjM hbit h2).2
      change Yw (χ.ω.compose χ.D) (y : ℤ) = 1
      change Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 at h
      rw [hww] at h
      rw [hcw]
      exact h)
  have hinjT : Function.Injective (noTailTopEval χ.ω.width) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw0)
  have hβα : β = α := by
    have h := hinjT (hβ.trans hα.symm)
    have h' := sub_right_injective h
    exact (Polynomial.C_injective h'.symm).symm
  subst hβα
  -- the turned source window at the pin is regular
  obtain ⟨Pt0, hPt0, hZt⟩ := mixed_source_nonlive_turned_regular hχ hW hc hI hph hF hNF hj hjM
    hbitr β hα hJ
  let S : PowerSeries (markedCapLowerField χ.ω.width) := r₀ * l₀
  have hS0 : PowerSeries.constantCoeff S = 1 := by
    apply (algebraMap (markedCapLowerField χ.ω.width) PhysicalCoframeField).injective
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hrl 0 (Nat.zero_le _), map_one]
    simp
  let Fpair : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField := Ps + Pt0
  have hFres : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) β Fpair
      (-coframeTensor χ.ω.width 1 S) :=
    cleared_live_matrix_add_zero (markedCapRawEval χ.ω.width) β hress hZt
  let rdS := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let rdH := oneTailOriginalRead H hH hNH
  have hband := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw hjM
  have hFmap : Fpair.map positiveRawEmbedding =
      (rdH false).Q.submatrix (strideWindow hJ) (strideWindow hJ) +
        (rdH true).Q.submatrix (strideWindow hJ) (strideWindow hJ) := by
    change (Ps + Pt0).map positiveRawEmbedding = _
    rw [Matrix.map_add _ (fun a b => map_add _ a b), hPs, hPt0, tts_band_eq (rdS false) hJ]
    dsimp only at hband
    rw [tts_band_eq (rdH false) hJ, tts_band_eq (rdH true) hJ, tts_band_eq (rdS false) hJ,
      tts_band_eq (rdS true) hJ] at hband
    exact hband.symm
  let mate : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) χ.ω.width
    | false => OneTailActualCap.ofCut H χ.ω.width hcapH
    | true => OneTailActualCap.ofCut (rotate H) χ.ω.width hcapHr
  have h₀ : 0 + (χ.ω.width + 1) ≤ N + 1 := by omega
  have hdm : ∀ σ : Bool, ∃ (P : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      PhysicalCoframeField) (V : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      (markedCapLowerField χ.ω.width)),
      P.map positiveRawEmbedding = (rdH σ).Q.submatrix (strideWindow hJ) (strideWindow hJ) ∧
      HasClearedLiveMatrix (markedCapRawEval χ.ω.width) β P V ∧
      (V = 0 ∨ (V 0 (Fin.last χ.ω.width) = -1 ∧ ∃ (r : ℕ) (E : BetaDiagram (r + 1))
        (Pole : ConnectedMarkedPole (w := χ.ω.width) E
          (liveCapGaugeResidue β (mate σ).lowerInverse (mate σ).no_zero) β P),
        (∀ x : Fin (χ.ω.width + 1),
          (strideWindow hJ x ∈ Set.range
              (wholeProperRows (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
            (x.val : ℤ) ∈ Set.range E.row) ∧
          (strideWindow hJ x ∈ Set.range
              (wholeProperCols (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
            (x.val : ℤ) ∈ Set.range E.col)) ∧
        noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
          noTailTopEval χ.ω.width (X - C β))) := by
    intro σ
    cases σ
    · obtain ⟨P, V, hP, hV, hd⟩ := tts_offset_head_read (rdH false) hw0 h₀ hJ hcapH
        (hjc H cH hcapH).2.1 (by
          have h := (hjc H cH hcapH).2.2
          rw [Nat.add_assoc] at h
          exact h)
        (mate false) β
      refine ⟨P, V, hP, hV, ?_⟩
      rcases hd with ⟨hV0, -⟩ | ⟨hV1, -, r, E, hE, hPole, hmon, -⟩
      · exact Or.inl hV0
      · obtain ⟨Pole⟩ := hPole
        exact Or.inr ⟨hV1, r, E, Pole, hE, hmon Pole.normalized Pole.connected⟩
    · obtain ⟨P, V, hP, hV, hd⟩ := tts_offset_head_read (rdH true) hw0 h₀ hJ hcapHr
        (hjc _ cHr hcapHr).2.1 (by
          have h := (hjc _ cHr hcapHr).2.2
          rw [Nat.add_assoc] at h
          exact h)
        (mate true) β
      refine ⟨P, V, hP, hV, ?_⟩
      rcases hd with ⟨hV0, -⟩ | ⟨hV1, -, r, E, hE, hPole, hmon, -⟩
      · exact Or.inl hV0
      · obtain ⟨Pole⟩ := hPole
        exact Or.inr ⟨hV1, r, E, Pole, hE, hmon Pole.normalized Pole.connected⟩
  choose Pm Vm hPm hVm hdm' using hdm
  have hPsum : Pm false + Pm true = Fpair := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change (Pm false + Pm true).map positiveRawEmbedding = Fpair.map positiveRawEmbedding
    rw [Matrix.map_add _ (fun a b => map_add _ a b), hPm false, hPm true, hFmap]
  have hVsum : Vm false + Vm true = -coframeTensor χ.ω.width 1 S := by
    have h1 := cleared_live_matrix_add (markedCapRawEval χ.ω.width) β (hVm false) (hVm true)
    rw [hPsum] at h1
    exact cleared_live_matrix_unique (markedCapRawEval χ.ω.width)
      (marked_cap_raw_eval_injective hw0) β h1 hFres
  have hT00 : coframeTensor χ.ω.width (1 : PowerSeries (markedCapLowerField χ.ω.width)) S 0
      (Fin.last χ.ω.width) = 1 := by
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
      PowerSeries.coeff_one, hS0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hcorner : Vm false 0 (Fin.last χ.ω.width) + Vm true 0 (Fin.last χ.ω.width) = -1 := by
    have := congrArg (fun A : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      (markedCapLowerField χ.ω.width) => A 0 (Fin.last χ.ω.width)) hVsum
    simpa only [Matrix.add_apply, Matrix.neg_apply, hT00] using this
  have hocc : ∃ ρ : Bool, Vm ρ 0 (Fin.last χ.ω.width) = -1 ∧ Vm (!ρ) = 0 := by
    rcases hdm' false with hf | ⟨hf, -⟩ <;> rcases hdm' true with ht | ⟨ht, -⟩
    · exfalso
      rw [hf, ht] at hcorner
      simp at hcorner
    · exact ⟨true, ht, hf⟩
    · exact ⟨false, hf, ht⟩
    · exfalso
      rw [hf, ht] at hcorner
      have : (1 : markedCapLowerField χ.ω.width) = 0 := by linear_combination -hcorner
      exact one_ne_zero this
  obtain ⟨ρ, hρc, hρ0⟩ := hocc
  obtain ⟨-, r, E, Pole, hE, hmon⟩ := (hdm' ρ).resolve_left (fun h => by
    rw [h] at hρc
    simp at hρc)
  have hZ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) β (Pm (!ρ)) 0 := hρ0 ▸ hVm (!ρ)
  have hrk : r = (cellProfile χ.ω.W).1 :=
    ordinary_rank_eq_of_same_connected_monic _ _ completeIntoCohField
      ordinary_native_complete_eval_injective (hmon.trans hα)
  obtain rfl := hrk
  have hg0 := tts_cap_gauge_one (mate ρ) β
  have hn := Pole.normalized
  have hEc := Pole.connected
  have hEw : SkewCoframeRigidity.Coframe.span E = χ.ω.width := Pole.width
  -- the cell diagram of the occupied board
  obtain ⟨hV0c, hV0w, hV0words, hV0X, hV0Y⟩ := mixed_pole_board_words (rdH ρ)
    (by cases ρ
        · exact hH
        · exact isConnectedSkew_rotate hH)
    (Nat.mul_pos hj (by omega)) hJ E hn hEc hEw hE
  have hmonV : noTailPanelMonic (cellProfile (connectedBetaProfile E hn hEc).cells).2 =
      noTailPanelMonic (cellProfile χ.ω.W).2 := by
    rw [SkewGluing.cellProfile_cells]
    exact hmon.trans hα
  have hschV := ordinary_no_tail_same_monic_schur hV0c hWc hmonV
  obtain ⟨hcf0, hcf1⟩ := mixed_cells_coframes E hn hEc
  -- the branch of one occurrence
  let Eb : Bool → BetaDiagram ((cellProfile χ.ω.W).1 + 1) := fun σ =>
    if σ = ρ then E else E.rotation
  let Rb : Bool → PowerSeries (markedCapLowerField χ.ω.width) := fun σ =>
    if σ = ρ then Pole.right else Pole.left
  have hEbc : ∀ σ, (Eb σ).Connected := fun σ => by
    by_cases h : σ = ρ
    · simp only [Eb, h, ite_true]; exact hEc
    · simp only [Eb, h, ite_false]; exact hEc.rotation
  have hEbw : ∀ σ, SkewCoframeRigidity.Coframe.span (Eb σ) = χ.ω.width := fun σ => by
    by_cases h : σ = ρ
    · simp only [Eb, h, ite_true]; exact hEw
    · simp only [Eb, h, ite_false]
      rw [SkewCoframeRigidity.Coframe.span_rotation]; exact hEw
  have hCoe : ∀ σ (i : Fin (χ.ω.width + 1)), algebraMap (markedCapLowerField χ.ω.width)
      PhysicalCoframeField (PowerSeries.coeff i.val (Rb σ)) =
        (physicalCoframe (Eb σ)).coeff i.val := by
    intro σ i
    by_cases h : σ = ρ
    · simp only [Rb, Eb, h, ite_true]; exact Pole.right_coeff i
    · simp only [Rb, Eb, h, ite_false]; exact Pole.left_coeff i
  have hres : LiveCapResidueBranch (markedCapRawEval χ.ω.width) β Fpair Pm
      (fun σ => liveCapGaugeResidue β (mate σ).lowerInverse (mate σ).no_zero) Rb S := by
    refine .one ρ (Pole.left * (liveCapGaugeResidue β (mate ρ).lowerInverse (mate ρ).no_zero :
      PowerSeries (markedCapLowerField χ.ω.width))) hFres ?_ hZ (tts_input_const Pole hg0)
    have h := Pole.residue
    simpa only [Rb, ite_true] using h
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span hF hNF
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) := xi_zero_of_span hH hNH
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span (isConnectedSkew_rotate hH) (span_rotate.trans hNH)
  have hwN : χ.ω.width < N + 1 := by omega
  have htopW := mixed_top_quotient_of_monic (cellProfile χ.ω.W).2 β hα
  have hαr : noTailTopEval χ.ω.width (X - C β) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hWc (isConnectedSkew_rotate hWc)
      (cellSchur_rotate χ.ω.W).symm)
  have htopWr := mixed_top_quotient_of_monic (cellProfile (rotate χ.ω.W)).2 β hαr
  have hcf0' : ∀ i : Fin (χ.ω.width + 1), algebraMap (markedCapLowerField χ.ω.width)
      PhysicalCoframeField (PowerSeries.coeff i.val Pole.right) =
        (cellPhysicalCoframe (connectedBetaProfile E hn hEc).cells).coeff i.val := fun i => by
    rw [Pole.right_coeff i, hcf0]
  have hcf1' : ∀ i : Fin (χ.ω.width + 1), algebraMap (markedCapLowerField χ.ω.width)
      PhysicalCoframeField (PowerSeries.coeff i.val Pole.left) =
        (cellPhysicalCoframe (rotate (connectedBetaProfile E hn hEc).cells)).coeff i.val :=
    fun i => by rw [Pole.left_coeff i, hcf1]
  have hcaps : ∃ τ : Bool,
      (((mate τ).cols.map Fin.valEmbedding = colSet (Eb τ) ∧
        ∃ a ∈ insert χ.ω.width (rowSet (Eb τ)), a ∉ (mate τ).rows.map Fin.valEmbedding ∧
          (mate τ).rows.map Fin.valEmbedding = (insert χ.ω.width (rowSet (Eb τ))).erase a)) ∧
      (∃ u, u ∉ colSet (Eb (!τ)) ∧
        (mate (!τ)).cols.map Fin.valEmbedding = insert u (colSet (Eb (!τ))) ∧
        (mate (!τ)).rows.map Fin.valEmbedding = insert χ.ω.width (rowSet (Eb (!τ)))) := by
    cases ρ
    · have hRfF : ∀ i : Fin (χ.ω.width + 1), algebraMap (markedCapLowerField χ.ω.width)
          PhysicalCoframeField (PowerSeries.coeff i.val (Rb false)) =
            (cellPhysicalCoframe (connectedBetaProfile E hn hEc).cells).coeff i.val :=
        fun i => by simpa [Rb] using hcf0' i
      have hRrF : ∀ i : Fin (χ.ω.width + 1), algebraMap (markedCapLowerField χ.ω.width)
          PhysicalCoframeField (PowerSeries.coeff i.val (Rb true)) =
            (cellPhysicalCoframe (rotate (connectedBetaProfile E hn hEc).cells)).coeff i.val :=
        fun i => by simpa [Rb] using hcf1' i
      exact mixed_live_caps_of_residue (H := H) (F := χ.ω.compose χ.D) rfl hχ hW hc hI hH hs hph
        hV0c hV0w hschV.symm hNF hNH hFTop hcapF hcapFr β htopW htopWr mate Eb hEbc hEbw Rb S hS0
        hCoe hRfF hRrF Fpair Pm hPsum.symm hres
    · have hRfT : ∀ i : Fin (χ.ω.width + 1), algebraMap (markedCapLowerField χ.ω.width)
          PhysicalCoframeField (PowerSeries.coeff i.val (Rb false)) =
            (cellPhysicalCoframe (rotate (connectedBetaProfile E hn hEc).cells)).coeff i.val :=
        fun i => by simpa [Rb] using hcf1' i
      have hRrT : ∀ i : Fin (χ.ω.width + 1), algebraMap (markedCapLowerField χ.ω.width)
          PhysicalCoframeField (PowerSeries.coeff i.val (Rb true)) =
            (cellPhysicalCoframe (rotate (rotate (connectedBetaProfile E hn hEc).cells))).coeff
              i.val :=
        fun i => by simpa [Rb, mixed_cp_rotate_rotate hV0c] using hcf0' i
      exact mixed_live_caps_of_residue (H := H) (F := χ.ω.compose χ.D) rfl hχ hW hc hI hH hs hph
        (isConnectedSkew_rotate hV0c) (span_rotate.trans hV0w)
        (hschV.symm.trans (cellSchur_rotate _).symm) hNF hNH hFTop hcapF hcapFr β htopW htopWr
        mate Eb hEbc hEbw Rb S hS0 hCoe hRfT hRrT Fpair Pm hPsum.symm hres
  obtain ⟨τ, hτ1, hτ2⟩ := hcaps
  have hfl : ∀ σ : Bool, (mate σ).rows.map Fin.valEmbedding =
        mixedCapRows (mixedCalibratedRead H σ) χ.ω.width ∧
      (mate σ).cols.map Fin.valEmbedding = mixedCapCols (mixedCalibratedRead H σ) χ.ω.width
    | false => mixed_cap_map_flags hH hHT hwN hcapH
    | true => mixed_cap_map_flags (isConnectedSkew_rotate hH) hHrT hwN hcapHr
  have hEbρ : Eb ρ = E := by simp [Eb]
  have hEbn : Eb (!ρ) = E.rotation := by cases ρ <;> simp [Eb]
  refine ⟨ρ, Eb, (connectedBetaProfile E hn hEc).cells, hV0c, hV0w, hschV, ?_, hEbc, hEbw, ?_,
    ?_, τ, ?_, ?_⟩
  · intro k hk
    cases ρ
    · exact hV0words k hk
    · exact hV0words k hk
  · rw [hEbρ, hEbn]
  · rw [hEbρ]; exact ⟨hV0X, hV0Y⟩
  · obtain ⟨hc1, a, ha, hna, hr⟩ := hτ1
    beta_reduce
    refine ⟨by rw [← (hfl τ).2]; exact hc1, a, ha, by rw [← (hfl τ).1]; exact hna, ?_⟩
    rw [← (hfl τ).1]; exact hr
  · obtain ⟨u, hu, hc2, hr2⟩ := hτ2
    beta_reduce
    refine ⟨u, hu, by rw [← (hfl (!τ)).2]; exact hc2, ?_⟩
    rw [← (hfl (!τ)).1]; exact hr2

end OnePin

end SkewRestorationBash
