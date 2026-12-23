/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailOriginal
import SkewRestorationBash.OrdinaryOneTailLiveOccurrence
import SkewRestorationBash.OrdinaryOneTailCapReturn
import SkewRestorationBash.OrdinaryOneTailZeroCut

/-!
# Original live-pole bootstrap of one-tail cap calibration

Use the full literal source word in the allocated direction and the two
actual whole readings of the specified mate. The turn changes the actual
cap and the read of the mark, not the physical comparison index.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewCofactorIndependence (BetaDiagram)

private theorem one_tail_source_live_words {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D j = true) :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw χ.ω.W k ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw χ.ω.W k := by
  intro k hk
  have hbit : Xw χ.D (j : ℤ) = 1 := of_decide_eq_true hlive
  have hc : (k : ℤ) ≤ χ.ω.widthZ := by change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk
  have h := ordinary_source_interior_driver_words hχ hW hHH hI hph
    (j := (j : ℤ)) (c := (k : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM)
    (by positivity) hc
  have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  rw [hbit, sub_self] at h
  simpa only [Nat.cast_add, Nat.cast_mul, hp, ite_self, sub_zero] using h

private theorem one_tail_source_turned_live_words {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlive : ordinarySourceLiveBit (rotate χ.D) j = true)
    (hSpan : span F = span χ.D * χ.ω.period.toNat + χ.ω.width) :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (rotate χ.ω.W) k ∧
      Yw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (rotate χ.ω.W) k := by
  let M := span χ.D
  let w := χ.ω.width
  let p := χ.ω.period.toNat
  let b := M - j
  have hb : 0 < b := by dsimp only [b, M]; omega
  have hbM : b < M := by dsimp only [b, M]; omega
  have hbZ : (b : ℤ) = (M : ℤ) - j := Nat.cast_sub hjM.le
  have hTurnD := terminal_closed_words_rotate hχ.1.1 (x := (b : ℤ)) (by positivity)
    (by exact_mod_cast hbM.le)
  have he : (span χ.D : ℤ) - b = (j : ℤ) := by change (M : ℤ) - b = _; omega
  rw [he] at hTurnD
  have hbit : Xw (rotate χ.D) (j : ℤ) = 1 := of_decide_eq_true hlive
  have hy : Yw χ.D (b : ℤ) = 1 := hTurnD.1.symm.trans hbit
  have hr : Yw χ.D (b : ℤ) = Xw χ.D (b : ℤ) := by
    have h1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have h2 : (b : ℤ) < span χ.D := by exact_mod_cast hbM
    rw [Yw_of_mem h1 h2, Xw_of_mem h1 h2]
    exact SkewRibbonPeriod.words_eq_of_ribbon hχ.1.1 hI h1 h2
  have hNative := one_tail_source_live_words hχ hW hHH hI hph hb hbM
    (show ordinarySourceLiveBit χ.D b = true from decide_eq_true (hr.symm.trans hy))
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hWc := (show χ.ω.IsLegalNonempty from ⟨hχ.1.2.2.2, hW⟩).nonemptyMark.2.1
  intro k hk
  let c := w - k
  have hc : c ≤ w := Nat.sub_le _ _
  have hcZ : (c : ℤ) = (w : ℤ) - k := Nat.cast_sub hk
  have hMain : (span F : ℤ) - ((b * p + c : ℕ) : ℤ) = ((j * p + k : ℕ) : ℤ) := by
    change span F = M * p + w at hSpan
    rw [hSpan, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
      Nat.cast_mul, hbZ, hcZ]
    ring
  have hv : ((b * p + c : ℕ) : ℤ) ≤ (span F : ℤ) := by
    have : 0 ≤ ((j * p + k : ℕ) : ℤ) := by positivity
    omega
  have hMark : (span χ.ω.W : ℤ) - c = (k : ℤ) := by change (w : ℤ) - c = _; omega
  have hParent := terminal_closed_words_rotate hF (x := ((b * p + c : ℕ) : ℤ))
    (by positivity) hv
  have hInner := terminal_closed_words_rotate hWc (x := (c : ℤ)) (by positivity)
    (by change (c : ℤ) ≤ (w : ℤ); exact_mod_cast hc)
  rw [hMain] at hParent
  rw [hMark] at hInner
  obtain ⟨hX, hY⟩ := hNative c hc
  exact ⟨hParent.1.trans (hY.trans hInner.1.symm), hParent.2.trans (hX.trans hInner.2.symm)⟩

section Physical

variable {w N p j : ℕ}
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField

private theorem one_tail_selected_window_top {D : Bool → NoTailRead N} {α : Low}
    {g : Bool → PSˣ} {hJ : j * p + (w + 1) ≤ N + 1} {σ : Bool}
    (R : OneTailSingleTensor α g D p j hJ σ) :
    (D σ).Q (strideWindow hJ 0) (strideWindow hJ (Fin.last w)) =
      -(noTailTopEval w (X - C α))⁻¹ := by
  have h := R.corners.1
  change oneTailBand (D σ) p w j 0 (Fin.last w) =
    -(noTailTopEval w (X - C α))⁻¹ at h
  have he : oneTailBand (D σ) p w j = (D σ).Q.submatrix
      (strideWindow hJ) (strideWindow hJ) := dite_eq_left hJ
  rw [he] at h
  exact h

private theorem one_tail_source_bit_of_actual_incidence {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (hp : 0 < χ.ω.period.toNat) (hj : 0 < j) (hjM : j < span χ.D)
    {α : markedCapLowerField χ.ω.width}
    {g : Bool → (PowerSeries (markedCapLowerField χ.ω.width))ˣ}
    {hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1} {σ : Bool}
    (R : OneTailSingleTensor α g (oneTailOriginalRead F hF hNF) χ.ω.period.toNat j hJ σ) :
    ordinarySourceLiveBit (if σ then rotate χ.D else χ.D) j = true := by
  let M := span χ.D
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let a := j * p
  let f := oneTailOriginalRead F hF hNF
  have ha : 0 < a := Nat.mul_pos hj hp
  have castp : (p : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  have from_zero_column (i : ℕ) (hi : 0 < i) (hiM : i < M)
      (hy : Yw F ((i * p : ℕ) : ℤ) = 1) : Xw χ.D (i : ℤ) = 1 := by
    have he := (ordinary_source_interior_driver_words hχ hW hHH hI hph
      (j := (i : ℤ)) (c := 0) (by exact_mod_cast hi) (by exact_mod_cast hiM)
      le_rfl (by have := hph.1; have := hph.2.1; omega)).2
    simp only [add_zero, ite_true, Yw_zero] at he
    rw [Nat.cast_mul, castp] at hy
    omega
  cases σ with
  | false =>
    have hpos : 0 < (strideWindow hJ (0 : Fin (w + 1))).val := by
      change 0 < a + (0 : Fin (w + 1)).val
      exact Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
    have he := (driver_proper_flags (f false) (strideWindow hJ 0) hpos).2.mp
      ((R.incidence 0).2.mpr ⟨0, R.border.col_first⟩)
    have hx := (SkewRibbonPeriod.mem_betaY_iff_Yw hF _).mp he
    have hVal : ((strideWindow hJ (0 : Fin (w + 1))).val : ℤ) = (a : ℤ) := by
      change ((a + (0 : Fin (w + 1)).val : ℕ) : ℤ) = _
      rw [Fin.val_zero, Nat.add_zero]
    have hY : Yw F (a : ℤ) = 1 := hVal ▸ hx.2.2
    exact decide_eq_true (from_zero_column j hj hjM hY)
  | true =>
    have hpos : 0 < (strideWindow hJ (Fin.last w)).val := by
      change 0 < a + w
      omega
    have hFin := (driver_proper_flags (f true) (strideWindow hJ (Fin.last w)) hpos).1.mp
      ((R.incidence (Fin.last w)).1.mpr ⟨Fin.last R.border.size, R.border.row_last⟩)
    have hX := (SkewRibbonPeriod.mem_betaX_iff_Xw (isConnectedSkew_rotate hF) _).mp hFin
    have hX' : Xw (rotate F) ((a + w : ℕ) : ℤ) = 1 := hX.2.2
    let b := M - j
    have hb : 0 < b := by dsimp only [b, M]; omega
    have hbM : b < M := by dsimp only [b, M]; omega
    have hbZ : (b : ℤ) = (M : ℤ) - j := Nat.cast_sub hjM.le
    have hSpan : span F = M * p + w := hNF.trans hN
    have hAbs : (span F : ℤ) - ((b * p : ℕ) : ℤ) = ((a + w : ℕ) : ℤ) := by
      change (span F : ℤ) - ((b * p : ℕ) : ℤ) = ((j * p + w : ℕ) : ℤ)
      rw [hSpan]
      push_cast
      rw [hbZ]
      ring
    have hPos : ((b * p : ℕ) : ℤ) ≤ span F := by
      have : 0 ≤ ((a + w : ℕ) : ℤ) := by positivity
      omega
    have hTurn := terminal_closed_words_rotate hF (x := ((b * p : ℕ) : ℤ)) (by positivity) hPos
    rw [hAbs, hX'] at hTurn
    have hbX := from_zero_column b hb hbM hTurn.1.symm
    have h1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have h2 : (b : ℤ) < span χ.D := by exact_mod_cast hbM
    have hbY : Yw χ.D (b : ℤ) = 1 := by
      rw [Yw_of_mem h1 h2, SkewRibbonPeriod.words_eq_of_ribbon hχ.1.1 hI h1 h2,
        ← Xw_of_mem h1 h2]
      exact hbX
    have hTurn' := terminal_closed_words_rotate hχ.1.1 (x := (b : ℤ)) (by positivity) h2.le
    rw [show (span χ.D : ℤ) - b = (j : ℤ) by change (M : ℤ) - _ = _; omega, hbY] at hTurn'
    exact decide_eq_true hTurn'.1

/-- The actual source pole has the calibrated normalized output at the
selected read. The full source reference remains the sum of its two real
directed matrices, including the one regular head. -/
theorem ordinary_one_tail_original_source_reference {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (hw : 0 < χ.ω.width) (hp : χ.ω.width < χ.ω.period.toNat)
    (hq : j < span χ.D) (hj : 0 < j)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width)
    (α : markedCapLowerField χ.ω.width)
    (hMono : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (src : ∀ u : Bool, OneTailActualCap (if u then rotate F else F) χ.ω.width)
    (C₀ : OneTailClosedFlags χ.ω.W χ.ω.width)
    (C₁ : OneTailClosedFlags (rotate χ.ω.W) χ.ω.width)
    (c : Fin (χ.ω.width + 1)) (h₀ : C₀.OmitsRow (src false).physicalBoard c)
    (h₁ : C₁.OmitsRow (src true).physicalBoard (Fin.last χ.ω.width))
    (hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1) (σ : Bool)
    (R : OneTailSingleTensor α
      (fun u => liveCapGaugeResidue α (src u).lowerInverse (src u).no_zero)
      (oneTailOriginalRead F hF hNF) χ.ω.period.toNat j hJ σ)
    (hLive : ordinarySourceLiveBit (if σ then rotate χ.D else χ.D) j = true) :
    ∃ f : PowerSeries (markedCapLowerField χ.ω.width), PowerSeries.constantCoeff f = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (R.head false + R.head true)
        (-coframeTensor χ.ω.width 1 f) := by
  let w := χ.ω.width
  let p := χ.ω.period.toNat
  let a := j * p
  let D := oneTailOriginalRead F hF hNF
  have ha : 0 < a := Nat.mul_pos hj (by omega)
  have hWc := (show χ.ω.IsLegalNonempty from ⟨hχ.1.2.2.2, hW⟩).nonemptyMark.2.1
  have hMono' : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile (rotate χ.ω.W)).2 :=
    hMono.trans (ordinary_one_tail_monic_of_whole hWc (isConnectedSkew_rotate hWc)
      (cellSchur_rotate χ.ω.W).symm)
  cases σ with
  | false =>
    have hcL : HasPhysicalSquareCutBefore (D false).diagram a := cF.1 j hj hq.le
    have hcR : HasPhysicalSquareCutBefore (D false).diagram (a + (w + 1)) := by
      change HasPhysicalSquareCutBefore F (a + (w + 1))
      simpa only [a, Nat.add_assoc] using cF.2 j hq
    obtain ⟨P⟩ := ordinary_one_tail_source_pole_of_compiled_words (D false)
      hF hw ha hJ hcL hcR R.border R.incidence (one_tail_selected_window_top R)
      hWc rfl (one_tail_source_live_words hχ hW hHH hI hph hj hq hLive)
    have hRef := ordinary_one_tail_source_paired_live_reference
      (src false) hWc rfl α hMono C₀ c h₀ P R.regular
    exact ⟨P.right * P.left, hRef⟩
  | true =>
    have hcL : HasPhysicalSquareCutBefore (D true).diagram a := cFr.1 j hj hq.le
    have hcR : HasPhysicalSquareCutBefore (D true).diagram (a + (w + 1)) := by
      change HasPhysicalSquareCutBefore (rotate F) (a + (w + 1))
      simpa only [a, Nat.add_assoc] using cFr.2 j hq
    obtain ⟨P⟩ := ordinary_one_tail_source_pole_of_compiled_words (D true)
      (isConnectedSkew_rotate hF) hw ha hJ hcL hcR R.border R.incidence
      (one_tail_selected_window_top R) (isConnectedSkew_rotate hWc) span_rotate
      (one_tail_source_turned_live_words hχ hW hHH hI hph hj hq hLive (hNF.trans hN))
    have hRef := ordinary_one_tail_source_paired_live_reference
      (src true) (isConnectedSkew_rotate hWc) span_rotate α hMono' C₁ (Fin.last w) h₁ P R.regular
    have hTurn := hRef.2
    change HasClearedLiveMatrix (markedCapRawEval w) α (R.head true + R.head false)
      (-coframeTensor w 1 (P.right * P.left)) at hTurn
    exact ⟨P.right * P.left, hRef.1, by simpa only [add_comm (R.head false) (R.head true)]
      using hTurn⟩

/-- Package the actual occupied mate window in the unturned mark frame.
The chosen mark remains a literal head from one of the two readings;
the returned connected tensor keeps the orientation of that observation. -/
theorem ordinary_one_tail_actual_mate_atlas {H : Diagram}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1) {M : ℕ}
    (hw : 0 < w) (hp : 0 < p) (hj : 0 < j) (hjM : j < M)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {α : Low} {g : Bool → PSˣ} {hJ : j * p + (w + 1) ≤ N + 1} {τ : Bool}
    (T : OneTailSingleTensor α g (oneTailOriginalRead H hH hNH) p j hJ τ) :
    let h := oneTailOriginalRead H hH hNH
    ∃ U : Diagram, IsConnectedSkew U ∧ span U = w ∧
      (∀ k : ℕ, k ≤ w →
        Xw (h τ).diagram ((j * p + k : ℕ) : ℤ) = Xw (if τ then rotate U else U) k ∧
        Yw (h τ).diagram ((j * p + k : ℕ) : ℤ) = Yw (if τ then rotate U else U) k) ∧
      noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2 ∧
      Nonempty (ConnectedMarkedPole (w := w)
        (let B := profileBetaDiagram (cellProfile U).2; if τ then B.rotation else B)
        (g τ) α (T.head τ)) := by
  intro h
  have ha : 0 < j * p := Nat.mul_pos hj hp
  have cD₀ : HasPhysicalSquareCutBefore (h τ).diagram (j * p) := by
    cases τ
    · exact cH.1 j hj hjM.le
    · exact cHr.1 j hj hjM.le
  have cD₁ : HasPhysicalSquareCutBefore (h τ).diagram (j * p + (w + 1)) := by
    cases τ
    · change HasPhysicalSquareCutBefore H (j * p + (w + 1))
      simpa only [Nat.add_assoc] using cH.2 j hjM
    · change HasPhysicalSquareCutBefore (rotate H) (j * p + (w + 1))
      simpa only [Nat.add_assoc] using cHr.2 j hjM
  have hD : IsConnectedSkew (h τ).diagram := by
    cases τ
    · exact hH
    · exact isConnectedSkew_rotate hH
  obtain ⟨V, hV, hVw, hWords, hMonic, ⟨R⟩⟩ := ordinary_one_tail_live_diagram_of_actual_window
    (h τ) hD hw ha hJ cD₀ cD₁ T.border T.incidence (one_tail_selected_window_top T)
  cases τ with
  | false => exact ⟨V, hV, hVw, hWords, hMonic, ⟨R⟩⟩
  | true =>
    have hVr := isConnectedSkew_rotate hV
    refine ⟨rotate V, hVr, span_rotate.trans hVw, ?_, ?_, ⟨?_⟩⟩
    · intro k hk
      change _ = Xw (rotate (rotate V)) k ∧ _ = Yw (rotate (rotate V)) k
      rw [SkewGluing.rotate_rotate]
      exact hWords k hk
    · exact hMonic.trans (ordinary_one_tail_monic_of_whole hV hVr (cellSchur_rotate V).symm)
    · change ConnectedMarkedPole (w := w)
        (profileBetaDiagram (cellProfile (rotate V)).2).rotation (g true) α (T.head true)
      rw [cellProfile_rotate hV, profileBetaDiagram_rotate, BetaDiagram.rotation_rotation]
      exact R

private noncomputable def calibrated_slot_labels {H U : Diagram} (hU : IsConnectedSkew U)
    (hw : span U = w) (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (C : OneTailClosedFlags U w) (C' : OneTailClosedFlags (rotate U) w)
    (a b : Fin (w + 1)) (ha : C.OmitsRow A.physicalBoard a) (hb : C'.OmitsRow B.physicalBoard b) :
    OrdinarySourceCapLabels H U (a.val : ℤ) ((w : ℤ) - b.val) := by
  subst w
  exact ordinary_one_tail_actual_labels_of_omits hU A B C C' a b ha hb

set_option maxHeartbeats 1200000 in
-- The map keeps each bound and each cap in the original dependent frame.
/-- Calibrate the actual two caps at an allocated original live witness.
The true weighted trace fixes the contact gap. The original quadratic
cap identity excludes a spanning zero choice even when both actual
terminal cap rows remain. No conclusion about an unseen zero head is used. -/
theorem ordinary_one_tail_calibrated_original_at_witness {H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hj : 0 < j) (hjM : j < span χ.D)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1)
    (α : markedCapLowerField χ.ω.width) (σ τ : Bool)
    (src : ∀ i : Bool, OneTailActualCap
      (if i then rotate (χ.ω.compose χ.D) else χ.ω.compose χ.D) χ.ω.width)
    (mate : ∀ i : Bool, OneTailActualCap (if i then rotate H else H) χ.ω.width)
    (S : OneTailSingleTensor α
      (fun i => liveCapGaugeResidue α (src i).lowerInverse (src i).no_zero)
      (oneTailOriginalRead (χ.ω.compose χ.D) (isConnectedSkew_of_isSourceMinimal hχ) hNF)
      χ.ω.period.toNat j hJ σ)
    (T : OneTailSingleTensor α
      (fun i => liveCapGaugeResidue α (mate i).lowerInverse (mate i).no_zero)
      (oneTailOriginalRead H hH hNH) χ.ω.period.toNat j hJ τ)
    (hMono : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hPair : S.head false + S.head true = T.head false + T.head true) :
    let M := span χ.D
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = w)
      (a b : Fin (w + 1)),
      let x := (a.val : ℤ)
      let y := (w : ℤ) - b.val
      (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow (mate false).physicalBoard a ∧
      (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
        (span_rotate.trans hUw)).OmitsRow (mate true).physicalBoard b ∧
      cellSchur χ.ω.W = cellSchur U ∧
      x - y = s ∧ 0 < x ∧ x ≤ w ∧ 0 ≤ y ∧ y < w ∧
      ¬ OrdinaryZeroSpans U x y ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H k = Xw U k - (if k = x then 1 else 0) ∧ Yw H k = Yw U k) ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H ((M : ℤ) * p + k) = Xw U k ∧
          Yw H ((M : ℤ) * p + k) = Yw U k - (if k = y then 1 else 0)) := by
  intro M p w
  let F := χ.ω.compose χ.D
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc := hω.nonemptyMark.2.1
  have hper : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw, hp, _, hSpanH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  obtain ⟨a, ha, h₀, h₁, _, _⟩ :=
    ordinary_one_tail_source_cap_flags hω hHH hper hχ.1.1 hph hNF (src false) (src true)
  let C := OneTailClosedFlags.ofSpan χ.ω.W hWc rfl
  let C' := OneTailClosedFlags.ofSpan (rotate χ.ω.W) (isConnectedSkew_rotate hWc) span_rotate
  have hLive := one_tail_source_bit_of_actual_incidence hχ hW hHH hI hph hF hNF hN
    (by omega) hj hjM S
  obtain ⟨f, hf, hRef⟩ := ordinary_one_tail_original_source_reference hχ hW hHH hI hph
    hF hNF hN hw hp hjM hj cF cFr α hMono src C C' a h₀ h₁ hJ σ S hLive
  obtain ⟨U, hU, hUw, _, hUm, ⟨P⟩⟩ := ordinary_one_tail_actual_mate_atlas
    hH hNH hw (by omega) hj hjM cH cHr T
  have hWU := ordinary_no_tail_same_monic_schur hWc hU (hMono.symm.trans hUm)
  have hMono' := hMono.trans (ordinary_one_tail_monic_of_whole hWc (isConnectedSkew_rotate hWc)
    (cellSchur_rotate χ.ω.W).symm)
  obtain ⟨b, c, hB, hC⟩ := ordinary_one_tail_calibrated_caps_from_pair hχ hW hHH hI hH hEq
    hph hshort hU hUw hWU α hMono hMono' src mate C C' a h₀ h₁
    (S.head false + S.head true) T.head hPair f hf hRef τ P T.regular
  let U₀ := OneTailClosedFlags.ofSpan U hU hUw
  let U₁ := OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU) (span_rotate.trans hUw)
  have hCap := ordinary_one_tail_original_true_cap_pair hF hH hEq hNF hNH hN hp hM
    cF cFr cH cHr (src false) (src true) (mate false) (mate true)
  have hx : 0 < a.val := by
    have h := hph.1
    omega
  have hWeight := ordinary_one_tail_contacts_of_literal_caps hWc hU hWU C C' U₀ U₁
    (src false).physicalBoard (src true).physicalBoard
    (mate false).physicalBoard (mate true).physicalBoard a b c hx h₀ h₁ hB hC hCap
  have d : 0 < (M : ℤ) * p := mul_pos (by omega) (by omega)
  have hSize : (span H : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hSpanH
  have hC₀ : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hC₁ : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  obtain ⟨hB₀, hBw, hC₀', hCw, hBr, hCc, hFirst, hLast⟩ :=
    ordinary_one_tail_end_words_of_calibrated_caps hH hU hNH hw hUw d hSize hC₀ hC₁
      (mate false) (mate true) U₀ U₁ b c hB hC
  have hRows : (b.val : ℤ) ∈ ordinaryFullRows U := by
    simpa only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hU,
      ordinaryFullRows, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI] using hBr
  have hCols : ((w : ℤ) - c.val) ∈ ordinaryFullCols U := by
    simpa only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hU,
      ordinaryFullCols, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC] using hCc
  have hLabels := calibrated_slot_labels hU hUw (mate false) (mate true) U₀ U₁ b c hB hC
  have hZero := ordinary_one_tail_calibrated_zero_nonspanning hχ hW hHH hI hH hU hEq
    hph hshort hUw hRows hCols hLabels
  exact ⟨U, hU, hUw, b, c, hB, hC, hWU, hWeight.1.trans ha, hB₀, hBw, hC₀', hCw,
    hZero, hFirst, hLast⟩

/-- The asymmetric original pair supplies its own full literal marked
occurrence and both actual calibrated caps. The only normalizing
translation is of the source presentation; the specified mate is never
replaced by a representative of its class. -/
theorem ordinary_one_tail_calibrated_original_caps {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ) (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j) :
    let M := span χ.D
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    ∃ (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
      (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = w)
      (a b : Fin (w + 1)),
      let x := (a.val : ℤ)
      let y := (w : ℤ) - b.val
      (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a ∧
      (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
        (span_rotate.trans hUw)).OmitsRow B.physicalBoard b ∧
      cellSchur χ.ω.W = cellSchur U ∧
      x - y = s ∧ 0 < x ∧ x ≤ w ∧ 0 ≤ y ∧ y < w ∧
      ¬ OrdinaryZeroSpans U x y ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H k = Xw U k - (if k = x then 1 else 0) ∧ Yw H k = Yw U k) ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H ((M : ℤ) * p + k) = Xw U k ∧
          Yw H ((M : ℤ) * p + k) = Yw U k - (if k = y then 1 else 0)) := by
  intro M p w
  let F₀ := χ.ω.compose χ.D
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v F₀ := hv
  have hc : χ.IsSourceMinimal F₀ := (Chart.isSourceMinimal_translate_iff χ F₀ v).mp
    (by rwa [← ht])
  have hEq₀ : cellSchur F₀ = cellSchur H := by
    rwa [ht, cellSchur_translate] at hEq
  have hω : χ.ω.IsLegalNonempty := ⟨hc.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hc.1.two_le_period
  obtain ⟨_, _, _, _, hHspan, _, _, _, _⟩ := ordinary_one_tail_original_grid
    hc hW hI hH hEq₀
  let n := span H - 1
  have hn : n + 1 = span H := Nat.sub_add_cancel (by have := span_pos hH; omega)
  have hN : n + 1 = M * p + w := hn.trans hHspan
  obtain ⟨hNF, hNH, hJ, src, mate, α, σ, τ, S, T, hMono, hPair⟩ :=
    ordinary_one_tail_first_live_of_original hω hHH hp hc.1.1 hI hph hH hEq₀ hj hjM hAs hN
  obtain ⟨U, hU, hUw, a, b, hCaps⟩ := ordinary_one_tail_calibrated_original_at_witness
    hc hW hHH hI hH hEq₀ hph hshort hj hjM hN hNF hNH hJ α σ τ src mate S T hMono hPair
  exact ⟨mate false, mate true, U, hU, hUw, a, b, hCaps⟩

end Physical

end SkewRestorationBash
