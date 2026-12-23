/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsActualPair

/-!
# Both original source readings at the live mark pole

The turned source is the whole half-turn of the actual composed parent.
The two copies of the normalized native tensor agree via the intrinsic
product at the same monic, not via equality of the individual coframes.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "PS" => PowerSeries Low
local notation "Mat" K => Matrix (Fin (w + 1)) (Fin (w + 1)) K

private theorem no_tail_native_band_bound {N M p j : ℕ}
    (hN : N + 1 = M * p + w) (hp : w < p) (hj : j < M) :
    j * p + (w + 1) ≤ N + 1 := by
  have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hm
  omega

private theorem no_tail_native_band_read {N p j : ℕ} (D : NoTailRead N)
    (h : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

private theorem no_tail_closed_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) (k : ℕ) (hk : k ≤ span D) :
    Xw (translate v D) (k : ℤ) = Xw D k ∧ Yw (translate v D) (k : ℤ) = Yw D k := by
  by_cases h0 : k = 0
  · subst k
    simp only [Nat.cast_zero, Xw_zero, Yw_zero, and_self]
  have ht : span (translate v D) = span D := span_translate _
  rcases eq_or_lt_of_le hk with rfl | hlt
  · have hDt := isConnectedSkew_translate v hD
    rw [← ht, Xw_span (span_pos hDt), Yw_span (span_pos hDt), ht,
      Xw_span (span_pos hD), Yw_span (span_pos hD)]
    exact ⟨rfl, rfl⟩
  have h₀ : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero h0
  have h₁ : (k : ℤ) < span D := by exact_mod_cast hlt
  have h₂ : (k : ℤ) < span (translate v D) := by rwa [ht]
  rw [Xw_of_mem h₀ h₂, Yw_of_mem h₀ h₂, Xw_of_mem h₀ h₁, Yw_of_mem h₀ h₁]
  exact ⟨wordB_translate hD v h₀ h₁, wordA_translate hD v h₀ h₁⟩

private theorem no_tail_source_turn_ribbon {D : Diagram} (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) : SkewRibbonPeriod.interior (rotate D) = ∅ := by
  have hcard : (rotate D).card = D.card := by
    rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]
  rw [SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span (isConnectedSkew_rotate hD).1,
    hcard, span_rotate]
  exact (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD.1).mp hI

private theorem no_tail_source_turn_profile (ω : MarkedInner) (hW : IsConnectedSkew ω.W) :
    cellProfile ω.rotate.W = cellProfile (rotate ω.W) := by
  have ht : ω.rotate.W = translate (-ω.v) (rotate ω.W) := by
    change rotate (translate ω.v ω.W) = _
    exact rotate_translate_eq ω.v ω.W
  rw [ht, cellProfile_translate (isConnectedSkew_rotate hW) (-ω.v)]

/-- The true corner in either original source reading is the native monic
or a genuine vacancy. The reflected mark's possible translation does not
change its closed words or its monic. -/
theorem ordinary_no_tail_original_source_top_pair {ω : MarkedInner} {D : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D) :
    let F := ω.compose D
    let f := oneTailOriginalRead F (hω.1.isConnectedSkew_compose hD) hNF
    let p := ω.period.toNat
    let w := ω.width
    let x := -(noTailPanelMonic (cellProfile ω.W).2)⁻¹
    oneTailBand (f false) p w j 0 (Fin.last w) = (if Xw D (j : ℤ) = 0 then 0 else x) ∧
    oneTailBand (f true) p w j 0 (Fin.last w) = (if Xw (rotate D) (j : ℤ) = 0 then 0 else x) := by
  intro F f p w x
  have hWP : w < p := by
    exact_mod_cast (show (w : ℤ) < p by
      rw [hω.1.period_toNat_cast]; exact hω.width_lt_period)
  have h := no_tail_native_band_bound hN hWP hjM
  have hFwd : oneTailBand (f false) p w j 0 (Fin.last w) =
      (if Xw D (j : ℤ) = 0 then 0 else x) := by
    rw [no_tail_native_band_read (f false) h]
    exact ordinary_no_tail_source_panel_top hω ha hp hph hD hI hj hjM (f false).top h
  have ha' : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
  have hp' : 2 ≤ ω.rotate.period := by rwa [MarkedInner.period_rotate]
  have hph' : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
    simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
  have he : ω.rotate.compose (rotate D) = rotate F := MarkedInner.rotate_compose hD.2.1 ω
  have hj' : j < span (rotate D) := by rwa [span_rotate]
  have hT : (cellProfile (ω.rotate.compose (rotate D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) := by
    rw [he]
    exact (f true).top
  have hB : j * ω.rotate.period.toNat + (ω.rotate.width + 1) ≤ N + 1 := by
    rwa [MarkedInner.period_rotate, MarkedInner.width_rotate]
  have hW := hω.nonemptyMark.2.1
  have hm : noTailPanelMonic (cellProfile ω.rotate.W).2 =
      noTailPanelMonic (cellProfile ω.W).2 := by
    rw [no_tail_source_turn_profile ω hW]
    exact ordinary_no_tail_monic_of_connected_whole_eq (isConnectedSkew_rotate hW) hW
      (span_rotate) (cellSchur_rotate ω.W)
  have hs := ordinary_no_tail_source_panel_top hω.rotate ha' hp' hph' (isConnectedSkew_rotate hD)
    (no_tail_source_turn_ribbon hD hI) hj hj' hT hB
  have transfer (E : Diagram) (q v : ℕ) (hE : E = rotate F) (hq : q = p) (hv : v = w)
      (t : (cellProfile E).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (b : j * q + (v + 1) ≤ N + 1)
      (hEtop : emptyRibbonPhysicalQ E t (strideWindow b 0) (strideWindow b (Fin.last v)) =
        (if Xw (rotate D) (j : ℤ) = 0 then 0 else x)) :
      oneTailBand (f true) p w j 0 (Fin.last w) =
        (if Xw (rotate D) (j : ℤ) = 0 then 0 else x) := by
    subst E
    subst q
    subst v
    rw [no_tail_native_band_read (f true) h]
    exact hEtop
  exact ⟨hFwd, transfer (ω.rotate.compose (rotate D)) ω.rotate.period.toNat ω.rotate.width
    he (congrArg Int.toNat (MarkedInner.period_rotate ω)) (MarkedInner.width_rotate ω) hT hB
    (by rw [hm] at hs; exact hs)⟩

/-- The positive native turned panel is the literal half-turn of the original
mark in its actual local frame, including the two live extreme flags. -/
theorem ordinary_no_tail_source_turned_live_words {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D) (he : Xw (rotate D) (j : ℤ) ≠ 0) :
    ∀ k : ℕ, k ≤ ω.width →
      Xw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw (rotate ω.W) k ∧
      Yw (rotate (ω.compose D)) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw (rotate ω.W) k := by
  have ha' : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
  have hp' : 2 ≤ ω.rotate.period := by rwa [MarkedInner.period_rotate]
  have hph' : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
    simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
  have hj' : j < span (rotate D) := by rwa [span_rotate]
  have hf := ordinary_no_tail_source_live_words hω.rotate ha' hp' hph' (isConnectedSkew_rotate hD)
    (no_tail_source_turn_ribbon hD hI) hj hj' he
  rw [MarkedInner.rotate_compose hD.2.1 ω, MarkedInner.period_rotate,
    MarkedInner.width_rotate] at hf
  intro k hk
  have hW := hω.nonemptyMark.2.1
  have hSpan : span (rotate ω.W) = ω.width := span_rotate
  have ht : ω.rotate.W = translate (-ω.v) (rotate ω.W) := by
    change rotate (translate ω.v ω.W) = _
    exact rotate_translate_eq ω.v ω.W
  have hh := hf k hk
  rw [ht] at hh
  have hj := no_tail_closed_translate (isConnectedSkew_rotate hW) (-ω.v) k (by rwa [hSpan])
  exact ⟨hh.1.trans hj.1, hh.2.trans hj.2⟩

/-- A genuine live source site supplies one common intrinsic product for
the two original readings. The gauge here is that of the actual source
parent at the selected site. -/
theorem ordinary_no_tail_choose_actual_source_reference {ω : MarkedInner} {D : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D) (he : Xw D (j : ℤ) ≠ 0) :
    ∃ (α : markedCapLowerField ω.width) (g : (PowerSeries (markedCapLowerField ω.width))ˣ)
      (A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys),
      Nonempty (ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A) ∧
      noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2 := by
  let F := ω.compose D
  let w := ω.width
  let p := ω.period.toNat
  have hF := hω.1.isConnectedSkew_compose hD
  let f := oneTailOriginalRead F hF hNF
  have hw : 0 < w := by exact_mod_cast (show (0 : ℤ) < w from hω.width_pos)
  have hWP : w < p := by
    exact_mod_cast (show (w : ℤ) < p by
      rw [hω.1.period_toNat_cast]; exact hω.width_lt_period)
  have h := no_tail_native_band_bound hN hWP hjM
  obtain ⟨_, cf, _⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hL : HasPhysicalSquareCutBefore F (j * p) := cf.1 j hj hjM.le
  have hR : HasPhysicalSquareCutBefore F (j * p + (w + 1)) := by
    simpa only [Nat.add_assoc] using cf.2 j hjM
  obtain ⟨hCap, _⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hF rfl
  obtain ⟨α, hg, A, hP, _, hα⟩ :=
    ordinary_no_tail_actual_connected_pole (f false) hF (Nat.mul_pos hj (by omega)) hw
      h hL hR hCap.2.2 hCap.1 hω.nonemptyMark.2.1 rfl
      (ordinary_no_tail_source_live_words hω ha hp hph hD hI hj hjM he)
  exact ⟨α, noTailCapSeries (noTailLowerGauge F w α) hg, A, hP, hα⟩

/-- The complete source windows in both actual directions have one common
normalized live residue, or the full zero residue at a genuine zero bit. -/
theorem ordinary_no_tail_original_source_residue_pair {ω : MarkedInner} {D : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2) :
    let F := ω.compose D
    let f := oneTailOriginalRead F (hω.1.isConnectedSkew_compose hD) hNF
    let p := ω.period.toNat
    let w := ω.width
    let E := -coframeTensor w 1 (P.right * P.left)
    HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand (f false) p w j)
        (if Xw D (j : ℤ) = 0 then 0 else E) ∧
      HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand (f true) p w j)
        (if Xw (rotate D) (j : ℤ) = 0 then 0 else E) := by
  intro F f p w E
  have hF := hω.1.isConnectedSkew_compose hD
  have hW := hω.nonemptyMark.2.1
  have hW' := isConnectedSkew_rotate hW
  have hw : 0 < w := by exact_mod_cast (show (0 : ℤ) < w from hω.width_pos)
  have hWP : w < p := by
    exact_mod_cast (show (w : ℤ) < p by
      rw [hω.1.period_toNat_cast]; exact hω.width_lt_period)
  have h := no_tail_native_band_bound hN hWP hjM
  have hFwd := ordinary_no_tail_forward_source_reference hω ha hp hph hD hI
    (f false).top hN hj hjM hW rfl P hα rfl
  have hFor : HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand (f false) p w j)
      (if Xw D (j : ℤ) = 0 then 0 else E) := by
    change HasClearedLiveMatrix (noTailTopEval ω.width) α
      (oneTailBand (⟨ω.compose D, (f false).top⟩ : NoTailRead N)
        ω.period.toNat ω.width j)
      (if Xw D (j : ℤ) = 0 then 0 else -coframeTensor ω.width 1 (P.right * P.left))
    by_cases hz : Xw D (j : ℤ) = 0
    · have hn : ¬ (Xw D (j : ℤ) ≠ 0) := fun hp => hp hz
      simpa only [ite_eq_left hz, ite_eq_right hn] using hFwd
    · simpa only [ite_eq_right hz, ite_eq_left hz] using hFwd
  refine ⟨hFor, ?_⟩
  obtain ⟨_, _, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  by_cases hz : Xw (rotate D) (j : ℤ) = 0
  · rw [ite_eq_left hz]
    apply ordinary_no_tail_zero_window_cleared (f true) hN hw hWP cfr hj hjM α
    rw [(ordinary_no_tail_original_source_top_pair hω ha hp hph hD hI hNF hN hj hjM).2,
      ite_eq_left hz]
  rw [ite_eq_right hz, no_tail_native_band_read (f true) h]
  have hL : HasPhysicalSquareCutBefore (rotate F) (j * p) := cfr.1 j hj hjM.le
  have hR : HasPhysicalSquareCutBefore (rotate F) (j * p + (w + 1)) := by
    simpa only [Nat.add_assoc] using cfr.2 j hjM
  obtain ⟨_, hv⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hF rfl
  obtain ⟨_, hc⟩ := ordinary_no_tail_source_cap_pair hω ha hp hph hD
  have hm : noTailPanelMonic (cellProfile (rotate ω.W)).2 = noTailPanelMonic (cellProfile ω.W).2 :=
    ordinary_no_tail_monic_of_connected_whole_eq hW' hW span_rotate (cellSchur_rotate ω.W)
  exact ordinary_no_tail_source_native_panel_residue (f true) (isConnectedSkew_rotate hF)
    (Nat.mul_pos hj (by omega)) hw h hL hR hv.2.2 hv.1 hW' span_rotate hW rfl hc
    (ordinary_no_tail_source_turned_live_words hω ha hp hph hD hI hj hjM hz)
    P (hα.trans hm.symm) hm

end SkewRestorationBash
