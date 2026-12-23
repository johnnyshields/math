/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsNativeProperFrame

/-!
# Constant native source regular matrices

The ordinary compiler's two live extreme flags are the only changes in the
marked windows. In the zero alternative their literal omission gives the
same proper lower inverse as the regular part of a complete live mark.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

private theorem no_tail_native_zero_words_of_port {F U : Diagram} {w a : ℕ}
    (hU : IsConnectedSkew U) (hUw : span U = w) (hw : 0 < w)
    (x0 : Xw F (a : ℤ) = 0) (y0 : Yw F (a : ℤ) = 0)
    (xW : Xw F ((a + w : ℕ) : ℤ) = 0) (yW : Yw F ((a + w : ℕ) : ℤ) = 0)
    (h : ∀ k : ℕ, 0 < k → k < w → Xw F ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw F ((a + k : ℕ) : ℤ) = Yw U k) :
    ∀ i : Fin (w + 1),
      (Xw F ((a + i.val : ℕ) : ℤ) = 1 ↔ i.val < w ∧ Xw U i.val = 1) ∧
      (Yw F ((a + i.val : ℕ) : ℤ) = 1 ↔ 0 < i.val ∧ Yw U i.val = 1) := by
  intro i
  by_cases h0 : i.val = 0
  · simp only [h0, Nat.add_zero, Nat.cast_zero, x0, y0, Xw_zero, zero_ne_one,
      and_false, Nat.lt_irrefl, false_and, iff_self, and_self]
  by_cases h1 : i.val = w
  · have hY : Yw U (w : ℤ) = 0 := by rw [← hUw]; exact Yw_span (span_pos hU)
    simp only [h1, xW, yW, hY, zero_ne_one, Nat.lt_irrefl, false_and,
      and_false, iff_self, and_self]
  have hi₀ : 0 < i.val := Nat.pos_of_ne_zero h0
  have hi₁ : i.val < w := by have := i.isLt; omega
  obtain ⟨hx, hy⟩ := h i.val hi₀ hi₁
  simp only [hx, hy, hi₀, hi₁, true_and, iff_self, and_self]

private theorem no_tail_compiled_zero_words {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (hz : Xw D (j : ℤ) = 0) :
    let a := j * ω.period.toNat
    let w := ω.width
    ∀ i : Fin (w + 1),
      (Xw (ω.compose D) ((a + i.val : ℕ) : ℤ) = 1 ↔ i.val < w ∧ Xw ω.W i.val = 1) ∧
      (Yw (ω.compose D) ((a + i.val : ℕ) : ℤ) = 1 ↔ 0 < i.val ∧ Yw ω.W i.val = 1) := by
  intro a w
  have hh := ordinary_no_tail_source_panel_words hω ha hp hph hD hI
    (j := (j : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM)
  have ha' : (a : ℤ) = (j : ℤ) * ω.period := by
    change ((j * ω.period.toNat : ℕ) : ℤ) = _
    rw [Nat.cast_mul, hω.1.period_toNat_cast]
  have hwZ : (w : ℤ) = ω.widthZ := rfl
  have hw : 0 < w := by exact_mod_cast (show (0 : ℤ) < w from hω.width_pos)
  dsimp only at hh
  simp only [← ha', ← hwZ, hz] at hh
  apply no_tail_native_zero_words_of_port hω.nonemptyMark.2.1 rfl hw hh.2.1 hh.2.2.1
  · rw [Nat.cast_add]
    exact hh.2.2.2.1
  · rw [Nat.cast_add]
    exact hh.2.2.2.2.1
  · intro k hk hkw
    rw [Nat.cast_add]
    exact hh.2.2.2.2.2 k (by exact_mod_cast hk) (by exact_mod_cast hkw)

private theorem no_tail_compiled_initial_words {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) :
    ∀ i : Fin (ω.width + 1), 0 < i.val →
      (Xw (ω.compose D) (i.val : ℤ) = 1 ↔ i.val < ω.width ∧ Xw ω.W i.val = 1) ∧
      (Yw (ω.compose D) (i.val : ℤ) = 1 ↔ 0 < i.val ∧ Yw ω.W i.val = 1) := by
  intro i hi
  have hw : (ω.width : ℤ) = ω.widthZ := rfl
  have hle : i.val ≤ ω.width := Nat.lt_succ_iff.mp i.isLt
  have hh := ordinary_first_mark_closed_words hω ha hp hph hD (k := (i.val : ℤ))
    (by positivity) (by rw [← hw]; exact_mod_cast hle)
  refine ⟨?_, by simp only [hh.2, hi, true_and]⟩
  by_cases hz : i.val = ω.width
  · have hZ : (i.val : ℤ) = ω.widthZ := by rw [hz]; exact hw
    have hX : Xw ω.W (i.val : ℤ) = 1 := by
      rw [hz]
      exact Xw_span (span_pos hω.nonemptyMark.2.1)
    rw [hh.1, ite_eq_left hZ, hX, sub_self, hz]
    simp
  · have hZ : (i.val : ℤ) ≠ ω.widthZ := by rw [← hw]; exact_mod_cast hz
    have hn : i.val < ω.width := lt_of_le_of_ne hle hz
    rw [hh.1, ite_eq_right hZ, sub_zero]
    simp only [hn, true_and]

private theorem no_tail_native_family_bound {N M p w j : ℕ}
    (hN : N + 1 = M * p + w) (hp : w < p) (hj : j < M) :
    j * p + (w + 1) ≤ N + 1 := by
  have hh := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hh
  omega

private theorem no_tail_native_family_band {N p w j : ℕ} (D : NoTailRead N)
    (b : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow b) (strideWindow b) :=
  dite_eq_left b

set_option maxHeartbeats 800000 in
-- Both actual source reads instantiate the same profile and finite-matrix identities.
/-- The source and its actual half-turn supply a single regular matrix per
direction through the true initial cap and every internal marked band. No
stationarity on the mate is used in this source preparation. -/
theorem ordinary_no_tail_original_native_regular_family {ω : MarkedInner} {D : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (α : markedCapLowerField ω.width)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2) :
    let f := oneTailOriginalRead (ω.compose D) (hω.1.isConnectedSkew_compose hD) hNF
    let w := ω.width
    let p := ω.period.toNat
    let L := markedCapLowerField w
    ∃ S : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) L,
      (∀ σ, oneTailBand (f σ) p w 0 = (S σ).map (noTailLowerEmbedding w)) ∧
      ∀ σ j, 0 < j → j < span D → ∃ V : Matrix (Fin (w + 1)) (Fin (w + 1)) L,
        oneTailBand (f σ) p w j = (S σ).map (noTailLowerEmbedding w) +
          (noTailTopEval w (X - C α))⁻¹ • V.map (noTailLowerEmbedding w) := by
  intro f w p L
  let F := ω.compose D
  let hF := hω.1.isConnectedSkew_compose hD
  let T := ω.rotate.W
  let hW := hω.nonemptyMark.2.1
  have hTW : IsConnectedSkew T := hω.rotate.nonemptyMark.2.1
  have hTspan : span T = w := MarkedInner.width_rotate ω
  have hw : 0 < w := by exact_mod_cast (show (0 : ℤ) < w from hω.width_pos)
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < p by
      rw [hω.1.period_toNat_cast]; exact hω.width_lt_period)
  have hp₀ : 0 < p := by omega
  have hW' : (cellProfile ω.W).2.xi 0 = (w : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hW).symm
  have hT' : (cellProfile T).2.xi 0 = (w : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hTW, hTspan]
  have hTα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile T).2 := by
    have ht : T = translate (-ω.v) (rotate ω.W) := by
      change rotate (translate ω.v ω.W) = _
      exact rotate_translate_eq ω.v ω.W
    rw [ht, cellProfile_translate (isConnectedSkew_rotate hW) (-ω.v)]
    exact hα.trans (ordinary_no_tail_monic_of_connected_whole_eq (isConnectedSkew_rotate hW)
      hW span_rotate (cellSchur_rotate ω.W)).symm
  obtain ⟨_, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨vF, vR⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hF rfl
  have hWid : w < N + 1 := by
    have hm : 0 < span D := by have := span_pos hD; omega
    have pos : 0 < span D * p := Nat.mul_pos hm hp₀
    change N + 1 = span D * p + w at hN
    omega
  obtain ⟨g₀, _⟩ := ordinary_no_tail_gauge_lower (f false) hWid vF.2.2 vF.1 α
  obtain ⟨g₁, _⟩ := ordinary_no_tail_gauge_lower (f true) hWid vR.2.2 vR.1 α
  let S₀ := noTailNativeRegular (cellProfile ω.W).2 hW' (noTailLowerGauge (f false).diagram w α) g₀
  let S₁ := noTailNativeRegular (cellProfile T).2 hT' (noTailLowerGauge (f true).diagram w α) g₁
  let S : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) L
    | false => S₀
    | true => S₁
  have cap (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (hc : HasPhysicalSquareCutBefore R.diagram (w + 1)) (hv : NoTailVacant R.diagram w)
      (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = w)
      (hUP : (cellProfile U).2.xi 0 = (w : ℤ)) (hG : noTailLowerGauge R.diagram w α 0 = 1)
      (hWords : ∀ i : Fin (w + 1), 0 < i.val →
        (Xw R.diagram (i.val : ℤ) = 1 ↔ i.val < w ∧ Xw U i.val = 1) ∧
        (Yw R.diagram (i.val : ℤ) = 1 ↔ 0 < i.val ∧ Yw U i.val = 1)) :
      oneTailBand R p w 0 =
        (noTailNativeRegular (cellProfile U).2 hUP (noTailLowerGauge R.diagram w α) hG).map
          (noTailLowerEmbedding w) := by
    have c₀ : HasPhysicalSquareCutBefore R.diagram 0 := by
      intro i
      exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
    have h₀ : 0 + (w + 1) ≤ N + 1 := by omega
    have h₁ : HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)) := by rwa [Nat.zero_add]
    unfold oneTailBand
    rw [Nat.zero_mul]
    unfold noTailWindow
    rw [dite_eq_left h₀]
    exact ordinary_no_tail_zero_native_regular R hR hw h₀ c₀ h₁ hc hv hU hUw hUP
      (fun i hi => by simpa only [Nat.zero_add] using hWords i (by simpa only [Nat.zero_add] using hi))
      α hG
  have hCapEq (σ : Bool) : oneTailBand (f σ) p w 0 = (S σ).map (noTailLowerEmbedding w) := by
    cases σ
    · exact cap (f false) hF vF.2.2 vF.1 ω.W hW rfl hW' g₀
        (no_tail_compiled_initial_words hω ha hp hph hD)
    · have ha' : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
      have hp' : 2 ≤ ω.rotate.period := by rwa [MarkedInner.period_rotate]
      have hph' : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
        simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
      have hh := no_tail_compiled_initial_words hω.rotate ha' hp' hph' (isConnectedSkew_rotate hD)
      rw [MarkedInner.rotate_compose hD.2.1 ω, MarkedInner.width_rotate] at hh
      exact cap (f true) (isConnectedSkew_rotate hF) vR.2.2 vR.1 T hTW hTspan hT' g₁ hh
  refine ⟨S, hCapEq, ?_⟩
  intro σ j hj hjM
  have b := no_tail_native_family_bound hN hwp hjM
  have hjp : 0 < j * p := Nat.mul_pos hj hp₀
  have window (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (cut : OrdinaryRibbonGridCuts R.diagram (span D) p w)
      (hCap : HasPhysicalSquareCutBefore R.diagram (w + 1)) (hVac : NoTailVacant R.diagram w)
      (hG : noTailLowerGauge R.diagram w α 0 = 1)
      (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = w)
      (hUP : (cellProfile U).2.xi 0 = (w : ℤ))
      (hUα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2)
      (ε : ℤ) (hLive : ε ≠ 0 → ∀ q : ℕ, q ≤ w →
        Xw R.diagram ((j * p + q : ℕ) : ℤ) = Xw U q ∧
        Yw R.diagram ((j * p + q : ℕ) : ℤ) = Yw U q)
      (hZero : ε = 0 → ∀ i : Fin (w + 1),
        (Xw R.diagram ((j * p + i.val : ℕ) : ℤ) = 1 ↔ i.val < w ∧ Xw U i.val = 1) ∧
        (Yw R.diagram ((j * p + i.val : ℕ) : ℤ) = 1 ↔ 0 < i.val ∧ Yw U i.val = 1)) :
      ∃ V : Matrix (Fin (w + 1)) (Fin (w + 1)) L,
        oneTailBand R p w j =
          (noTailNativeRegular (cellProfile U).2 hUP (noTailLowerGauge R.diagram w α) hG).map
            (noTailLowerEmbedding w) + (noTailTopEval w (X - C α))⁻¹ • V.map (noTailLowerEmbedding w) := by
    have c₀ : HasPhysicalSquareCutBefore R.diagram (j * p) := cut.1 j hj hjM.le
    have c₁ : HasPhysicalSquareCutBefore R.diagram (j * p + (w + 1)) := by
      simpa only [Nat.add_assoc] using cut.2 j hjM
    by_cases hz : ε = 0
    · refine ⟨0, ?_⟩
      rw [Matrix.map_zero _ (map_zero _), smul_zero, add_zero, no_tail_native_family_band R b]
      exact ordinary_no_tail_zero_native_regular R hR hw b c₀ c₁ hCap hVac
        hU hUw hUP (fun i _ => hZero hz i) α hG
    · rw [no_tail_native_family_band R b]
      exact ordinary_no_tail_live_native_regular R hR hjp hw b c₀ c₁ hCap hVac
        hU hUw hUP (hLive hz) α hUα hG
  cases σ
  · exact window (f false) hF cf vF.2.2 vF.1 g₀ ω.W hW rfl hW' hα _
      (ordinary_no_tail_source_live_words hω ha hp hph hD hI hj hjM)
      (no_tail_compiled_zero_words hω ha hp hph hD hI hj hjM)
  · have ha' : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
    have hp' : 2 ≤ ω.rotate.period := by rwa [MarkedInner.period_rotate]
    have hph' : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
      simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
    have hD' := isConnectedSkew_rotate hD
    have hI' : SkewRibbonPeriod.interior (rotate D) = ∅ := by
      have hcard : (rotate D).card = D.card := by
        rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]
      rw [SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD'.1, hcard, span_rotate]
      exact (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD.1).mp hI
    have hjM' : j < span (rotate D) := by rwa [span_rotate]
    have live := ordinary_no_tail_source_live_words hω.rotate ha' hp' hph' hD' hI' hj hjM'
    have zero := no_tail_compiled_zero_words hω.rotate ha' hp' hph' hD' hI' hj hjM'
    rw [MarkedInner.rotate_compose hD.2.1 ω, MarkedInner.period_rotate, MarkedInner.width_rotate] at live
    dsimp only at zero
    rw [MarkedInner.rotate_compose hD.2.1 ω, MarkedInner.period_rotate, MarkedInner.width_rotate] at zero
    exact window (f true) (isConnectedSkew_rotate hF) cfr vR.2.2 vR.1 g₁ T hTW hTspan hT' hTα
      (Xw (rotate D) (j : ℤ)) live zero

end SkewRestorationBash
