/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsWeakRegular

/-!
# First rows of the original four marked reads

Source vacancies follow from the real port words. The actual live rows come
from the complete normalized residue and its proper zero support. Only then
are the one or two unknown zero rows removed by the original paired equality.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "PS" => PowerSeries Low
local notation "Seat" => Fin (w + 1)

/-- The common full live first row in the original positive physical field. -/
noncomputable def noTailLiveRow (w : ℕ) (α : markedCapLowerField w)
    (S : PowerSeries (markedCapLowerField w)) (q : Fin (w + 1)) : CohField :=
  -(noTailTopEval w (X - C α))⁻¹ * noTailLowerEmbedding w (PowerSeries.coeff q.rev.val S)

private theorem no_tail_original_rows_band_bound {N M p j : ℕ}
    (hN : N + 1 = M * p + w) (hp : w < p) (hj : j < M) :
    j * p + (w + 1) ≤ N + 1 := by
  have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hm
  omega

private theorem no_tail_original_rows_band_read {N p j : ℕ} (D : NoTailRead N)
    (h : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

private theorem no_tail_physical_vacancy_of_words {N a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (ha : a < N + 1)
    (hx : Xw D.diagram (a : ℤ) = 0) (hy : Yw D.diagram (a : ℤ) = 0) :
    NoTailVacant D.diagram a := by
  let P := (cellProfile D.diagram).2
  let E := profileBetaDiagram P
  let x : Fin (N + 1) := ⟨a, ha⟩
  obtain ⟨hnx, hny⟩ := ordinary_no_tail_omit_whole_flags D hD x
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hr := rowPos_cast E i
    change (rowPos E i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
    rw [P.zeta_last, sub_zero, hi] at hr
    exact hnx hx ⟨i, Fin.ext (Int.ofNat_inj.mp ((whole_proper_row_int P D.top i).trans hr.symm))⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hc := colPos_cast E i
    change (colPos E i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
    rw [P.zeta_last, sub_zero, hi] at hc
    exact hny hy ⟨i, Fin.ext (Int.ofNat_inj.mp ((whole_proper_col_int P D.top i).trans hc.symm))⟩

private theorem no_tail_cut_after_vacant {D : Diagram} {a : ℕ}
    (hV : NoTailVacant D a) (hL : HasPhysicalSquareCutBefore D a) :
    HasPhysicalSquareCutBefore D (a + 1) := by
  let B := profileBetaDiagram (cellProfile D).2
  intro i
  have hr : rowPos B i ≠ a := fun h => hV.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have hc : colPos B i ≠ a := fun h => hV.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  change rowPos B i < a + 1 ↔ colPos B i < a + 1
  have he : rowPos B i < a ↔ colPos B i < a := hL i
  rw [show rowPos B i < a + 1 ↔ rowPos B i < a by omega,
    show colPos B i < a + 1 ↔ colPos B i < a by omega]
  exact he

private theorem no_tail_first_row_at_vacant_words {N a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (h : a + (w + 1) ≤ N + 1)
    (hL : HasPhysicalSquareCutBefore D.diagram a)
    (hx : Xw D.diagram (a : ℤ) = 0) (hy : Yw D.diagram (a : ℤ) = 0) (q : Seat) :
    D.Q (strideWindow h 0) (strideWindow h q) = 0 := by
  have ha : a < N + 1 := by omega
  have hv := no_tail_physical_vacancy_of_words D hD ha hx hy
  rw [← ordinary_no_tail_connection_of_window_row D h q]
  have hcut := no_tail_cut_after_vacant hv hL
  have hu : a + q.val < N + 1 := (strideWindow h q).isLt
  change (if hh : a + q.val < N + 1 then columnCoefficients
    (D.Q *ᵥ Pi.single (⟨a + q.val, hh⟩ : Fin (N + 1)) 1) (a + 0) else 0) = 0
  rw [dite_eq_left hu, Nat.add_zero a]
  exact ordinary_no_tail_driver_vacant D.diagram D.top ha hv hL hcut (strideWindow h q)
    (by change a ≤ a + q.val; omega)

private theorem no_tail_source_zero_start {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D) (hz : Xw D (j : ℤ) = 0) :
    Xw (ω.compose D) ((j * ω.period.toNat : ℕ) : ℤ) = 0 ∧
      Yw (ω.compose D) ((j * ω.period.toNat : ℕ) : ℤ) = 0 := by
  have hh := ordinary_no_tail_source_panel_words hω ha hp hph hD hI
    (j := (j : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM)
  rw [Nat.cast_mul, hω.1.period_toNat_cast]
  exact ⟨hh.2.1, hh.2.2.1.trans hz⟩

private theorem no_tail_source_turned_zero_start {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D) (hz : Xw (rotate D) (j : ℤ) = 0) :
    Xw (rotate (ω.compose D)) ((j * ω.period.toNat : ℕ) : ℤ) = 0 ∧
      Yw (rotate (ω.compose D)) ((j * ω.period.toNat : ℕ) : ℤ) = 0 := by
  have ha' : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
  have hp' : 2 ≤ ω.rotate.period := by rwa [MarkedInner.period_rotate]
  have hph' : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
    simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
  have hD' := isConnectedSkew_rotate hD
  have hI' : SkewRibbonPeriod.interior (rotate D) = ∅ := by
    have hcard : (rotate D).card = D.card := by
      rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]
    rw [SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD'.1, hcard, span_rotate]
    exact (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD.1).mp hI
  have hh := no_tail_source_zero_start hω.rotate ha' hp' hph' hD' hI' hj
    (by rwa [span_rotate]) hz
  simpa only [MarkedInner.rotate_compose hD.2.1 ω, MarkedInner.period_rotate] using hh

open scoped Classical in
/-- The original source first rows, in the two actual directions, equal the
same live row on an occupied site and vanish on an actual zero port. -/
theorem ordinary_no_tail_original_source_rows {ω : MarkedInner} {D : Diagram} {N : ℕ}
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
    let ρ := noTailLiveRow w α (P.right * P.left)
    ∀ σ (q : Fin (w + 1)), oneTailBand (f σ) p w j 0 q =
      if oneTailBand (f σ) p w j 0 (Fin.last w) = 0 then 0 else ρ q := by
  classical
  intro F f p w ρ
  have hF := hω.1.isConnectedSkew_compose hD
  have hW := hω.nonemptyMark.2.1
  have hw : 0 < w := by exact_mod_cast (show (0 : ℤ) < w from hω.width_pos)
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < p by
      rw [hω.1.period_toNat_cast]; exact hω.width_lt_period)
  have hb := no_tail_original_rows_band_bound hN hwp hjM
  have hn : (noTailTopEval w (X - C α)) ≠ 0 :=
    (map_ne_zero_iff (noTailTopEval w)
      (positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw))).mpr
      (Polynomial.X_sub_C_ne_zero α)
  have ha₀ : 0 < j * p := Nat.mul_pos hj (by omega)
  obtain ⟨_, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨vf, vfr⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hF rfl
  have hTop := ordinary_no_tail_original_source_top_pair hω ha hp hph hD hI hNF hN hj hjM
  have hRes := ordinary_no_tail_original_source_residue_pair hω ha hp hph hD hI
    hNF hN hj hjM P hα
  dsimp only at hTop hRes
  have row (R : NoTailRead N) (hR : IsConnectedSkew R.diagram) (U : Diagram)
      (hU : IsConnectedSkew U) (hUw : span U = w)
      (hC : OrdinaryRibbonGridCuts R.diagram (span D) p w)
      (hCap : HasPhysicalSquareCutBefore R.diagram (w + 1)) (hV : NoTailVacant R.diagram w)
      (ε : ℤ) (hT : oneTailBand R p w j 0 (Fin.last w) =
        if ε = 0 then 0 else -(noTailTopEval w (X - C α))⁻¹)
      (hM : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2)
      (hPole : HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand R p w j)
        (if ε = 0 then 0 else -coframeTensor w 1 (P.right * P.left)))
      (hZ : ε = 0 → Xw R.diagram ((j * p : ℕ) : ℤ) = 0 ∧ Yw R.diagram ((j * p : ℕ) : ℤ) = 0)
      (hWords : ε ≠ 0 → ∀ k : ℕ, k ≤ w →
        Xw R.diagram ((j * p + k : ℕ) : ℤ) = Xw U k ∧
        Yw R.diagram ((j * p + k : ℕ) : ℤ) = Yw U k) (q : Fin (w + 1)) :
      oneTailBand R p w j 0 q =
        if oneTailBand R p w j 0 (Fin.last w) = 0 then 0 else ρ q := by
    have hL : HasPhysicalSquareCutBefore R.diagram (j * p) := hC.1 j hj hjM.le
    have hR' : HasPhysicalSquareCutBefore R.diagram (j * p + (w + 1)) := by
      simpa only [Nat.add_assoc] using hC.2 j hjM
    by_cases hh : ε = 0
    · rw [hT, ite_eq_left hh, ite_eq_left rfl, no_tail_original_rows_band_read R hb]
      exact no_tail_first_row_at_vacant_words R hR hb hL (hZ hh).1 (hZ hh).2 q
    · rw [hT, ite_eq_right hh, ite_eq_right (neg_ne_zero.mpr (inv_ne_zero hn)),
        no_tail_original_rows_band_read R hb]
      rw [ite_eq_right hh, no_tail_original_rows_band_read R hb] at hPole
      obtain ⟨B, hB, hB₀, _⟩ := ordinary_no_tail_live_regular_window R hR ha₀ hw hb
        hL hR' hCap hV hU hUw (hWords hh) α hM _ hPole
      exact ordinary_no_tail_live_regular_first_row α _ _ B hB hB₀ q
  have hαr : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile (rotate ω.W)).2 :=
    hα.trans (ordinary_no_tail_monic_of_connected_whole_eq (isConnectedSkew_rotate hW) hW
      span_rotate (cellSchur_rotate ω.W)).symm
  intro σ q
  cases σ
  · exact row (f false) hF ω.W hW rfl cf vf.2.2 vf.1 (Xw D (j : ℤ))
      (by rw [hTop.1, hα]) hα hRes.1
      (no_tail_source_zero_start hω ha hp hph hD hI hj hjM)
      (ordinary_no_tail_source_live_words hω ha hp hph hD hI hj hjM) q
  · exact row (f true) (isConnectedSkew_rotate hF) (rotate ω.W) (isConnectedSkew_rotate hW)
      span_rotate cfr vfr.2.2 vfr.1 (Xw (rotate D) (j : ℤ)) (by rw [hTop.2, hα]) hαr hRes.2
      (no_tail_source_turned_zero_start hω ha hp hph hD hI hj hjM)
      (ordinary_no_tail_source_turned_live_words hω ha hp hph hD hI hj hjM) q

open scoped Classical in
/-- After comparing the original unordered top allocation and subtracting the
whole live row, the actual mate's complete first row is known in each
direction. No absence of either zero-panel flag is assumed. -/
theorem ordinary_no_tail_original_mate_rows {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2) :
    let h := oneTailOriginalRead H hH hNH
    let p := ω.period.toNat
    let w := ω.width
    let ρ := noTailLiveRow w α (P.right * P.left)
    (∀ σ (q : Fin (w + 1)), oneTailBand (h σ) p w j 0 q =
      if oneTailBand (h σ) p w j 0 (Fin.last w) = 0 then 0 else ρ q) ∧
    (∀ σ, oneTailBand (h σ) p w j 0 (Fin.last w) ≠ 0 →
      ∃ B : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w),
        oneTailBand (h σ) p w j = B.map (noTailLowerEmbedding w) -
          (noTailTopEval w (X - C α))⁻¹ • (coframeTensor w 1 (P.right * P.left)).map
            (noTailLowerEmbedding w) ∧
        (∀ q, B 0 q = 0) ∧ ∀ i, B i (Fin.last w) = 0) := by
  classical
  intro h p w ρ
  let F := ω.compose D
  let hF := hω.1.isConnectedSkew_compose hD
  let f := oneTailOriginalRead F hF hNF
  let M := span D
  have hw : 0 < w := by exact_mod_cast (show (0 : ℤ) < w from hω.width_pos)
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < p by
      rw [hω.1.period_toNat_cast]; exact hω.width_lt_period)
  have hb := no_tail_original_rows_band_bound hN hwp hjM
  have ha₀ : 0 < j * p := Nat.mul_pos hj (by omega)
  obtain ⟨hGeom, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hGeom hwp cf cfr
  obtain ⟨vh, vhr⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hWhole
  have hA := ordinary_no_tail_actual_site_inventory hω ha hp hph hD hI
    hH hWhole hNF hNH hN hj hjM P hα
  have hTop := ordinary_no_tail_original_source_top_pair hω ha hp hph hD hI hNF hN hj hjM
  have hCount := ordinary_one_tail_original_top_inventory hF hH hWhole hNF hNH
    hN hw hwp cf cfr ch chr hj hjM
  let a (σ : Bool) := oneTailBand (h σ) p w j
  let b (σ : Bool) := oneTailBand (f σ) p w j
  let top (X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := X 0 (Fin.last w)
  have hCount' : (top (a false) = top (b false) ∧ top (a true) = top (b true)) ∨
      (top (a false) = top (b true) ∧ top (a true) = top (b false)) := hCount
  have hMarked : ∀ σ, top (a σ) ≠ 0 → top (a σ) = -(noTailTopEval w (X - C α))⁻¹ := by
    have hFwd (h' : top (b false) ≠ 0) : top (b false) = -(noTailTopEval w (X - C α))⁻¹ := by
      have e1 : top (b false) =
          if Xw D (j : ℤ) = 0 then 0 else -(noTailPanelMonic (cellProfile ω.W).2)⁻¹ := hTop.1
      by_cases hz : Xw D (j : ℤ) = 0
      · exact (h' (by rw [e1, ite_eq_left hz])).elim
      · rw [e1, ite_eq_right hz, hα]
    have hTurn (h' : top (b true) ≠ 0) : top (b true) = -(noTailTopEval w (X - C α))⁻¹ := by
      have e2 : top (b true) =
          if Xw (rotate D) (j : ℤ) = 0 then 0 else -(noTailPanelMonic (cellProfile ω.W).2)⁻¹ :=
        hTop.2
      by_cases hz : Xw (rotate D) (j : ℤ) = 0
      · exact (h' (by rw [e2, ite_eq_left hz])).elim
      · rw [e2, ite_eq_right hz, hα]
    intro σ hn
    rcases hCount' with hh | hh <;> cases σ
    · rw [hh.1] at hn ⊢
      exact hFwd hn
    · rw [hh.2] at hn ⊢
      exact hTurn hn
    · rw [hh.1] at hn ⊢
      exact hTurn hn
    · rw [hh.2] at hn ⊢
      exact hFwd hn
  have c (σ : Bool) : OrdinaryRibbonGridCuts (h σ).diagram M p w := by
    cases σ
    · exact ch
    · exact chr
  have hc (σ : Bool) : IsConnectedSkew (h σ).diagram := by
    cases σ
    · exact hH
    · exact isConnectedSkew_rotate hH
  have hl (σ : Bool) : HasPhysicalSquareCutBefore (h σ).diagram (j * p) := (c σ).1 j hj hjM.le
  have hr (σ : Bool) : HasPhysicalSquareCutBefore (h σ).diagram (j * p + (w + 1)) := by
    simpa only [Nat.add_assoc] using (c σ).2 j hjM
  have hv (σ : Bool) : NoTailVacant (h σ).diagram w ∧
      HasPhysicalSquareCutBefore (h σ).diagram (w + 1) := by
    cases σ
    · exact ⟨vh.1, vh.2.2⟩
    · exact ⟨vhr.1, vhr.2.2⟩
  have live (σ : Bool) (hn : top (a σ) ≠ 0) :
      ∃ B : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w),
        a σ = B.map (noTailLowerEmbedding w) -
          (noTailTopEval w (X - C α))⁻¹ • (coframeTensor w 1 (P.right * P.left)).map
            (noTailLowerEmbedding w) ∧
          (∀ q, B 0 q = 0) ∧ ∀ i, B i (Fin.last w) = 0 := by
    obtain ⟨U⟩ := (hA σ).2 hn
    have hT := hMarked σ hn
    have hRes := (hA σ).1
    beta_reduce at hRes
    change oneTailBand (h σ) p w j 0 (Fin.last w) ≠ 0 at hn
    rw [ite_eq_right hn, no_tail_original_rows_band_read (h σ) hb] at hRes
    change oneTailBand (h σ) p w j 0 (Fin.last w) = _ at hT
    rw [no_tail_original_rows_band_read (h σ) hb] at hT
    have hβ := ordinary_no_tail_actual_panel_monic (h σ) (hc σ) ha₀ hb
      (hl σ) (hr σ) U.connected U.width U.words
    have hβ' := inv_injective (neg_injective (hT.symm.trans hβ))
    dsimp only [a]
    rw [no_tail_original_rows_band_read (h σ) hb]
    exact ordinary_no_tail_live_regular_window (h σ) (hc σ) ha₀ hw hb (hl σ) (hr σ)
      (hv σ).2 (hv σ).1 U.connected U.width U.words α hβ' _ hRes
  have hLiveRow (σ : Bool) (hn : top (a σ) ≠ 0) :
      ∀ q, a σ 0 q = ρ q := by
    obtain ⟨B, hB, hB₀, _⟩ := live σ hn
    exact ordinary_no_tail_live_regular_first_row α _ (a σ) B hB hB₀
  have hPair : a false + a true = b false + b true :=
    ordinary_one_tail_original_band_pair hF hH hWhole hNF hNH hN hwp hjM
  have hRows := ordinary_no_tail_original_source_rows hω ha hp hph hD hI hNF hN hj hjM P hα
  have hEq (q : Fin (w + 1)) :
      a false 0 q + a true 0 q = (if top (a false) = 0 then 0 else ρ q) +
        (if top (a true) = 0 then 0 else ρ q) := by
    have he :
        a false 0 q + a true 0 q = b false 0 q + b true 0 q :=
      congrArg (fun X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => X 0 q) hPair
    calc
      _ = (if top (b false) = 0 then 0 else ρ q) +
          (if top (b true) = 0 then 0 else ρ q) := he.trans (congrArg₂ (· + ·)
            (hRows false q) (hRows true q))
      _ = _ := by
        rcases hCount' with hh | hh
        · rw [hh.1, hh.2]
        · rw [hh.1, hh.2, add_comm]
  have hr0 (q : Fin (w + 1)) : a false 0 q =
      (h false).Q (strideWindow hb 0) (strideWindow hb q) := by
    change oneTailBand (h false) p w j 0 q = _
    rw [no_tail_original_rows_band_read (h false) hb]
    rfl
  have hr1 (q : Fin (w + 1)) : a true 0 q =
      (h true).Q (strideWindow hb 0) (strideWindow hb q) := by
    change oneTailBand (h true) p w j 0 q = _
    rw [no_tail_original_rows_band_read (h true) hb]
    rfl
  have hout := ordinary_no_tail_actual_rows_from_live_subtraction (h false) (h true)
    (by omega) hb (hl false) (hr false) (hl true) (hr true) ρ
    (fun hn => funext fun q => (hr0 q).symm.trans (hLiveRow false (fun h0 => hn ((hr0 (Fin.last w)).symm.trans h0)) q))
    (fun hn => funext fun q => (hr1 q).symm.trans (hLiveRow true (fun h0 => hn ((hr1 (Fin.last w)).symm.trans h0)) q))
    (fun q => by
      have e := hEq q
      rw [hr0 q, hr1 q, show top (a false) = _ from hr0 (Fin.last w),
        show top (a true) = _ from hr1 (Fin.last w)] at e
      beta_reduce
      exact e)
  exact ⟨fun σ q => by
    cases σ
    · have e := (hr0 q).trans (congrFun hout.1 q)
      beta_reduce at e
      rw [← hr0 (Fin.last w)] at e
      exact e
    · have e := (hr1 q).trans (congrFun hout.2 q)
      beta_reduce at e
      rw [← hr1 (Fin.last w)] at e
      exact e, live⟩

end SkewRestorationBash
