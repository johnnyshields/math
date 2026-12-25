/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/NonspanningShortRibbon.lean (cited tensor)
import SkewRestorationTensor.ShortRibbonRestoration

/-!
# Nonspanning width-one ribbon chains

A zero width-one corner makes a cut on each side of its first site. Both end controls then
reflect to the opposite terminal diagonal at the last internal head. The physical paired pulse
on each adjacent edge reads the binary chain and rules out an exchange of the two diagonals.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

private theorem short_internal_cut_of_corner_zero {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hb : a + 1 < Prof.span P)
    (left : heightB P.cells (a - 1) = 1) (right : heightB P.cells (a + 1) = 1)
    (hz : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 0 1 = 0) :
    heightB P.cells a = 1 := by
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  let r : Fin (Prof.span P + 1) := ⟨a, by omega⟩
  let c : Fin (Prof.span P + 1) := ⟨a + 1, by omega⟩
  have he : Q r c = 0 := by
    change ext Q a (a + 1) = 0 at hz
    exact (ext_fin Q r c).symm.trans hz
  have hbt := (closedWord_wordX_wordY P.isConnectedSkew_cells)
  have hspan : span P.cells = Prof.span P := by
    simpa [Prof.span] using congrArg Int.toNat P.span_cells
  have ht : 0 < heightB P.cells a := hbt.height_pos _ (by omega)
  by_contra hn
  have hp : ∀ k, r.val ≤ k → k < c.val → 1 < heightB P.cells k := by
    intro j hj hj'
    have heq : j = a := by change a ≤ j at hj; change j < a + 1 at hj'; omega
    rw [heq]
    omega
  have hr : r.val = a := rfl
  have hc : c.val = a + 1 := rfl
  have hCorner := proper_component_corner_law P r c ha (Fin.lt_def.mpr (by omega)) hb left right hp
  have hEQ := proper_inverse_eq_projection_at_maximal_crossing P (p := a) (r := r) (c := c)
    (by omega) (by change a < a + 1; omega) (by
      intro i j hi hj hf
      by_cases hil : i.val < a
      · exact proper_proj_crossing_zero P (p := a - 1) (by omega) left (by omega) (by omega)
      · have hji : a + 1 < j.val := by omega
        exact proper_proj_crossing_zero P hb right (by omega) hji)
  obtain ⟨k, R, hR, hχ⟩ := hCorner
  have hnz : coeff (Prof.span R) (valueV (Prof.span R) (Prof.properPaddedInverse R) jtSeries) ≠ 0 :=
    (borderChi_eq_coeff (H := jtSeries) (Prof.properPaddedInverse R)) ▸
      Prof.borderChi_properPaddedInverse_ne_zero R
  rw [hEQ] at hχ
  change Q r c = _ at hχ
  rw [he] at hχ
  exact (inv_ne_zero hnz) hχ.symm

set_option maxHeartbeats 900000 in
-- The four physical derivative readouts are transported through the dependent profile indices.
/-- If all width-one source head pairs are nonspanning, the two mate terminal diagonals
are stationary individually, rather than only as an unordered pair. -/
theorem nonspanning_short_ribbon_diagonals {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (hw : χ.ω.width = 1) (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (zero : ∀ i, 0 < i → i < span χ.D →
      ribbonActualHead (cellProfile F).2 p 1 i 0 1 = 0 ∧
      ribbonActualHead (cellProfile (rotate F)).2 p 1 i 0 1 = 0) :
    ∀ i < span χ.D,
      ribbonActualHead (cellProfile H).2 p 1 i 1 1 = ribbonActualHead (cellProfile H).2 p 1 0 1 1 ∧
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 =
        ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1 := by
  let M := span χ.D
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  let x i := ribbonActualHead Q p 1 i 1 1
  let y i := ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1
  have hp0 : 0 < p := by have := (chart_numerics hp.symm hχ).2.1; omega
  have hM : 2 ≤ M := (chart_numerics hp.symm hχ).2.2.1
  have hspan : Prof.span Q = M * p + 1 := by
    rw [diagram_profile_operator_span H hH, ← span_eq_of_cellSchur_eq hF hH hS,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hpR : χ.rotate.period = p := chart_turn_period hp
  have hwR : χ.rotate.ω.width = 1 := (MarkedInner.width_rotate χ.ω).trans hw
  have spanR : span χ.rotate.D = M := span_rotate
  have ribbonR (i : ℕ) (hi : i < span χ.rotate.D) : heightB χ.rotate.D i = 1 := by
    rw [spanR] at hi
    change heightB (rotate χ.D) i = 1
    rw [heightB_rotate_reflect hχ.1 hi]
    exact ribbon _ (by omega)
  have hSR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have noCorner (i : ℕ) (hi : i < M) :
      ribbonActualHead Q p 1 i 0 1 = 0 ∧
        ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1 = 0 := by
    by_cases hi0 : i = 0
    · subst i
      exact ⟨ribbon_initial_head_row_zero Q p 1 1,
        ribbon_initial_head_row_zero (cellProfile (rotate H)).2 p 1 1⟩
    · have ho := ribbon_mate_internal_corner_unordered hF hH hS hχ hch hp ribbon
        (by omega) i (by omega) hi
      dsimp only at ho
      have ht : Fin.last 1 = (1 : Fin 2) := by decide
      rw [hw, ht] at ho
      obtain ⟨z, z'⟩ := zero i (by omega) hi
      exact ho.elim (fun e => ⟨e.1.symm.trans z, e.2.symm.trans z'⟩)
        (fun e => ⟨e.2.symm.trans z', e.1.symm.trans z⟩)
  have bins (i : ℕ) (hi : i < M) : (x i = 0 ∨ x i = 1) ∧ (y i = 0 ∨ y i = 1) := by
    let j := max 1 i
    have hj : j < M := max_lt (by omega) hi
    have hj0 : 0 < j := (Nat.succ_pos 0).trans_le (le_max_left ..)
    have e := short_ribbon_mate_head_cases hF hH hS hχ hch hp ribbon hw j hj0 hj
    have e' := short_ribbon_mate_head_cases (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH)
      hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR j hj0 (spanR.symm ▸ hj)
    by_cases h0 : i = 0
    · subst i
      exact ⟨e.1, e'.1⟩
    · have hji : j = i := max_eq_right (by omega)
      have hz := noCorner j hj
      have a := e.2.resolve_right (fun h => h.1 hz.1)
      have b := e'.2.resolve_right (fun h => h.1 hz.2)
      exact ⟨hji ▸ a.2.2, hji ▸ b.2.2⟩
  have sums (i : ℕ) (hi : i < M) : x i + y i = x (M - 1) + y (M - 1) :=
    (short_ribbon_mate_paired_diagonal_stationary hF hH hS hχ hch hp ribbon hw i hi).trans
      (short_ribbon_mate_paired_diagonal_stationary hF hH hS hχ hch hp ribbon hw (M - 1)
        (by omega)).symm
  let V := projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries
  let V' := projOp (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries
  have findCuts (s : ℕ) (hs : 0 < s) (hsm : s < M) :
      heightB Q.cells (s * p - 1) = 1 ∧ heightB Q.cells (s * p) = 1 ∧
        heightB Q.rotate.cells (s * p - 1) = 1 ∧ heightB Q.rotate.cells (s * p) = 1 := by
    have pre := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (s - 1) (by omega)
    have post := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon s hsm
    rw [show s - 1 + 1 = s by omega] at pre
    rw [hw] at post
    have lo := (diagram_profile_height H hH (s * p - 1)).trans pre.2.1
    have hi := (diagram_profile_height H hH (s * p + 1)).trans post.1.1
    have lo' := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH)
      (s * p - 1)).trans pre.2.2
    have hi' := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH)
      (s * p + 1)).trans post.1.2
    rw [cellProfile_rotate hH] at lo' hi'
    have he : s * p + 1 < Prof.span Q := by
      rw [hspan]
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hsm hp0) _
    have he' : s * p + 1 < Prof.span Q.rotate := by rwa [operator_span_rotate]
    have hpos := Nat.mul_pos hs hp0
    have hz := noCorner s hsm
    rw [cellProfile_rotate hH] at hz
    exact ⟨lo, short_internal_cut_of_corner_zero Q hpos he lo hi hz.1,
      lo', short_internal_cut_of_corner_zero Q.rotate hpos he' lo' hi' hz.2⟩
  have hcut := findCuts 1 (by omega) (by omega)
  have hlast := findCuts (M - 1) (by omega) (by omega)
  have middle : (M - 1) * p + p = M * p := by
    calc
      _ = (M - 1 + 1) * p := by simpa only [one_mul] using (Nat.add_mul (M - 1) 1 p).symm
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ M)]
  have href : Prof.span Q - p = (M - 1) * p + 1 := by rw [hspan]; omega
  have href' : Prof.span Q.rotate - p = (M - 1) * p + 1 := by rwa [operator_span_rotate]
  have rightCut : heightB Q.cells (Prof.span Q - p) = 1 ∧
      heightB Q.rotate.cells (Prof.span Q - p) = 1 := by
    have h := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (M - 1) (by omega)
    rw [hw] at h
    constructor
    · rw [href, diagram_profile_height H hH]
      exact h.1.1
    · rw [href]
      have he := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) _).trans h.1.2
      rw [cellProfile_rotate hH] at he
      exact he
  have hpp : p < Prof.span Q := by
    rw [hspan]
    have he := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    simp only [one_mul] at he
    omega
  have vp : ext V p p = y (M - 1) := by
    have he := short_actual_reflected_singleton Q hp0 hpp
      (by simpa only [one_mul] using hcut.1) (by simpa only [one_mul] using hcut.2.1)
      (by rw [href, Nat.add_sub_cancel]; exact hlast.2.2.2) rightCut.2
    change ext V (p + 0) (p + 0) = ext V' (Prof.span Q - p + 0) (Prof.span Q - p + 0) at he
    change ext V p p = blk (projOp (Prof.span (cellProfile (rotate H)).2)
      (Prof.properPaddedInverse (cellProfile (rotate H)).2) jtSeries)
        ((M - 1) * p) ((M - 1) * p) 2 1 1
    rw [cellProfile_rotate hH]
    change ext V p p = ext V' ((M - 1) * p + 1) ((M - 1) * p + 1)
    simpa only [Nat.add_zero, href] using he
  have hQQ : Q.rotate.rotate = Q := by
    have e := cellProfile_rotate (isConnectedSkew_rotate hH)
    rw [rotate_rotate, cellProfile_rotate hH] at e
    have ee : (⟨(cellProfile H).1, Q⟩ : Sigma Profile) =
        ⟨(cellProfile H).1, Q.rotate.rotate⟩ := e
    exact (eq_of_heq (Sigma.mk.inj_iff.mp ee).2).symm
  have vp' : ext V' p p = x (M - 1) := by
    have he := short_actual_reflected_singleton Q.rotate hp0 (by rwa [operator_span_rotate])
      (by simpa only [one_mul] using hcut.2.2.1) (by simpa only [one_mul] using hcut.2.2.2)
      (by rw [hQQ, href', Nat.add_sub_cancel]; exact hlast.2.1)
      (by rw [hQQ, operator_span_rotate]; exact rightCut.1)
    rw [hQQ] at he
    change ext V' p p = ext V ((M - 1) * p + 1) ((M - 1) * p + 1)
    change ext V' (p + 0) (p + 0) = ext V (Prof.span Q.rotate - p + 0)
      (Prof.span Q.rotate - p + 0) at he
    simpa only [Nat.add_zero, href'] using he
  have motion (i : ℕ) (hi : i < M - 1) :
      (x (i + 1) * (1 - x i) + y (M - 1) * (x i - x (i + 1))) +
        (y (i + 1) * (1 - y i) + x (M - 1) * (y i - y (i + 1))) = 0 := by
    have hzi := noCorner i (by omega)
    have hsrc := short_ribbon_source_corners_of_mate_zero hF hH hS hχ hch hp ribbon hw i
      (by omega) hzi.1 hzi.2
    have hF0 := short_ribbon_source_edge_zero hF hχ hch hp ribbon hw i (by omega) hsrc.1
    have hFR0 := short_ribbon_source_edge_zero (isConnectedSkew_rotate hF) hχ.rotate
      (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR i (by rw [spanR]; omega) hsrc.2
    have hH0 := short_ribbon_mate_edge_bottom hF hH hS hχ hch hp ribbon hw i (by omega) hzi.1
    have hHR0 := short_ribbon_mate_edge_bottom (isConnectedSkew_rotate hF)
      (isConnectedSkew_rotate hH) hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR
      ribbonR hwR i (by rw [spanR]; omega) hzi.2
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ p)
    have hs : P.schur = Q.schur := by
      rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
      exact hS
    have hd := operator_span_eq_of_schur_eq P Q hs
    have hpair := paired_proper_derivative_blocks_eq P Q hs D ((i + 1) * p) (i * p) 2
    have read := congrArg (fun T : Matrix (Fin 2) (Fin 2) LambdaField => T 1 1) hpair
    dsimp only at read hF0 hFR0 hH0 hHR0
    simp only [Matrix.add_apply] at read
    rw [cellProfile_rotate hF] at hFR0
    rw [cellProfile_rotate hH] at hHR0
    dsimp only at hFR0 hHR0
    let pulse (n : ℕ) := properDirection n ((X : LambdaField⟦X⟧) ^ p)
    have hDR : pulse (Prof.span P.rotate) = D := congrArg pulse (operator_span_rotate P)
    have hHQ : pulse (Prof.span Q) = D := congrArg pulse hd.symm
    have hHQR : pulse (Prof.span Q.rotate) = D :=
      (congrArg pulse (operator_span_rotate Q)).trans hHQ
    change blk (matD (pulse (Prof.span P.rotate)) _) _ _ 2 1 1 = _ at hFR0
    change blk (matD (pulse (Prof.span Q)) _) _ _ 2 1 1 = _ at hH0
    change blk (matD (pulse (Prof.span Q.rotate)) _) _ _ 2 1 1 = _ at hHR0
    rw [hDR] at hFR0
    rw [hHQ] at hH0
    rw [hHQR] at hHR0
    let observed {n : ℕ} (R : Profile n) : LambdaField :=
      blk (matD D (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries))
        ((i + 1) * p) (i * p) 2 1 1
    change observed P + observed P.rotate = observed Q + observed Q.rotate at read
    change observed P = 0 at hF0
    change observed P.rotate = 0 at hFR0
    have yturn (j : ℕ) : y j = ribbonActualHead Q.rotate p 1 j 1 1 := by
      dsimp [y, Q]
      rw [cellProfile_rotate hH]
    have eH : observed Q = x (i + 1) * (1 - x i) + ext V p p * (x i - x (i + 1)) := hH0
    have eHR : observed Q.rotate =
        y (i + 1) * (1 - y i) + ext V' p p * (y i - y (i + 1)) := by
      rw [yturn (i + 1), yturn i]
      exact hHR0
    rw [← vp, ← vp', ← eH, ← eHR, ← read, hF0, hFR0, zero_add]
  have stat := short_field_binary_paired_motion_stationary (M - 1) x y
    (fun i hi => (bins i (by omega)).1) (fun i hi => (bins i (by omega)).2)
    (fun i hi => sums i (by omega)) motion
  intro i hi
  exact ⟨(stat i (by omega)).1.trans (stat 0 (by omega)).1.symm,
    (stat i (by omega)).2.trans (stat 0 (by omega)).2.symm⟩

/-- A short width-one ribbon restores if neither member spans in any internal source pair. -/
theorem restore_nonspanning_short_ribbon {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (hw : χ.ω.width = 1) (hlen : p - χ.ω.width - 1 ≤ 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (zero : ∀ i, 0 < i → i < span χ.D →
      ribbonActualHead (cellProfile F).2 p 1 i 0 1 = 0 ∧
        ribbonActualHead (cellProfile (rotate F)).2 p 1 i 0 1 = 0) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card :=
  restore_short_ribbon_of_diagonals hF hH hS hχ hch hp hw hlen ribbon
    (fun i _ hi => nonspanning_short_ribbon_diagonals hF hH hS hχ hch hp hw ribbon zero i hi)

/-- The entire class of a short width-one nonspanning ribbon is its prescribed marked fiber. -/
theorem nonspanning_short_ribbon_fiber_class_eq {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hw : χ.ω.width = 1)
    (hlen : p - χ.ω.width - 1 ≤ 1) (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (zero : ∀ i, 0 < i → i < span χ.D →
      ribbonActualHead (cellProfile χ.parent).2 p 1 i 0 1 = 0 ∧
        ribbonActualHead (cellProfile (rotate χ.parent)).2 p 1 i 0 1 = 0) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hp2 := (chart_numerics hp.symm hχ).2.1
  have prime : p.Prime := by
    have h : p = 2 ∨ p = 3 := by omega
    rcases h with rfl | rfl <;> decide
  apply prime_pitch_fiber_class_eq prime hχ hp
  intro H hH
  have hF := hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨_, ψ, hψ, hψH, hψp, _⟩ := restore_nonspanning_short_ribbon hF hH.1 hH.2.symm hχ
    ⟨0, translate_zero.symm⟩ hp hw hlen ribbon zero
  exact ⟨ψ, hψ, hψH, hψp⟩

end SkewRestorationTensor
