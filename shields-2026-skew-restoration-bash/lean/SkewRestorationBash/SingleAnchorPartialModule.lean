/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CommonCut
import SkewRestorationBash.SameChildGauge
import SkewCoframeRigidity.Stationary.NeitherCase
import SkewAreaInduction.SingleAnchorRestoration

/-!
# Opposite directional module at a finite cutoff

The original whole equality gives the paired product. A forward comparison needs
only its measured prefix and a normalized grid quotient against the source. The
comparison diagram is never assumed whole-equal to the source.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open scoped Polynomial

private theorem singleAnchor_adjacent_height_one {H Y : Diagram} (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H)) {d : ℤ} {y : ℤ × ℤ}
    (hd : d ∈ contents H) (hdY : d ∉ contents Y) (hy : y ∈ Y)
    (h₁ : d ≤ content y + 1) (h₂ : content y ≤ d + 1) : height H d = 1 := by
  have hI : IsSkew (SkewRibbonPeriod.interior H) := CornerGluing.IsSkew.interior hH.1
  by_contra h
  have hpos := diagLo_le_diagHi hd
  have htwo : 2 ≤ height H d := by unfold height at h ⊢; omega
  obtain ⟨x, hx, hxd⟩ := SkewRibbonPeriod.exists_interior_of_height hH.1 hd htwo
  have hr := Plan.diagReach_of_content_le_one hI (component_subset hY hy) hx
    (by omega : content x ≤ content y + 1) (by omega : content y ≤ content x + 1)
  exact hdY (hxd ▸ content_mem_contents (mem_component_of_reach hY hy hr))

/-- The actual lower cut of a positioned anchor. Every proper row below the
cut has its paired column below the cut, including coincident scalar flags. -/
theorem single_anchor_actual_lower_cut {H Y : Diagram} (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    {a : ℕ} (hpos : minContent Y = minContent H + (a : ℤ)) :
    0 < a ∧ a ≤ span H ∧ HasPhysicalSquareCutBefore H a := by
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hHS := span_eq_of_isConnectedSkew hH
  obtain ⟨y, hy, hyd⟩ := Finset.mem_image.mp (minContent_mem hYc.2.1)
  obtain ⟨hleft, hright⟩ := CornerGluing.interior_content_strict hH (component_subset hY hy)
  change minContent H < content y at hleft
  change content y < maxContent H at hright
  have ha : 0 < a := by omega
  have haH : a ≤ span H := by omega
  let k := (a : ℤ) - 1
  let d := minContent H + k
  have hd : d = minContent Y - 1 := by dsimp only [d, k]; omega
  have hdH : d ∈ contents H :=
    (isConnectedSkew_iff_diagonal.mp hH).mem_contents_iff.mpr
      ⟨by dsimp only [d, k]; omega, by omega⟩
  have hdY : d ∉ contents Y := fun he => by have := minContent_le he; omega
  have hh := singleAnchor_adjacent_height_one hH hY hdH hdY hy (by omega) (by omega)
  have hw : hwd H ((a : ℤ) - 1) = 1 :=
    (hwd_eq_height hH (k := k) (by dsimp only [k]; omega) (by dsimp only [k]; omega)).trans hh
  exact ⟨ha, haH, nativeCut_of_hwd_pred hH ha haH hw⟩

/-- The first diagonal after the actual interior anchor has height one. Otherwise
an interior cell on the next diagonal would lie in the same connected component. -/
theorem single_anchor_actual_upper_cut {H Y : Diagram} (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    {a C : ℕ} (hpos : minContent Y = minContent H + (a : ℤ)) (hC : C = a + span Y) :
    C + 1 ≤ span H ∧ hwd H (C : ℤ) = 1 := by
  have hI : IsSkew (SkewRibbonPeriod.interior H) := CornerGluing.IsSkew.interior hH.1
  have hYc := isConnectedSkew_component hI hY
  have hYS := span_eq_of_isConnectedSkew hYc
  have hHS := span_eq_of_isConnectedSkew hH
  let d := minContent H + (C : ℤ)
  have hd : d = maxContent Y + 1 := by dsimp only [d]; omega
  obtain ⟨y, hy, hyd⟩ := Finset.mem_image.mp (maxContent_mem hYc.2.1)
  have hyH := (CornerGluing.interior_content_strict hH (component_subset hY hy)).2
  change content y < maxContent H at hyH
  have hbound : C + 1 ≤ span H := by dsimp only [d] at hd; omega
  have hcont : d ∈ contents H :=
    (isConnectedSkew_iff_diagonal.mp hH).mem_contents_iff.mpr
      ⟨by dsimp only [d]; omega, by omega⟩
  have hnot : d ∉ contents Y := fun he => by have := le_maxContent he; omega
  have hheight := singleAnchor_adjacent_height_one hH hY hcont hnot hy (by omega) (by omega)
  exact ⟨hbound, (hwd_eq_height hH (by positivity) (by omega)).trans hheight⟩

/-- The inclusive physical forward read from a literal positioned anchor
comparison. Its two cuts are the actual final height-one diagonals, not cuts
introduced by truncating a minor. The earlier equality is only a short prefix. -/
theorem single_anchor_forward_prefix_of_literal_comparison {H G Y Z : Diagram}
    (hH : IsConnectedSkew H) (hG : IsConnectedSkew G)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hZ : Z ∈ edgeComponents (SkewRibbonPeriod.interior G))
    {a C : ℕ} (hC : C = a + span Y)
    (hYpos : minContent Y = minContent H + (a : ℤ))
    (hZpos : minContent Z = minContent G + (a : ℤ))
    {v : ℤ × ℤ} (hZY : Z = translate v Y)
    (hStart : ∀ i < a, (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe G).coeff i) :
    ∀ i < C + 1, (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe G).coeff i := by
  have hZC : C = a + span Z := by rw [hZY, span_translate]; exact hC
  obtain ⟨hCH, hh⟩ := single_anchor_actual_upper_cut hH hY hYpos hC
  obtain ⟨hCG, hg⟩ := single_anchor_actual_upper_cut hG hZ hZpos hZC
  have haH : a < span H := by omega
  have haG : a < span G := by omega
  have hh' : hwd H (((C + 1 : ℕ) : ℤ) - 1) = 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hh
  have hg' : hwd G (((C + 1 : ℕ) : ℤ) - 1) = 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hg
  intro i hi
  refine cell_coframe_window_of_words hH hG (Nat.succ_pos C) hCH hCG hh' hg' ?_ hi
  intro j hj
  have hjY : (j : ℤ) ≤ (a : ℤ) + span Y := by
    have hj' : j ≤ a + span Y := by omega
    exact_mod_cast hj'
  exact lower_window_words_of_literal_anchor hH hG hY hZ haH haG hYpos hZpos hZY hStart
    (Int.natCast_nonneg j) hjY

private theorem singleAnchor_mul_prefix {K : Type*} [Semiring K] {A B B' : K[X]}
    {L k : ℕ} (h : ∀ j < L, B.coeff j = B'.coeff j) (hk : k < L) :
    (A * B).coeff k = (A * B').coeff k := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [h ij.2 (by omega)]

/-- The paired product part of `a20completion:partial-module`. The forward
read is inclusive through `C`; the resulting opposite trace is strict at its
true cut `b`, also when `b = C + 1`. `G` need not have the original whole. -/
theorem single_anchor_opposite_module_of_forward_prefix {F H G : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {b C : ℕ} (hL : min b (C + 1) ≤ span F) (Q : PhysicalCoframeField[X])
    (hRG : ∀ j < C + 1, (cellPhysicalCoframe H).coeff j = (cellPhysicalCoframe G).coeff j)
    (hQ : ∀ j < min b (C + 1), (cellPhysicalCoframe F).coeff j =
      (cellPhysicalCoframe G * Q).coeff j) :
    ∀ j < min b (C + 1), (cellPhysicalCoframe (rotate H)).coeff j =
      (cellPhysicalCoframe (rotate F) * Q).coeff j := by
  let L := min b (C + 1)
  let RH := cellPhysicalCoframe H
  let RG := cellPhysicalCoframe G
  let RF := cellPhysicalCoframe F
  let LH := cellPhysicalCoframe (rotate H)
  let LF := cellPhysicalCoframe (rotate F)
  have hPair := original_paired_coframe_product_before_cut hF hH hwhole hL
  have hBridge : ∀ j < L, (LH * RG).coeff j = ((LF * Q) * RG).coeff j := by
    intro j hj
    have hjC : j < C + 1 := hj.trans_le (min_le_right _ _)
    calc
      _ = (LH * RH).coeff j := (singleAnchor_mul_prefix (A := LH) hRG hjC).symm
      _ = (LF * RF).coeff j := hPair j hj
      _ = (LF * (RG * Q)).coeff j := singleAnchor_mul_prefix hQ hj
      _ = _ := by rw [mul_comm RG Q, ← mul_assoc]
  have h := SkewCoframeRigidity.Coframe.series_eq_of_mul_eq_trunc L RG
    (cellPhysicalCoframe_coeff_zero G) (LH : PowerSeries PhysicalCoframeField) (LF * Q)
    (fun j hj => by simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using hBridge j hj)
  intro j hj
  simpa only [Polynomial.coeff_coe] using h j hj

/-- A common actual native probe gives the relative grid quotient of two
finite moving coframes. Apply the original paired product only after taking
that quotient in the forward direction. The finite gauges have exactly the
needed size; neither original is assigned an extra cut. -/
theorem single_anchor_opposite_module_of_native_gauges {F H G : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {b C p : ℕ} (hL : min b (C + 1) ≤ span F)
    (hRG : ∀ j < C + 1, (cellPhysicalCoframe H).coeff j = (cellPhysicalCoframe G).coeff j)
    (g₀ : (Matrix (Fin (min b (C + 1))) (Fin (min b (C + 1))) PhysicalCoframeField)ˣ)
    (u v : ℕ → PhysicalCoframeField) (hu : u 0 = 1) (hv : v 0 = 1)
    (hup : NativeGridSupported p u) (hvp : NativeGridSupported p v)
    (huF : toeplitzGaugeUnit (min b (C + 1)) (cellPhysicalCoframe_coeff_zero F) =
      g₀ * toeplitzGaugeUnit (min b (C + 1)) hu)
    (hvG : toeplitzGaugeUnit (min b (C + 1)) (cellPhysicalCoframe_coeff_zero G) =
      g₀ * toeplitzGaugeUnit (min b (C + 1)) hv) :
    ∃ Q : PhysicalCoframeField[X], NativeGridSupported p Q.coeff ∧
      ∀ j < min b (C + 1), (cellPhysicalCoframe (rotate H)).coeff j =
        (cellPhysicalCoframe (rotate F) * Q).coeff j := by
  let L := min b (C + 1)
  let RF := cellPhysicalCoframe F
  let RG := cellPhysicalCoframe G
  obtain ⟨a, ha₀, hap, hrel⟩ := native_relative_toeplitz_unit _ _ g₀ u v hu hv hup hvp huF hvG
  let Q := PowerSeries.trunc L (PowerSeries.mk a)
  have hQa (j : ℕ) (hj : j < L) : Q.coeff j = a j := by
    simp only [Q, PowerSeries.coeff_trunc, ite_eq_left hj, PowerSeries.coeff_mk]
  have hQp : NativeGridSupported p Q.coeff := by
    intro j hj
    by_cases h : j < L
    · exact (hQa j h).trans (hap j hj)
    · simp only [Q, PowerSeries.coeff_trunc, ite_eq_right h]
  have hQ : ∀ j < L, RF.coeff j = (RG * Q).coeff j := by
    intro j hj
    let i : Fin L := ⟨j, hj⟩
    let o : Fin L := ⟨0, by omega⟩
    have hmat : Shields.toeplitzLower RF.coeff L =
        Shields.toeplitzLower RG.coeff L * Shields.toeplitzLower a L := by
      exact congrArg Units.val hrel
    rw [Shields.toeplitzLower_mul] at hmat
    have he := congrArg (fun B : Matrix (Fin L) (Fin L) PhysicalCoframeField => B i o) hmat
    have hco : RF.coeff j = Shields.convCoeff RG.coeff a j := by
      simpa only [Shields.toeplitzLower_apply, i, o, Nat.zero_le, ite_true, Nat.sub_zero] using he
    rw [hco, mul_comm RG Q, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Shields.convCoeff]
    refine Finset.sum_congr rfl fun l hl => ?_
    change RG.coeff (j - l) * a l = Q.coeff l * RG.coeff (j - l)
    rw [hQa l ((Finset.mem_range.mp hl).trans_le (Nat.succ_le_of_lt hj)), mul_comm]
  exact ⟨Q, hQp, single_anchor_opposite_module_of_forward_prefix hF hH hwhole hL Q hRG hQ⟩

end SkewRestorationBash
