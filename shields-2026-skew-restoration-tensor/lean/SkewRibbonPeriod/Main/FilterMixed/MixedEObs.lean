-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEObs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEObs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEObs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedEMain
import SkewRibbonPeriod.Main.FilterMixed.MixedFromObs

/-!
# The exact observer constants of the two mixed states

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`: `D(z) = w_c (1 - T_R - T_L)`) and section "Type and clock
compatibility" (`prop:clocks`: "for mixed/mixed charts the genuine relation is `T_R + T_L = 1`").

With one end degenerate the other has `[z⁰] T = 1 - b`, `b` the exact constant coefficient of the
degenerate end: `b = 0` when its top index is not a row of the return, `b = 1` when it is a unit
of the return, whose projection is exactly `1` (`proj_top_unit`).  `RowObs` and `ColObs` follow
from the Hall zero of the mixed competing chart and the Boolean state of the absent end
(`mixedQuotients_of_boolean`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

theorem rdU_top {S : Diagram} (hSc : IsConnectedSkew S) (astar : ℤ) (r : ℕ) :
    rdU S astar r r = hnu 0 := by
  unfold rdU readNu readGen
  simp only [sub_self, Int.toNat_zero, zero_add, Finset.sum_range_one, Nat.cast_zero, one_mul]
  rw [Polynomial.coeff_map, leftBase_coeff_zero _ _ _ (fun i => srcRows_lt_span hSc i), map_one,
    mul_one]

theorem rdL_top {S : Diagram} (hSc : IsConnectedSkew S) (astar : ℤ) (r : ℕ) :
    rdL S astar r r = hnu 0 := by
  unfold rdL readNu readGen
  simp only [sub_self, Int.toNat_zero, zero_add, Finset.sum_range_one, Nat.cast_zero, one_mul]
  rw [Polynomial.coeff_map, rightBase_coeff_zero _ _ (fun j => srcCols_pos hSc j), map_one,
    mul_one]

namespace HallPairData

variable {S : Diagram} {g r B : ℕ} {T Tu T2 : CapTemplate}

theorem rows_u_le (P : HallPairData S g r B T Tu T2) :
    ∀ i ∈ (coreSetup Tu (retUp S B g r) P.disj_u.1 P.disj_u.2).I₀ ∪
      (coreSetup Tu (retUp S B g r) P.disj_u.1 P.disj_u.2).Z, i ≤ (r : ℤ) := by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · have := (Tu.core_range i (Finset.mem_union_left _ h)).2
    have := P.hcu
    omega
  · have := refColsOf_range (Finset.mem_inter.mp h).2
    omega

theorem rows_v_le (P : HallPairData S g r B T Tu T2) :
    ∀ i ∈ (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) P.disj_v'.1
      P.disj_v'.2).I₀ ∪ (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c))
      P.disj_v'.1 P.disj_v'.2).Z, i ≤ (r : ℤ) := by
  intro i hi
  have hc := P.hcv
  rcases Finset.mem_union.mp hi with h | h
  · have := (T2.reflectT.core_range i (Finset.mem_union_left _ h)).2
    change i ≤ T2.c at this
    omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
    have := lowRowsOf_range (Finset.mem_inter.mp hj).1
    simp only [ProjSetup.refl_apply]
    omega

/-- Lower end absent from the return: `[z⁰] T_R = 1`. -/
theorem obsOne_upper_zero (P : HallPairData S g r B T Tu T2) {L : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hB1 : 1 ≤ B) (hBL : B < L) (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (hu : Tu.ActiveUp) (hcapu : Tu.c ∈ Tu.I₀) (Zu : Finset ℤ) (hZu : Zu = retUp S B g r)
    (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hnot : T2.reflectT.c ∉ T2.reflectT.I₀ ∪ (retLow S B g r).map (ProjSetup.refl T2.c)) :
    Response.ObsOne Tu hu hcapu Zu hIu hCu (epsH true) := by
  refine obsOne_upper_of_hall P hSc hPS hspS hr0 hrg hB1 hBL hast hW hu hcapu Zu hZu hIu hCu
    (epsH true) 0 (by simp [epsH]) fun yLR _ => ?_
  have hc : T2.reflectT.c = (r : ℤ) := P.hcv
  exact numer_coeff_zero_of_not_mem _ (r : ℤ) P.rows_v_le (by rw [← hc]; exact hnot) yLR

/-- Lower end a unit at the top of the return: `[z⁰] T_R = 0`. -/
theorem obsOne_upper_one (P : HallPairData S g r B T Tu T2) {L : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hB1 : 1 ≤ B) (hBL : B < L) (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (hu : Tu.ActiveUp) (hcapu : Tu.c ∈ Tu.I₀) (Zu : Finset ℤ) (hZu : Zu = retUp S B g r)
    (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hunit : T2.reflectT.c ∈ (retLow S B g r).map (ProjSetup.refl T2.c))
    (hnotI : T2.reflectT.c ∉ T2.reflectT.I₀) :
    Response.ObsOne Tu hu hcapu Zu hIu hCu (epsH false) := by
  refine obsOne_upper_of_hall P hSc hPS hspS hr0 hrg hB1 hBL hast hW hu hcapu Zu hZu hIu hCu
    (epsH false) 1 (by simp [epsH]) fun yLR hyLR => ?_
  have hc : T2.reflectT.c = (r : ℤ) := P.hcv
  have hm : (r : ℤ) ∈ (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c))
      P.disj_v'.1 P.disj_v'.2).Z := by rw [← hc]; exact hunit
  rw [coeff_zero_numer_unit _ (r : ℤ) hm (fun i hi => ?_) (fun z hz => P.rows_v_le z
    (Finset.mem_union_right _ hz)) yLR]
  · exact proj_top_unit _ (r : ℤ) hm (fun i hi => P.rows_v_le i hi) _ yLR hyLR (by
      rw [rdL_top hSc])
  · have := P.rows_v_le i (Finset.mem_union_left _ hi)
    have hne : i ≠ (r : ℤ) := fun h => hnotI (by rw [hc, ← h]; exact hi)
    omega

/-- Upper end absent from the return: `[z⁰] T_L = 1`. -/
theorem obsOne_lower_zero (P : HallPairData S g r B T Tu T2) {L : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hB1 : 1 ≤ B) (hBL : B < L) (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (Tv : CapTemplate) (hTv : T2.reflectT = Tv) (hv : Tv.ActiveUp) (hcapv : Tv.c ∈ Tv.I₀)
    (Zv : Finset ℤ) (hZv : Zv = (retLow S B g r).map (ProjSetup.refl T2.c))
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv)
    (hnot : Tu.c ∉ Tu.I₀ ∪ retUp S B g r) :
    Response.ObsOne Tv hv hcapv Zv hIv hCv (epsH true) := by
  refine obsOne_lower_of_hall P hSc hPS hspS hr0 hrg hB1 hBL hast hW Tv hTv hv hcapv Zv hZv hIv hCv
    (epsH true) 0 (by simp [epsH]) fun yR _ => ?_
  have hc : Tu.c = (r : ℤ) := P.hcu
  exact numer_coeff_zero_of_not_mem _ (r : ℤ) P.rows_u_le (by rw [← hc]; exact hnot) yR

/-- Upper end a unit at the top of the return: `[z⁰] T_L = 0`. -/
theorem obsOne_lower_one (P : HallPairData S g r B T Tu T2) {L : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hB1 : 1 ≤ B) (hBL : B < L) (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (Tv : CapTemplate) (hTv : T2.reflectT = Tv) (hv : Tv.ActiveUp) (hcapv : Tv.c ∈ Tv.I₀)
    (Zv : Finset ℤ) (hZv : Zv = (retLow S B g r).map (ProjSetup.refl T2.c))
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv)
    (hunit : Tu.c ∈ retUp S B g r) (hnotI : Tu.c ∉ Tu.I₀) :
    Response.ObsOne Tv hv hcapv Zv hIv hCv (epsH false) := by
  refine obsOne_lower_of_hall P hSc hPS hspS hr0 hrg hB1 hBL hast hW Tv hTv hv hcapv Zv hZv hIv hCv
    (epsH false) 1 (by simp [epsH]) fun yR hyR => ?_
  have hc : Tu.c = (r : ℤ) := P.hcu
  have hm : (r : ℤ) ∈ (coreSetup Tu (retUp S B g r) P.disj_u.1 P.disj_u.2).Z := by
    rw [← hc]; exact hunit
  rw [coeff_zero_numer_unit _ (r : ℤ) hm (fun i hi => ?_) (fun z hz => P.rows_u_le z
    (Finset.mem_union_right _ hz)) yR]
  · exact proj_top_unit _ (r : ℤ) hm (fun i hi => P.rows_u_le i hi) _ yR hyR (by
      rw [rdU_top hSc])
  · have := P.rows_u_le i (Finset.mem_union_left _ hi)
    have hne : i ≠ (r : ℤ) := fun h => hnotI (by rw [hc, ← h]; exact hi)
    omega

end HallPairData

end SkewRibbonPeriod
