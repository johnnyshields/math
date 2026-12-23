-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEQuot.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEQuot.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedEQuot.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedEBool
import SkewRibbonPeriod.Main.FilterMixed.ObserverQuotients

/-!
# The exact observer constants of a mixed pair of ends

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`: `D(z) = w_c (1 - T_R - T_L)`) and section "Type and clock
compatibility" (`prop:clocks`: "for mixed/mixed charts the genuine relation is `T_R + T_L = 1`").

`HallPairData` gathers the facts about a pair of ends `(Tu, T2.reflectT)` of a source with the
Hall zero at `q = B g` that the argument consumes.  For every pair of projections of the cap
systems, the quotients `T_R`, `T_L` of the return numerators by the cap series have
`[z⁰] T_R + [z⁰] T_L = 1` (`obsPair_of_hall`, the exact Hall identity `mixed_hall_sum`), and with one
end degenerate `[z⁰] T = 1 - b` where `b` is the exact constant coefficient of the degenerate end
(`obsOne_upper_of_hall`, `obsOne_lower_of_hall`): `b = 0` when the top index is not a row of the
return, `b = 1` when it is a unit of the return (`numer_coeff_zero_of_not_mem`,
`proj_top_unit`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- The facts about the pair of ends `(Tu, T2.reflectT)` that the Hall identity consumes. -/
structure HallPairData (S : Diagram) (g r B : ℕ) (T Tu T2 : CapTemplate) : Prop where
  hc : T.c = r
  a1 : refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀
  a2 : refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀
  a3 : lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀
  a4 : lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀
  hAu : Tu.ActiveUp
  hcu : Tu.c = r
  h1u : Tu.capRows = Ucap S r
  h2u : Tu.capCols = Cplus S r
  hUu : ∀ u, 0 ≤ u → u < Tu.c → 1 ≤ Tu.upperHeight u
  hσu : Tu.σ ≤ r
  hIu : Tu.I₀ = T.I₀
  hCu : Tu.C₀ = T.C₀
  hAv : T2.reflectT.ActiveUp
  hcv : T2.c = r
  hUv : ∀ u, 0 ≤ u → u < T2.c → 1 ≤ T2.reflectT.upperHeight u
  h3v : T2.lowCapRows = Iminus S r
  h4v : T2.lowCapCols = Vcap S r
  hτ0 : 0 ≤ T2.τ
  hIv : T2.I₀ = T.I₀
  hCv : T2.C₀ = T.C₀

/-- The first-window left reading, in the variable `x`, at the slot `r - x`. -/
noncomputable abbrev rdU (S : Diagram) (astar : ℤ) (r : ℕ) : ℤ → HahnSeries ℤ LamK :=
  fun x => readNu ((leftBase (srcRows S) (srcCols S) (span S : ℤ) astar).map nuScaleK) ((r : ℤ) - x)

/-- The first-window right reading, in the variable `x`, at the slot `r - x`. -/
noncomputable abbrev rdL (S : Diagram) (astar : ℤ) (r : ℕ) : ℤ → HahnSeries ℤ LamK :=
  fun x => readNu ((rightBase (srcRows S) (srcCols S) astar).map nuScaleK) ((r : ℤ) - x)

namespace HallPairData

variable {S : Diagram} {g r B : ℕ} {T Tu T2 : CapTemplate}

theorem disj_u (P : HallPairData S g r B T Tu T2) :
    Disjoint Tu.I₀ (retUp S B g r) ∧ Disjoint Tu.C₀ (retUp S B g r) := by
  obtain ⟨h1, h2⟩ := inter_disjoint_strict ⟨P.a1, P.a2⟩
  exact ⟨by rw [P.hIu]; exact h1, by rw [P.hCu]; exact h2⟩

theorem disj_v (P : HallPairData S g r B T Tu T2) :
    Disjoint T2.I₀ (retLow S B g r) ∧ Disjoint T2.C₀ (retLow S B g r) := by
  obtain ⟨h1, h2⟩ := inter_disjoint_strict ⟨P.a3, P.a4⟩
  exact ⟨by rw [P.hIv]; exact h1, by rw [P.hCv]; exact h2⟩

theorem disj_v' (P : HallPairData S g r B T Tu T2) :
    Disjoint T2.reflectT.I₀ ((retLow S B g r).map (ProjSetup.refl T2.c)) ∧
      Disjoint T2.reflectT.C₀ ((retLow S B g r).map (ProjSetup.refl T2.c)) :=
  ⟨Finset.disjoint_map _ |>.mpr P.disj_v.2, Finset.disjoint_map _ |>.mpr P.disj_v.1⟩

/-- **The exact Hall identity for the pair of ends.** -/
theorem hall_exact (P : HallPairData S g r B T Tu T2) {L : ℕ} (hSc : IsConnectedSkew S)
    (hPS : HasPHeights S g r) (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hB1 : 1 ≤ B) (hBL : B < L)
    (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (hIZu : Disjoint Tu.I₀ (retUp S B g r)) (hCZu : Disjoint Tu.C₀ (retUp S B g r))
    (hIZv : Disjoint T2.reflectT.I₀ ((retLow S B g r).map (ProjSetup.refl T2.c)))
    (hCZv : Disjoint T2.reflectT.C₀ ((retLow S B g r).map (ProjSetup.refl T2.c)))
    (yR yLR : ℤ → HahnSeries ℤ LamK)
    (hyR : (coreSetup Tu (retUp S B g r) hIZu hCZu).IsProj
      (rdU S (((L * g : ℕ) : ℤ) - (B * g : ℕ)) r) yR)
    (hyL : (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) hIZv hCZv).IsProj
      (rdL S (((L * g : ℕ) : ℤ) - (B * g : ℕ)) r) yLR) :
    PowerSeries.coeff 0 ((coreSetup Tu (retUp S B g r) hIZu hCZu).numer r yR) +
      PowerSeries.coeff 0
        ((coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) hIZv hCZv).numer
          r yLR) = 1 := by
  have hdu := coreSetup_det_ne_zero Tu P.hAu P.hUu (retUp S B g r) hIZu hCZu
  have hdl := coreSetup_det_ne_zero T2.reflectT P.hAv P.hUv
    ((retLow S B g r).map (ProjSetup.refl T2.c)) hIZv hCZv
  exact mixed_hall_sum hSc hPS hspS hr0 hrg hB1 hBL hW T P.hc P.a1 P.a2 P.a3 P.a4
    (coreSetup Tu (retUp S B g r) hIZu hCZu)
    (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) hIZv hCZv)
    P.hIu P.hCu rfl (by change T2.C₀.map (ProjSetup.refl T2.c) = _; rw [P.hCv, P.hcv, P.hc])
    (by change T2.I₀.map (ProjSetup.refl T2.c) = _; rw [P.hIv, P.hcv, P.hc])
    (by
      change Finset.map (ProjSetup.refl T2.c) (retLow S B g r) =
        Finset.map (ProjSetup.refl T.c) (retLow S B g r)
      rw [P.hcv, P.hc]) hdu hdl _ hast yR yLR hyR hyL

end HallPairData

/-- The constant coefficient of a numerator whose top index is not a row of the return. -/
theorem numer_coeff_zero_of_not_mem (R : ProjSetup) (c : ℤ)
    (hrows : ∀ i ∈ R.I₀ ∪ R.Z, i ≤ c) (hc : c ∉ R.I₀ ∪ R.Z) (y : ℤ → HahnSeries ℤ LamK) :
    PowerSeries.coeff 0 (R.numer c y) = 0 := by
  rw [numer_eq_sum R c y, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [PowerSeries.coeff_monomial, if_neg]
  have h1 := hrows x hx
  have h2 : x ≠ c := fun h => hc (h ▸ hx)
  omega

theorem nuS_ne_zero' : (nuS : HahnSeries ℤ LamK) ≠ 0 := fun h => by
  have := nuS_mul_tinv (K := LamK)
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- **A unit at the top of the return has projection `1`.** -/
theorem proj_top_unit (R : ProjSetup) (c : ℤ) (hc : c ∈ R.Z) (hrows : ∀ i ∈ R.I₀ ∪ R.Z, i ≤ c)
    (v y : ℤ → HahnSeries ℤ LamK) (hy : R.IsProj v y) (hv : v c = hnu 0) : y c = 1 := by
  have hcol : c ∈ R.C₀ ∪ R.Z := Finset.mem_union_right _ hc
  have h := hy.2 c hcol
  have hcm : c ∈ R.I₀ ∪ R.Z := Finset.mem_union_right _ hc
  rw [Finset.sum_eq_single c, hv, sub_self] at h
  · rw [hnu_zero] at h
    exact mul_right_cancel₀ nuS_ne_zero' (by rw [h, one_mul])
  · intro i hi hne
    have : i < c := lt_of_le_of_ne (hrows i hi) hne
    rw [hnu_of_neg (by omega), mul_zero]
  · intro hn; exact absurd hcm hn

/-- A quotient of a numerator by a series with constant term `1`. -/
theorem exists_quot (N L : PowerSeries (HahnSeries ℤ LamK)) (hL : PowerSeries.constantCoeff L = 1) :
    ∃ TT : PowerSeries (HahnSeries ℤ LamK), TT * L = N ∧
      PowerSeries.coeff 0 TT = PowerSeries.coeff 0 N := by
  refine ⟨N * L⁻¹, ?_, ?_⟩
  · rw [mul_assoc, mul_comm L⁻¹ L, PowerSeries.mul_inv_cancel L (by rw [hL]; exact one_ne_zero),
      mul_one]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv, hL,
      inv_one, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]

namespace HallPairData

variable {S : Diagram} {g r B L : ℕ} {T Tu T2 : CapTemplate}

/-- The projections of the cap residuals of the upper end carry the first-window reading. -/
theorem isProj_up (P : HallPairData S g r B T Tu T2) (hSc : IsConnectedSkew S)
    (hcS : (r : ℤ) ≤ span S) (astar : ℤ) (hast : (r : ℤ) < astar) (Zu : Finset ℤ)
    (hZu : Zu = retUp S B g r) (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hu : Tu.ActiveUp) (hcapu : Tu.c ∈ Tu.I₀) (y yR : ℤ → HahnSeries ℤ LamK)
    (hy : (capSetup Tu hu hcapu).IsProj (ProjSetup.capRhs Tu.c) y)
    (hyR : (coreSetup Tu Zu hIu hCu).IsProj ((capSetup Tu hu hcapu).capResidual Tu.c y) yR) :
    (coreSetup Tu Zu hIu hCu).IsProj (rdU S astar r) yR := by
  subst hZu
  have hZR : ∀ z ∈ retUp S B g r, 0 ≤ z ∧ z ≤ Tu.c := fun z hz => by
    have := refColsOf_range (Finset.mem_inter.mp hz).2
    have := P.hcu
    omega
  refine ⟨hyR.1, fun j hj => (hyR.2 j hj).trans ?_⟩
  rw [upperU_resid hSc hcS Tu P.hAu P.hcu P.h1u P.h2u P.hUu astar hast _ hIu hZR hcapu y hy j hj,
    P.hcu]

/-- The projections of the cap residuals of the lower end carry the first-window reading. -/
theorem isProj_low (P : HallPairData S g r B T Tu T2) (hSc : IsConnectedSkew S)
    (astar : ℤ) (hast : (r : ℤ) < astar) (Zv : Finset ℤ)
    (hZv : Zv = (retLow S B g r).map (ProjSetup.refl T2.c))
    (hIv : Disjoint T2.reflectT.I₀ Zv) (hCv : Disjoint T2.reflectT.C₀ Zv)
    (hv : T2.reflectT.ActiveUp) (hcapv : T2.reflectT.c ∈ T2.reflectT.I₀) (y yLR : ℤ → HahnSeries ℤ LamK)
    (hy : (capSetup T2.reflectT hv hcapv).IsProj (ProjSetup.capRhs T2.reflectT.c) y)
    (hyL : (coreSetup T2.reflectT Zv hIv hCv).IsProj
      ((capSetup T2.reflectT hv hcapv).capResidual T2.reflectT.c y) yLR) :
    (coreSetup T2.reflectT Zv hIv hCv).IsProj (rdL S astar r) yLR := by
  subst hZv
  have hZ' : ∀ z ∈ (retLow S B g r).map (ProjSetup.refl T2.c), 0 ≤ z ∧ z ≤ T2.reflectT.c := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    have := lowRowsOf_range (Finset.mem_inter.mp hi).1
    have := P.hcv
    simp only [ProjSetup.refl_apply]
    change 0 ≤ T2.c - i ∧ T2.c - i ≤ T2.c
    omega
  refine ⟨hyL.1, fun j hj => (hyL.2 j hj).trans ?_⟩
  rw [lowerW_resid hSc T2 hv P.hcv P.hUv P.h3v P.h4v astar hast _ hIv hZ' hcapv y hy j hj, P.hcv]

end HallPairData

/-- **The exact Hall identity `[z⁰] T_R + [z⁰] T_L = 1` for the quotients of the return numerators
by the cap series of the pair of ends.** -/
theorem obsPair_of_hall {S : Diagram} {g r B L : ℕ} {T Tu T2 : CapTemplate}
    (P : HallPairData S g r B T Tu T2) (hSc : IsConnectedSkew S) (hPS : HasPHeights S g r)
    (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g) (hB1 : 1 ≤ B) (hBL : B < L)
    (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (Tv : CapTemplate) (hTv : T2.reflectT = Tv) (hu : Tu.ActiveUp) (hv : Tv.ActiveUp)
    (hcapu : Tu.c ∈ Tu.I₀) (hcapv : Tv.c ∈ Tv.I₀) (Zu Zv : Finset ℤ)
    (hZu : Zu = retUp S B g r) (hZv : Zv = (retLow S B g r).map (ProjSetup.refl T2.c))
    (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu) (hIv : Disjoint Tv.I₀ Zv)
    (hCv : Disjoint Tv.C₀ Zv) :
    Response.ObsPair Tu Tv hu hv hcapu hcapv Zu Zv hIu hCu hIv hCv 1 := by
  subst hTv
  intro y yR yL yLR hy hyR hyL hyLR
  have hcS : (r : ℤ) ≤ span S := by rw [hspS]; push_cast; have := hr0; omega
  have hyR' := P.isProj_up hSc hcS _ hast Zu hZu hIu hCu hu hcapu y yR hy hyR
  have hyL' := P.isProj_low hSc _ hast Zv hZv hIv hCv hv hcapv yL yLR hyL hyLR
  have hZu' := hZu
  have hZv' := hZv
  subst hZu hZv
  have hall := P.hall_exact hSc hPS hspS hr0 hrg hB1 hBL hast hW hIu hCu hIv hCv yR yLR hyR' hyL'
  obtain ⟨TR, e1, f1⟩ := exists_quot ((coreSetup Tu (retUp S B g r) hIu hCu).numer Tu.c yR)
    ((capSetup Tu hu hcapu).capL Tu.c y)
    ((capSetup Tu hu hcapu).capL_const y (capSetup_rows_lt Tu hu hcapu))
  obtain ⟨TL, e2, f2⟩ := exists_quot
    ((coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) hIv hCv).numer
      T2.reflectT.c yLR)
    ((capSetup T2.reflectT hv hcapv).capL T2.reflectT.c yL)
    ((capSetup T2.reflectT hv hcapv).capL_const yL (capSetup_rows_lt T2.reflectT hv hcapv))
  refine ⟨TR, TL, e1, e2, ?_⟩
  have nR : (coreSetup Tu (retUp S B g r) hIu hCu).numer Tu.c yR =
      (coreSetup Tu (retUp S B g r) hIu hCu).numer r yR :=
    congrArg (fun c' => ProjSetup.numer _ c' yR) P.hcu
  have nL : (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) hIv hCv).numer
      T2.reflectT.c yLR =
      (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) hIv hCv).numer r yLR :=
    congrArg (fun c' => ProjSetup.numer _ c' yLR) P.hcv
  rw [f1, f2, nR]
  rw [nL] at f2 ⊢
  exact hall

/-- **The upper end alone**: with the lower end degenerate, `[z⁰] T_R = κ` where the exact constant
coefficient of the lower numerator is `b = 1 - κ`. -/
theorem obsOne_upper_of_hall {S : Diagram} {g r B L : ℕ} {T Tu T2 : CapTemplate}
    (P : HallPairData S g r B T Tu T2) (hSc : IsConnectedSkew S) (hPS : HasPHeights S g r)
    (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g) (hB1 : 1 ≤ B) (hBL : B < L)
    (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (hu : Tu.ActiveUp) (hcapu : Tu.c ∈ Tu.I₀) (Zu : Finset ℤ) (hZu : Zu = retUp S B g r)
    (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu) (κ b : HahnSeries ℤ LamK)
    (hκ : κ + b = 1)
    (hb : ∀ yLR : ℤ → HahnSeries ℤ LamK,
      (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) P.disj_v'.1
        P.disj_v'.2).IsProj (rdL S (((L * g : ℕ) : ℤ) - (B * g : ℕ)) r) yLR →
      PowerSeries.coeff 0 ((coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c))
        P.disj_v'.1 P.disj_v'.2).numer r yLR) = b) :
    Response.ObsOne Tu hu hcapu Zu hIu hCu κ := by
  intro y yR hy hyR
  have hcS : (r : ℤ) ≤ span S := by rw [hspS]; push_cast; have := hr0; omega
  have hyR' := P.isProj_up hSc hcS _ hast Zu hZu hIu hCu hu hcapu y yR hy hyR
  subst hZu
  have hdl := coreSetup_det_ne_zero T2.reflectT P.hAv P.hUv
    ((retLow S B g r).map (ProjSetup.refl T2.c)) P.disj_v'.1 P.disj_v'.2
  obtain ⟨yLR, -, hyLR, -⟩ := (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c))
    P.disj_v'.1 P.disj_v'.2).proj_exists hdl (rdL S (((L * g : ℕ) : ℤ) - (B * g : ℕ)) r)
  have hall := P.hall_exact hSc hPS hspS hr0 hrg hB1 hBL hast hW hIu hCu P.disj_v'.1 P.disj_v'.2
    yR yLR hyR' hyLR
  have hY := hb yLR hyLR
  obtain ⟨TT, e1, f1⟩ := exists_quot ((coreSetup Tu (retUp S B g r) hIu hCu).numer Tu.c yR)
    ((capSetup Tu hu hcapu).capL Tu.c y)
    ((capSetup Tu hu hcapu).capL_const y (capSetup_rows_lt Tu hu hcapu))
  refine ⟨TT, e1, ?_⟩
  have nR : (coreSetup Tu (retUp S B g r) hIu hCu).numer Tu.c yR =
      (coreSetup Tu (retUp S B g r) hIu hCu).numer r yR :=
    congrArg (fun c' => ProjSetup.numer _ c' yR) P.hcu
  rw [f1, nR]
  rw [hY] at hall
  linear_combination hall - hκ

/-- **The lower end alone**: with the upper end degenerate, `[z⁰] T_L = κ` where the exact constant
coefficient of the upper numerator is `b = 1 - κ`. -/
theorem obsOne_lower_of_hall {S : Diagram} {g r B L : ℕ} {T Tu T2 : CapTemplate}
    (P : HallPairData S g r B T Tu T2) (hSc : IsConnectedSkew S) (hPS : HasPHeights S g r)
    (hspS : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g) (hB1 : 1 ≤ B) (hBL : B < L)
    (hast : (r : ℤ) < ((L * g : ℕ) : ℤ) - (B * g : ℕ))
    (hW : Response.hallDer (B * g) (cellProfile S).2.schur = 0)
    (Tv : CapTemplate) (hTv : T2.reflectT = Tv) (hv : Tv.ActiveUp) (hcapv : Tv.c ∈ Tv.I₀)
    (Zv : Finset ℤ) (hZv : Zv = (retLow S B g r).map (ProjSetup.refl T2.c))
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv) (κ b : HahnSeries ℤ LamK)
    (hκ : κ + b = 1)
    (hb : ∀ yR : ℤ → HahnSeries ℤ LamK,
      (coreSetup Tu (retUp S B g r) P.disj_u.1 P.disj_u.2).IsProj
        (rdU S (((L * g : ℕ) : ℤ) - (B * g : ℕ)) r) yR →
      PowerSeries.coeff 0 ((coreSetup Tu (retUp S B g r) P.disj_u.1 P.disj_u.2).numer r yR) = b) :
    Response.ObsOne Tv hv hcapv Zv hIv hCv κ := by
  subst hTv
  intro y yLR hy hyL
  have hyL' := P.isProj_low hSc _ hast Zv hZv hIv hCv hv hcapv y yLR hy hyL
  subst hZv
  have hdu := coreSetup_det_ne_zero Tu P.hAu P.hUu (retUp S B g r) P.disj_u.1 P.disj_u.2
  obtain ⟨yR, -, hyR, -⟩ := (coreSetup Tu (retUp S B g r) P.disj_u.1 P.disj_u.2).proj_exists hdu
    (rdU S (((L * g : ℕ) : ℤ) - (B * g : ℕ)) r)
  have hall := P.hall_exact hSc hPS hspS hr0 hrg hB1 hBL hast hW P.disj_u.1 P.disj_u.2 hIv hCv
    yR yLR hyR hyL'
  have hX := hb yR hyR
  obtain ⟨TT, e1, f1⟩ := exists_quot
    ((coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) hIv hCv).numer
      T2.reflectT.c yLR)
    ((capSetup T2.reflectT hv hcapv).capL T2.reflectT.c y)
    ((capSetup T2.reflectT hv hcapv).capL_const y (capSetup_rows_lt T2.reflectT hv hcapv))
  refine ⟨TT, e1, ?_⟩
  have nL : (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) hIv hCv).numer
      T2.reflectT.c yLR =
      (coreSetup T2.reflectT ((retLow S B g r).map (ProjSetup.refl T2.c)) hIv hCv).numer r yLR :=
    congrArg (fun c' => ProjSetup.numer _ c' yLR) P.hcv
  rw [f1, nL]
  rw [hX] at hall
  linear_combination hall - hκ

end SkewRibbonPeriod
