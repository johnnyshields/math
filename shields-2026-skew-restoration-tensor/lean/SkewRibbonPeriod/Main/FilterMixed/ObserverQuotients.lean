-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/ObserverQuotients.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/ObserverQuotients.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/ObserverQuotients.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.PresentTemplate
import SkewRibbonPeriod.Main.FilterMixed.FrameMode
import SkewRibbonPeriod.Main.FilterColumn.ColumnFirstResponse

/-!
# The response equations of a frame pair from the exact observer quotients

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `prop:clocks`) and section "Endpoint poles and outward
boundary defects" (`sec:poles`, `lem:first-response`, `thm:end-filter`, input).

An end of a frame is in a mode: absent (`e = 0`, the quotient of the return numerator by the cap
series is `ν⁻¹ φ_A / l_∞ + O(ν⁻²)` over the added return units, `upper_phi_small_of_anchor`) or
present (`e = 1`, the quotient is `1 + ν⁻¹ φ_M / l_∞ + O(ν⁻²)` over the missing cap units,
`present_phi_small`).  `EndExp` is that expansion with the coefficient of `φ`, and `end_exp_false`,
`end_exp_true` prove it.

`ObsPair κ`, `ObsOne κ` state the exact constant coefficients of the observer: the quotients of the
two ends have `[z⁰] T_R + [z⁰] T_L = κ` (`κ = 0` ordinary, `κ = 1` mixed, `T_R + T_L = κ`); with one
end degenerate, `[z⁰] T = e`.  `frameRespM_of_obs` gives `FrameRespM` from them, the modes `e` of the
two ends satisfying `e_R + e_L = κ`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open CapTemplate PowerSeries HahnSeries

/-- The Boolean value of a mode, as a series. -/
noncomputable def eps (mode : Bool) : PowerSeries (HahnSeries ℤ LamK) := if mode then 1 else 0

/-- The Boolean value of a mode. -/
noncomputable def epsH (mode : Bool) : HahnSeries ℤ LamK := if mode then 1 else 0

theorem coeff_zero_eps (mode : Bool) : PowerSeries.coeff 0 (eps mode) = epsH mode := by
  cases mode <;> simp [eps, epsH]

/-- The expansion of the quotient of an end in its mode: `TT = e + ν⁻¹ φ / l_∞ + O(ν⁻²)`, with the
constant coefficient of `φ` that of the limiting numerator of the setup with units `Zu`. -/
def EndExp (mode : Bool) (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) (Zr : Finset ℤ)
    (hIZ : Disjoint T.I₀ Zr) (hCZ : Disjoint T.C₀ Zr) (Zu : Finset ℤ)
    (hIu : Disjoint T.I₀ Zu) (hCu : Disjoint T.C₀ Zu) : Prop :=
  ∃ y yR : ℤ → HahnSeries ℤ LamK,
    (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y ∧
    (coreSetup T Zr hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR ∧
    ∀ TT : PowerSeries (HahnSeries ℤ LamK),
      TT * (capSetup T hA hc).capL T.c y = (coreSetup T Zr hIZ hCZ).numer T.c yR →
      ∃ Φ : PowerSeries LamK,
        PowerSeries.coeff 0 Φ = PowerSeries.coeff 0
          ((coreSetup T Zu hIu hCu).phiSum T.c (fun z => cutM mode T hA hc (z : ℤ))) ∧
        SmallPS 2 (TT - eps mode - PowerSeries.C tinv * PowerSeries.map cK
          (Φ * ((capSetup T hA hc).capLInf T.c)⁻¹))

/-- **The absent end.** -/
theorem end_exp_false (T : CapTemplate) (hA : T.ActiveUp) (hno : NoCoreAnchor T)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hc : T.c ∈ T.I₀)
    (Zr : Finset ℤ) (hIZ : Disjoint T.I₀ Zr) (hCZ : Disjoint T.C₀ Zr)
    (hZR : ∀ z ∈ Zr, z ∈ T.capCols ∨ z ∉ T.capRows) :
    EndExp false T hA hc Zr hIZ hCZ Zr hIZ hCZ := by
  obtain ⟨y, yR, hy, hyR, hT⟩ := upper_phi_small_of_anchor T hA hno hU hc Zr hIZ hCZ hZR
  refine ⟨y, yR, hy, hyR, fun TT hTT => ⟨_, rfl, ?_⟩⟩
  have := hT TT hTT
  simpa [eps, cutM] using this

/-- **The present end.** -/
theorem end_exp_true (T : CapTemplate) (hA : T.ActiveUp) (hk : T.kind ≠ .ordinaryRow)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ T.upperHeight u) (hc : T.c ∈ T.I₀)
    (Zr : Finset ℤ) (hIZ : Disjoint T.I₀ Zr) (hCZ : Disjoint T.C₀ Zr)
    (hZr : ∀ z ∈ Zr, z ≤ T.c) (hσ : T.σ ∈ T.Zref → T.σ ∈ Zr) :
    EndExp true T hA hc Zr hIZ hCZ (T.Zref \ Zr) (zrefDiff_disjoint_I T Zr)
      (zrefDiff_disjoint_C T Zr) := by
  obtain ⟨y, yR, hy, hyR, hT⟩ := present_phi_small T hA hk hU hc Zr hIZ hCZ hZr hσ
  refine ⟨y, yR, hy, hyR, fun TT hTT => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := hT TT hTT
  exact ⟨Φ, h1, by simpa [eps] using h2⟩

/-- The exact observer constant for a frame pair with both ends: `[z⁰] T_R + [z⁰] T_L = κ`. -/
def ObsPair (Tu Tv : CapTemplate) (hu : Tu.ActiveUp) (hv : Tv.ActiveUp) (hcu : Tu.c ∈ Tu.I₀)
    (hcv : Tv.c ∈ Tv.I₀) (Zu Zv : Finset ℤ) (hIu : Disjoint Tu.I₀ Zu) (hCu : Disjoint Tu.C₀ Zu)
    (hIv : Disjoint Tv.I₀ Zv) (hCv : Disjoint Tv.C₀ Zv) (κ : HahnSeries ℤ LamK) : Prop :=
  ∀ y yR yL yLR : ℤ → HahnSeries ℤ LamK,
    (capSetup Tu hu hcu).IsProj (ProjSetup.capRhs Tu.c) y →
    (coreSetup Tu Zu hIu hCu).IsProj ((capSetup Tu hu hcu).capResidual Tu.c y) yR →
    (capSetup Tv hv hcv).IsProj (ProjSetup.capRhs Tv.c) yL →
    (coreSetup Tv Zv hIv hCv).IsProj ((capSetup Tv hv hcv).capResidual Tv.c yL) yLR →
    ∃ TR TL : PowerSeries (HahnSeries ℤ LamK),
      TR * (capSetup Tu hu hcu).capL Tu.c y = (coreSetup Tu Zu hIu hCu).numer Tu.c yR ∧
      TL * (capSetup Tv hv hcv).capL Tv.c yL = (coreSetup Tv Zv hIv hCv).numer Tv.c yLR ∧
      PowerSeries.coeff 0 TR + PowerSeries.coeff 0 TL = κ

/-- The exact observer constant with the other end degenerate: `[z⁰] T = κ`. -/
def ObsOne (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) (Zr : Finset ℤ)
    (hIZ : Disjoint T.I₀ Zr) (hCZ : Disjoint T.C₀ Zr) (κ : HahnSeries ℤ LamK) : Prop :=
  ∀ y yR : ℤ → HahnSeries ℤ LamK,
    (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y →
    (coreSetup T Zr hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR →
    ∃ TT : PowerSeries (HahnSeries ℤ LamK),
      TT * (capSetup T hA hc).capL T.c y = (coreSetup T Zr hIZ hCZ).numer T.c yR ∧
      PowerSeries.coeff 0 TT = κ

/-- **`[z⁰] φ_R + [z⁰] φ_L = 0` from the exact constant `κ = e_R + e_L`.** -/
theorem phi_coeff_zero_add_modes {TR TL : PowerSeries (HahnSeries ℤ LamK)} {φR φL lR lL : PowerSeries LamK}
    (mu mv : Bool) {κ : HahnSeries ℤ LamK} (hκ : epsH mu + epsH mv = κ)
    (hR : PowerSeries.constantCoeff lR = 1) (hL : PowerSeries.constantCoeff lL = 1)
    (hTR : SmallPS 2 (TR - eps mu - PowerSeries.C tinv * PowerSeries.map cK (φR * lR⁻¹)))
    (hTL : SmallPS 2 (TL - eps mv - PowerSeries.C tinv * PowerSeries.map cK (φL * lL⁻¹)))
    (hsum : PowerSeries.coeff 0 TR + PowerSeries.coeff 0 TL = κ) :
    PowerSeries.coeff 0 φR + PowerSeries.coeff 0 φL = 0 := by
  refine phi_coeff_zero_add (TR := TR - eps mu) (TL := TL - eps mv) hR hL hTR hTL ?_
  rw [map_sub, map_sub, coeff_zero_eps, coeff_zero_eps]
  rw [← hκ] at hsum
  linear_combination hsum

/-- **`[z⁰] φ = 0` with the other end degenerate.** -/
theorem phi_coeff_zero_one {TT : PowerSeries (HahnSeries ℤ LamK)} {φ l : PowerSeries LamK}
    (mode : Bool) (hl : PowerSeries.constantCoeff l = 1)
    (hT : SmallPS 2 (TT - eps mode - PowerSeries.C tinv * PowerSeries.map cK (φ * l⁻¹)))
    (h0 : PowerSeries.coeff 0 TT = epsH mode) : PowerSeries.coeff 0 φ = 0 := by
  have h1 : PowerSeries.constantCoeff (1 : PowerSeries LamK) = 1 := by simp
  have hzero : SmallPS 2 ((0 : PowerSeries (HahnSeries ℤ LamK)) - PowerSeries.C tinv *
      PowerSeries.map cK ((0 : PowerSeries LamK) * (1 : PowerSeries LamK)⁻¹)) := by
    intro k; simp [Small.zero]
  have := phi_coeff_zero_add (TR := TT - eps mode) (TL := 0) (φR := φ) (φL := 0) (lR := l)
    (lL := 1) hl h1 hT hzero (by rw [map_sub, coeff_zero_eps, h0]; simp)
  simpa using this

/-- **`FrameRespM` from the expansions of the ends and the exact observer constants.** -/
theorem frameRespM_of_exp {Tu Tv : CapTemplate} (F : Frame2 Tu Tv) (mu mv : Bool)
    (Zru Zrv Zu Zv : Finset ℤ) {κ : HahnSeries ℤ LamK} (hκ : epsH mu + epsH mv = κ)
    (hIru : Disjoint Tu.I₀ Zru) (hCru : Disjoint Tu.C₀ Zru)
    (hIrv : Disjoint Tv.I₀ Zrv) (hCrv : Disjoint Tv.C₀ Zrv)
    (hxu : ∀ (h1 : Tu.σ < Tu.c) (hI : Disjoint Tu.I₀ Zu) (hC : Disjoint Tu.C₀ Zu),
      EndExp mu Tu F.hu (Tu.top_mem_core F.hcapu F.hcolsu h1) Zru hIru hCru Zu hI hC)
    (hxv : ∀ (h2 : Tv.σ < Tv.c) (hI : Disjoint Tv.I₀ Zv) (hC : Disjoint Tv.C₀ Zv),
      EndExp mv Tv F.hv (Tv.top_mem_core F.hcapv F.hcolsv h2) Zrv hIrv hCrv Zv hI hC)
    (hpair : ∀ (h1 : Tu.σ < Tu.c) (h2 : Tv.σ < Tv.c),
      ObsPair Tu Tv F.hu F.hv (Tu.top_mem_core F.hcapu F.hcolsu h1)
        (Tv.top_mem_core F.hcapv F.hcolsv h2) Zru Zrv hIru hCru hIrv hCrv κ)
    (hone_u : ∀ (h1 : Tu.σ < Tu.c), Tv.σ = Tv.c →
      ObsOne Tu F.hu (Tu.top_mem_core F.hcapu F.hcolsu h1) Zru hIru hCru (epsH mu))
    (hone_v : Tu.σ = Tu.c → ∀ (h2 : Tv.σ < Tv.c),
      ObsOne Tv F.hv (Tv.top_mem_core F.hcapv F.hcolsv h2) Zrv hIrv hCrv (epsH mv)) :
    FrameRespM F mu mv Zu Zv := by
  refine ⟨fun h1 h2 hIu hCu hIv hCv => ?_, fun h1 h2 hIu hCu => ?_, fun h1 h2 hIv hCv => ?_⟩
  · obtain ⟨y, yR, hy, hyR, hu⟩ := hxu h1 hIu hCu
    obtain ⟨yL, yLR, hyL, hyLR, hv⟩ := hxv h2 hIv hCv
    obtain ⟨TR, TL, e1, e2, e3⟩ := hpair h1 h2 y yR yL yLR hy hyR hyL hyLR
    obtain ⟨Φu, hΦu, hsu⟩ := hu TR e1
    obtain ⟨Φv, hΦv, hsv⟩ := hv TL e2
    have := phi_coeff_zero_add_modes mu mv hκ
      ((capSetup Tu F.hu (Tu.top_mem_core F.hcapu F.hcolsu h1)).capLInf_const
        (capSetup_rows_lt _ _ _))
      ((capSetup Tv F.hv (Tv.top_mem_core F.hcapv F.hcolsv h2)).capLInf_const
        (capSetup_rows_lt _ _ _)) hsu hsv e3
    exact ⟨0, by rw [add_zero, ← hΦu, ← hΦv]; exact this, fun s s' _ _ => by simp [lowerField]⟩
  · obtain ⟨y, yR, hy, hyR, hu⟩ := hxu h1 hIu hCu
    obtain ⟨TT, e1, e3⟩ := hone_u h1 h2 y yR hy hyR
    obtain ⟨Φu, hΦu, hsu⟩ := hu TT e1
    exact ⟨0, by
      rw [add_zero, ← hΦu]
      exact phi_coeff_zero_one mu ((capSetup Tu F.hu (Tu.top_mem_core F.hcapu F.hcolsu h1)).capLInf_const
        (capSetup_rows_lt _ _ _)) hsu e3, fun s _ => by simp [lowerField]⟩
  · obtain ⟨y, yR, hy, hyR, hu⟩ := hxv h2 hIv hCv
    obtain ⟨TT, e1, e3⟩ := hone_v h1 h2 y yR hy hyR
    obtain ⟨Φu, hΦu, hsu⟩ := hu TT e1
    exact ⟨0, by
      rw [add_zero, ← hΦu]
      exact phi_coeff_zero_one mv ((capSetup Tv F.hv (Tv.top_mem_core F.hcapv F.hcolsv h2)).capLInf_const
        (capSetup_rows_lt _ _ _)) hsu e3, fun s _ => by simp [lowerField]⟩

end SkewRibbonPeriod.Response
