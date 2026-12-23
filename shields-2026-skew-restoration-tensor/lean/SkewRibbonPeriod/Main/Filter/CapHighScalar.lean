-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/CapHighScalar.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/CapHighScalar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/CapHighScalar.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.OrdResponseReduction
import SkewRibbonPeriod.Main.Filter.ClockAssembly

/-!
# The constant coefficient of the response from the scalar high equations

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:sum-horizon`, `prop:clocks`, `eq:cap-high`, `eq:complementary`).

`ScalarHigh a b` is the scalar content of the `c + 1` shared-high equations at the constant
`z`-coefficient, over the field of Laurent series in `ν⁻¹`: the clocks `α`, `β`, the sum-horizon
clock `γ`, the cap-high polynomial `D = w (1 - T_R - T_L)` with `w = r l` of constant coefficient
one, the difference of the `q` and `p + q` high equations `0 = -p r l - (γ - β) D` (low data equal
by `lem:sum-horizon`), the coherent limit `η` of `D / (r l)`, and the weighted cap limits
`β = η d_q`, `α = ε d_p`.  `scalarHigh_sum_zero` derives `a + b = 0` (`eq:complementary`) through
`sum_horizon_clock` and `clocks_assembly`.

`ConstHighBoth`, `ConstHighUpper`, `ConstHighLower` state, for the actual cap and return solutions
of a template, that the quotients of the return numerators by the cap series exist and satisfy
`ScalarHigh`; `constResponseBoth_of_high`, `constResponse_of_high`, `constResponse_of_high_lower`
give the constant-coefficient statements of `ResponseFromConstant`.

**Differs from the paper's route.**  The scalar equations enter as the hypothesis `ScalarHigh`;
their extraction from the actual cap and return vectors (the `ν`-level coefficients of
`h_a, …, h_{a+c}` of the whole observer) is the statement of the `ConstHigh*` predicates.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open CapTemplate

/-- The scalar high equations at the constant coefficient (see the module docstring). -/
def ScalarHigh (a b : HahnSeries ℤ LamK) : Prop :=
  ∃ p q α β γ D rl η ε dp dq : HahnSeries ℤ LamK,
    q - p ≠ 0 ∧ p ≠ 0 ∧ p - q ≠ 0 ∧ rl ≠ 0 ∧ η * η = 1 ∧ ε * ε = 1 ∧ ε = 1 ∧ dp ≠ 0 ∧
    dp = dq + (q - p) ∧ (α - β) * η = q - p ∧ β = η * dq ∧ α = ε * dp ∧
    γ * (p - q) = p * α - q * β ∧ 0 = -p * rl - (γ - β) * D ∧ D = rl * (1 - a - b)

/-- **`eq:complementary` from the scalar high equations.** -/
theorem scalarHigh_sum_zero {a b : HahnSeries ℤ LamK} (h : ScalarHigh a b) : a + b = 0 := by
  obtain ⟨p, q, α, β, γ, D, rl, η, ε, dp, dq, hpq, hp, hpq', hrl, hη, hε, hε1, hdp0, hd, hlim,
    hβ, hα, hγ, hdiff, hD⟩ := h
  have hH := (sum_horizon_clock hp hpq' hγ hdiff).1
  exact clocks_assembly hpq hrl hη hε hε1 hdp0 hd hlim hβ hα hH hD

/-- The scalar high equations for the upper cap alone. -/
def ConstHighUpper (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) (ZR : Finset ℤ)
    (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR) : Prop :=
  ∀ y yR : ℤ → HahnSeries ℤ LamK,
    (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y →
    (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR →
    ∃ TT : PowerSeries (HahnSeries ℤ LamK),
      TT * (capSetup T hA hc).capL T.c y = (coreSetup T ZR hIZ hCZ).numer T.c yR ∧
        ScalarHigh (PowerSeries.coeff 0 TT) 0

/-- The scalar high equations for the lower cap alone, read on the reflected template. -/
def ConstHighLower (T : CapTemplate) (hA : T.ActiveUp) (hc : T.c ∈ T.I₀) (ZR : Finset ℤ)
    (hIZ : Disjoint T.I₀ ZR) (hCZ : Disjoint T.C₀ ZR) : Prop :=
  ∀ y yR : ℤ → HahnSeries ℤ LamK,
    (capSetup T hA hc).IsProj (ProjSetup.capRhs T.c) y →
    (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA hc).capResidual T.c y) yR →
    ∃ TT : PowerSeries (HahnSeries ℤ LamK),
      TT * (capSetup T hA hc).capL T.c y = (coreSetup T ZR hIZ hCZ).numer T.c yR ∧
        ScalarHigh 0 (PowerSeries.coeff 0 TT)

theorem constResponse_of_high {T : CapTemplate} {hA : T.ActiveUp} {hc : T.c ∈ T.I₀}
    {ZR : Finset ℤ} {hIZ : Disjoint T.I₀ ZR} {hCZ : Disjoint T.C₀ ZR}
    (h : ConstHighUpper T hA hc ZR hIZ hCZ) : ConstResponse T hA hc ZR hIZ hCZ := by
  intro y yR hy hyR
  obtain ⟨TT, h1, h2⟩ := h y yR hy hyR
  exact ⟨TT, h1, by simpa using scalarHigh_sum_zero h2⟩

theorem constResponse_of_high_lower {T : CapTemplate} {hA : T.ActiveUp} {hc : T.c ∈ T.I₀}
    {ZR : Finset ℤ} {hIZ : Disjoint T.I₀ ZR} {hCZ : Disjoint T.C₀ ZR}
    (h : ConstHighLower T hA hc ZR hIZ hCZ) : ConstResponse T hA hc ZR hIZ hCZ := by
  intro y yR hy hyR
  obtain ⟨TT, h1, h2⟩ := h y yR hy hyR
  exact ⟨TT, h1, by simpa using scalarHigh_sum_zero h2⟩

/-- The scalar high equations for the two ends. -/
def ConstHighBoth (T : CapTemplate) (hA : T.Active) (hc : T.c ∈ T.I₀)
    (hc' : T.reflectT.c ∈ T.reflectT.I₀) (ZR ZL : Finset ℤ) (hIZ : Disjoint T.I₀ ZR)
    (hCZ : Disjoint T.C₀ ZR) (hIZ' : Disjoint T.I₀ ZL) (hCZ' : Disjoint T.C₀ ZL) : Prop :=
  ∀ y yR yL yLR : ℤ → HahnSeries ℤ LamK,
    (capSetup T hA.up hc).IsProj (ProjSetup.capRhs T.c) y →
    (coreSetup T ZR hIZ hCZ).IsProj ((capSetup T hA.up hc).capResidual T.c y) yR →
    (capSetup T.reflectT (T.reflectT_activeUp hA) hc').IsProj (ProjSetup.capRhs T.reflectT.c) yL →
    (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
        (Finset.disjoint_map _ |>.mpr hIZ')).IsProj
      ((capSetup T.reflectT (T.reflectT_activeUp hA) hc').capResidual T.reflectT.c yL) yLR →
    ∃ TR TL : PowerSeries (HahnSeries ℤ LamK),
      TR * (capSetup T hA.up hc).capL T.c y = (coreSetup T ZR hIZ hCZ).numer T.c yR ∧
      TL * (capSetup T.reflectT (T.reflectT_activeUp hA) hc').capL T.reflectT.c yL =
        (coreSetup T.reflectT (ZL.map (ProjSetup.refl T.c)) (Finset.disjoint_map _ |>.mpr hCZ')
          (Finset.disjoint_map _ |>.mpr hIZ')).numer T.reflectT.c yLR ∧
      ScalarHigh (PowerSeries.coeff 0 TR) (PowerSeries.coeff 0 TL)

theorem constResponseBoth_of_high {T : CapTemplate} {hA : T.Active} {hc : T.c ∈ T.I₀}
    {hc' : T.reflectT.c ∈ T.reflectT.I₀} {ZR ZL : Finset ℤ} {hIZ : Disjoint T.I₀ ZR}
    {hCZ : Disjoint T.C₀ ZR} {hIZ' : Disjoint T.I₀ ZL} {hCZ' : Disjoint T.C₀ ZL}
    (h : ConstHighBoth T hA hc hc' ZR ZL hIZ hCZ hIZ' hCZ') :
    ConstResponseBoth T hA hc hc' ZR ZL hIZ hCZ hIZ' hCZ' := by
  intro y yR yL yLR h1 h2 h3 h4
  obtain ⟨TR, TL, e1, e2, e3⟩ := h y yR yL yLR h1 h2 h3 h4
  exact ⟨TR, TL, e1, e2, scalarHigh_sum_zero e3⟩

end SkewRibbonPeriod.Response

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate

/-- The scalar high equations of an ordinary actual template, at the three end
configurations of `OrdRespEq` (`[z⁰] T_R + [z⁰] T_L = 0`, `[z⁰] T_R = 0`, `[z⁰] T_L = 0`). -/
def OrdHighEq {S : Diagram} {r A B g : ℕ} {σ τ : ℤ} {T : CapTemplate}
    (d : ActualBase S r A g σ τ T) (hτT : T.τ ≤ T.c) : Prop :=
  (∀ (h1' : T.σ < T.c) (h2' : 0 < T.τ)
      (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
      (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)),
      ConstHighBoth T d.hA (T.top_mem_core d.hcap d.hcols h1')
        (reflectT_top_mem_core T d.hA d.hL h2' hτT)
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
        (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)
        hIZ hCZ hIZ' hCZ') ∧
  (∀ (h1' : T.σ < T.c), T.τ = 0 →
      ∀ (hIZ : Disjoint T.I₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r))
        (hCZ : Disjoint T.C₀ (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)),
      ConstHighUpper T d.hA.up (T.top_mem_core d.hcap d.hcols h1')
        (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r) hIZ hCZ) ∧
  (T.σ = T.c → ∀ (h2' : 0 < T.τ)
      (hIZ' : Disjoint T.I₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r))
      (hCZ' : Disjoint T.C₀ (lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r)),
      ConstHighLower T.reflectT (T.reflectT_activeUp d.hA)
        (reflectT_top_mem_core T d.hA d.hL h2' hτT)
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r ∩ lowColsOf S ((B * g : ℕ) : ℤ) r).map
          (ProjSetup.refl T.c))
        (Finset.disjoint_map _ |>.mpr hCZ') (Finset.disjoint_map _ |>.mpr hIZ'))

/-- **The scalar high equations of a row-kind template**
(`prop:clocks`, `eq:cap-high`: `D = ε r l`, `ε = 1`), at the zero of `S` at the clock
`a + σ - τ`. -/
def RowCapHighEqs : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ S : Diagram,
    (S = F ∨ S = antitranspose F) → ClockZero S B g L σ τ → ∀ T : CapTemplate,
    ∀ d : ActualBase S r A g σ τ T, T.kind = .ordinaryRow → ∀ hτT : T.τ ≤ T.c,
    OrdHighEq (B := B) d hτT

/-- **`RowConstResponse` from the scalar high equations.** -/
theorem rowConstResponse_of_high (h : RowCapHighEqs) : RowConstResponse := by
  intro n F H χ χ' c A B g L r σ τ x hord S hS hz T d hrow hτT
  obtain ⟨k1, k2, k3⟩ := h c x hord S hS hz T d hrow hτT
  exact ⟨fun h1' h2' hIZ hCZ hIZ' hCZ' => constResponseBoth_of_high (k1 h1' h2' hIZ hCZ hIZ' hCZ'),
    fun h1' h0 hIZ hCZ => constResponse_of_high (k2 h1' h0 hIZ hCZ),
    fun hσc h2' hIZ' hCZ' => constResponse_of_high_lower (k3 hσc h2' hIZ' hCZ')⟩

end SkewRibbonPeriod
