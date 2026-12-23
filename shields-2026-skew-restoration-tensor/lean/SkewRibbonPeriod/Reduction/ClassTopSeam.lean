-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ClassTopSeam.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ClassTopSeam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ClassTopSeam.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.ClassPorts
import SkewRibbonPeriod.Coincident.Chart.SourceCards

/-!
# The weighted seam identity of the two parents from the seam form of each

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant", `eq:marked-floor`,
`eq:weighted-seam-ribbon`): "Keep only `x_j = h_{jg+u}` among the high variables, while keeping
every low variable physical ... The two endpoint factors cancel in the full proper normalization
... The two parents have the same" `W_L(x; q)`.

The variables: `PortK` is the fraction field of the polynomials in independent `x_j` over the
fraction field of `Λ`; `portLo m` is `h_m` itself and `portX j` the variable `x_j`.

* `TopSeamForm`: the seam form of one diagram with `𝒫(g, u)` heights and one span-`u` component
  per internal band.  The specialized top `g`-graded component of its function is an `x`-free
  nonzero factor times the weighted seam polynomial whose port at band `i` is the ratio
  `∂_{h_u} s_{B_i} / s_{B_i}` of its component (`eq:marked-floor` with the private, cap and band
  determinants collected in the factor, and `eq:weighted-seam-ribbon`).  It is proved in
  `TopSeamProof` (`topSeamForm`).
* `CounterpartHeights`: the counterpart has `𝒫(g, u)` (`lem:coincident-width`, "both original
  parents have `𝒫(g, u)`").
* `seamSum_delta`: at `x = δ_L` the weighted seam polynomial is `1`, whatever the ports.
* `classSeamPorts_of_top`: **`ClassSeamPorts`**.  The two parents have one function (translation
  and simultaneous antitransposition preserve the equality), so one top component; reading both
  seam forms at `x = δ_L` identifies the two factors, which then cancel.
  `classSeamEquality_of_top` and `indicatorSeamEquality_of_top` assemble `ClassSeamEquality` and
  `IndicatorSeamEquality`.
* `CounterpartShift`: the counterpart is invariant under a vector of content `B g` in its middle, a
  named input; `counterpartClassPeriodic_of_shift` gives `CounterpartClassPeriodic` from it.
  The scripted check of `TopSeamForm` is
  `scripts/check_top_seam_form.py`.

Differs from the paper's route.  The paper divides by `κ(S)` and cancels the endpoint factors in
the proper normalization; here the factor of each side, private, cap and band determinants
together, is identified from the coefficient of `x_L` alone, so no corner normalization is used.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial Finset

/-! ### The variables -/

/-- Polynomials in the independent high variables `x_j` over the fraction field of `Λ`. -/
abbrev PortPoly : Type := MvPolynomial ℕ PortField

/-- Their fraction field, where the top component is evaluated. -/
abbrev PortK : Type := FractionRing PortPoly

/-- The embedding of the polynomials into their fraction field. -/
noncomputable def portEmb : PortPoly →+* PortK := algebraMap PortPoly PortK

/-- A constant. -/
noncomputable def portC (a : PortField) : PortK := portEmb (C a)

/-- The high variable `x_j`. -/
noncomputable def portX (j : ℕ) : PortK := portEmb (X j)

/-- The low variable `h_m`. -/
noncomputable def portLo (m : ℕ) : PortK :=
  portC (algebraMap Lambda PortField (X (Nat.toPNat' m)))

/-! ### The two named inputs -/

/-- **The seam form of one diagram** (`eq:marked-floor`, `eq:weighted-seam-ribbon`, "Across
different bands the only remaining port has row residue `u` and column residue `0`.  Its actual
signed inverse ratio is `q_i = (M(B_i)^{-1})_{0,u} = ∂_{h_u} s_{B_i} / s_{B_i}` ... Expansion of the
ordered block inverse gives the entire polynomial" `W_L(x; q)`): for a diagram with `𝒫(g, u)` and
one span-`u` component `B_i` on every internal band, the specialized top component of its function
is a nonzero `x`-free factor times `W_L(x; q)`, with `s_{B_i} q_i = ∂_{h_u} s_{B_i}`. -/
def TopSeamForm : Prop :=
  ∀ (X : Diagram) (g u L : ℕ), HasPHeights X g u → 2 ≤ u → 0 < L → span X = L * g + u →
    (∀ i, 0 < i → i < L → ∃ C, bandComponents X g u i = {C} ∧ span C = u) →
    ∃ (Φ : PortField) (q : ℕ → PortField), Φ ≠ 0 ∧
      (∀ i, 0 < i → i < L → ∀ C ∈ bandComponents X g u i,
        algebraMap Lambda PortField (cellSchur C) * q i =
          algebraMap Lambda PortField (pderiv (Nat.toPNat' u) (cellSchur C))) ∧
      evalHn g u portLo portX (weightedHomogeneousComponent (gWeight g) (L : ℤ) (cellSchur X)) =
        portC Φ * seamSum portX (fun i => portC (q i)) 0 L

/-- **The counterpart has `𝒫(g, u)`** (`lem:coincident-width`, "If the distinguished side's actual
outer is a ribbon, both original parents have `𝒫(g, u)`"). -/
def CounterpartHeights : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g → HasPHeights T g u

/-! ### Reading the factor at `x = δ_L` -/

/-- **At `x = δ_L` the weighted seam polynomial is `1`.** -/
theorem seamSum_delta {A : Type*} [CommRing A] (q : ℕ → A) (L : ℕ) :
    seamSum (fun j => if j = L then (1 : A) else 0) q 0 L = 1 := by
  rw [seamSum_first_cut]
  rw [Finset.sum_eq_zero fun m hm => by
    have hmL : m - 0 ≠ L := by have := (Finset.mem_Ioo.mp hm).2; omega
    simp only [hmL, ↓reduceIte, mul_zero, zero_mul]]
  simp

/-- The seam form, pulled back to the polynomial ring. -/
theorem portC_mul_seamSum (Φ : PortField) (q : ℕ → PortField) (L : ℕ) :
    portC Φ * seamSum portX (fun i => portC (q i)) 0 L =
      portEmb (C Φ * seamSum (fun j => (X j : PortPoly)) (fun i => C (q i)) 0 L) := by
  rw [map_mul, map_seamSum]
  rfl

/-- Two seam forms with one left side have one weighted seam polynomial. -/
theorem seamSum_eq_of_forms {Φ Φ' : PortField} (hΦ : Φ ≠ 0) {q q' : ℕ → PortField} {L : ℕ}
    (h : portC Φ * seamSum portX (fun i => portC (q i)) 0 L =
      portC Φ' * seamSum portX (fun i => portC (q' i)) 0 L) :
    seamSum (fun j => (X j : PortPoly)) (fun i => C (q i)) 0 L =
      seamSum (fun j => (X j : PortPoly)) (fun i => C (q' i)) 0 L := by
  rw [portC_mul_seamSum, portC_mul_seamSum] at h
  have h' := IsFractionRing.injective PortPoly PortK h
  set δ : ℕ → PortField := fun j => if j = L then 1 else 0
  have hev : ∀ Q : ℕ → PortField,
      eval δ (seamSum (fun j => (X j : PortPoly)) (fun i => C (Q i)) 0 L) = 1 := by
    intro Q
    rw [map_seamSum]
    have e1 : (eval δ) ∘ (fun j => (X j : PortPoly)) = fun j => if j = L then 1 else 0 := by
      funext j; simp [δ]
    have e2 : (eval δ) ∘ (fun i => C (Q i)) = Q := by funext i; simp
    rw [e1, e2, seamSum_delta Q L]
  have hΦΦ : Φ = Φ' := by
    have := congrArg (eval δ) h'
    rw [map_mul, map_mul, hev, hev, eval_C, eval_C, mul_one, mul_one] at this
    exact this
  rw [← hΦΦ] at h'
  exact mul_left_cancel₀ (by rwa [Ne, C_eq_zero]) h'

/-! ### The two parents have one function -/

/-- The source and its counterpart have one function. -/
theorem cellSchur_counterpart {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {S T : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hS : CoincidentSource c S χS A B g u m j k L r) (hT : CounterpartOf c S T B g) :
    cellSchur S = cellSchur T := by
  have hp : χ.period ≠ χ'.period := c.larger.ne'
  obtain ⟨t, t', ⟨hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hp', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ := hT
  · rw [cellSchur_translate, cellSchur_translate, c.schur]
  · rw [cellSchur_translate, cellSchur_translate, cellSchur_antitranspose,
      cellSchur_antitranspose, c.schur]
  · rw [cellSchur_translate, cellSchur_translate, c.schur]
  · rw [cellSchur_translate, cellSchur_translate, cellSchur_antitranspose,
      cellSchur_antitranspose, c.schur]

/-- **`ClassSeamPorts`** from the seam form of one diagram, the heights of the counterpart and its
single band components. -/
theorem classSeamPorts_of_top (hTop : TopSeamForm) (hHt : CounterpartHeights)
    (h1 : CounterpartBandSingle) : ClassSeamPorts := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS T hT
  have hfr := hS.frame
  have hH := coincident_heights coincidentCoreChain c hnd hcase hS
  have hL : 0 < L := by have := hfr.add_le; have := hfr.A_two; omega
  have hHT := hHt c S χS A B g u m j k L r hnd hcase hS T hT
  have he := cellSchur_counterpart c hS hT
  have hspT : span T = L * g + u := by
    rw [← span_eq_of_cellSchur_eq hH.1 hHT.1 he, hfr.span_eq]
  obtain ⟨Φ, q, hΦ, hq, hE⟩ := hTop S g u L hH hfr.width_two hL hfr.span_eq
    (fun i hi0 hiL => source_band_single hnd hcase hS hi0 hiL)
  obtain ⟨Φ', q', -, hq', hE'⟩ := hTop T g u L hHT hfr.width_two hL hspT
    (h1 c S χS A B g u m j k L r hnd hcase hS T hT)
  refine ⟨q, q', hq, hq', seamSum_eq_of_forms (Φ' := Φ') hΦ ?_⟩
  rw [← hE, ← hE', he]

/-- **`ClassSeamEquality`** from the seam form of one diagram and the two counterpart inputs. -/
theorem classSeamEquality_of_top (hTop : TopSeamForm) (hHt : CounterpartHeights)
    (h1 : CounterpartBandSingle) : ClassSeamEquality :=
  classSeamEquality_of_ports (classSeamPorts_of_top hTop hHt h1) h1

/-- **`IndicatorSeamEquality`** from the seam form of one diagram, the three counterpart inputs. -/
theorem indicatorSeamEquality_of_top (hTop : TopSeamForm) (hHt : CounterpartHeights)
    (h1 : CounterpartBandSingle) (hG : CounterpartClassPeriodic) : IndicatorSeamEquality :=
  indicatorSeamEquality_of (classSeamEquality_of_top hTop hHt h1) hG

/-! ### The counterpart class positions from the counterpart shift -/

/-- **The counterpart is invariant under its period vector in the middle**
(`lem:one-coincident-entry`, "The row coding has only the initial `t` correction and terminal
`M a g + s = L g + t` correction.  Both are outside the internal marked bands, so their complete
component words have period `a`"; `lem:mark-pair`, "The original seam assignment gives literal
charts through `A_0`- and `B_0`-cell ribbon natives"): membership in the counterpart is invariant
under a vector of content `B g` on the contents `[c₀ + u, c₀ + (L - B) g)`, as `source_shift_mem`
gives on the source with `A` in place of `B`. -/
def CounterpartShift : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ∀ T, CounterpartOf c S T B g →
      ∃ v : ℤ × ℤ, content v = ((B * g : ℕ) : ℤ) ∧ ∀ y : ℤ × ℤ,
        minContent T + u ≤ content y → content y < minContent T + (((L - B) * g : ℕ) : ℤ) →
          (y ∈ T ↔ y + v ∈ T)

/-- **`CounterpartClassPeriodic` from the counterpart shift**, as `classCuts_periodic` on the
source. -/
theorem counterpartClassPeriodic_of_shift (hSh : CounterpartShift) : CounterpartClassPeriodic := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hS T hT φ
  obtain ⟨v, hv, h⟩ := hSh c S χS A B g u m j k L r hnd hcase hS T hT
  have hug := hS.frame.width_lt
  intro i hi hiB
  unfold classCuts
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨-, C, hC, hφ⟩
    exact ⟨⟨by omega, hiB⟩, translate v C, bandComponent_shift hv hug h hi hiB hC,
      by rw [cellSchur_translate]; exact hφ⟩
  · rintro ⟨-, C, hC, hφ⟩
    exact ⟨⟨hi, by omega⟩, translate (-v) C, bandComponent_unshift hv hug h hi hiB hC,
      by rw [cellSchur_translate]; exact hφ⟩

/-- **`IndicatorSeamEquality`** from the seam form of one diagram and three counterpart inputs. -/
theorem indicatorSeamEquality_of_top_shift (hTop : TopSeamForm) (hHt : CounterpartHeights)
    (h1 : CounterpartBandSingle) (hSh : CounterpartShift) : IndicatorSeamEquality :=
  indicatorSeamEquality_of_top hTop hHt h1 (counterpartClassPeriodic_of_shift hSh)

end SkewRibbonPeriod
