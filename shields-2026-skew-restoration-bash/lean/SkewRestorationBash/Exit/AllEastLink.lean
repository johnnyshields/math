/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastBands

/-!
# The private stationarity of the mate from the outer-stride connection bias alone

`ordinary_private_stationary_of_marked_bands_gradient` reads the marked bands of the mate only
through `connection_bias_of_bands`, that is, through the first row of the two outer interior
sites.  So the private stationarity follows from

* the bias at the two outer strides, \(c_1(q)+c_{M-1}(q)=2d(q)\) for \(q\le w\), where \(c_k\) is
  the first-row difference of the two connections of the mate at stride \(k\) and \(d\) is a
  prescribed gradient, and
* the exclusion of a change at the greatest nonzero index of \(d\) (`BalancedGradientExcluded`).

Beyond the width the connections vanish by the square cut, so no band statement is needed.  For an
all-east source this reduces the open step of item 1 to the single equality of the first-row
connection difference with the cap log-gradient at the two outer strides (`AllEastBias`).

**Conditional on `AllEastBias` and the exclusion.**  Intermediate form.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The private stationarity from the outer-stride bias and the exclusion.** -/
theorem ordinary_private_stationary_of_bias {ω : MarkedInner} {D H : Diagram} {s t : ℤ} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hM : 2 ≤ span D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (d : Fin (ω.width + 1) → CohField)
    (hbias : ∀ (q : ℕ) (hq : q ≤ ω.width),
      (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) q 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false) ((span D - 1) * ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) ((span D - 1) * ω.period.toNat) q 0)
        = 2 * d ⟨q, Nat.lt_succ_of_le hq⟩)
    (hex : BalancedGradientExcluded ω D H hH hNH d) :
    OrdinaryPrivateStationary H ω.period.toNat ω.width := by
  classical
  have hF := hω.1.isConnectedSkew_compose hD
  have hpZ := hω.1.period_toNat_cast
  have hwp : ω.width < ω.period.toNat := by
    have h' := hω.width_lt_period
    change (ω.width : ℤ) < ω.period at h'
    omega
  obtain ⟨hg, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hwhole hg hwp cf cfr
  let grad : ℕ → CohField := fun q => if hq : q ≤ ω.width then d ⟨q, by omega⟩ else 0
  have hBias : ∀ q,
      (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) q 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false) ((span D - 1) * ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) ((span D - 1) * ω.period.toNat) q 0)
        = 2 * grad q := by
    intro q
    by_cases hq : q ≤ ω.width
    · simp only [grad, hq, ↓reduceDIte]
      exact hbias q hq
    · simp only [grad, hq, ↓reduceDIte, mul_zero]
      have hw : ω.width < q := by omega
      have c1 : HasPhysicalSquareCutBefore H (1 * ω.period.toNat + ω.width + 1) :=
        ch.2 1 (by omega)
      have c1r : HasPhysicalSquareCutBefore (rotate H) (1 * ω.period.toNat + ω.width + 1) :=
        chr.2 1 (by omega)
      have c2 : HasPhysicalSquareCutBefore H ((span D - 1) * ω.period.toNat + ω.width + 1) :=
        ch.2 (span D - 1) (by omega)
      have c2r : HasPhysicalSquareCutBefore (rotate H)
          ((span D - 1) * ω.period.toNat + ω.width + 1) := chr.2 (span D - 1) (by omega)
      rw [noTailConnection_zero_of_cut _ hw c1, noTailConnection_zero_of_cut _ hw c1r,
        noTailConnection_zero_of_cut _ hw c2, noTailConnection_zero_of_cut _ hw c2r]
      ring
  by_cases hall : ∀ q (hq : q ≤ ω.width), d ⟨q, by omega⟩ = 0
  · refine ordinary_private_stationary_of_constant_cap hω hp hph hD hI hM hH hwhole hNF hNH ?_
    intro q
    have : grad q = 0 := by
      by_cases hq : q ≤ ω.width
      · simp only [grad, hq, ↓reduceDIte]; exact hall q hq
      · simp only [grad, hq, ↓reduceDIte]
    rw [hBias q, this, mul_zero]
  · let S := (Finset.range (ω.width + 1)).filter fun q => ∃ hq : q ≤ ω.width, d ⟨q, by omega⟩ ≠ 0
    obtain ⟨q₀, hq₀, hq₀ne⟩ : ∃ q, ∃ hq : q ≤ ω.width, d ⟨q, by omega⟩ ≠ 0 := by
      by_contra h'
      apply hall
      intro q hq
      by_contra hne
      exact h' ⟨q, hq, hne⟩
    have hS : q₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq₀, hq₀ne⟩
    let B := S.max' ⟨_, hS⟩
    have hBS := Finset.max'_mem S ⟨_, hS⟩
    have hBf := Finset.mem_filter.mp hBS
    have hBr := hBf.1
    obtain ⟨hBw', hBne⟩ := hBf.2
    have hBle : B ≤ ω.width := by have := Finset.mem_range.mp hBr; omega
    have hAbove' : ∀ q (hq : q ≤ ω.width), B < q → d ⟨q, by omega⟩ = 0 := by
      intro q hq hBq
      by_contra hne
      have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, hne⟩
      have := Finset.le_max' S q hqS
      omega
    have hgradB : grad B ≠ 0 := by
      simp only [grad, hBle, ↓reduceDIte]
      exact hBne
    have hgradAbove : ∀ q, B < q → grad q = 0 := by
      intro q hBq
      by_cases hq : q ≤ ω.width
      · simp only [grad, hq, ↓reduceDIte]; exact hAbove' q hq hBq
      · simp only [grad, hq, ↓reduceDIte]
    exact ordinary_private_stationary_of_exclusion hω hp hph hD hI hM hH hwhole hNF hNH grad B
      hBias hBle hgradB hgradAbove (hex B hBle hBne hAbove')

/-- **The outer-stride bias of the mate at an all-east source.**  At every all-east entrance, the sum
over the two outer interior strides of the first-row difference of the two connections of the mate
is twice the cap log-gradient of the two actual caps.
Superseded: `all_east_private_input` proves item 1 with no premise (average gradient,
`all_east_private_excluded`). -/
def AllEastBias : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1)
      (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
      (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
    ∀ (q : ℕ) (hq : q ≤ χ.ω.width),
      (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false)
            ((span χ.D - 1) * χ.ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true)
            ((span χ.D - 1) * χ.ω.period.toNat) q 0)
        = 2 * capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
            (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard
            ⟨q, Nat.lt_succ_of_le hq⟩

/-- **Item 1 of the all-east exit from the outer-stride bias and the exclusion.**  Weaker than
`allEastPrivateInput_of_bands`: no band decomposition of the mate is assumed.
Superseded: `all_east_private_input` proves item 1 with no premise (average gradient,
`all_east_private_excluded`). -/
theorem allEastPrivateInput_of_bias (hB : AllEastBias)
    (hExcl : ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
      ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1)
        (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
        (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
      BalancedGradientExcluded χ.ω χ.D H hH hNH
        (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)) :
    AllEastPrivateInput := by
  intro H χ s₀ N hE
  have hE' := hE
  obtain ⟨hχ, hH, hEq, hI, hW, hHH, hph, hshort, hNF, hNH, hna, hae⟩ := hE'
  obtain ⟨hM, hw0, hpw, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  exact ordinary_private_stationary_of_bias hω hp hph hχ.1.1 hI hM hH hEq hNF hNH
    (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)
    (fun q hq => hB H χ s₀ N hE hH hNH hd₀ hd₁ q hq) (hExcl H χ s₀ N hE hH hNH hd₀ hd₁)

end SkewRestorationBash
