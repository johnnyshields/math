/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedInteriorETO
import SkewRestorationBash.Exit.MixedCapMoveInputs

/-!
# The cap-move inputs of the mixed (c) mate from the interior stationarity and the pivots

`mixed_c_cap_move_inputs` has the upper agreements of each head with its cap as its named
premises.  Here they are derived: the first-row-removed cap difference of the forward reading
vanishes (`mixed_c_interior_E_zero`), the two readings' differences are opposite off row zero
(`mixed_c_pair_rows`), and the turned head is the turned band at pin \(M-1\), which is its band at
pin \(1\) by `hstat`.  The remaining inputs are the stationarity of the interior bands and the
three pivots of the short commutant test.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The cap-move inputs of the mixed (c) mate from the interior stationarity and the pivots.**
The upper agreements `hup₁`, `hup₂` of `mixed_c_cap_move_inputs` are not hypotheses here: the
vanishing of the first-row-removed cap difference (`mixed_c_interior_E_zero`) and the oppositeness
of the two readings' differences off row zero (`mixed_c_pair_rows`) give both.  The inputs are the
stationarity of the interior bands (`hZ`, and `hstat` for the turned band between the pins `1` and
`M - 1`) and the three pivots of the short commutant test. -/
theorem mixed_c_cap_move_inputs_of_pivots {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM3 : 3 ≤ span χ.D)
    (hZ : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 2)
    (hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1))
    {c₀ d : ℕ} (hcd : c₀ ≤ d) (hcw : c₀ + d = χ.ω.width)
    (hD0d : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
        ⟨d, by omega⟩ ≠ 0)
    (hD0hi : ∀ b : Fin (χ.ω.width + 1), d < b.val →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0)
    (hDcw : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
        ⟨c₀, by omega⟩ ⟨χ.ω.width, by omega⟩ ≠ 0) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) := by
  classical
  obtain ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, hb1, hb2, hc1, hc2, himp⟩ := mixed_c_cap_move_inputs hχ hW hc hI
    hph hF hNF hFTop hH hs hNH hAE (j := 1) (by norm_num) (by omega) hstat
  have hE := mixed_c_interior_E_zero hχ hW hc hI hph hF hNF hH hs hNH hAE hM3 hZ hcd hcw hD0d
    hD0hi hDcw
  have hP := mixed_c_pair_rows hχ hW hc hI hph hF hNF hH hs hNH hAE (by omega)
  have hf : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) a b = 0 := by
    intro a b hab
    have := congrFun (congrFun hE a) b
    simpa [dropFirstRow, hab] using this
  refine ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, himp ?_ ?_⟩
  · intro i k _ hi
    rw [← hb1, ← hc1]
    have := hf i k hi
    exact sub_eq_zero.mp this
  · intro i k _ hi
    rw [← hb2, ← hc2, ← hstat]
    have h1 := hP i k hi
    have h2 := hf i k hi
    rw [h2, zero_add] at h1
    exact sub_eq_zero.mp h1

end SkewRestorationBash
