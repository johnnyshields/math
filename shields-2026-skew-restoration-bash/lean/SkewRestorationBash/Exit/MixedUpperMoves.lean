/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCapEdgeCeiling
import SkewRestorationBash.Exit.MixedCapHeadStarts

/-!
# The mixed (c) cap-move inputs from the upper agreement

`mixed_c_legal_of_cap_moves` consumes the flag relations `MixedCapDeletes`, `MixedCapKeepsRows` and
the weights, which `mixed_c_cap_move_inputs` derives from two upper agreements of a band with its
cap window off row 0, on and above the diagonal.  The short commutant test proves the stronger
statement `E = 0` for `c ≤ d`; for `d < c` the paper's route gives only the flag relations, and
the upper agreement is the statement they need.  `mixed_c_cap_move_inputs_of_upper` takes it as its
premise in place of the three pivots, and `mixed_c_cap_move_inputs_forward_of_upper` derives
everything else.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate from the stationarity of the interior bands and the
upper agreement of the first band with the cap window.**  The premise `hupper` is the vanishing on
and above the diagonal, off row 0, of the false reading's change from the cap window to the first
band; it is all that the flag relations consume (it follows from `E = 0` when `c ≤ d`). -/
theorem mixed_c_cap_move_inputs_of_upper {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM3 : 3 ≤ span χ.D)
    (hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1))
    (hupper : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0) :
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
  have hP := mixed_c_pair_rows hχ hW hc hI hph hF hNF hH hs hNH hAE (by omega)
  refine ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, himp ?_ ?_⟩
  · intro i k hik hi
    rw [← hb1, ← hc1]
    exact sub_eq_zero.mp (hupper i k hi hik)
  · intro i k hik hi
    rw [← hb2, ← hc2, ← hstat]
    have h1 := hP i k hi
    have h2 := hupper i k hi hik
    rw [h2, zero_add] at h1
    exact sub_eq_zero.mp h1

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, forward owner, from the upper agreement alone.**
Everything but `hupper` is derived: the interior stationarity (from the marked exclusion, itself
derived from the cap-head relation, the exact counts and the corner regularity).  `hupper` is the
vanishing on and above the diagonal, off row 0, of the false reading's change from the cap window to
the first band.  It is what the flag relations consume, and it does not require `E = 0`; for
`c ≤ d` it follows from `mixed_c_interior_E_zero`. -/
theorem mixed_c_cap_move_inputs_forward_of_upper {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hupper : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0) :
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
  have hexact := mixed_hexact_of_lists_forward hχ hW hI hF hNF hH hs hNH hcut hcutr hcf
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_forward hχ hW hI hph hF hNF hcut hcf U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_forward hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct htf
            hst hlt U hU hcN hwN hspanU hprime h1 h2))
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    mixed_owner_package_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := χ.ω.width - cf.val) (by have := hcf.lt; omega) (by have := hcf.pos; omega) U σ hmin h1
    (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hexcl := mixed_marked_exclusion hχ hW hc hI hph hF hNF hH hs hNH hAE
    (d := χ.ω.width - cf.val) (by have := hcf.lt; omega) (by have := hcf.pos; omega) U hU hspanU
    hint (mixed_corner_regular_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
      hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime)
  obtain ⟨grad, hBias, hgz, hex⟩ := mixed_c_marked_gradient_of_excluded_forward hχ hW hc hI hph ht0
    hF hNF hFTop hH hs hNH hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hexcl
  obtain ⟨-, hstat⟩ := mixed_c_stationary_inputs_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE
    hM3 grad hBias hgz hex
  exact mixed_c_cap_move_inputs_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM3 hstat hupper

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, turned owner, from the upper agreement alone.**
The start lists, the corner regularity and the interior stationarity are derived; `hupper` is the
vanishing on and above the diagonal, off row 0, of the false reading's change from the cap window to
the first band. -/
theorem mixed_c_cap_move_inputs_turned_of_upper {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hupper : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0) :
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
  have hc1 := ct.isLt
  have hc0 := hct.pos
  have hcw := hct.lt
  have hexact := mixed_hexact_of_lists_turned hχ hW hI hF hNF hH hs hNH hcut hcutr hct
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_turned hχ hW hI hph hF hNF hcutr hct U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_turned hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct htf
            hst hlt U hU hcN hwN hspanU hprime h1 h2))
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    mixed_owner_package_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := χ.ω.width - ct.val) (by omega) (by omega) U σ hmin h1
    (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hexcl := mixed_marked_exclusion hχ hW hc hI hph hF hNF hH hs hNH hAE
    (d := χ.ω.width - ct.val) (by omega) (by omega) U hU hspanU hint
    (mixed_corner_regular_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr
      hcf hct htf hst hlt U hU hcN hwN hspanU hprime)
  obtain ⟨grad, hBias, hgz, hex⟩ := mixed_c_marked_gradient_of_excluded_turned hχ hW hc hI hph ht0
    hF hNF hFTop hH hs hNH hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hexcl
  obtain ⟨-, hstat⟩ := mixed_c_stationary_inputs_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE
    hM3 grad hBias hgz hex
  exact mixed_c_cap_move_inputs_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM3 hstat hupper

end SkewRestorationBash
