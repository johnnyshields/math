/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedReturnC
import SkewRestorationBash.Exit.MixedCompensatedTrace
import SkewRestorationBash.Exit.MixedCompensatedTraceTurned

/-!
# The marked return of the mixed (c) mate with no premise on the upper agreement

`mixed_marked_return_forward_of_upper` and `mixed_marked_return_turned_of_upper` with `hupper` given
by the compensated trace (`mixed_c_hupper_forward`, `mixed_c_hupper_turned`).  What remains are the
structural hypotheses of the covered shape: all-east coarse bits of the outer, at least three grids,
\(t>0\), and the two reader starts with their order.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
-- The owner chain is rebuilt as in the cap-move statement.
/-- **The marked return of the mixed (c) mate, forward owner, from the structural hypotheses
alone.**  `hupper` is the compensated trace `mixed_c_hupper_forward`, fed by the exact counts
derived from the cap-head relation and the start lists; there is no `hmid`.  The conclusion is the
data of `MixedMarkedReturnGate` for the chart, with every internal head non-live (the all-east
case). -/
theorem mixed_marked_return_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM2 : 2 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val) :
    ∃ (turn : Bool) (s' t' : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t' ∧ t' < s' ∧ s' ≤ (χ.ω.width : ℤ) ∧ MixedMarkedFlagProfile X Y χ.ω.width ∧
      s' ∉ Y ∧ t' ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width (span χ.D)
        s' t' X Y live := by
  classical
  have hexact := mixed_hexact_of_lists_forward hχ hW hI hF hNF hH hs hNH hcut hcutr hcf
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_forward hχ hW hI hph hF hNF hcut hcf U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_forward hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct htf
            hst hlt U hU hcN hwN hspanU hprime h1 h2))
  have hupper := mixed_c_hupper_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
    hcutr hcf hct htf hst hlt hexact
  by_cases hM3 : 3 ≤ span χ.D
  · obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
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
    have hAll := mixed_c_marked_stationary_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE grad
      hBias hgz hex
    exact mixed_marked_return_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE (by omega) hstat
      hAll
      hupper
  · have hMeq : span χ.D = 2 := by omega
    have hpred : span χ.D - 1 = 1 := by omega
    refine mixed_marked_return_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM2 ?_ ?_ hupper
    · rw [hpred]
    · intro σ j k hj hjM hk hkM x y hxy
      have h1 : j = 1 := by omega
      have h2 : k = 1 := by omega
      subst h1 h2
      rfl

set_option maxHeartbeats 3200000 in
-- The owner chain is rebuilt as in the cap-move statement.
/-- **The marked return of the mixed (c) mate, turned owner, from the structural hypotheses
alone.**  `hupper` is the compensated trace `mixed_c_hupper_turned`, fed by the exact counts
derived from the cap-head relation and the start lists; there is no `hmid`.  The conclusion is the
data of `MixedMarkedReturnGate` for the chart, with every internal head non-live (the all-east
case). -/
theorem mixed_marked_return_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM2 : 2 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val) :
    ∃ (turn : Bool) (s' t' : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t' ∧ t' < s' ∧ s' ≤ (χ.ω.width : ℤ) ∧ MixedMarkedFlagProfile X Y χ.ω.width ∧
      s' ∉ Y ∧ t' ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width (span χ.D)
        s' t' X Y live := by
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
  have hupper := mixed_c_hupper_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
    hcutr hcf hct htf hst hlt hexact
  by_cases hM3 : 3 ≤ span χ.D
  · obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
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
    have hAll := mixed_c_marked_stationary_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE grad
      hBias hgz hex
    exact mixed_marked_return_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE (by omega) hstat
      hAll
      hupper
  · have hMeq : span χ.D = 2 := by omega
    have hpred : span χ.D - 1 = 1 := by omega
    refine mixed_marked_return_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM2 ?_ ?_ hupper
    · rw [hpred]
    · intro σ j k hj hjM hk hkM x y hxy
      have h1 : j = 1 := by omega
      have h2 : k = 1 := by omega
      subst h1 h2
      rfl

end SkewRestorationBash
