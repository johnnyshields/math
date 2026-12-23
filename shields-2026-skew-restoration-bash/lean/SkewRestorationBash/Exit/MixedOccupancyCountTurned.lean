/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedOrientedOfCapsTurned
import SkewRestorationBash.Exit.OneTailOccupancyCount

/-!
# The occupancy counts of the mixed mate

With the oriented occupancy of `mixed_occupancy_oriented_of_caps_turned`, the half-turn reflects the count
at the last site to the count of the opposite reading at the first site, and the minus reading
loses the occupancy at position \(w\) between the two ends.  So the minus count at the first site
exceeds the other reading's count at the first site: \(n_0^{!\sigma}+1\le n_0^{\sigma}\).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The occupancy counts of the mixed mate, turned cap longer.** -/
theorem mixed_occupancy_counts_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 := by
  classical
  obtain ⟨U, hU, σ, h1, h0, hmin, hmax, -⟩ := mixed_occupancy_oriented_of_caps_turned hχ hW hc hI hph ht0
    hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt
  refine ⟨U, hU, σ, ?_⟩
  have hct1 := ct.isLt
  have hct0 := hct.pos
  have hcw := hct.lt
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hrel : (oneTailOriginalRead H hH hNH (!σ)).diagram =
      rotate (oneTailOriginalRead H hH hNH σ).diagram := by
    cases σ
    · simp [oneTailOriginalRead]
    · simp [oneTailOriginalRead, rotate_rotate]
  have hcσ : IsConnectedSkew (oneTailOriginalRead H hH hNH σ).diagram := by
    cases σ
    · simpa [oneTailOriginalRead] using hH
    · simpa [oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hspσ : span (oneTailOriginalRead H hH hNH σ).diagram = N + 1 := by
    cases σ
    · simpa [oneTailOriginalRead] using hNH
    · simpa [oneTailOriginalRead, span_rotate] using hNH
  have hd0 : 0 < χ.ω.width - ct.val := by omega
  have hdw : χ.ω.width - ct.val < χ.ω.width := by omega
  -- the sum reflects: n_M^σ = n_0^{!σ}
  have hrefl := occCount_reflect (oneTailOriginalRead H hH hNH σ)
    (oneTailOriginalRead H hH hNH (!σ)) (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw
    (j := 0) (Nat.zero_le _)
  rw [Nat.sub_zero] at hrefl
  -- the minus count drops by one between the ends
  have hle : ∀ j ≤ span χ.D, ∀ i : ℕ, i ≤ χ.ω.width →
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
        (cellSchur U) j i ≤
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
        (cellSchur U) 0 i := by
    intro j hj i hi
    induction j with
    | zero => exact le_rfl
    | succ k ih =>
      exact (hmin k (by omega) ⟨i, by omega⟩).trans (ih (by omega))
  have hterm : occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
      (cellSchur U) (span χ.D) χ.ω.width = 0 := by
    unfold occBit seatBit
    have hd : χ.ω.width - ct.val ≤ χ.ω.width := Nat.sub_le _ _
    have hj : span χ.D ≠ 0 := by omega
    have hmp : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hn : ¬ (span χ.D * χ.ω.period.toNat + (χ.ω.width - (χ.ω.width - ct.val)) < N + 1 ∧
        span χ.D * χ.ω.period.toNat + χ.ω.width < N + 1) := by omega
    simp only [hd, ↓reduceIte, hj, hn, ↓reduceDIte]
  have hdrop : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
        (cellSchur U) χ.ω.width (span χ.D) + 1 ≤
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
        (cellSchur U) χ.ω.width 0 := by
    unfold occCount
    have hsum : ∑ i ∈ Finset.range (χ.ω.width + 1),
        (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) 0 i -
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) (span χ.D) i) ≥ 1 := by
      have hpos : ∀ i ∈ Finset.range (χ.ω.width + 1), 0 ≤
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
            (cellSchur U) 0 i -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
            (cellSchur U) (span χ.D) i := fun i hi => by
        have hi' : i ≤ χ.ω.width := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have := hle (span χ.D) le_rfl i hi'
        omega
      have hw : χ.ω.width ∈ Finset.range (χ.ω.width + 1) := Finset.mem_range.mpr (by omega)
      have hone := Finset.single_le_sum hpos hw
      rw [hterm, h1] at hone
      omega
    rw [Finset.sum_sub_distrib] at hsum
    omega
  omega

end SkewRestorationBash
