/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedOccupancyCount
import SkewRestorationBash.Exit.MixedMarkedConnectionJ
import SkewRestorationBash.Exit.MixedGridData
import SkewRestorationBash.Exit.MixedPrivateOwnerCore

/-!
# The occupancy gap of the mixed mate for a given owner reading

`mixed_occupancy_counts` for the owner prime and reading supplied by the owner package: the reading
that carries the corner occupancy at \(0\) and does not increase along the grid loses one at the
last
site, so the count of the other reading at the first site is smaller by at least one.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The occupancy gap of the mixed mate, from the owner reading.** -/
theorem mixed_occ_gap_of_owner {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {d : ℕ} (hd0 : 0 < d) (hdw : d < χ.ω.width) (U : Diagram) (σ : Bool)
    (h1 : occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) 0
      χ.ω.width = 1)
    (hmin : ∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) (j + 1) i.val ≤
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) j i.val) :
    occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d (cellSchur U) χ.ω.width 0 + 1 ≤
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width 0 := by
  classical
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
  -- the sum reflects: n_M^σ = n_0^{!σ}
  have hrefl := occCount_reflect (oneTailOriginalRead H hH hNH σ)
    (oneTailOriginalRead H hH hNH (!σ)) (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw
    (j := 0) (Nat.zero_le _)
  rw [Nat.sub_zero] at hrefl
  -- the minus count drops by one between the ends
  have hle : ∀ j ≤ span χ.D, ∀ i : ℕ, i ≤ χ.ω.width →
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
        (cellSchur U) j i ≤
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
        (cellSchur U) 0 i := by
    intro j hj i hi
    induction j with
    | zero => exact le_rfl
    | succ k ih =>
      exact (hmin k (by omega) ⟨i, by omega⟩).trans (ih (by omega))
  have hterm : occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
      (cellSchur U) (span χ.D) χ.ω.width = 0 := by
    unfold occBit seatBit
    have hd : d ≤ χ.ω.width := hdw.le
    have hj : span χ.D ≠ 0 := by omega
    have hmp : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hn : ¬ (span χ.D * χ.ω.period.toNat + (χ.ω.width - (d)) < N + 1 ∧
        span χ.D * χ.ω.period.toNat + χ.ω.width < N + 1) := by omega
    simp only [hd, ↓reduceIte, hj, hn, ↓reduceDIte]
  have hdrop : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
        (cellSchur U) χ.ω.width (span χ.D) + 1 ≤
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
        (cellSchur U) χ.ω.width 0 := by
    unfold occCount
    have hsum : ∑ i ∈ Finset.range (χ.ω.width + 1),
        (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
          (cellSchur U) 0 i -
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
          (cellSchur U) (span χ.D) i) ≥ 1 := by
      have hpos : ∀ i ∈ Finset.range (χ.ω.width + 1), 0 ≤
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
            (cellSchur U) 0 i -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (d)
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
