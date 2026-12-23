/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCornerRegular

/-!
# The first grid edge does not change the oriented occupancy of the mixed (c) mate

The pointwise stationarity of the oriented reading along the first grid edge: the argument of
`mixed_occupancy_interior_stationary_of_pair` at `j = 0`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The oriented occupancy of the mixed mate does not change on the first edge.** -/
theorem mixed_first_edge_unchanged_of_pair {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) {d : ℕ} (hd0 : 0 < d) (hdw : d < χ.ω.width) (U : Diagram) (σ : Bool)
    (hmin : ∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) (j + 1) i.val ≤
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) j i.val)
    (h1 : occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) 0 χ.ω.width = 1)
    (hexact : occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d (cellSchur U)
        χ.ω.width 0 + 1 ≤
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d (cellSchur U)
          χ.ω.width 0 + 1)
    (hpair : ∀ i : Fin (χ.ω.width + 1),
      (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) 1 i.val -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) 0 i.val) +
        (occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d (cellSchur U) 1 i.val -
          occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d (cellSchur U) 0 i.val) =
      if i.val = d then 1 else 0) :
    ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) 1 i.val =
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) 0 i.val := by
  classical
  have hineq : occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d
        (cellSchur U) χ.ω.width 0 + 1 ≤
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
        (cellSchur U) χ.ω.width 0 := by
    obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
      ordinary_one_tail_original_grid hχ hW hI hH hs
    have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
    -- the readings and their half-turn relation
    have hdiag : ∀ τ : Bool, (oneTailOriginalRead H hH hNH τ).diagram =
        if τ then rotate H else H := by
      intro τ; cases τ <;> simp [oneTailOriginalRead]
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
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
          (cellSchur U) j i ≤
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
          (cellSchur U) 0 i := by
      intro j hj i hi
      induction j with
      | zero => exact le_rfl
      | succ k ih =>
        exact (hmin k (by omega) ⟨i, by omega⟩).trans (ih (by omega))
    have hterm : occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
        (cellSchur U) (span χ.D) χ.ω.width = 0 := by
      unfold occBit seatBit
      have hd : d ≤ χ.ω.width := by omega
      have hj : span χ.D ≠ 0 := by omega
      have hmp : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hn : ¬ (span χ.D * χ.ω.period.toNat + (χ.ω.width - d) < N + 1 ∧
          span χ.D * χ.ω.period.toNat + χ.ω.width < N + 1) := by omega
      simp only [hd, ↓reduceIte, hj, hn, ↓reduceDIte]
    have hdrop : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
          (cellSchur U) χ.ω.width (span χ.D) + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
          (cellSchur U) χ.ω.width 0 := by
      unfold occCount
      have hsum : ∑ i ∈ Finset.range (χ.ω.width + 1),
          (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
            (cellSchur U) 0 i -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
            (cellSchur U) (span χ.D) i) ≥ 1 := by
        have hpos : ∀ i ∈ Finset.range (χ.ω.width + 1), 0 ≤
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
              (cellSchur U) 0 i -
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d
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
  have hex := hexact hineq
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
  have hsum : (occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width
      1 -
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width 0) +
      (occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d (cellSchur U) χ.ω.width 1 -
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat d (cellSchur U) χ.ω.width 0)
            = 1 := by
    unfold occCount
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun i hi => ?_)]
    · rw [Finset.sum_ite_eq' (Finset.range (χ.ω.width + 1)) d (fun _ => (1 : ℤ))]
      simp [show d < χ.ω.width + 1 by omega]
    · have := hpair ⟨i, Finset.mem_range.mp hi⟩
      simpa using this
  have hr1 := occCount_reflect (oneTailOriginalRead H hH hNH σ) (oneTailOriginalRead H hH hNH (!σ))
    (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw (j := 1) (by omega)
  have hr0 := occCount_reflect (oneTailOriginalRead H hH hNH σ) (oneTailOriginalRead H hH hNH (!σ))
    (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw (j := 0) (by omega)
  rw [Nat.sub_zero] at hr0
  -- monotone chain
  have hchain : ∀ (k j : ℕ), j + k ≤ (span χ.D) → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) (j + k) i.val ≤
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) j i.val := by
    intro k
    induction k with
    | zero => intro j _ i; exact le_rfl
    | succ k ih =>
      intro j hjk i
      exact (hmin (j + k) (by omega) i).trans (ih j (by omega) i)
  have hcount_le : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ ≤ (span χ.D) →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width j₂ ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width j₁ :=
            by
    intro j₁ j₂ hj hj₂
    unfold occCount
    refine Finset.sum_le_sum fun i hi => ?_
    have := hchain (j₂ - j₁) j₁ (by omega) ⟨i, Finset.mem_range.mp hi⟩
    rwa [show j₁ + (j₂ - j₁) = j₂ by omega] at this
  have a1 := hcount_le 0 1 (by omega) (by omega)
  have a2 := hcount_le 1 ((span χ.D) - 1) (by omega) (by omega)
  have a3 := hcount_le ((span χ.D) - 1) (span χ.D) (by omega) le_rfl
  rw [hr1, hr0] at hsum
  have hM0 : (span χ.D) - 1 + 1 = (span χ.D) := by omega
  have hend : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width
      ((span χ.D) - 1) =
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width 0 := by
    omega
  -- every site up to `M - 1` has the same count
  have hall : ∀ j ≤ (span χ.D) - 1,
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width j =
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) χ.ω.width 0 := by
    intro j hj
    have b1 := hcount_le 0 j (by omega) (by omega)
    have b2 := hcount_le j ((span χ.D) - 1) hj (by omega)
    omega
  -- pointwise stationarity of the minus reading
  have hσ : ∀ j, j + 1 ≤ (span χ.D) - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) (j + 1) i.val =
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) j i.val := by
    intro j hj
    have hnn : ∀ i ∈ Finset.range (χ.ω.width + 1),
        0 ≤ occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) j i -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) (j + 1) i := by
      intro i hi
      have := hmin j (by omega) ⟨i, Finset.mem_range.mp hi⟩
      simp only at this
      linarith
    have hsz : ∑ i ∈ Finset.range (χ.ω.width + 1),
        (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) j i -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) (j + 1) i) = 0
              := by
      rw [Finset.sum_sub_distrib]
      have e1 := hall j (by omega)
      have e2 := hall (j + 1) hj
      unfold occCount at e1 e2
      linarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsz i.val (Finset.mem_range.mpr i.isLt)
    linarith
  intro i
  exact hσ 0 (by omega) i


end SkewRestorationBash
