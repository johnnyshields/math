/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedGradient
import SkewRestorationBash.Exit.MixedFirstEdgePair
import SkewRestorationBash.Exit.CapEdgeOccupancy

/-!
# The terminal occupancy of the mixed (c) mate does not change at the interior marked sites

The argument of `mate_interior_occupancy_stationary` uses only the first-edge pair relation
\(z^{\mathrm f}_i+z^{\mathrm t}_i=[i=d]\), the monotonicity of the oriented reading along the grid,
and
the half-turn that reflects the occupancy counts.  `mixed_occupancy_interior_stationary_of_pair`
takes the first two as premises.  For the mixed (c) source the pair relation is
`mixed_first_edge_pair` and the monotonicity is `mixed_occupancy_oriented`, for either owner order
(`mixed_owner_package_forward`, `mixed_owner_package_turned`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **No change of the terminal occupancy between interior marked sites, from the first-edge pair
relation and the monotone reading.** -/
theorem mixed_occupancy_interior_stationary_of_pair {χ : Chart} {H : Diagram} {N : ℕ}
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
    ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) (j + 1) i.val =
        occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat d (cellSchur U) j i.val := by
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
  -- the other reading, by reflection
  intro τ
  have hτ : τ = σ ∨ τ = !σ := by cases τ <;> cases σ <;> simp
  rcases hτ with rfl | rfl
  · intro j _ hj
    exact hσ j hj
  · intro j hj1 hj i
    by_cases hdi : d ≤ i.val
    · have hiw : i.val ≤ χ.ω.width := Nat.lt_succ_iff.mp i.isLt
      have e1 := occBit_reflect (j := j + 1) (oneTailOriginalRead H hH hNH σ)
        (oneTailOriginalRead H hH hNH (!σ)) (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw
        (by omega) hdi hiw
      have e0 := occBit_reflect (j := j) (oneTailOriginalRead H hH hNH σ)
        (oneTailOriginalRead H hH hNH (!σ)) (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw
        (by omega) hdi hiw
      rw [e1, e0]
      have hk : χ.ω.width + d - i.val < χ.ω.width + 1 := by omega
      have hMj : span χ.D - j = span χ.D - (j + 1) + 1 := by omega
      rw [hMj]
      exact (hσ (span χ.D - (j + 1)) (by omega) ⟨_, hk⟩).symm
    · unfold occBit
      rw [if_neg hdi, if_neg hdi]

set_option maxHeartbeats 3200000 in
/-- **The owner data of the mixed (c) mate, forward owner.**  The terminal prime `U` of the forward
cap corner, the oriented reading `σ` (whose occupancy at the corner `(0, w)` is one, nonincreasing
along the grid, and zero at the offset-`d` corner of every site), and the pair relation of the first
edge. -/
theorem mixed_owner_package_forward {χ : Chart} {H : Diagram} {N : ℕ}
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
      (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      ∃ σ : Bool,
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) 0 χ.ω.width = 1 ∧
        (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) (j + 1) i.val ≤
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) j i.val) ∧
        (∀ i : Fin (χ.ω.width + 1),
          (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 1 i.val -
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 0 i.val) +
          (occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 1 i.val -
            occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
              (cellSchur U) 0 i.val) =
          if i.val = χ.ω.width - cf.val then 1 else 0) ∧
        (∀ j ≤ span χ.D,
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
            (cellSchur U) j (χ.ω.width - cf.val) = 0) := by
  classical
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime hF hNF hcut hcf
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec hχ hW hc hI hph ht0 hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  have hsum := mixed_cap_bit_sum hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf hct
    hlt U hU hcN hwN hspanU hprime
  obtain ⟨-, hYint, -⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  obtain ⟨hXint, -, -⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  have hstat := mixed_mate_stationary_above_offset hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
  rw [hmax] at hstat
  have hor := mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - cf.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - cf.val), h1⟩ : Fin (N + 1)) = ⟨cf.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)
  obtain ⟨σ, h1, -, hmin, -, hcor0⟩ := hor
  have hfp := mixed_first_edge_pair hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - cf.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) r y hrS hyS hr0 hy0 hrs hys U hU
    hspec
  refine ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, ?_, hcor0⟩
  intro i
  have h := hfp i
  rw [← occBit_first_edge, ← occBit_first_edge] at h
  cases σ
  · simpa using h
  · simp only [Bool.not_true]
    linarith

set_option maxHeartbeats 3200000 in
/-- **The owner data of the mixed (c) mate, turned owner.**  The terminal prime `U` of the forward
cap corner, the oriented reading `σ` (whose occupancy at the corner `(0, w)` is one, nonincreasing
along the grid, and zero at the offset-`d` corner of every site), and the pair relation of the first
edge. -/
theorem mixed_owner_package_turned {χ : Chart} {H : Diagram} {N : ℕ}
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
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1) (hwN : χ.ω.width < N + 1)
      (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      ∃ σ : Bool,
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) 0 χ.ω.width = 1 ∧
        (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
              (cellSchur U) (j + 1) i.val ≤
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
              (cellSchur U) j i.val) ∧
        (∀ i : Fin (χ.ω.width + 1),
          (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
              (cellSchur U) 1 i.val -
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
              (cellSchur U) 0 i.val) +
          (occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
              (cellSchur U) 1 i.val -
            occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
              (cellSchur U) 0 i.val) =
          if i.val = χ.ω.width - ct.val then 1 else 0) ∧
        (∀ j ≤ span χ.D,
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
            (cellSchur U) j (χ.ω.width - ct.val) = 0) := by
  classical
  have hct1 := ct.isLt
  have hct0 := hct.pos
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime
    (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hcutr hct
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec_turned hχ hW hc hI hph ht0
      hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  have hsum := mixed_cap_bit_sum_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr
      hcf hct
    hlt U hU hcN hwN hspanU hprime
  obtain ⟨-, hYint, -⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  obtain ⟨hXint, -, -⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  have hstat := mixed_mate_stationary_above_offset hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - ct.val := by omega
  rw [hmax] at hstat
  have hor := mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - ct.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - ct.val), h1⟩ : Fin (N + 1)) = ⟨ct.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)
  obtain ⟨σ, h1, -, hmin, -, hcor0⟩ := hor
  have hfp := mixed_first_edge_pair hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - ct.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) r y hrS hyS hr0 hy0 hrs hys U hU
    hspec
  refine ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, ?_, hcor0⟩
  intro i
  have h := hfp i
  rw [← occBit_first_edge, ← occBit_first_edge] at h
  cases σ
  · simpa using h
  · simp only [Bool.not_true]
    linarith

end SkewRestorationBash
