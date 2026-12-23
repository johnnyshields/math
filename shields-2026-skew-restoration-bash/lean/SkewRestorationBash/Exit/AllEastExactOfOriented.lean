/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.AllEastOccupancyExact

/-!
# The exact counts for given oriented data

`mate_occupancy_counts_exact` produces its own `(c, U, σ)`.  For the data of
`mate_occupancy_oriented` that a caller already holds, the same argument gives the exact count: the
ordering is the monotonicity of the minus reading and the drop at the terminal site, the equality
is `mate_exact_cap_counts` with the start premise `firstRowSpec_start`.  Used by the cap-edge chain,
which holds the oriented data when it needs the count.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

theorem mate_exact_of_oriented {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ)
    (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U)
    (hspec : FirstRowSpec hF hNF hH hNH hHTop c U hU) (σ : Bool)
    (h1 : occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) 0 χ.ω.width = 1)
    (hmin : ∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
          (cellSchur U) (j + 1) i.val ≤
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
          (cellSchur U) j i.val) :
    occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) χ.ω.width 0 =
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) χ.ω.width 0 + 1 := by
  classical
  have hineq : occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) χ.ω.width 0 + 1 ≤
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) χ.ω.width 0 := by
    obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
      ordinary_one_tail_original_grid hχ hW hI hH hs
    have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
    have hspec' := hspec
    obtain ⟨-, -, hc0, hcw, -⟩ := hspec'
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
    have hd0 : 0 < χ.ω.width - c.val := by omega
    have hdw : χ.ω.width - c.val < χ.ω.width := by omega
    -- the sum reflects: n_M^σ = n_0^{!σ}
    have hrefl := occCount_reflect (oneTailOriginalRead H hH hNH σ)
      (oneTailOriginalRead H hH hNH (!σ)) (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw
      (j := 0) (Nat.zero_le _)
    rw [Nat.sub_zero] at hrefl
    -- the minus count drops by one between the ends
    have hle : ∀ j ≤ span χ.D, ∀ i : ℕ, i ≤ χ.ω.width →
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
          (cellSchur U) j i ≤
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
          (cellSchur U) 0 i := by
      intro j hj i hi
      induction j with
      | zero => exact le_rfl
      | succ k ih =>
        exact (hmin k (by omega) ⟨i, by omega⟩).trans (ih (by omega))
    have hterm : occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
        (cellSchur U) (span χ.D) χ.ω.width = 0 := by
      unfold occBit seatBit
      have hd : χ.ω.width - c.val ≤ χ.ω.width := Nat.sub_le _ _
      have hj : span χ.D ≠ 0 := by omega
      have hmp : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hn : ¬ (span χ.D * χ.ω.period.toNat + (χ.ω.width - (χ.ω.width - c.val)) < N + 1 ∧
          span χ.D * χ.ω.period.toNat + χ.ω.width < N + 1) := by omega
      simp only [hd, ↓reduceIte, hj, hn, ↓reduceDIte]
    have hdrop : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
          (cellSchur U) χ.ω.width (span χ.D) + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
          (cellSchur U) χ.ω.width 0 := by
      unfold occCount
      have hsum : ∑ i ∈ Finset.range (χ.ω.width + 1),
          (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) 0 i -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) (span χ.D) i) ≥ 1 := by
        have hpos : ∀ i ∈ Finset.range (χ.ω.width + 1), 0 ≤
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) 0 i -
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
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
  obtain ⟨hcRs, hstat, hc0, hcw, hspanU, cU, hbits⟩ := hspec
  have hstart := firstRowSpec_start hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
    ⟨hcRs, hstat, hc0, hcw, hspanU, cU, hbits⟩
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have hsp : CornerGluing.span U = χ.ω.width - c.val := hspanU
  have key := mate_exact_cap_counts hχ hW hHH hI hph hF hNF hH hs hNH hAE cU hc0 hcw
    (by omega) hstart σ (by rw [hπ, hsp]; exact hineq)
  rw [hπ, hsp] at key
  exact key


end SkewRestorationBash
