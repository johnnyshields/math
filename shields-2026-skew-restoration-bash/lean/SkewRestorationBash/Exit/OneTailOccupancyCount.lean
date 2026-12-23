/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailCapOccupancy

/-!
# The occupancy counts of the mate

Let `n_j^σ` be the number of positions `i` whose offset-`d` corner at grid site `j` of the reading
`σ` carries a placed copy of the terminal prime.  The half-turn exchanges the readings and reverses
the order of the sites, so `n_M^σ = n_0^{!σ}`.  The minus reading is nonincreasing along the grid
and loses the occupancy at position `w` between the two ends, so `n_0^σ ≥ n_M^σ + 1`; hence
`n_0^{!σ} < n_0^σ`.  If the two cap counts have an odd total `2n + 1`, the minus count is at
least `n + 1`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The number of occupied offset-`d` corners at grid site `j`. -/
noncomputable def occCount {N : ℕ} (R : NoTailRead N) (p d : ℕ) (π : Lambda) (w j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (w + 1), occBit R p d π j i

/-- **The half-turn reflects the occupancy counts.** -/
theorem occCount_reflect {N w d p M : ℕ} (Rmf Rmt : NoTailRead N) (π : Lambda)
    (hRt : Rmt.diagram = rotate Rmf.diagram) (hcR : IsConnectedSkew Rmf.diagram)
    (hspR : span Rmf.diagram = N + 1) (hN : N + 1 = M * p + w) (hM : 2 ≤ M) (hwp : w < p)
    (hd0 : 0 < d) (hdw : d < w) {j : ℕ} (hj : j ≤ M) :
    occCount Rmt p d π w j = occCount Rmf p d π w (M - j) := by
  have hz : ∀ (R : NoTailRead N) (j' : ℕ),
      ∑ i ∈ Finset.range (w + 1), occBit R p d π j' i =
        ∑ i ∈ Finset.Ico d (w + 1), occBit R p d π j' i := by
    intro R j'
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
      omega
    · intro i hi hni
      simp only [Finset.mem_Ico, Finset.mem_range, not_and, not_lt] at hi hni
      unfold occBit
      simp only [show ¬ d ≤ i by omega, ↓reduceIte]
  unfold occCount
  rw [hz, hz]
  have h1 : ∑ i ∈ Finset.Ico d (w + 1), occBit Rmt p d π j i =
      ∑ i ∈ Finset.Ico d (w + 1), occBit Rmf p d π (M - j) (w + d - i) :=
    Finset.sum_congr rfl fun i hi => by
      simp only [Finset.mem_Ico] at hi
      exact occBit_reflect Rmf Rmt π hRt hcR hspR hN hM hwp hd0 hdw hj hi.1 (by omega)
  rw [h1, Finset.sum_Ico_reflect (fun i => occBit Rmf p d π (M - j) i) d
    (show w + 1 ≤ w + d + 1 by omega)]
  have e1 : w + d + 1 - (w + 1) = d := by omega
  have e2 : w + d + 1 - d = w + 1 := by omega
  rw [e1, e2]

/-- **The occupancy counts of the mate.**  For the minus reading σ of `mate_occupancy_oriented`, the
count at the first site exceeds the count of the other reading at the first site:
`n_0^{!σ} + 1 ≤ n_0^σ`. -/
theorem mate_occupancy_counts {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU ∧
      ∃ σ : Bool,
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) χ.ω.width 0 + 1 ≤
          occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) χ.ω.width 0 := by
  classical
  obtain ⟨c, U, hU, hspec, σ, h1, h0, hmin, hmax, -⟩ :=
    mate_occupancy_oriented hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  refine ⟨c, U, hU, hspec, σ, ?_⟩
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

/-- **The minus count is at least `n + 1`.**  If the two counts at the first site have the odd total
`2 n + 1` (the paired cap determinant product), the minus count is at least `n + 1`.  Conditional on
the count `hcount`, which is the content of the paired cap determinant product. -/
theorem occCount_minus_ge {a b n : ℤ} (hlt : b + 1 ≤ a) (hcount : a + b = 2 * n + 1) :
    n + 1 ≤ a := by omega

end SkewRestorationBash
