/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapEdgeOccupancy

/-!
# The terminal occupancy of the mate does not change at the interior marked sites

For the minus reading `σ` of the mate, the placed-prime occupancy at the offset `d` of the terminal
prime is nonincreasing along the grid, equals `n + 1` at the sites `0, 1` and `M - 1`, and equals
`n` at the site `M`: the first edge does not change it, and the pair relation of the first edge
reflects to a drop of exactly one on the last edge.  Hence the occupancy of both readings is the
same at every pair of adjacent sites between `1` and `M - 1`, at every position.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **No change of the terminal occupancy between interior marked sites.** -/
theorem mate_interior_occupancy_stationary {χ : Chart} {H : Diagram} {N : ℕ}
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
        (∀ j ≤ span χ.D,
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) j (χ.ω.width - c.val) = 0) ∧
        ∀ τ : Bool, ∀ j, 1 ≤ j → j + 1 ≤ span χ.D - 1 → ∀ i : Fin (χ.ω.width + 1),
          occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) (j + 1) i.val =
            occBit (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) j i.val := by
  classical
  obtain ⟨c, U, hU, hspec, σ, h1, h0, hmin, hmax, hcor⟩ :=
    mate_occupancy_oriented hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  refine ⟨c, U, hU, hspec, σ, hcor, ?_⟩
  have hex := mate_exact_of_oriented hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU
    hspec σ h1 hmin
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hspec' := hspec
  obtain ⟨-, -, hc0, hcw, -⟩ := hspec'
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
  have eF := mate_first_edge_ean hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU
    hspec
  -- the pair relation on the first edge, in terms of the oriented reading
  have hpair : ∀ i : Fin (χ.ω.width + 1),
      (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) 1 i.val -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
            c.val) (cellSchur U) 0 i.val) +
        (occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) 1 i.val -
          occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width -
            c.val) (cellSchur U) 0 i.val) =
      if i.val = (χ.ω.width - c.val) then 1 else 0 := by
    intro i
    have h := eF.2 i
    rw [← occBit_first_edge, ← occBit_first_edge] at h
    cases σ
    · simpa using h
    · simp only [Bool.not_true] at *
      linarith
  have hsum : (occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
    c.val) (cellSchur U) χ.ω.width 1 -
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) χ.ω.width 0) +
      (occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) χ.ω.width 1 -
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) χ.ω.width 0) = 1 := by
    unfold occCount
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun i hi => ?_)]
    · rw [Finset.sum_ite_eq' (Finset.range (χ.ω.width + 1)) (χ.ω.width - c.val) (fun _ => (1 : ℤ))]
      simp [show (χ.ω.width - c.val) < χ.ω.width + 1 by omega]
    · have := hpair ⟨i, Finset.mem_range.mp hi⟩
      simpa using this
  have hr1 := occCount_reflect (oneTailOriginalRead H hH hNH σ) (oneTailOriginalRead H hH hNH (!σ))
    (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw (j := 1) (by omega)
  have hr0 := occCount_reflect (oneTailOriginalRead H hH hNH σ) (oneTailOriginalRead H hH hNH (!σ))
    (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw (j := 0) (by omega)
  rw [Nat.sub_zero] at hr0
  -- monotone chain
  have hchain : ∀ (k j : ℕ), j + k ≤ (span χ.D) → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) (j + k) i.val ≤
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) j i.val := by
    intro k
    induction k with
    | zero => intro j _ i; exact le_rfl
    | succ k ih =>
      intro j hjk i
      exact (hmin (j + k) (by omega) i).trans (ih j (by omega) i)
  have hcount_le : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ ≤ (span χ.D) →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) χ.ω.width j₂ ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) χ.ω.width j₁ := by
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
  have hend : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
      c.val) (cellSchur U) χ.ω.width ((span χ.D) - 1) =
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) χ.ω.width 0 := by
    omega
  -- every site up to `M - 1` has the same count
  have hall : ∀ j ≤ (span χ.D) - 1,
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) χ.ω.width j =
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) χ.ω.width 0 := by
    intro j hj
    have b1 := hcount_le 0 j (by omega) (by omega)
    have b2 := hcount_le j ((span χ.D) - 1) hj (by omega)
    omega
  -- pointwise stationarity of the minus reading
  have hσ : ∀ j, j + 1 ≤ (span χ.D) - 1 → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) (j + 1) i.val =
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) j i.val := by
    intro j hj
    have hnn : ∀ i ∈ Finset.range (χ.ω.width + 1),
        0 ≤ occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) j i -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
            c.val) (cellSchur U) (j + 1) i := by
      intro i hi
      have := hmin j (by omega) ⟨i, Finset.mem_range.mp hi⟩
      simp only at this
      linarith
    have hsz : ∑ i ∈ Finset.range (χ.ω.width + 1),
        (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) j i -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
            c.val) (cellSchur U) (j + 1) i) = 0 := by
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
    by_cases hdi : χ.ω.width - c.val ≤ i.val
    · have hiw : i.val ≤ χ.ω.width := Nat.lt_succ_iff.mp i.isLt
      have e1 := occBit_reflect (j := j + 1) (oneTailOriginalRead H hH hNH σ)
        (oneTailOriginalRead H hH hNH (!σ)) (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw
        (by omega) hdi hiw
      have e0 := occBit_reflect (j := j) (oneTailOriginalRead H hH hNH σ)
        (oneTailOriginalRead H hH hNH (!σ)) (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw
        (by omega) hdi hiw
      rw [e1, e0]
      have hk : χ.ω.width + (χ.ω.width - c.val) - i.val < χ.ω.width + 1 := by omega
      have hMj : span χ.D - j = span χ.D - (j + 1) + 1 := by omega
      rw [hMj]
      exact (hσ (span χ.D - (j + 1)) (by omega) ⟨_, hk⟩).symm
    · unfold occBit
      rw [if_neg hdi, if_neg hdi]

end SkewRestorationBash
