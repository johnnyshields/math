/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLastEdgeEAN
import SkewRestorationBash.Exit.OneTailOccupancySigns

/-!
# The occupancy sequences of the mixed mate are monotone

The three edge equations of the all-east mixed source (`mixed_first_edge_ean`,
`mate_interior_ean_of_offset`, `mixed_last_edge_ean`) have the common sign \(2u_1-1\), so by
`occupancy_signs_of_edges` the binary occupancy of the placed prime at the offset-\(d\) corners
changes on every edge by zero or by that sign in the forward reading and by zero or the opposite
sign in the half-turned reading: one reading is nonincreasing and the other nondecreasing along
the grid.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The occupancy sequences of the mixed mate are monotone.** -/
theorem mixed_occupancy_monotone {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (d : ℕ) (hd0 : 0 < d) (hdw : d < χ.ω.width)
    (hstat : ∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1), a.val + d < b.val →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
        padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
          χ.ω.width a b)
    (hXint : ∀ j, 0 < j → j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (j * χ.ω.period.toNat)
          χ.ω.width =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width)
    (hYint : ∀ j, 0 < j → j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (j * χ.ω.period.toNat)
          χ.ω.width =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width) :
    ∀ (r y : Fin (χ.ω.width + 1) → CohField),
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) →
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → r b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → y b = 0) →
      ∀ (U : Diagram) (hU : IsConnectedSkew U),
        MixedOwnerSpec (χ := χ) hNH hH hHTop d U hU (r ⟨d, by omega⟩) (y ⟨d, by omega⟩) →
        ((seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
              (1 * χ.ω.period.toNat + d) (cellSchur U) = 0 ∧
            (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
              occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
                (cellSchur U) (j + 1) i.val ≤
              occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
                (cellSchur U) j i.val) ∧
            (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
              occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat d
                (cellSchur U) j i.val ≤
              occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat d
                (cellSchur U) (j + 1) i.val)) ∨
          (seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
              (1 * χ.ω.period.toNat + d) (cellSchur U) = 1 ∧
            (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
              occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
                (cellSchur U) j i.val ≤
              occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
                (cellSchur U) (j + 1) i.val) ∧
            (∀ j < span χ.D, ∀ i : Fin (χ.ω.width + 1),
              occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat d
                (cellSchur U) (j + 1) i.val ≤
              occBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat d
                (cellSchur U) j i.val))) := by
  classical
  intro r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec
  have eF := mixed_first_edge_ean hχ hW hI hF hNF hFTop hH hs hNH hHTop d hd0 hdw hstat
    r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec
  have eL := mixed_last_edge_ean hχ hW hI hF hNF hFTop hH hs hNH hHTop d hd0 hdw hstat
    r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec
  have hoff : OffsetSpec (χ := χ) hNH hH hHTop d U hU := by
    obtain ⟨h1, h2, h3, h4, cU, h5⟩ := hspec
    refine ⟨h1, h2, h3, h4, cU, fun h1' h2' => ?_⟩
    obtain ⟨hs1, hz⟩ := h5 h1' h2'
    refine ⟨hs1, fun j₀ hj₀ => ?_⟩
    obtain ⟨zmf, zmt, -, -, a, b, -, -, c, e, -, -⟩ := hz j₀ hj₀
    exact ⟨zmf, zmt, a, b, c, e⟩
  have eI := mate_interior_ean_of_offset hχ hW hI hF hNF hFTop hH hs hNH hHTop hXint hYint d U hU
    hoff
  obtain ⟨-, -, -, -, cU0, hbits⟩ := hspec
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hRf : (oneTailOriginalRead H hH hNH false).diagram = H := by
    simp [oneTailOriginalRead]
  have hRt : (oneTailOriginalRead H hH hNH true).diagram =
      rotate (oneTailOriginalRead H hH hNH false).diagram := by
    simp [oneTailOriginalRead]
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hbin := seatBit_bin (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
    (1 * χ.ω.period.toNat + d) (cellSchur U)
  set u := seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
    (1 * χ.ω.period.toNat + d) (cellSchur U) with hu
  have hb : (2 * u - 1) = 1 ∨ (2 * u - 1) = -1 := by
    rcases hbin with h | h <;> [right; left] <;> rw [h] <;> norm_num
  have hedge : ∀ j < span χ.D, ∑ i : Fin (χ.ω.width + 1),
      (occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
        (cellSchur U) (j + 1) i.val -
        occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
          (cellSchur U) j i.val) ^ 2 =
      (2 * u - 1) * ∑ i : Fin (χ.ω.width + 1),
        (occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
          (cellSchur U) (j + 1) i.val -
          occBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d
            (cellSchur U) j i.val) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [occBit_first_edge, zero_add]
      exact eF
    · have hj1 : 1 ≤ j := by omega
      simp only [occBit_edge _ _ _ _ hj1]
      by_cases hjl : j + 1 < span χ.D
      · exact eI j hj1 hjl
      · have : span χ.D - 1 = j := by omega
        have := eL
        rw [‹span χ.D - 1 = j›] at this
        exact this
  obtain ⟨sF, sT⟩ := occupancy_signs_of_edges (oneTailOriginalRead H hH hNH false)
    (oneTailOriginalRead H hH hNH true) (cellSchur U) hRt (by rw [hRf]; exact hH)
    (by rw [hRf]; exact hNH) hN hM hwp hd0 hdw _ hb hedge
  rcases hbin with h | h
  · left
    refine ⟨h, fun j hj i => ?_, fun j hj i => ?_⟩
    · rcases sF j hj i with h' | h' <;> (try rw [h] at h') <;> linarith
    · rcases sT j hj i with h' | h' <;> (try rw [h] at h') <;> linarith
  · right
    refine ⟨h, fun j hj i => ?_, fun j hj i => ?_⟩
    · rcases sF j hj i with h' | h' <;> (try rw [h] at h') <;> linarith
    · rcases sT j hj i with h' | h' <;> (try rw [h] at h') <;> linarith

end SkewRestorationBash
