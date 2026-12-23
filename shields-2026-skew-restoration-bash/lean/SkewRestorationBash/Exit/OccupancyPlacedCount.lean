/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailOccupancyCount
import SkewRestorationBash.BirthCount
import SkewRestorationBash.CapCountsBridge
import SkewRestorationBash.Exit.UpperCapBridge

/-!
# The occupancy count at the first grid site is the placed count of the cap window

The occupancy count of a prime `π` of span `d` at grid site `0` of a read, over the positions
`[0, w]`, counts the corners `(i - d, i)` with a placed copy of `π`, with `i` from `d + 1` to `w`
(the cap window has no corner in its first row).  A placed copy of a prime of span `d` starting at
`k` ends at `k + d`, so this is the number of starts `k` in `[1, w - d]` carrying a placed copy:
`placedCount R π (w - d)`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The occupancy count at the first site is the placed count of the cap window.** -/
theorem occCount_zero_eq_placedCount {N : ℕ} (R : NoTailRead N) (p w d : ℕ) (π : Lambda)
    (hdw : d ≤ w)
    (hspan : ∀ U : Diagram, IsConnectedSkew U → SkewGluing.cellSchur U = π → span U = d) :
    occCount R p d π w 0 = (placedCount R π (w - d) : ℤ) := by
  classical
  have hsplit : w + 1 = (d + 1) + (w - d) := by omega
  unfold occCount
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range (d + 1), occBit R p d π 0 i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    unfold occBit
    by_cases h1 : d ≤ i
    · have : i = d := by omega
      simp [h1, this]
    · simp [h1]
  rw [hzero, zero_add]
  unfold placedCount
  rw [Finset.card_filter, Finset.sum_range_succ' _ (w - d)]
  have h0 : (if ∃ (hk : 0 < N + 1) (j : Fin (N + 1)), 0 < 0 ∧
      OrdinaryPlacedPrivatePrime R ⟨0, hk⟩ j π then 1 else 0 : ℕ) = 0 := by
    rw [if_neg]
    rintro ⟨_, _, h, _⟩
    exact lt_irrefl _ h
  rw [h0, add_zero]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : d + 1 + k - d = k + 1 := by omega
  have hocc : occBit R p d π 0 (d + 1 + k) = seatBit R (k + 1) (d + 1 + k) π := by
    unfold occBit
    rw [if_pos (by omega), if_pos rfl, if_neg (by omega), e]
  rw [hocc]
  unfold seatBit placedBit
  -- a placed copy starting at `k + 1` ends at `k + 1 + d`
  have hend : ∀ (hk : k + 1 < N + 1) (j : Fin (N + 1)),
      OrdinaryPlacedPrivatePrime R ⟨k + 1, hk⟩ j π → j.val = d + 1 + k := by
    intro hk j hP
    obtain ⟨U, hU, hUπ, hj, -⟩ := hP
    have hUd := hspan U hU hUπ
    rw [hj, hUd]
    simp only
    omega
  by_cases hb : k + 1 < N + 1 ∧ d + 1 + k < N + 1
  · rw [dif_pos hb]
    by_cases hmem : OrdinaryPlacedPrivatePrime R ⟨k + 1, hb.1⟩ ⟨d + 1 + k, hb.2⟩ π
    · rw [if_pos hmem, if_pos]
      exact ⟨hb.1, ⟨d + 1 + k, hb.2⟩, by omega, hmem⟩
    · rw [if_neg hmem, if_neg]
      rintro ⟨hk, j, -, hP⟩
      apply hmem
      have hjeq : j = ⟨d + 1 + k, hb.2⟩ := Fin.ext (hend hk j hP)
      rw [hjeq] at hP
      exact hP
  · rw [dif_neg hb, if_neg]
    rintro ⟨hk, j, -, hP⟩
    have := hend hk j hP
    have hj := j.isLt
    exact hb ⟨hk, by omega⟩

/-- **The cap multiplicities of the mate are its occupancy counts at the first site.**  If the
determinants of the two mapped actual caps of the mate are `π ^ rK * K'` and `π ^ rL * L'` with
`π ∤ K', L'`, for the connected prime `π` of span `B ≤ w`, then `rK` and `rL` are the occupancy
counts at grid site `0` of the false and of the true reading of the mate. -/
theorem cap_exponents_eq_occ {N w p : ℕ} {H : Diagram} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hd₀ : HasPhysicalSquareCutBefore H (w + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hBw : CornerGluing.span P ≤ w) {rK rL : ℕ} {K' L' : Lambda}
    (hK : capRational ((((OneTailActualCap.ofCut H w hd₀).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ rK * K')
    (hK' : ¬ CornerGluing.cellSchur P hP.1 ∣ K')
    (hL : capRational ((((OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ rL * L')
    (hL' : ¬ CornerGluing.cellSchur P hP.1 ∣ L') :
    (rK : ℤ) = occCount (oneTailOriginalRead H hH hNH false) p (CornerGluing.span P)
        (CornerGluing.cellSchur P hP.1) w 0 ∧
      (rL : ℤ) = occCount (oneTailOriginalRead H hH hNH true) p (CornerGluing.span P)
        (CornerGluing.cellSchur P hP.1) w 0 := by
  obtain ⟨h1, h2⟩ := cap_exponents_eq_placed (P := P) (hP := hP) hH hNH hd₀ hd₁ hBw hK hK' hL hL'
  have hspan : ∀ U : Diagram, IsConnectedSkew U →
      SkewGluing.cellSchur U = CornerGluing.cellSchur P hP.1 → span U = CornerGluing.span P := by
    intro U hU hUπ
    have hPs : SkewGluing.cellSchur P = CornerGluing.cellSchur P hP.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hP.1
    exact span_eq_of_cellSchur_eq hU hP (hUπ.trans hPs.symm)
  rw [occCount_zero_eq_placedCount _ p w _ _ hBw hspan,
    occCount_zero_eq_placedCount _ p w _ _ hBw hspan, h1, h2]
  exact ⟨rfl, rfl⟩

/-- **The two occupancy counts of the mate at the first site add to the source's cap multiplicities.**
For the mate `H` and the source `F` of equal cell function and span `N + 1 = w + 1 + w'`, with genuine
cuts before `w + 1` in each and in its half-turn, and a connected prime `π` of span `B ≤ w`
dividing the four mapped actual cap determinants to the exact powers `rK, rL` (the mate) and
`sK, sL` (the source), the sum of the occupancy counts of the two readings of the mate at grid
site `0` is `sK + sL`. -/
theorem mate_occ_sum_eq_source {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur F) {N w w' p : ℕ} (hNF : span F = N + 1)
    (hNH : span H = N + 1) (hw' : N + 1 = w + 1 + w')
    (cH : HasPhysicalSquareCutBefore H (w + 1)) (cF : HasPhysicalSquareCutBefore F (w + 1))
    (cHr : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (cFr : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hBw : CornerGluing.span P ≤ w) {rK rL sK sL : ℕ} {K' L' M' Q' : Lambda}
    (hK : capRational ((((OneTailActualCap.ofCut H w cH).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ rK * K')
    (hK' : ¬ CornerGluing.cellSchur P hP.1 ∣ K')
    (hL : capRational ((((OneTailActualCap.ofCut (rotate H) w cHr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ rL * L')
    (hL' : ¬ CornerGluing.cellSchur P hP.1 ∣ L')
    (hS : capRational ((((OneTailActualCap.ofCut F w cF).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ sK * M')
    (hS' : ¬ CornerGluing.cellSchur P hP.1 ∣ M')
    (hT : capRational ((((OneTailActualCap.ofCut (rotate F) w cFr).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ sL * Q')
    (hT' : ¬ CornerGluing.cellSchur P hP.1 ∣ Q') :
    occCount (oneTailOriginalRead H hH hNH false) p (CornerGluing.span P)
        (CornerGluing.cellSchur P hP.1) w 0 +
      occCount (oneTailOriginalRead H hH hNH true) p (CornerGluing.span P)
        (CornerGluing.cellSchur P hP.1) w 0 = ((sK + sL : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := cap_exponents_eq_occ (p := p) (P := P) (hP := hP) hH hNH cH cHr hBw hK hK'
    hL hL'
  have hsum := ofCut_cap_multiplicity_sum_eq hH hF hwhole (w := w) (w' := w')
    (by rw [hNH]; exact hw') (by rw [hNF]; exact hw') cH cF cHr cFr
    (CornerGluing.irreducible_cellSchur hP) hK hL hS hT hK' hL' hS' hT'
  rw [← h1, ← h2]
  exact_mod_cast hsum

/-- **The paired cap determinant product in placed counts.**  For the mate `H` and the source `F` of
equal cell function and span `N + 1`, with genuine cuts before `w + 1` in each and in its
half-turn, and a connected prime `π` of span `B ≤ w`, the placed counts of the two readings of the
mate in the cap window `[1, w - B]` have the same total as those of the two readings of the
source. -/
theorem hr_of_cap_products {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur F) {N w : ℕ} (hwN : w ≤ N) (hNF : span F = N + 1)
    (hNH : span H = N + 1)
    (cH : HasPhysicalSquareCutBefore H (w + 1)) (cF : HasPhysicalSquareCutBefore F (w + 1))
    (cHr : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (cFr : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hBw : CornerGluing.span P ≤ w) :
    placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) +
      placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) =
    placedCount (oneTailOriginalRead F hF hNF false) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) +
      placedCount (oneTailOriginalRead F hF hNF true) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) := by
  obtain ⟨K₁, e₁, n₁⟩ := cap_multiplicity_eq_placed (hD := hP)
    (oneTailOriginalRead H hH hNH false) hH cH hBw
  obtain ⟨K₂, e₂, n₂⟩ := cap_multiplicity_eq_placed (hD := hP)
    (oneTailOriginalRead H hH hNH true) (isConnectedSkew_rotate hH) cHr hBw
  obtain ⟨K₃, e₃, n₃⟩ := cap_multiplicity_eq_placed (hD := hP)
    (oneTailOriginalRead F hF hNF false) hF cF hBw
  obtain ⟨K₄, e₄, n₄⟩ := cap_multiplicity_eq_placed (hD := hP)
    (oneTailOriginalRead F hF hNF true) (isConnectedSkew_rotate hF) cFr hBw
  exact ofCut_cap_multiplicity_sum_eq hH hF hwhole (w := w) (w' := N - w)
    (by rw [hNH]; omega) (by rw [hNF]; omega) cH cF cHr cFr
    (CornerGluing.irreducible_cellSchur hP) e₁ e₂ e₃ e₄ n₁ n₂ n₃ n₄

end SkewRestorationBash
