/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.AllEastExactCounts

/-!
# The mate's minus count exceeds its plus count by exactly one

For an all-east source with a terminal start `c` at the prime of span `w - c`, a connected mate of the
same cell function whose two readings have `occCount` at the first site ordered by one
(`b + 1 ≤ a`) has `a = b + 1`.  The total of the two counts is the source's
(`hr_of_cap_products`), the source's forward count is `n + 1` and its turned count at least `n`
(`all_east_source_cap_counts`), and each count of the mate is at most `n + 1`
(`all_east_mate_cap_counts_le`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

theorem all_east_mate_exact_counts {N : ℕ} {ω : MarkedInner} {D H : Diagram} {s : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s 0)
    (hcase : ω.case = .a) (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hX1 : Xw D 1 = 0) (hF : IsConnectedSkew (ω.compose D)) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (ω.compose D) = cellSchur H) (hNH : span H = N + 1)
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (cB : SelectedCoordinate B hB) (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cW : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (cH : HasPhysicalSquareCutBefore (ω.compose D) (ω.period.toNat + ω.width + 1))
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat))
    (cWr : HasPhysicalSquareCutBefore (rotate (ω.compose D)) (ω.width + 1))
    (cHw : HasPhysicalSquareCutBefore H (ω.width + 1))
    (cHrw : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    {c : ℕ} (hc0 : 0 < c) (hcB : c + CornerGluing.span B = ω.width)
    (hB0 : 0 < CornerGluing.span B)
    (hcL : (c : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2))
    (σ : Bool)
    (hab : occCount (oneTailOriginalRead H hH hNH (!σ)) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 + 1 ≤
      occCount (oneTailOriginalRead H hH hNH σ) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0) :
    occCount (oneTailOriginalRead H hH hNH σ) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 =
      occCount (oneTailOriginalRead H hH hNH (!σ)) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 + 1 := by
  classical
  have hdw : CornerGluing.span B ≤ ω.width := by omega
  have hspan : ∀ U : Diagram, IsConnectedSkew U →
      SkewGluing.cellSchur U = CornerGluing.cellSchur B hB.1 → span U = CornerGluing.span B := by
    intro U hU hUπ
    have hPs : SkewGluing.cellSchur B = CornerGluing.cellSchur B hB.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hB.1
    exact span_eq_of_cellSchur_eq hU hB (hUπ.trans hPs.symm)
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hMp2 : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hwN : ω.width ≤ N := by
    have : 0 < ω.period.toNat := by omega
    omega
  have hbound := all_east_mate_cap_counts_le hω hp2 hph hcase hD hMD hX1 hF hH hwhole hNH cB hNF hN cp cW
    cH cM cHw cHrw hc0 hcB hB0 hcL
  have hS := all_east_source_cap_counts hω hp2 hph hcase hD hMD hX1 hF (hB := hB) hNF hN cp cW cH cM
    cWr hc0 hcB hB0 hcL
  -- the total of the two counts
  have hr := hr_of_cap_products (F := ω.compose D) (H := H) hF hH hwhole.symm hwN hNF hNH cHw cW
    cHrw cWr (P := B) (hP := hB) hdw
  have o1 := occCount_zero_eq_placedCount (oneTailOriginalRead H hH hNH false)
    ω.period.toNat ω.width (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) hdw hspan
  have o2 := occCount_zero_eq_placedCount (oneTailOriginalRead H hH hNH true)
    ω.period.toNat ω.width (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) hdw hspan
  have o3 := occCount_zero_eq_placedCount (oneTailOriginalRead (ω.compose D) hF hNF false)
    ω.period.toNat ω.width (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) hdw hspan
  have o4 := occCount_zero_eq_placedCount (oneTailOriginalRead (ω.compose D) hF hNF true)
    ω.period.toNat ω.width (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) hdw hspan
  have hsum : occCount (oneTailOriginalRead H hH hNH false) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 +
      occCount (oneTailOriginalRead H hH hNH true) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 =
      occCount (oneTailOriginalRead (ω.compose D) hF hNF false) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 +
      occCount (oneTailOriginalRead (ω.compose D) hF hNF true) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 := by
    rw [o1, o2, o3, o4]
    exact_mod_cast hr
  obtain ⟨hmt, hmf⟩ := hbound
  obtain ⟨hsf, hst⟩ := hS
  cases σ
  · simp only [Bool.not_false] at hab ⊢
    have key := all_east_exact_counts hmf hmt (Or.inl hab) hsum hsf hst
    omega
  · simp only [Bool.not_true] at hab ⊢
    have key := all_east_exact_counts hmf hmt (Or.inr hab) hsum hsf hst
    omega

/-- **`hexact` on the `Chart` API.**  For a mate `H` of an all-east source `χ`, a reader start `c` and a
terminal prime `U` of span `w - c` that the forward source reading carries at its cap corner
`(c, w)` (the data of `source_terminal_prime`), and a reading `σ` of the mate whose count at the first
site exceeds that of the other reading, the excess is exactly one.  The hypotheses are those of
`mate_occupancy_counts`, which supplies the ordering `hab` for the minus reading. -/
theorem mate_exact_cap_counts {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ)
    {U : Diagram} {hU : IsConnectedSkew U} (cU : SelectedCoordinate U hU) {c : ℕ}
    (hc0 : 0 < c) (hcw : c < χ.ω.width) (hcU : c + CornerGluing.span U = χ.ω.width)
    (hstart : ∃ (hc : c < N + 1) (hw : χ.ω.width < N + 1),
      OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) ⟨c, hc⟩
        ⟨χ.ω.width, hw⟩ (CornerGluing.cellSchur U hU.1))
    (σ : Bool)
    (hab : occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (CornerGluing.span U)
        (CornerGluing.cellSchur U hU.1) χ.ω.width 0 + 1 ≤
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (CornerGluing.span U)
        (CornerGluing.cellSchur U hU.1) χ.ω.width 0) :
    occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (CornerGluing.span U)
        (CornerGluing.cellSchur U hU.1) χ.ω.width 0 =
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (CornerGluing.span U)
        (CornerGluing.cellSchur U hU.1) χ.ω.width 0 + 1 := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hX1 : Xw χ.D 1 = 0 := by
    have hlive := (hAE 1 one_pos (by omega)).1
    have hne : ¬ Xw χ.D 1 = 1 := by
      intro h
      simp [ordinarySourceLiveBit, h] at hlive
    rcases Xw_bit hχ.1.1 (k := 1) (by norm_num) (by exact_mod_cast (by omega : 1 ≤ span χ.D)) with h | h
    · exact h
    · exact absurd h hne
  have cW : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa using cF.2 0 (by omega)
  have cWr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa using cFr.2 0 (by omega)
  have cHw : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by simpa using cH.2 0 (by omega)
  have cHrw : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa using cHr.2 0 (by omega)
  have cp : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) χ.ω.period.toNat := by
    simpa using cF.1 1 one_pos (by omega)
  have cHp : HasPhysicalSquareCutBefore (χ.ω.compose χ.D)
      (χ.ω.period.toNat + χ.ω.width + 1) := by
    simpa [Nat.add_assoc] using cF.2 1 (by omega)
  have cM : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (span χ.D * χ.ω.period.toNat) :=
    cF.1 (span χ.D) (by omega) le_rfl
  obtain ⟨hc, hwN, hpl⟩ := hstart
  have hcL : (c : ℤ) ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2) := by
    have := placed_prime_mem_starts (hD := hU) (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      hF ⟨c, hc⟩ ⟨χ.ω.width, hwN⟩ hc0 hpl
    exact this
  exact all_east_mate_exact_counts hω hp2 hph hHH hχ.1.1 hM hX1 hF hH hs hNH cU hNF hN cp cW cHp cM
    cWr cHw cHrw hc0 hcU (by omega) hcL σ hab

end SkewRestorationBash
