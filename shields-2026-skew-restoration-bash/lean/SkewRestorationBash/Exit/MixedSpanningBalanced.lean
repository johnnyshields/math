/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedTiedCr
import SkewRestorationBash.Exit.MixedSpanningNativeChart
import SkewRestorationBash.Exit.MixedAllLiveBalanced
import SkewRestorationBash.Exit.MixedGridData

/-!
# The balanced branch and the chart exit of the all-east mixed (c) chart with a connected spanning
# zero board

The analog of `mixed_all_live_exclusion` for the spanning shape: every interior window is the zero
board, so the heads at the pins `1` and `M - 1` are the candidate zero of the mark itself
(`mixed_c_cap_move_tied_cr`), the caps are included in them as a deleting and a keeping cap
(`mixed_caps_included_head`), and the first-row difference of the bands is the cap log-gradient
(`mixed_spanning_gradient_link`).  `mixed_spanning_exclusion` discharges the exclusion clause of
`MixedSpanningDecomposition` from `MixedSpanningUnitExcluded`, `mixedSpanningBalanced_of_decomposition`
gives the balanced private stationarity, and `mixedSpanningExit_of_decomposition` the chart exit.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The deleting and the keeping cap of a head are included in the head and its reflection. -/
theorem mixed_caps_included_head {X Y L I R C : Finset ℤ} {w : ℤ}
    (hdel : MixedCapDeletes X Y L I)
    (hkeep : MixedCapKeepsRows (mixedReflectFlags w Y) (mixedReflectFlags w X) R C) :
    L ⊆ X ∧ (∀ z ∈ Y, z ≠ 0 → z ∈ I) ∧ R = mixedReflectFlags w Y ∧
      (∀ z ∈ mixedReflectFlags w X, z ≠ 0 → z ∈ C) := by
  obtain ⟨t₀, ht₀, hL⟩ := hdel.row_erased
  refine ⟨?_, fun z hz hz0 => ?_, hkeep.rows_eq, fun z hz hz0 => ?_⟩
  · rw [hL]; exact Finset.erase_subset _ _
  · rw [hdel.cols_eq]; exact Finset.mem_erase.mpr ⟨hz0, hz⟩
  · rcases hkeep.cols_eq with ⟨_, hC⟩ | ⟨_, u, _, _, _, hC⟩
    · rw [hC]; exact hz
    · rw [hC]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz0, hz⟩)

/-- **The first-row connection difference of the all-east mate is the cap log-gradient.** -/
theorem mixed_spanning_gradient_link {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM2 : 2 ≤ span χ.D)
    (hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1))
    (hup₁ : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0)
    (hup₂ : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
          (span χ.D - 1) -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0) i k = 0)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (q : Fin (χ.ω.width + 1)) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 q =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := by
  classical
  obtain ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, hb1, hb2, hc1, hc2, wZ1, wZ2, wC1, wC2, hcr₁, hcr₂, hrefl,
      himp⟩ := mixed_c_cap_move_tied_cr hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM2 hstat
  obtain ⟨X, Y, L, I', R, C, hsq, hx, hy, hb, hc0, hdel, hkeep, hZh, hLh, hRh, hweight, ties⟩ :=
    himp (fun i k hik hi => by
      rw [← hb1, ← hc1]
      exact sub_eq_zero.mp (hup₁ i k hi hik))
      (fun i k hik hi => by
        rw [← hb2, ← hc2]
        exact sub_eq_zero.mp (hup₂ i k hi hik))
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hMp : 0 < span χ.D * χ.ω.period.toNat := Nat.mul_pos (by omega) (by omega)
  have hwN : χ.ω.width < N + 1 := by omega
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hHc := isConnectedSkew_rotate hH
  have hrow : ∀ i, i ∈ Z₂.rows ↔ i.rev ∈ Z₁.cols := by
    intro i
    have h1 := fin_mem_img (S := Z₂.rows) (i := i)
    have h2 := fin_mem_img (S := Z₁.cols) (i := i.rev)
    rw [← h1, ← h2, hrefl.1, mem_mixedReflectFlags, fin_rev_val]
  have hcol : ∀ i, i ∈ Z₂.cols ↔ i.rev ∈ Z₁.rows := by
    intro i
    have h1 := fin_mem_img (S := Z₂.cols) (i := i)
    have h2 := fin_mem_img (S := Z₁.rows) (i := i.rev)
    rw [← h1, ← h2, hrefl.2, mem_mixedReflectFlags, fin_rev_val]
  have hZ1r : Z₁.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
      mixedReflectFlags (χ.ω.width : ℤ) (Z₂.cols.image fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
    rw [hrefl.2, mixedReflectFlags_involutive]
  have hZ1c : Z₁.cols.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
      mixedReflectFlags (χ.ω.width : ℤ) (Z₂.rows.image fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
    rw [hrefl.1, mixedReflectFlags_involutive]
  have hne0 : ∀ i : Fin (χ.ω.width + 1), i ≠ 0 → (i.val : ℤ) ≠ 0 := fun i hi h => by
    have h' : i.val = 0 := by exact_mod_cast h
    exact hi (Fin.ext (by simpa using h'))
  have h0₁ : (0 : Fin (χ.ω.width + 1)) ∉ C₁.cols := fun h => by
    have := ((wC1 0).2.mp h).1; simp at this
  have h0₂ : (0 : Fin (χ.ω.width + 1)) ∉ C₂.cols := fun h => by
    have := ((wC2 0).2.mp h).1; simp at this
  have hmain : C₁.rows ⊆ Z₁.rows ∧ (∀ i ∈ Z₁.cols, i ≠ 0 → i ∈ C₁.cols) ∧
      C₂.rows ⊆ Z₂.rows ∧ (∀ i ∈ Z₂.cols, i ≠ 0 → i ∈ C₂.cols) := by
    obtain ⟨h1, h2, h3, h4⟩ := mixed_caps_included_head hdel hkeep
    rcases ties with ⟨hXr, hY, hLt, hIt, hRt, hCt⟩ | ⟨hXr, hY, hLt, hIt, hRt, hCt⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · apply fin_sub_of_img
        rw [← hLt, ← hXr]; exact h1
      · intro i hi hne
        have hY' : (i.val : ℤ) ∈ Y := by rw [hY]; exact fin_mem_img.mpr hi
        have := h2 _ hY' (hne0 i hne)
        rw [hIt] at this
        exact fin_mem_img.mp this
      · apply fin_sub_of_img
        have e : C₂.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
            Z₂.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
          rw [← hRt, h3, hY, hrefl.1]
        exact Finset.subset_of_eq e
      · intro i hi hne
        have hr : (i.val : ℤ) ∈ mixedReflectFlags (χ.ω.width : ℤ) X := by
          rw [hXr, ← hrefl.2]; exact fin_mem_img.mpr hi
        have := h4 _ hr (hne0 i hne)
        rw [hCt] at this
        exact fin_mem_img.mp this
    · refine ⟨?_, ?_, ?_, ?_⟩
      · apply fin_sub_of_img
        have e : C₁.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
            Z₁.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
          rw [← hRt, h3, hY, hZ1r]
        exact Finset.subset_of_eq e
      · intro i hi hne
        have hr : (i.val : ℤ) ∈ mixedReflectFlags (χ.ω.width : ℤ) X := by
          rw [hXr, ← hZ1c]; exact fin_mem_img.mpr hi
        have := h4 _ hr (hne0 i hne)
        rw [hCt] at this
        exact fin_mem_img.mp this
      · apply fin_sub_of_img
        rw [← hLt, ← hXr]; exact h1
      · intro i hi hne
        have hY' : (i.val : ℤ) ∈ Y := by rw [hY]; exact fin_mem_img.mpr hi
        have := h2 _ hY' (hne0 i hne)
        rw [hIt] at this
        exact fin_mem_img.mp this
  have hgr := mixed_pair_band_gradient g₁ g₂ Z₁ Z₂ C₁ C₂ hcr₁ hcr₂ h0₁ h0₂ hrow hcol hmain.1
    hmain.2.1 hmain.2.2.1 hmain.2.2.2 q
  have eR₁ : C₁.rows = (OneTailActualCap.ofCut H χ.ω.width hd₀).rows := by
    ext x; rw [(wC1 x).1, (cap_flags_of_words hH hHT hwN hd₀ x).1]
  have eC₁ : C₁.cols = (OneTailActualCap.ofCut H χ.ω.width hd₀).cols := by
    ext x; rw [(wC1 x).2, (cap_flags_of_words hH hHT hwN hd₀ x).2]
  have eR₂ : C₂.rows = (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows := by
    ext x; rw [(wC2 x).1, (cap_flags_of_words hHc hHrT hwN hd₁ x).1]
  have eC₂ : C₂.cols = (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols := by
    ext x; rw [(wC2 x).2, (cap_flags_of_words hHc hHrT hwN hd₁ x).2]
  have hcap : capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit χ.ω.width))
        C₁.toBias.coherentDet C₂.toBias.coherentDet q := by
    exact capLogGradient_eq_of_flags _ _ C₁ C₂ eR₁.symm eC₁.symm eR₂.symm eC₂.symm q
  rw [hcap, ← hgr, Matrix.sub_apply, hb1, hstat, hb2]

/-- **The unit exclusion on the spanning shape**: the statement of `MixedAllLiveUnitExcluded` for the
all-east charts with a connected spanning zero board.  **Not proved.** -/
def MixedSpanningUnitExcluded : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (_hM2 : 2 ≤ span χ.D) (_hSZ : MixedSpanningZero χ)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
    MixedUnitExcluded χ.ω χ.D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)

/-- **The band decomposition of the all-east mate with a connected spanning zero board.**  The first
bands of the two readings are `Z - A`, `Z' - A'` with `A`, `A'` first-row matrices, and the interior
bands are `Z + X_k`, `Z' - X_k` with `X_k` vanishing on and above the diagonal.  The exclusion of a
change of the first row of `Z - Z'` is not part of it: `mixed_spanning_exclusion` derives it from
`MixedSpanningUnitExcluded`.  **Not proved.** -/
def MixedSpanningDecomposition : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (_hM2 : 2 ≤ span χ.D) (_hSZ : MixedSpanningZero χ),
    ∃ (Z Z' A A' : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A' a b = 0) ∧
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0 = Z' - A' ∧
      (∀ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k = Z + X k ∧
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
            Z' - X k) ∧
      (∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0)

/-- **The exclusion clause of the spanning decomposition, from the unit exclusion.** -/
theorem mixed_spanning_exclusion (hunit : MixedSpanningUnitExcluded)
    {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM2 : 2 ≤ span χ.D) (hSZ : MixedSpanningZero χ)
    {Z Z' A A' : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    {X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    (hA : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0)
    (hA' : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A' a b = 0)
    (h0f : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A)
    (h0t : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0 = Z' - A')
    (hj : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k = Z + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k = Z' - X k)
    (hX : ∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) :
    BalancedGradientExcluded χ.ω χ.D H hH hNH (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hFTop := cells_top_of_span hF hNF
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1) := by
    have hup0 : ∀ i k : Fin (χ.ω.width + 1), i ≤ k →
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 i k =
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
            (span χ.D - 1) i k := by
      intro i k hik
      rw [(hj 1 one_pos (by omega)).2, (hj (span χ.D - 1) (by omega) (by omega)).2]
      simp only [Matrix.sub_apply, hX 1 (by omega) i k hik, hX (span χ.D - 1) (by omega) i k hik]
    exact band_stationary_of_upper (D := rotate H) hHrT hN hwp cHr (j₁ := 1)
      (j₂ := span χ.D - 1) (by omega) (by omega) (by omega) (by omega) hup0
  have hup₁ : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0 := by
    intro i k hi hik
    rw [(hj 1 one_pos (by omega)).1, h0f]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    rw [hX 1 (by omega) i k hik, hA i k hi]
    ring
  have hup₂ : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
          (span χ.D - 1) -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0) i k = 0 := by
    intro i k hi hik
    rw [(hj (span χ.D - 1) (by omega) (by omega)).2, h0t]
    simp only [Matrix.sub_apply]
    rw [hX (span χ.D - 1) (by omega) i k hik, hA' i k hi]
    ring
  have hlinkQ : ∀ q : Fin (χ.ω.width + 1), (Z - Z') 0 q =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := by
    intro q
    have h := mixed_spanning_gradient_link hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM2 hstat
      hup₁ hup₂ hd₀ hd₁ q
    rw [← h, (hj 1 one_pos (by omega)).1, (hj 1 one_pos (by omega)).2]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    rw [hX 1 (by omega) 0 q (Fin.zero_le _)]
    ring
  have hfit : ∀ k, 0 < k → k < span χ.D →
      k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro k hk hkM
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcut : ∀ k, 0 < k → k < span χ.D →
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) ∧
        HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) := fun k hk hkM => ⟨cH.2 k hkM, cHr.2 k hkM⟩
  have hbands : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          Z - (fun _ => (0 : CohField)) k • (0 : Matrix (Fin (χ.ω.width + 1))
            (Fin (χ.ω.width + 1)) CohField) + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          Z' - (fun _ => (0 : CohField)) k • (0 : Matrix (Fin (χ.ω.width + 1))
            (Fin (χ.ω.width + 1)) CohField) - X k := by
    intro k hk hkM
    obtain ⟨a, b⟩ := hj k hk hkM
    refine ⟨?_, ?_⟩
    · rw [a]; simp
    · rw [b]; simp
  have hd : (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) =
      fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := funext hlinkQ
  rw [hd]
  exact mixed_cap_gradient_excluded hH hNH hd₀ hd₁ hF hs hω.width_lt_period
    (fun B hB _ _ _ => by
      have hcon := connection_stride_of_bands (p := χ.ω.period.toNat) (w := χ.ω.width)
        (M := span χ.D) (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
        Z Z' (0 : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField) X
        (fun _ => (0 : CohField)) hfit hcut hbands hX 1 one_pos (by omega) B
      rw [hcon]
      simp only [Nat.lt_succ_of_le hB, hB, dite_true]
      exact hlinkQ ⟨B, Nat.lt_succ_of_le hB⟩)
    (balanced_grid_data_of_mixed_chart hχ hW hc hI hph hH hs hNF hNH)
    (balanced_changing_prime_birth_of_cap hH hNH hd₀ hd₁ hω hχ.1.1)
    (hunit hχ hW hc hI hph hF hNF hH hs hNH hAE hM2 hSZ hd₀ hd₁)

/-- **The balanced branch of the private stationarity on the spanning shape, from the band
decomposition and the unit exclusion.** -/
theorem mixedSpanningBalanced_of_decomposition (hD : MixedSpanningDecomposition)
    (hunit : MixedSpanningUnitExcluded) :
    MixedShapeBalanced MixedSpanningShape := by
  classical
  intro F H χ hχ hH hs hI hmix hshape turn s t X Y live _ _
  obtain ⟨hc, hM2, hAE, hSZ⟩ := hshape
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm.trans hNF
  obtain ⟨s₀, t₀, hph⟩ := hωn.exists_phases
  have hp : 2 ≤ χ.ω.period := by
    have hpCast := hχ.1.2.2.2.period_toNat_cast
    rw [← hpCast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  obtain ⟨Z, Z', A, A', X', hA, hA', h0f, h0t, hband, hup⟩ :=
    hD hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAE hM2 hSZ
  have hExcl := mixed_spanning_exclusion hunit hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAE hM2 hSZ
    hA hA' h0f h0t hband hup
  have hbands : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          Z - (fun _ => (0 : CohField)) k • (0 : Matrix (Fin (χ.ω.width + 1))
            (Fin (χ.ω.width + 1)) CohField) + X' k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          Z' - (fun _ => (0 : CohField)) k • (0 : Matrix (Fin (χ.ω.width + 1))
            (Fin (χ.ω.width + 1)) CohField) - X' k := by
    intro k hk hkM
    obtain ⟨a, b⟩ := hband k hk hkM
    refine ⟨?_, ?_⟩
    · rw [a]; simp
    · rw [b]; simp
  have hord := ordinary_private_stationary_of_marked_bands_gradient hωn hp hph hχ.1.1 hI hM hH
    hEq₀ hNF hNH Z Z' (0 : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField) X'
    (fun _ => (0 : CohField))
    (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) (fun q => rfl) hbands hup hExcl
  exact mixed_private_stationary_of_ordinary hH hHspan hwp hord turn

/-- **The chart exit of the spanning shape from the pin-level data, the band decomposition and the
unit exclusion.** -/
theorem mixedSpanningExit_of_decomposition (hpin : MixedSpanningPinData)
    (hD : MixedSpanningDecomposition) (hunit : MixedSpanningUnitExcluded)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hP : MixedSpanningShape χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  ribbon_mixed_exit_of_shape (mixed_spanning_return_of_native (mixed_spanning_native_of_pin_data hpin))
    (mixedSpanningBalanced_of_decomposition hD hunit) hχ hH hs hI hmix hP

end SkewRestorationBash
