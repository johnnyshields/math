/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedHeadWeight
import SkewRestorationBash.Exit.MixedMateStationary

/-!
# The paired rank and weight of the mixed (c) mate's two caps

`subsec:two-mixed-tails-e51`: "the original paired matrix equalities therefore give the same
paired ranks as the source: \(2r-1\) on true caps, where \(r=r(W_F)\)", and "the determinants'
paired raw weights" give the weight of the source.  For the mate, the paired rank of its two first
caps is \(2r-1\) with \(r\) the number of column flags of the mark, and their paired raw weight is
\(2\,\mathrm{wt}(X,Y)-s+t-w\) in the flags of the mark.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The column flags of the mark counted on the Fin-band. -/
theorem card_filter_Yw_eq_betaY {W : Diagram} (hW : IsConnectedSkew W) :
    (Finset.univ.filter (fun k : Fin (span W + 1) => Yw W (k.val : ℤ) = 1)).card =
      (betaY W).card := by
  classical
  have hinj : Function.Injective (fun i : Fin (span W + 1) => (i.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (native_beta_words hW (by positivity) (by have := i.isLt; omega)).2.mpr hi
  · intro hy
    obtain ⟨h1, h2⟩ := betaY_bounds hW hy
    have hmem := (native_beta_words hW h1 (by omega)).2.mp hy
    exact ⟨⟨y.toNat, by omega⟩, by simpa [Int.toNat_of_nonneg h1] using hmem, by simp; omega⟩

/-- **The paired rank of the mate's two first caps is \(2r-1\).** -/
theorem mixed_c_mate_cap_rank_sum {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hwN : χ.ω.width < N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    (hcH : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hcHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    (OneTailActualCap.ofCut H χ.ω.width hcH).cols.card +
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr).cols.card + 1 =
      2 * (betaY χ.ω.W).card := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have h1 := actual_cap_rank_sum_eq hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
    (OneTailActualCap.ofCut H χ.ω.width hcH) (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr)
  have h2 := mixed_c_source_cap_rank_sum hχ hW hc hph hF hNF hFTop hwN hcut hcutr
  have h3 := card_filter_Yw_eq_betaY hWc
  have hw' : span χ.ω.W = χ.ω.width := rfl
  rw [hw'] at h3
  omega

/-- **The paired raw weight of the mate's two first caps.** -/
theorem mixed_c_mate_cap_weights {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hwN : χ.ω.width < N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    (hcH : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hcHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ((∑ i ∈ (OneTailActualCap.ofCut H χ.ω.width hcH).rows, (i.val : ℤ)) -
          ∑ i ∈ (OneTailActualCap.ofCut H χ.ω.width hcH).cols, (i.val : ℤ)) +
        ((∑ i ∈ (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr).rows, (i.val : ℤ)) -
          ∑ i ∈ (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr).cols, (i.val : ℤ)) =
      2 * mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) - s + t - (χ.ω.width : ℤ) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  rw [actual_cap_weight_sum_eq hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
    (OneTailActualCap.ofCut H χ.ω.width hcH) (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr)]
  exact mixed_c_source_cap_weights hχ hW hc hph hF hNF hFTop hwN hcut hcutr

/-- **The weight of an interior zero board of the mixed (c) source.**  At a grid site with
forward coarse bit zero, the zero board has the flags of the mark with row \(s\) replaced by
row \(t\), so its weight is that of the mark shifted by \(t-s\). -/
theorem mixed_c_interior_board_weight {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false)
    (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
    (hB : ∀ x : Fin (χ.ω.width + 1),
      (x ∈ B.rows ↔ Xw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ B.cols ↔ Yw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) :
    mixedFlagWeight (B.rows.image fun i => (i.val : ℤ)) (B.cols.image fun i => (i.val : ℤ)) =
      mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) - s + t := by
  classical
  revert B
  set w := χ.ω.width with hw'
  intro B hB
  have hD := hχ.1.1
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hwz : (w : ℤ) = (span χ.ω.W : ℤ) := rfl
  have hph1 := hph.1
  have hph2 : s ≤ (w : ℤ) := hph.2.1
  have hph3 := hph.2.2.1
  have hph4 : t < (w : ℤ) := hph.2.2.2.1
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hXm := fun x => mem_betaX_iff_Xw hWc x
  have hYm := fun y => mem_betaY_iff_Yw hWc y
  have hXD : Xw χ.D (j : ℤ) = 0 := by
    unfold ordinarySourceLiveBit at hbit
    have h := Xw_bit hD (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
    rcases h with h | h
    · exact h
    · simp [h] at hbit
  have hYD : Yw χ.D (j : ℤ) = 0 := by rw [ribbon_Yw_eq_Xw hD hI hj hjM]; exact hXD
  have hpin : ∀ k : ℕ, k ≤ w →
      Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        (if (k : ℤ) = s then 0 else if (k : ℤ) = t then 1 else Xw χ.ω.W k) ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw χ.ω.W k := by
    intro k hk
    have h := mixed_c_source_pin_words hχ hW hc hph (j := j) hjM.le (k := k) hk
    rw [h.1, hXD, hYD, h.2]
    exact ⟨by simp, rfl⟩
  have hst : s ≠ t := fun e => by rw [e] at hXs; omega
  have finOf : ∀ x : ℤ, 0 ≤ x → x ≤ w → ∃ i : Fin (w + 1), (i.val : ℤ) = x := fun x h1 h2 =>
    ⟨⟨x.toNat, by omega⟩, by simp; omega⟩
  have hcast : ∀ (S : Finset (Fin (w + 1))) (x : ℤ),
      x ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔ ∃ i ∈ S, (i.val : ℤ) = x := by
    intro S x; simp only [Finset.mem_image]
  have htX : t ∉ betaX χ.ω.W := fun h => by have := ((hXm t).mp h).2.2; omega
  have hrows : B.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) =
      insert t ((betaX χ.ω.W).erase s) := by
    ext x
    rw [hcast, Finset.mem_insert, Finset.mem_erase, hXm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := ((hB i).1.mp hi)
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).1] at h2
      split_ifs at h2 with e1 e2
      · omega
      · exact Or.inl e2
      · have h1i : 1 ≤ (i.val : ℤ) := by
          by_contra hlt
          have h0 : (i.val : ℤ) = 0 := by omega
          rw [h0, Xw_zero] at h2
          omega
        exact Or.inr ⟨e1, h1i, by omega, h2⟩
    · rintro (rfl | ⟨hne, h1, h2, h3⟩)
      · obtain ⟨i, hix⟩ := finOf x hph3 (by omega)
        refine ⟨i, (hB i).1.mpr ?_, hix⟩
        have hi' := i.isLt
        rw [(hpin i.val (by omega)).1, if_neg (by rw [hix]; exact fun e => hst e.symm),
          if_pos (by rw [hix])]
      · obtain ⟨i, hix⟩ := finOf x (by omega) (by omega)
        refine ⟨i, (hB i).1.mpr ?_, hix⟩
        have hi' := i.isLt
        have hit : (i.val : ℤ) ≠ t := fun e => by rw [hix] at e; rw [e] at h3; omega
        rw [(hpin i.val (by omega)).1, if_neg (by rw [hix]; exact hne), if_neg hit, hix]
        exact h3
  have hcols : B.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)) = betaY χ.ω.W := by
    ext y
    rw [hcast, hYm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := ((hB i).2.mp hi)
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).2] at h2
      have hlt : (i.val : ℤ) < (span χ.ω.W : ℤ) := by
        by_contra hge
        have h0 : (i.val : ℤ) = (span χ.ω.W : ℤ) := by omega
        rw [h0, Yw_span (span_pos hWc)] at h2
        omega
      exact ⟨by omega, hlt, h2⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hix⟩ := finOf y h1 (by omega)
      refine ⟨i, (hB i).2.mpr ?_, hix⟩
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).2, hix]
      exact h3
  rw [hrows, hcols]
  have hsX : s ∈ betaX χ.ω.W := (hXm s).mpr ⟨hph1, by omega, hXs⟩
  have hx := Finset.sum_erase_add (betaX χ.ω.W) (fun i : ℤ => i) hsX
  have htn : t ∉ (betaX χ.ω.W).erase s := fun h => htX (Finset.mem_of_mem_erase h)
  unfold mixedFlagWeight
  rw [Finset.sum_insert htn]
  omega

/-- **The weight of the mate's head from the paired interior windows.**  If the mate's forward
and turned heads and the source's forward and turned interior zero boards have the same paired
normalized sums in their own gauges, the mate's forward head has the weight of the source's zero
board, \(\mathrm{wt}(X,Y)-s+t\). -/
theorem mixed_head_weight_of_pair {w : ℕ} {s t : ℤ} {XW YW : Finset ℤ}
    (Z₁ Z₂ T₁ T₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (g₁ g₂ g₃ g₄ : (PowerSeries CohField)ˣ)
    (hPair : normalizedInverse (capSeriesGauge w g₁) Z₁.physicalInverse +
        normalizedInverse (capSeriesGauge w g₂) Z₂.physicalInverse =
      normalizedInverse (capSeriesGauge w g₃) T₁.physicalInverse +
        normalizedInverse (capSeriesGauge w g₄) T₂.physicalInverse)
    (hWin : ordinaryCapFrameTurn g₂ g₁
        (normalizedInverse (capSeriesGauge w g₁) Z₁.physicalInverse) =
      normalizedInverse (capSeriesGauge w g₂) Z₂.physicalInverse)
    (hT₁ : mixedFlagWeight (T₁.rows.image fun i => (i.val : ℤ))
        (T₁.cols.image fun i => (i.val : ℤ)) = mixedFlagWeight XW YW - s + t)
    (hT₂ : mixedFlagWeight (T₂.rows.image fun i => (i.val : ℤ))
        (T₂.cols.image fun i => (i.val : ℤ)) = mixedFlagWeight XW YW - s + t) :
    mixedFlagWeight (Z₁.rows.image fun i => (i.val : ℤ)) (Z₁.cols.image fun i => (i.val : ℤ)) =
      mixedFlagWeight XW YW - s + t := by
  classical
  obtain ⟨-, hwt⟩ := board_pair_rank_weight_sum Z₁ Z₂ T₁ T₂ g₁ g₂ g₃ g₄ hPair
  obtain ⟨hr, hc⟩ := head_flags_reflect_int Z₁ Z₂ g₁ g₂ hWin
  beta_reduce at hr hc
  have hinj : Function.Injective (fun i : Fin (w + 1) => (i.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  have hcard : (Z₁.rows.image fun i => (i.val : ℤ)).card =
      (Z₁.cols.image fun i => (i.val : ℤ)).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact Z₁.card_rows_eq_card_cols
  have e2 : mixedFlagWeight (Z₂.rows.image fun i => (i.val : ℤ))
      (Z₂.cols.image fun i => (i.val : ℤ)) =
      mixedFlagWeight (Z₁.rows.image fun i => (i.val : ℤ))
        (Z₁.cols.image fun i => (i.val : ℤ)) := by
    rw [hr, hc]
    exact mixedFlagWeight_reflect hcard _
  rw [← mixedFlagWeight_cast, ← mixedFlagWeight_cast, ← mixedFlagWeight_cast,
    ← mixedFlagWeight_cast] at hwt
  have hZ2 : mixedFlagWeight (Z₂.rows.image fun i => (i.val : ℤ))
      (Z₂.cols.image fun i => (i.val : ℤ)) = _ := e2
  omega

/-- **`hweight` of the cap-move recovery, from the paired cap weight and the head weight.** -/
theorem mixed_hweight_of_pairs {L I R C X Y XW YW : Finset ℤ} {s t w : ℤ}
    (hXY : X.card = Y.card)
    (hcaps : mixedFlagWeight L I + mixedFlagWeight R C =
      2 * mixedFlagWeight XW YW - s + t - w)
    (hhead : mixedFlagWeight X Y = mixedFlagWeight XW YW - s + t) :
    mixedFlagWeight L I + mixedFlagWeight R C =
      mixedFlagWeight X Y + mixedFlagWeight (mixedReflectFlags w Y) (mixedReflectFlags w X) +
        (s - t - w) := by
  rw [mixedFlagWeight_reflect hXY]
  omega

end SkewRestorationBash
