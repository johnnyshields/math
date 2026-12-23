/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMateHeads
import SkewRestorationBash.Exit.MixedBoardFeasible
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCapWords

/-!
# The cap-move inputs of the mixed (c) mate

`subsec:two-mixed-tails-e51`: the mate's first caps and interior heads are boards in the same cap
gauges, the heads have rank \(r=\#\beta^Y(W)\), reflected flags and the weight of the source zero
board, and the caps have paired rank \(2r-1\) and paired weight \(2\,\mathrm{wt}(X,Y)-s+t-w\).
The upper agreement of each head with its cap off row 0 then gives the two literal cap operations
and every hypothesis of `mixed_c_legal_of_cap_moves` that concerns them
(`mixed_c_cap_move_inputs`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

theorem mixedReflectFlags_involutive (S : Finset ℤ) (w : ℤ) :
    mixedReflectFlags w (mixedReflectFlags w S) = S := by
  ext x
  rw [mem_mixedReflectFlags, mem_mixedReflectFlags]
  constructor
  · intro hx
    have : w - (w - x) = x := by ring
    rwa [this] at hx
  · intro hx
    have : w - (w - x) = x := by ring
    rwa [this]

theorem cast_flags_range {w : ℕ} (S : Finset (Fin (w + 1))) :
    ∀ i ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)), 0 ≤ i ∧ i ≤ (w : ℤ) := by
  intro i hi
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
  have := a.isLt
  exact ⟨by positivity, by omega⟩

/-- The cap of a ribbon-grid diagram as a board in the given gauge series. -/
theorem mate_cap_board {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 0 < M) (cD : OrdinaryRibbonGridCuts D M p w) (g : (PowerSeries CohField)ˣ)
    (hg : ∀ hg' : wholeCreationCoefficients (cellProfile D).2 hT 0 = 1,
      capSeriesGauge w g = toeplitzGaugeUnit (w + 1) hg') :
    ∃ C : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      (∀ x : Fin (w + 1), (x ∈ C.rows ↔ 1 ≤ x.val ∧ Xw D (x.val : ℤ) = 1) ∧
        (x ∈ C.cols ↔ 1 ≤ x.val ∧ Yw D (x.val : ℤ) = 1)) ∧
      (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
          (Pi.single 0 1 : Fin (w + 1) → CohField) =
        creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) ∧
      oneTailBand (⟨D, hT⟩ : NoTailRead N) p w 0 =
        normalizedInverse (capSeriesGauge w g) C.physicalInverse := by
  obtain ⟨hg', C, hC, ⟨h0, hQ⟩, hcr⟩ := tts_cap_board_words hD hT hN hw hM cD
  refine ⟨C, hC, by rw [hg hg']; exact hcr, ?_⟩
  have key : ∀ a : ℕ, a = 0 → noTailWindow (⟨D, hT⟩ : NoTailRead N) a (w + 1) =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg') C.physicalInverse := by
    intro a ha
    subst ha
    rw [noTailWindow, dite_eq_left h0]
    exact hQ
  rw [hg hg']
  exact key (0 * p) (by simp)

set_option maxHeartbeats 1600000 in
/-- **The inputs of the cap-move recovery for the mixed (c) mate, with the upper stationarity of
both readings as the only physical hypotheses.**  With the mate's caps and interior heads read as
boards in the same cap gauges, and \(\mathtt{hstat}\) the stationarity of the turned band between
the two reflected pins, the upper agreement of each head with its cap (off row 0) gives flag lists
\(X,Y,L,I,R,C\) with every hypothesis of `mixed_c_legal_of_cap_moves` that concerns the cap moves:
the square flags in the band, no column zero in the second cap, the two cap operations, the
feasibility heights, and the paired weight comparison. -/
theorem mixed_c_cap_move_inputs {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - j)) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
        normalizedInverse (capSeriesGauge χ.ω.width g₁) Z₁.physicalInverse ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
          (span χ.D - j) =
        normalizedInverse (capSeriesGauge χ.ω.width g₂) Z₂.physicalInverse ∧
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 =
        normalizedInverse (capSeriesGauge χ.ω.width g₁) C₁.physicalInverse ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0 =
        normalizedInverse (capSeriesGauge χ.ω.width g₂) C₂.physicalInverse ∧
      ((∀ i k : Fin (χ.ω.width + 1), i ≤ k → i ≠ 0 →
          normalizedInverse (capSeriesGauge χ.ω.width g₁) Z₁.physicalInverse i k =
            normalizedInverse (capSeriesGauge χ.ω.width g₁) C₁.physicalInverse i k) →
        (∀ i k : Fin (χ.ω.width + 1), i ≤ k → i ≠ 0 →
          normalizedInverse (capSeriesGauge χ.ω.width g₂) Z₂.physicalInverse i k =
            normalizedInverse (capSeriesGauge χ.ω.width g₂) C₂.physicalInverse i k) →
        ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ))) := by
  classical
  obtain ⟨g₁, g₂, Z₁, Z₂, hZ₁, hZ₂, hg₁', hg₂', ⟨hrefl1, hrefl2⟩, hr1, hr2, hhead⟩ :=
    mixed_c_mate_heads hχ hW hc hI hph hF hNF hH hs hNH hAE hj hjM hstat
  beta_reduce at hrefl1 hrefl2
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hHc := isConnectedSkew_rotate hH
  have hpM : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
    Nat.le_mul_of_pos_left _ hM0
  have hwN : χ.ω.width < N + 1 := by omega
  have hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa [add_assoc] using cF.2 0 hM0
  have hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa [add_assoc] using cFr.2 0 hM0
  have hcH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa [add_assoc] using cH.2 0 hM0
  have hcHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa [add_assoc] using cHr.2 0 hM0
  obtain ⟨C₁, hC₁, hcr₁, hcb₁⟩ := mate_cap_board hH hHT hN hwp hM0 cH g₁ (fun hg => hg₁' hg)
  obtain ⟨C₂, hC₂, hcr₂, hcb₂⟩ := mate_cap_board hHc hHrT hN hwp hM0 cHr g₂ (fun hg => hg₂' hg)
  refine ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, hZ₁, hZ₂, hcb₁, hcb₂, fun hup₁ hup₂ => ?_⟩
  have h0₁ : (0 : Fin (χ.ω.width + 1)) ∉ C₁.cols := fun h => by
    have := ((hC₁ 0).2.mp h).1; simp at this
  have h0₂ : (0 : Fin (χ.ω.width + 1)) ∉ C₂.cols := fun h => by
    have := ((hC₂ 0).2.mp h).1; simp at this
  -- the caps against the actual caps of the readings
  have eR₁ : C₁.rows = (OneTailActualCap.ofCut H χ.ω.width hcH).rows := by
    ext x; rw [(hC₁ x).1, (cap_flags_of_words hH hHT hwN hcH x).1]
  have eC₁ : C₁.cols = (OneTailActualCap.ofCut H χ.ω.width hcH).cols := by
    ext x; rw [(hC₁ x).2, (cap_flags_of_words hH hHT hwN hcH x).2]
  have eR₂ : C₂.rows = (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr).rows := by
    ext x; rw [(hC₂ x).1, (cap_flags_of_words hHc hHrT hwN hcHr x).1]
  have eC₂ : C₂.cols = (OneTailActualCap.ofCut (rotate H) χ.ω.width hcHr).cols := by
    ext x; rw [(hC₂ x).2, (cap_flags_of_words hHc hHrT hwN hcHr x).2]
  have hrank := mixed_c_mate_cap_rank_sum hχ hW hc hI hph hF hNF hFTop hH hs hNH hwN hcut hcutr
    hcH hcHr
  have hwt := mixed_c_mate_cap_weights hχ hW hc hI hph hF hNF hFTop hH hs hNH hwN hcut hcutr
    hcH hcHr
  rw [← eC₁, ← eC₂] at hrank
  rw [← eR₁, ← eC₁, ← eR₂, ← eC₂] at hwt
  have htotal : (C₁.rows.card : ℤ) + C₂.rows.card = 2 * ((betaY χ.ω.W).card : ℤ) - 1 := by
    rw [C₁.card_rows_eq_card_cols, C₂.card_rows_eq_card_cols]
    omega
  have hcapsw : mixedFlagWeight (C₁.rows.image fun i => (i.val : ℤ))
      (C₁.cols.image fun i => (i.val : ℤ)) +
      mixedFlagWeight (C₂.rows.image fun i => (i.val : ℤ))
        (C₂.cols.image fun i => (i.val : ℤ)) =
      2 * mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) - s + t - (χ.ω.width : ℤ) := by
    rw [mixedFlagWeight_cast, mixedFlagWeight_cast]; exact hwt
  have hsplit := mixed_mate_cap_rank_split C₁ Z₁ C₂ Z₂ g₁ g₂ hcr₁ hcr₂ h0₁ h0₂ hup₁ hup₂ hr1 hr2
    htotal
  beta_reduce at hsplit
  have hinj : Function.Injective (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  have hZcard : (Z₁.rows.image fun i => (i.val : ℤ)).card =
      (Z₁.cols.image fun i => (i.val : ℤ)).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact Z₁.card_rows_eq_card_cols
  have hZcard2 : (Z₂.rows.image fun i => (i.val : ℤ)).card =
      (Z₂.cols.image fun i => (i.val : ℤ)).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact Z₂.card_rows_eq_card_cols
  have hnz : ∀ (C : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      (0 : Fin (χ.ω.width + 1)) ∉ C.cols → (0 : ℤ) ∉ C.cols.image fun i => (i.val : ℤ) := by
    intro C h h'
    obtain ⟨a, ha, h0⟩ := Finset.mem_image.mp h'
    exact h (by
      have h1 : a.val = 0 := by exact_mod_cast h0
      have : a = 0 := Fin.ext (by simpa using h1)
      rwa [← this])
  rcases hsplit with ⟨-, -, hdel, hkeep⟩ | ⟨-, -, hdel, hkeep⟩
  · refine ⟨_, _, _, _, _, _, hZcard, cast_flags_range _, cast_flags_range _,
      cast_flags_range _, hnz C₂ h0₂, hdel, ?_, board_height_nonneg Z₁, board_height_nonneg C₁,
      board_height_nonneg C₂, ?_⟩
    · rw [← hrefl1, ← hrefl2]; exact hkeep
    · exact mixed_hweight_of_pairs hZcard hcapsw hhead
  · have hkeep' : MixedCapKeepsRows
        (mixedReflectFlags (χ.ω.width : ℤ) (Z₂.cols.image fun i => (i.val : ℤ)))
        (mixedReflectFlags (χ.ω.width : ℤ) (Z₂.rows.image fun i => (i.val : ℤ)))
        (C₁.rows.image fun i => (i.val : ℤ)) (C₁.cols.image fun i => (i.val : ℤ)) := by
      rw [hrefl1, hrefl2, mixedReflectFlags_involutive, mixedReflectFlags_involutive]
      exact hkeep
    have hhead2 : mixedFlagWeight (Z₂.rows.image fun i => (i.val : ℤ))
        (Z₂.cols.image fun i => (i.val : ℤ)) =
        mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) - s + t := by
      rw [hrefl1, hrefl2, mixedFlagWeight_reflect hZcard]; exact hhead
    refine ⟨_, _, _, _, _, _, hZcard2, cast_flags_range _, cast_flags_range _,
      cast_flags_range _, hnz C₁ h0₁, hdel, hkeep', board_height_nonneg Z₂, board_height_nonneg C₂,
      board_height_nonneg C₁, ?_⟩
    rw [add_comm]
    exact mixed_hweight_of_pairs hZcard2 (by linarith [hcapsw]) hhead2

end SkewRestorationBash
