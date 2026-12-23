/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedTied
import SkewRestorationBash.Exit.MixedMateHeadsBothLive
import SkewRestorationBash.Exit.MixedLiveCandidate

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 6400000 in
-- The head boards, the caps and the rank split are assembled in one proof.
/-- **The cap-move inputs of the mixed (c) mate with the flag lists tied to the boards.**
`mixed_c_cap_move_inputs` at the pin `1`, with the words of the head boards `Z₁`, `Z₂` and of
the cap boards `C₁`, `C₂` as conclusions, and the flag lists `X, Y, L, I, R, C` of the cap
operations identified with the flags of those boards: the reading that deletes is the head
`Z₁` (resp. `Z₂`) with its cap, the other reading keeps its rows. -/
theorem mixed_c_cap_move_tied_live {χ : Chart} {H : Diagram} {N : ℕ} {j : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hbit₁ : ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hbit₂ : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = true)
    (hj : 0 < j) (hjM : j < span χ.D)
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
      (∀ x : Fin (χ.ω.width + 1),
        (x ∈ Z₁.rows ↔ Xw H ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ Z₁.cols ↔ Yw H ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) ∧
      (∀ x : Fin (χ.ω.width + 1),
        (x ∈ Z₂.rows ↔
          Xw (rotate H) (((span χ.D - j) * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ Z₂.cols ↔
          Yw (rotate H) (((span χ.D - j) * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) ∧
      (∀ x : Fin (χ.ω.width + 1), (x ∈ C₁.rows ↔ 1 ≤ x.val ∧ Xw H (x.val : ℤ) = 1) ∧
        (x ∈ C₁.cols ↔ 1 ≤ x.val ∧ Yw H (x.val : ℤ) = 1)) ∧
      (∀ x : Fin (χ.ω.width + 1), (x ∈ C₂.rows ↔ 1 ≤ x.val ∧ Xw (rotate H) (x.val : ℤ) = 1) ∧
        (x ∈ C₂.cols ↔ 1 ≤ x.val ∧ Yw (rotate H) (x.val : ℤ) = 1)) ∧
      (capSeriesGauge χ.ω.width g₁ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField) *ᵥ
          (Pi.single 0 1 : Fin (χ.ω.width + 1) → CohField) =
        creationColumn C₁.physicalInverse (physicalRawMatrix (χ.ω.width + 1)) (Pi.single 0 1) ∧
      (capSeriesGauge χ.ω.width g₂ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField) *ᵥ
          (Pi.single 0 1 : Fin (χ.ω.width + 1) → CohField) =
        creationColumn C₂.physicalInverse (physicalRawMatrix (χ.ω.width + 1)) (Pi.single 0 1) ∧
      ((Z₂.rows.image fun i => (i.val : ℤ)) =
          mixedReflectFlags (χ.ω.width : ℤ) (Z₁.cols.image fun i => (i.val : ℤ)) ∧
        (Z₂.cols.image fun i => (i.val : ℤ)) =
          mixedReflectFlags (χ.ω.width : ℤ) (Z₁.rows.image fun i => (i.val : ℤ))) ∧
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
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) ∧
          ((∃ t' s' : ℤ, t' ∈ X ∧ s' ∉ X ∧ L = X.erase t' ∧ s' - t' = s - t ∧
              insert s' (X.erase t') = Z₁.rows.image (fun i => (i.val : ℤ)) ∧
              Y = Z₁.cols.image (fun i => (i.val : ℤ)) ∧
              L = C₁.rows.image (fun i => (i.val : ℤ)) ∧ I = C₁.cols.image (fun i => (i.val : ℤ)) ∧
              R = C₂.rows.image (fun i => (i.val : ℤ)) ∧ C = C₂.cols.image (fun i => (i.val : ℤ))) ∨
            (∃ t' s' : ℤ, t' ∈ X ∧ s' ∉ X ∧ L = X.erase t' ∧ s' - t' = s - t ∧
              insert s' (X.erase t') = Z₂.rows.image (fun i => (i.val : ℤ)) ∧
              Y = Z₂.cols.image (fun i => (i.val : ℤ)) ∧
              L = C₂.rows.image (fun i => (i.val : ℤ)) ∧ I = C₂.cols.image (fun i => (i.val : ℤ)) ∧
              R = C₁.rows.image (fun i => (i.val : ℤ)) ∧
              C = C₁.cols.image (fun i => (i.val : ℤ))))) := by
  classical
  obtain ⟨g₁, g₂, Z₁, Z₂, hZ₁, hZ₂, hg₁', hg₂', ⟨hrefl1, hrefl2⟩, hr1, hr2, hhead⟩ :=
    mixed_c_mate_heads_live hχ hW hc hI hph hF hNF hH hs hNH (j := j) hj hjM hbit₁ hbit₂ hstat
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
  -- the words of the heads, by uniqueness of the board of a normalized inverse
  obtain ⟨hgb₁, B₁, -, hB₁, -, hbd₁, -⟩ := read_boards hH hHT hN hwp cH (j := j) hj hjM
  obtain ⟨hgb₂, B₂, -, hB₂, -, hbd₂, -⟩ := read_boards hHc hHrT hN hwp cHr
    (j := span χ.D - j) (by omega) (by omega)
  have eZ₁ : Z₁.rows = B₁.rows ∧ Z₁.cols = B₁.cols := by
    apply gapBoard_flags_of_inverse_eq
    apply normalizedInverse_injective (toeplitzGaugeUnit (χ.ω.width + 1) hgb₁)
    rw [← hbd₁, ← hg₁' hgb₁]
    exact hZ₁.symm
  have eZ₂ : Z₂.rows = B₂.rows ∧ Z₂.cols = B₂.cols := by
    apply gapBoard_flags_of_inverse_eq
    apply normalizedInverse_injective (toeplitzGaugeUnit (χ.ω.width + 1) hgb₂)
    rw [← hbd₂, ← hg₂' hgb₂]
    exact hZ₂.symm
  refine ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, hZ₁, hZ₂, hcb₁, hcb₂, ?_, ?_, hC₁, hC₂, hcr₁, hcr₂,
    ⟨hrefl1, hrefl2⟩, fun hup₁ hup₂ => ?_⟩
  · intro x
    rw [eZ₁.1, eZ₁.2]
    exact hB₁ x
  · intro x
    rw [eZ₂.1, eZ₂.2]
    exact hB₂ x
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
  have hZw : mixedFlagWeight (Z₁.rows.image fun i => (i.val : ℤ))
      (Z₁.cols.image fun i => (i.val : ℤ)) = mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) :=
    hhead
  have hZw2 : mixedFlagWeight (Z₂.rows.image fun i => (i.val : ℤ))
      (Z₂.cols.image fun i => (i.val : ℤ)) = mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) := by
    rw [hrefl1, hrefl2, mixedFlagWeight_reflect hZcard]; exact hZw
  have hbx : ∀ (Z : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∀ i ∈ Z.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)),
        0 ≤ i ∧ i ≤ (χ.ω.width : ℤ) := fun Z => cast_flags_range _
  rcases hsplit with ⟨-, -, hdel, hkeep⟩ | ⟨-, -, hdel, hkeep⟩
  · have hw1 : mixedFlagWeight (C₁.rows.image fun i => (i.val : ℤ))
        (C₁.cols.image fun i => (i.val : ℤ)) +
        mixedFlagWeight (C₂.rows.image fun i => (i.val : ℤ))
          (C₂.cols.image fun i => (i.val : ℤ)) =
        mixedFlagWeight (Z₁.rows.image fun i => (i.val : ℤ)) (Z₁.cols.image fun i => (i.val : ℤ)) +
          mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) (Z₁.cols.image fun i => (i.val : ℤ)))
            (mixedReflectFlags (χ.ω.width : ℤ) (Z₁.rows.image fun i => (i.val : ℤ))) -
          (s - t) - (χ.ω.width : ℤ) := by
      rw [mixedFlagWeight_reflect hZcard, hcapsw, hZw]; ring
    have hkeep1 : MixedCapKeepsRows
        (mixedReflectFlags (χ.ω.width : ℤ) (Z₁.cols.image fun i => (i.val : ℤ)))
        (mixedReflectFlags (χ.ω.width : ℤ) (Z₁.rows.image fun i => (i.val : ℤ)))
        (C₂.rows.image fun i => (i.val : ℤ)) (C₂.cols.image fun i => (i.val : ℤ)) := by
      rw [← hrefl1, ← hrefl2]; exact hkeep
    have hsource : t < s := by
      have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
      exact hωn.phases_lt (Or.inl hc) hph
    obtain ⟨a, t', ha, ht'U, hL, hI', ht0, hta, haw, had, hdel', hkeep', hcard', hbd', hZ', herase, hback,
      hwt'⟩ := mixed_live_candidate (U := Z₁.rows.image fun i => (i.val : ℤ))
      (Y := Z₁.cols.image fun i => (i.val : ℤ)) (L := C₁.rows.image fun i => (i.val : ℤ))
      (I := C₁.cols.image fun i => (i.val : ℤ)) (R := C₂.rows.image fun i => (i.val : ℤ))
      (C := C₂.cols.image fun i => (i.val : ℤ)) (w := (χ.ω.width : ℤ)) (t := t) (s := s)
      hsource hZcard (cast_flags_range _) (cast_flags_range _) hdel hkeep1
      (board_height_nonneg Z₁) (board_height_nonneg C₁) hw1
    refine ⟨_, _, _, _, _, _, hcard', hbd', cast_flags_range _, cast_flags_range _,
      hnz C₂ h0₂, hdel', hkeep', hZ', board_height_nonneg C₁, board_height_nonneg C₂, hwt',
      Or.inl ⟨t', a, Finset.mem_insert_self _ _, ?_, hL.trans herase.symm, had, hback, rfl, rfl, rfl, rfl, rfl⟩⟩
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact ht'U (by rw [← h]; exact ha)
    · exact (Finset.notMem_erase a _) h
  · have hkeep' : MixedCapKeepsRows
        (mixedReflectFlags (χ.ω.width : ℤ) (Z₂.cols.image fun i => (i.val : ℤ)))
        (mixedReflectFlags (χ.ω.width : ℤ) (Z₂.rows.image fun i => (i.val : ℤ)))
        (C₁.rows.image fun i => (i.val : ℤ)) (C₁.cols.image fun i => (i.val : ℤ)) := by
      rw [hrefl1, hrefl2, mixedReflectFlags_involutive, mixedReflectFlags_involutive]
      exact hkeep
    have hw2 : mixedFlagWeight (C₂.rows.image fun i => (i.val : ℤ))
        (C₂.cols.image fun i => (i.val : ℤ)) +
        mixedFlagWeight (C₁.rows.image fun i => (i.val : ℤ))
          (C₁.cols.image fun i => (i.val : ℤ)) =
        mixedFlagWeight (Z₂.rows.image fun i => (i.val : ℤ)) (Z₂.cols.image fun i => (i.val : ℤ)) +
          mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) (Z₂.cols.image fun i => (i.val : ℤ)))
            (mixedReflectFlags (χ.ω.width : ℤ) (Z₂.rows.image fun i => (i.val : ℤ))) -
          (s - t) - (χ.ω.width : ℤ) := by
      rw [mixedFlagWeight_reflect hZcard2, add_comm, hcapsw, hZw2]; ring
    have hsource : t < s := by
      have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
      exact hωn.phases_lt (Or.inl hc) hph
    obtain ⟨a, t', ha, ht'U, hL, hI', ht0, hta, haw, had, hdel', hkeep'', hcard', hbd', hZ', herase, hback,
      hwt'⟩ := mixed_live_candidate (U := Z₂.rows.image fun i => (i.val : ℤ))
      (Y := Z₂.cols.image fun i => (i.val : ℤ)) (L := C₂.rows.image fun i => (i.val : ℤ))
      (I := C₂.cols.image fun i => (i.val : ℤ)) (R := C₁.rows.image fun i => (i.val : ℤ))
      (C := C₁.cols.image fun i => (i.val : ℤ)) (w := (χ.ω.width : ℤ)) (t := t) (s := s)
      hsource hZcard2 (cast_flags_range _) (cast_flags_range _) hdel hkeep'
      (board_height_nonneg Z₂) (board_height_nonneg C₂) hw2
    refine ⟨_, _, _, _, _, _, hcard', hbd', cast_flags_range _, cast_flags_range _,
      hnz C₁ h0₁, hdel', hkeep'', hZ', board_height_nonneg C₂, board_height_nonneg C₁, hwt',
      Or.inr ⟨t', a, Finset.mem_insert_self _ _, ?_, hL.trans herase.symm, had, hback, rfl, rfl, rfl, rfl, rfl⟩⟩
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact ht'U (by rw [← h]; exact ha)
    · exact (Finset.notMem_erase a _) h

end SkewRestorationBash
