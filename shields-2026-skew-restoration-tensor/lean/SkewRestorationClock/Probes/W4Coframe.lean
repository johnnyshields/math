/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/W4Coframe.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.TrialLayout4

/-!
# The coframe input of the second witness holds

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
`c_j`, `j > 0`, are independent by the coframe coordinates on a sufficiently long strip".

On the second witness the row strip `rowInnerFour ∘ (5)` is a single row of `16` cells: its closed words
vanish at `1, …, 15` (`w4_rowB_words`), so its proper selection is empty, the proper padded inverse is `0`
and `U = 1`, `V = H`.  The second sequence is `σ_i = h_{3 i + s}`, the coarse letters are `c_i = h_{3 i + s}/h_s`,
and the coarse square of the outer `(3,3,2)/(1)` (columns `{1, 3}`, rows `{2, 4}`) has determinant `c_1²`:
no independence beyond `c_1 ≠ 0` is used.  `w4_coframe : W4Coframe`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

theorem coeff_jtSeries_ne_zero (k : ℕ) : coeff k jtSeries ≠ 0 := by
  unfold jtSeries
  rw [coeff_mk]
  intro h
  have h2 : hh (k : ℤ) = 0 := (IsFractionRing.injective Lambda LambdaField) (by rw [h, map_zero])
  unfold hh hPos at h2
  rw [if_neg (by omega), Int.toNat_natCast] at h2
  by_cases hk : 0 < k
  · rw [dif_pos hk] at h2; exact MvPolynomial.X_ne_zero _ h2
  · rw [dif_neg hk] at h2; exact one_ne_zero h2

/-- **A diagram whose closed words vanish at the interior positions has `U = 1`.** -/
theorem diagU_eq_one_of_words {B : Diagram} (hB : IsConnectedSkew B)
    (h : ∀ k, 1 ≤ k → k ≤ span B → wordY B k = 0) : diagU B = 1 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile B).2)
  have hC : ∀ u : Fin (Prof.span (cellProfile B).2 + 1),
      u ∉ Finset.univ.image (Prof.properCol (cellProfile B).2) := by
    intro u hu
    rw [Domino.mem_properCol_iff, ← Domino.wordY_cellProfile hB] at hu
    have hs := Domino.span_cellProfile hB
    have := h u (by have := hu.2; simp only [ne_eq, Fin.ext_iff, Fin.val_zero] at this; omega)
      (by have := u.2; omega)
    exact absurd hu.1 (by rw [this]; norm_num)
  have h0 : Prof.properPaddedInverse (cellProfile B).2 = 0 :=
    Matrix.ext fun i j => hL.row_eq_zero i (hC i) j
  unfold diagU unitU
  rw [h0]
  simp only [Matrix.zero_mulVec]
  have : ofVec (Prof.span (cellProfile B).2) (0 : Fin (Prof.span (cellProfile B).2 + 1) →
      LambdaField) = 0 := by
    ext n
    simp [ofVec]
  rw [this, sub_zero]


/-- **A padded inverse of the coarse square of an outer of span `5` with columns `{1, 3}` and rows
`{2, 4}`**: the square is `[[c₁, 0], [c₃, c₁]]`, of determinant `c₁²`. -/
theorem exists_Lc_two {A : Diagram} (hA : IsConnectedSkew A) (hs : span A = 5)
    (hY : ∀ k, 1 ≤ k → k ≤ 5 → (wordY A k = 1 ↔ (k = 1 ∨ k = 3)))
    (hX : ∀ k, k ≤ 4 → (wordX A k = 1 ↔ (k = 2 ∨ k = 4))) {Hc : LambdaField⟦X⟧}
    (hc1 : coeff 1 Hc ≠ 0) :
    ∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField, IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) Hc) Lc
        (Finset.univ.image (Prof.properCol (cellProfile A).2))
        (Finset.univ.image (Prof.properRow (cellProfile A).2)) := by
  have hP : Prof.span (cellProfile A).2 = 5 := by rw [Domino.span_cellProfile hA, hs]
  let v : Fin 2 → Fin (Prof.span (cellProfile A).2 + 1) := fun i => ⟨1 + 2 * (i : ℕ), by
    have := i.2; omega⟩
  let u : Fin 2 → Fin (Prof.span (cellProfile A).2 + 1) := fun i => ⟨2 + 2 * (i : ℕ), by
    have := i.2; omega⟩
  have hvv : ∀ i, ((v i : Fin _) : ℕ) = 1 + 2 * (i : ℕ) := fun i => rfl
  have huv : ∀ i, ((u i : Fin _) : ℕ) = 2 + 2 * (i : ℕ) := fun i => rfl
  have hv : Function.Injective v := fun i j h => by
    have := congrArg Fin.val h; simp only [v] at this; exact Fin.ext (by omega)
  have hu : Function.Injective u := fun i j h => by
    have := congrArg Fin.val h; simp only [u] at this; exact Fin.ext (by omega)
  have hC : Finset.univ.image (Prof.properCol (cellProfile A).2) = Finset.univ.image v := by
    ext x
    rw [Domino.mem_properCol_iff, ← Domino.wordY_cellProfile hA, Finset.mem_image]
    have hx := x.2
    constructor
    · rintro ⟨h1, h0⟩
      have h0' : (x : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have := (hY x (by omega) (by omega)).1 h1
      refine ⟨⟨(x : ℕ) / 2, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp only [v]; omega
    · rintro ⟨i, -, rfl⟩
      have hi := i.2
      refine ⟨(hY _ (by rw [hvv]; omega) (by rw [hvv]; omega)).2 ?_, ?_⟩
      · rw [hvv]; omega
      · intro h; have := congrArg Fin.val h; rw [hvv] at this; simp at this
  have hR : Finset.univ.image (Prof.properRow (cellProfile A).2) = Finset.univ.image u := by
    ext x
    rw [Domino.mem_properRow_iff, ← Domino.wordX_cellProfile hA, Finset.mem_image]
    have hx := x.2
    constructor
    · rintro ⟨h1, h0⟩
      have h0' : (x : ℕ) ≠ 5 := fun h => h0 (Fin.ext (by simp only [Fin.val_last]; omega))
      have := (hX x (by omega)).1 h1
      refine ⟨⟨(x : ℕ) / 2 - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp only [u]; omega
    · rintro ⟨i, -, rfl⟩
      have hi := i.2
      refine ⟨(hX _ (by rw [huv]; omega)).2 ?_, ?_⟩
      · rw [huv]; omega
      · intro h; have := congrArg Fin.val h; rw [huv] at this; simp only [Fin.val_last] at this; omega
  rw [hC, hR]
  refine ⟨_, isPaddedInverse_paddedInv _ (selectEquiv u v hu hv) ?_⟩
  rw [det_squareOf_selectEquiv _ u v hu hv, Matrix.det_fin_two]
  simp only [Matrix.of_apply, mulMat_apply, u, v]
  simp
  exact hc1


set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w4_outer_flags :
    (∀ k, 1 ≤ k → k ≤ 5 → (wordY witnessOuter k = 1 ↔ (k = 1 ∨ k = 3))) ∧
    (∀ k, k ≤ 4 → (wordX witnessOuter k = 1 ↔ (k = 2 ∨ k = 4))) ∧
    (∀ k, 1 ≤ k → k ≤ 5 → (wordX witnessOuter (5 - k) = 1 ↔ (k = 1 ∨ k = 3))) ∧
    (∀ k, k ≤ 4 → (wordY witnessOuter (5 - k) = 1 ↔ (k = 2 ∨ k = 4))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w4_rowB_words :
    span (rowInnerFour.compose (skewOf [5] [])) = 16 ∧
      (∀ k, 1 ≤ k → k ≤ 16 → wordY (rowInnerFour.compose (skewOf [5] [])) k = 0) ∧
    span (rowInnerFour.rotate.compose (rotate (skewOf [5] []))) = 16 ∧
      (∀ k, 1 ≤ k → k ≤ 16 →
        wordY (rowInnerFour.rotate.compose (rotate (skewOf [5] []))) k = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem w4_sig_eq (h : ∀ k, 1 ≤ k → k ≤ 16 → wordY (rowInnerFour.compose (skewOf [5] [])) k = 0) :
    diagSignal (rowInnerFour.compose (skewOf [5] [])) (xPortLabel rowInnerFour.case) = jtSeries := by
  obtain ⟨hR, hspR, hRrow⟩ := w4_rowOuter
  have hB := w4_legal.isConnectedSkew_compose hR
  have hU : diagU (rowInnerFour.compose (skewOf [5] [])) = 1 :=
    diagU_eq_one_of_words hB (fun k hk1 hk => h k hk1 (by rw [w4_rowB_words.1] at hk; exact hk))
  show jtSeries * diagU (rowInnerFour.compose (skewOf [5] [])) = jtSeries
  rw [hU, mul_one]

theorem w4_sig'_eq : diagSignal (rowInnerFour.rotate.compose (rotate (skewOf [5] [])))
    (xPortLabel rowInnerFour.rotate.case) = jtSeries := by
  obtain ⟨hR, hspR, hRrow⟩ := w4_rowOuter
  have hωr := MarkedInner.isLegal_rotate w4_legal
  have hB := hωr.isConnectedSkew_compose (isConnectedSkew_rotate hR)
  have hU : diagU (rowInnerFour.rotate.compose (rotate (skewOf [5] []))) = 1 :=
    diagU_eq_one_of_words hB (fun k hk1 hk => w4_rowB_words.2.2.2 k hk1
      (by rw [w4_rowB_words.2.2.1] at hk; exact hk))
  show jtSeries * diagU (rowInnerFour.rotate.compose (rotate (skewOf [5] []))) = jtSeries
  rw [hU, mul_one]

/-- **The coframe input of the second witness holds.** -/
theorem w4_coframe : W4Coframe := by
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases w4_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts w4_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hωr := MarkedInner.isLegal_rotate w4_legal
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph'
  obtain ⟨s'', rfl⟩ := Int.eq_ofNat_of_zero_le hs1
  obtain ⟨t'', rfl⟩ := Int.eq_ofNat_of_zero_le ht1
  have e1 := w4_sig_eq w4_rowB_words.2.1
  have e2 := w4_sig'_eq
  have hA := trialOuter_connected witnessLayout
  have hspA : span w4Outer = 5 := trialOuter_span witnessLayout
  have hspA' : span (trialOuter 2 5 witnessCoarseA (fun _ => cellD)) = 5 := trialOuter_span witnessLayout
  have hw := w4_outer_flags
  have hwo : ∀ k, k ≤ 5 → wordX w4Outer k = wordX witnessOuter k ∧ wordY w4Outer k = wordY witnessOuter k :=
    fun k hk => witness_trialOuter_words hk
  have hHc1 : coeff 1 (PowerSeries.mk fun i => coeff (i * 3 + s') jtSeries / coeff s' jtSeries :
      LambdaField⟦X⟧) ≠ 0 := by
    rw [coeff_mk]; exact div_ne_zero (coeff_jtSeries_ne_zero _) (coeff_jtSeries_ne_zero _)
  have hHc1' : coeff 1 (PowerSeries.mk fun i => coeff (i * 3 + s'') jtSeries / coeff s'' jtSeries :
      LambdaField⟦X⟧) ≠ 0 := by
    rw [coeff_mk]; exact div_ne_zero (coeff_jtSeries_ne_zero _) (coeff_jtSeries_ne_zero _)
  refine ⟨s', t', s'', t'', PowerSeries.mk fun i => coeff (i * 3 + s') jtSeries / coeff s' jtSeries,
    PowerSeries.mk fun i => coeff (i * 3 + s'') jtSeries / coeff s'' jtSeries, hph, hph', ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact coeff_jtSeries_ne_zero _
  · rw [e2]; exact coeff_jtSeries_ne_zero _
  · intro i; rw [coeff_mk, e1]
  · intro i; rw [coeff_mk, e2]
  · refine exists_Lc_two hA hspA ?_ ?_ hHc1
    · intro k hk1 hk5
      rw [(hwo k hk5).2]; exact hw.1 k hk1 hk5
    · intro k hk4
      rw [(hwo k (by omega)).1]; exact hw.2.1 k hk4
  · refine exists_Lc_two (isConnectedSkew_rotate hA) (by rw [span_rotate]; exact hspA) ?_ ?_ hHc1'
    · intro k hk1 hk5
      rw [wordY_rotate hA (by rw [hspA']; omega), hspA', (hwo (5 - k) (by omega)).1]
      exact hw.2.2.1 k hk1 hk5
    · intro k hk4
      rw [wordX_rotate hA (by rw [hspA']; omega), hspA', (hwo (5 - k) (by omega)).2]
      exact hw.2.2.2 k hk4

/-- **`lem:private-return` at the second witness, unconditionally**: the conclusion of
`lemPrivateReturn_final_of_trial` for the profile of `rowInnerFour ∘ (3,3,2)/(1)`, with its trial, its
`Setting` and every input produced. -/
theorem w4_final6 :
    ∃ LT : Matrix (Fin (Prof.span (cellProfile witnessB4).2 + 1))
        (Fin (Prof.span (cellProfile witnessB4).2 + 1)) LambdaField,
      PrivateReturnFinal (cellProfile witnessB4).2 rowInnerFour.E LT
        (trialRatio (cellProfile witnessB4).2 w4Trial)
        (trialRatio' (cellProfile witnessB4).2 w4Trial) 3 1 5
        (trialLarge 2 witnessCoarseA (fun _ => cellD)) :=
  w4_final5 w4_coframe

end SkewRestorationClock.Probes
