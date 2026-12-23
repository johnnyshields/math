/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceBands
import SkewRestorationBash.Exit.StraightHeadBoardDet
import SkewRestorationBash.OrdinaryBoardFlags

/-!
# The first row of the mixed source increment ends at the first zero cut

The inverse of a lower triangular gap board with a square cut before \(L\) is block triangular:
no entry from an output before \(L\) to an input at or after \(L\).  In the all-east mixed (c)
source the interior window minus the first window is a first-row tensor whose row is the first row
of the zero board's inverse times the cap gauge, so it has no entry at or beyond the first cut.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section CutVanishing

variable {K : Type*} [Field K] {w : ℕ}

/-- **The inverse across a square cut.**  A gap board of a lower triangular matrix whose flag
counts agree before \(L\) has no inverse entry from an output before \(L\) to an input at or
after \(L\). -/
theorem ordinary_inverse_vanish_across_cut {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (Z : OrdinaryGapBoard H) (hH : H.IsLowerTriangular) {L : ℕ}
    (hp : (Z.rows.filter (fun i => i.val < L)).card = (Z.cols.filter (fun i => i.val < L)).card)
    (c r : Fin (w + 1)) (hcL : c.val < L) (hrL : L ≤ r.val) :
    Z.physicalInverse c r = 0 := by
  classical
  by_cases hr : r ∈ Z.rows
  swap
  · exact Z.input_absent hr
  by_cases hc : c ∈ Z.cols
  swap
  · exact Z.output_absent hc
  have hsq : Z.rows.card = Z.cols.card := Z.card_rows_eq_card_cols
  let tag (S : Finset (Fin (w + 1))) (i : S) : Bool := decide ((i : Fin (w + 1)).val < L)
  let ef (S : Finset (Fin (w + 1))) (b : Bool) :
      {i : S // tag S i = b} ≃ ↥(S.filter fun i => decide (i.val < L) = b) :=
    { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨i.val.property, i.property⟩⟩
      invFun := fun i => ⟨⟨i.val, (Finset.mem_filter.mp i.property).1⟩,
        (Finset.mem_filter.mp i.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hq : (Z.rows.filter (fun i => ¬ i.val < L)).card =
      (Z.cols.filter (fun i => ¬ i.val < L)).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Z.rows) (fun i => i.val < L)
    have h2 := Finset.card_filter_add_card_filter_not (s := Z.cols) (fun i => i.val < L)
    omega
  have hf (b : Bool) : Fintype.card {i : Z.rows // tag Z.rows i = b} =
      Fintype.card {j : Z.cols // tag Z.cols j = b} := by
    rw [Fintype.card_congr (ef Z.rows b), Fintype.card_congr (ef Z.cols b),
      Fintype.card_coe, Fintype.card_coe]
    cases b
    · simpa only [decide_eq_false_iff_not] using hq
    · simpa only [decide_eq_true_eq] using hp
  let f (b : Bool) : {i : Z.rows // tag Z.rows i = b} ≃
      {j : Z.cols // tag Z.cols j = b} := Fintype.equivOfCardEq (hf b)
  let e : Z.rows ≃ Z.cols := Equiv.ofFiberEquiv f
  have hcut : ∀ i : Z.rows, (i : Fin (w + 1)).val < L ↔ (e i : Fin (w + 1)).val < L := by
    intro i
    have h := Equiv.ofFiberEquiv_map f i
    change decide ((e i : Fin (w + 1)).val < L) = decide ((i : Fin (w + 1)).val < L) at h
    by_cases hi : (i : Fin (w + 1)).val < L
    · have hj := of_decide_eq_true (h.trans (decide_eq_true hi))
      exact iff_of_true hi hj
    · have hj : ¬ (e i : Fin (w + 1)).val < L := fun hj =>
        hi (of_decide_eq_true (h.symm.trans (decide_eq_true hj)))
      exact iff_of_false hi hj
  let rr : Z.rows := ⟨r, hr⟩
  let cc : Z.cols := ⟨c, hc⟩
  let A := (H.submatrix (Function.Embedding.subtype (· ∈ Z.rows)) (Function.Embedding.subtype (· ∈ Z.cols))).submatrix id e
  let B := Z.inverse.submatrix e id
  have hBA : B * A = 1 := by
    have h := congrArg (fun M : Matrix Z.cols Z.cols K => M.submatrix e e) Z.inverse_mul_raw
    simp only [Matrix.submatrix_one_equiv] at h
    rw [← h]
    exact (Matrix.submatrix_mul Z.inverse _ e id e Function.bijective_id).symm
  let _ : Invertible A := invertibleOfLeftInverse _ _ hBA
  let tg (i : Z.rows) : ℕ := if (i : Fin (w + 1)).val < L then 1 else 0
  have hbt : A.BlockTriangular tg := by
    intro i j hij
    dsimp only [tg] at hij
    have hi : (i : Fin (w + 1)).val < L := by
      by_contra! hn
      rw [ite_eq_right (not_lt_of_ge hn)] at hij
      omega
    have hj : L ≤ (j : Fin (w + 1)).val := by
      by_contra! hn
      rw [ite_eq_left hn] at hij
      split_ifs at hij <;> omega
    have hej : L ≤ (e j : Fin (w + 1)).val := by
      by_contra! hn
      have ht := (hcut j).mpr hn
      exact (not_lt_of_ge hj) ht
    change H (i : Fin (w + 1)) (e j : Fin (w + 1)) = 0
    exact hH (show (i : Fin (w + 1)) < (e j : Fin (w + 1)) from by
      change (i : Fin (w + 1)).val < (e j : Fin (w + 1)).val
      omega)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hbt
  rw [Matrix.inv_eq_left_inv hBA] at hinv
  have hcr : (e.symm cc : Fin (w + 1)).val < L := by
    apply (hcut (e.symm cc)).mpr
    change (e (e.symm cc) : Fin (w + 1)).val < L
    rw [e.apply_symm_apply]
    exact hcL
  have ht : tg rr < tg (e.symm cc) := by
    change (if (rr : Fin (w + 1)).val < L then 1 else 0) <
      (if (e.symm cc : Fin (w + 1)).val < L then 1 else 0)
    rw [ite_eq_right (not_lt_of_ge hrL), ite_eq_left hcr]
    decide
  have hz := hinv ht
  change Z.inverse (e (e.symm cc)) rr = 0 at hz
  rw [e.apply_symm_apply] at hz
  have hp' := gapBoard_physicalInverse_apply Z hc hr
  rw [hp']
  change -Z.inverse cc rr = 0
  rw [hz, neg_zero]

end CutVanishing

/-- The physical raw matrix is lower triangular. -/
theorem physicalRawMatrix_lowerTriangular (d : ℕ) : (physicalRawMatrix d).IsLowerTriangular := by
  intro i j hij
  change Shields.toeplitzLower physicalLetters d i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]

/-- **The first row of a board's inverse in a cap gauge ends at the first square cut.**  If the
flag counts of the board agree before \(L>0\), the first row of the physical inverse times the
lower triangular gauge matrix vanishes at every position from \(L\) on. -/
theorem board_first_row_gauge_vanish {w : ℕ}
    (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g : (PowerSeries CohField)ˣ)
    {L : ℕ} (hL : 0 < L)
    (hp : (B.rows.filter (fun i => i.val < L)).card = (B.cols.filter (fun i => i.val < L)).card)
    (b : Fin (w + 1)) (hb : L ≤ b.val) :
    (B.physicalInverse.row 0 ᵥ*
      (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) b = 0 := by
  classical
  rw [Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hab : a < b
  · have : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a b = 0 := by
      change Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField))
        (w + 1) a b = 0
      rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show a.val < b.val from hab))]
    rw [this, mul_zero]
  · have hab' : b.val ≤ a.val := not_lt.mp hab
    have h0 := ordinary_inverse_vanish_across_cut B (physicalRawMatrix_lowerTriangular _) hp 0 a
      (by simpa using hL) (by omega)
    simp only [Matrix.row_apply]
    rw [h0, zero_mul]

/-- Prefix flag counts of a board, read off the predicates that define its flags. -/
theorem board_prefix_counts_of_flags {w : ℕ}
    (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (R C : Fin (w + 1) → Prop)
    [DecidablePred R] [DecidablePred C] {L : ℕ}
    (hB : ∀ x : Fin (w + 1), (x ∈ B.rows ↔ R x) ∧ (x ∈ B.cols ↔ C x))
    (h : (Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ R x)).card =
      (Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ C x)).card) :
    (B.rows.filter (fun i => i.val < L)).card = (B.cols.filter (fun i => i.val < L)).card := by
  classical
  have e1 : B.rows.filter (fun i => i.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ R x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).1]; exact and_comm
  have e2 : B.cols.filter (fun i => i.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ C x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).2]; exact and_comm
  rw [e1, e2]; exact h

/-- **The first row of the mixed source increment ends at the first zero cut.**  In the
all-east mixed (c) source, if the zero board of an interior window has equal flag counts before
\(L\), the interior window minus the first window is a first-row tensor whose row vanishes at
every position from \(L\) on. -/
theorem mixed_c_source_first_row_support {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew F) (hFTop : (cellProfile F).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width) (hwp : χ.ω.width < χ.ω.period.toNat)
    (hM : 0 < span χ.D)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false) {L : ℕ} (hL : 0 < L)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    ∃ r : Fin (χ.ω.width + 1) → CohField,
      oneTailBand ⟨F, hFTop⟩ χ.ω.period.toNat χ.ω.width j -
          oneTailBand ⟨F, hFTop⟩ χ.ω.period.toNat χ.ω.width 0 =
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r ∧
      ∀ b : Fin (χ.ω.width + 1), L ≤ b.val → r b = 0 := by
  classical
  obtain ⟨B, g, hB, heq⟩ := mixed_c_source_interior_surgery hχ hW hc hI hph hF hFTop hN hwp hM
    cF hj hjM hbit
  refine ⟨_, heq, fun b hb => ?_⟩
  have hp := board_prefix_counts_of_flags B (fun x => Xw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)
    (fun x => Yw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) hB hsplit
  exact board_first_row_gauge_vanish B g hL hp ⟨b.val, b.isLt⟩ hb

end SkewRestorationBash
