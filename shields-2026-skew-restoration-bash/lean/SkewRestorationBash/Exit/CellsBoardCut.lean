/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap
import SkewRestorationBash.Exit.CellsFreeRegular
import SkewRestorationBash.Exit.OneTailLastComponent

/-!
# A square cut of a weak board kills the crossing entries of its inverse

For a weak board of the physical raw matrix with a matching of rows to columns that respects a cut at
`L`, every entry of the physical inverse from an input at or after `L` to an output before `L`
vanishes.  This is the block triangularity behind `ordinary_weak_zero_raw_corner`, for every crossing
entry rather than the corner.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

theorem physical_raw_lower (w : ℕ) : (physicalRawMatrix (w + 1)).IsLowerTriangular := by
  intro p q hpq
  change Shields.toeplitzLower physicalLetters (w + 1) p q = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show p.val < q.val from hpq))]

theorem gapBoard_cut_inverse_zero {w : ℕ} (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    {L : ℕ} (e : Z.rows ≃ Z.cols)
    (hc : HasSquareCutBefore (fun i : Z.rows => (i : Fin (w + 1)).val)
      (fun i : Z.rows => (e i : Fin (w + 1)).val) L)
    (b r : Fin (w + 1)) (hb : b.val < L) (hr : L ≤ r.val) :
    Z.physicalInverse b r = 0 := by
  classical
  by_cases hrr : r ∈ Z.rows
  swap
  · exact Z.input_absent hrr
  by_cases hbc : b ∈ Z.cols
  swap
  · exact Z.output_absent hbc
  let rr : Z.rows := ⟨r, hrr⟩
  let cc : Z.cols := ⟨b, hbc⟩
  let A := ((physicalRawMatrix (w + 1)).submatrix (Function.Embedding.subtype (· ∈ Z.rows))
    (Function.Embedding.subtype (· ∈ Z.cols))).submatrix id e
  let B := Z.inverse.submatrix e id
  have hBA : B * A = 1 := by
    change Z.inverse.submatrix e id *
      ((physicalRawMatrix (w + 1)).submatrix (Function.Embedding.subtype (· ∈ Z.rows))
        (Function.Embedding.subtype (· ∈ Z.cols))).submatrix id e = 1
    rw [← Matrix.submatrix_mul Z.inverse _ e id e Function.bijective_id]
    have h : Z.inverse * (physicalRawMatrix (w + 1)).submatrix
        (Function.Embedding.subtype (· ∈ Z.rows)) (Function.Embedding.subtype (· ∈ Z.cols)) = 1 :=
      Z.inverse_mul_raw
    rw [h, Matrix.submatrix_one_equiv]
  let _ : Invertible A := invertibleOfLeftInverse _ _ hBA
  let tag (i : Z.rows) : ℕ := if (i : Fin (w + 1)).val < L then 1 else 0
  have hbt : A.BlockTriangular tag := by
    intro i j hij
    dsimp only [tag] at hij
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
      have ht := (hc j).mpr hn
      change (j : Fin (w + 1)).val < L at ht
      exact (not_lt_of_ge hj) ht
    change (physicalRawMatrix (w + 1)) (i : Fin (w + 1)) (e j : Fin (w + 1)) = 0
    exact physical_raw_lower w (show (i : Fin (w + 1)) < (e j : Fin (w + 1)) from by
      change (i : Fin (w + 1)).val < (e j : Fin (w + 1)).val
      omega)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hbt
  rw [Matrix.inv_eq_left_inv hBA] at hinv
  have hcr : (e.symm cc : Fin (w + 1)).val < L := by
    apply (hc (e.symm cc)).mpr
    change (e (e.symm cc) : Fin (w + 1)).val < L
    rw [e.apply_symm_apply]
    exact hb
  have ht : tag rr < tag (e.symm cc) := by
    change (if (rr : Fin (w + 1)).val < L then 1 else 0) <
      (if (e.symm cc : Fin (w + 1)).val < L then 1 else 0)
    rw [ite_eq_right (not_lt_of_ge hr), ite_eq_left hcr]
    decide
  have hz := hinv ht
  change Z.inverse (e (e.symm cc)) rr = 0 at hz
  rw [e.apply_symm_apply] at hz
  change embeddedNegativeInverse (Function.Embedding.subtype (· ∈ Z.rows))
    (Function.Embedding.subtype (· ∈ Z.cols)) Z.inverse b r = 0
  have := embedded_entry_at_flags (Function.Embedding.subtype (· ∈ Z.rows))
    (Function.Embedding.subtype (· ∈ Z.cols)) Z.inverse cc rr
  change embeddedNegativeInverse _ _ Z.inverse b r = _ at this
  rw [this]
  change -(Z.inverse cc rr) = 0
  rw [hz, neg_zero]

theorem gapBoard_card_eq {w : ℕ} (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    Z.rows.card = Z.cols.card := by
  have h1 := congrArg Matrix.trace Z.raw_mul_inverse
  have h2 := congrArg Matrix.trace Z.inverse_mul_raw
  rw [Matrix.trace_mul_comm] at h1
  have h3 := h1.symm.trans h2
  simp only [Matrix.trace_one] at h3
  have : Fintype.card Z.rows = Fintype.card Z.cols := by exact_mod_cast h3
  simpa using this

/-- Equal prefix counts of a square weak board give a cut witnessed on a matching, at the same `L`. -/
theorem gapBoard_cut_of_prefix_counts {w : ℕ} (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    {L : ℕ} (hsq : Z.rows.card = Z.cols.card)
    (hp : (Z.rows.filter (fun i => i.val < L)).card = (Z.cols.filter (fun i => i.val < L)).card) :
    ∃ e : Z.rows ≃ Z.cols, HasSquareCutBefore (fun i : Z.rows => (i : Fin (w + 1)).val)
      (fun i : Z.rows => (e i : Fin (w + 1)).val) L := by
  classical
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
    have hr := Finset.card_filter_add_card_filter_not (s := Z.rows) (fun i => i.val < L)
    have hc := Finset.card_filter_add_card_filter_not (s := Z.cols) (fun i => i.val < L)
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
  refine ⟨e, ?_⟩
  intro (i : ↥Z.rows)
  have h := Equiv.ofFiberEquiv_map f i
  change decide ((e i : Fin (w + 1)).val < L) = decide ((i : Fin (w + 1)).val < L) at h
  change (i : Fin (w + 1)).val < L ↔ (e i : Fin (w + 1)).val < L
  by_cases hi : (i : Fin (w + 1)).val < L
  · have hj := of_decide_eq_true (h.trans (decide_eq_true hi))
    exact iff_of_true hi hj
  · have hj : ¬ (e i : Fin (w + 1)).val < L := fun hj =>
      hi (of_decide_eq_true (h.symm.trans (decide_eq_true hj)))
    exact iff_of_false hi hj

/-- The last column of the physical inverse of a weak board is supported on the last square component:
there is `L ≤ w` with `P(b, w) = 0` for `b + L < w`. -/
theorem gapBoard_last_col_support {w : ℕ} (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    ∃ L ≤ w, ∀ b : Fin (w + 1), b.val + L < w → Z.physicalInverse b (Fin.last w) = 0 := by
  classical
  have hsq := gapBoard_card_eq Z
  by_cases hr : Fin.last w ∈ Z.rows
  swap
  · exact ⟨0, Nat.zero_le _, fun b _ => Z.input_absent hr⟩
  -- a cut at `c` gives the support
  have key : ∀ c : ℕ, c ≤ w → 0 < c →
      (Z.rows.filter (fun i => i.val < c)).card = (Z.cols.filter (fun i => i.val < c)).card →
      ∃ L ≤ w, ∀ b : Fin (w + 1), b.val + L < w → Z.physicalInverse b (Fin.last w) = 0 := by
    intro c hcw hc0 hp
    obtain ⟨e, he⟩ := gapBoard_cut_of_prefix_counts Z hsq hp
    refine ⟨w - c, Nat.sub_le _ _, fun b hb => ?_⟩
    exact gapBoard_cut_inverse_zero Z e he b (Fin.last w) (by omega) (by simp only [Fin.val_last]; omega)
  by_cases hc : Fin.last w ∈ Z.cols
  · -- both at the top: the cut before `w`
    rcases Nat.eq_zero_or_pos w with hw0 | hw0
    · exact ⟨0, Nat.zero_le _, fun b hb => by omega⟩
    refine key w le_rfl hw0 ?_
    have h1 : (Z.rows.filter (fun i => i.val < w)) = Z.rows.erase (Fin.last w) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hi, hlt⟩
        exact ⟨fun h => by subst h; simp at hlt, hi⟩
      · rintro ⟨hne, hi⟩
        refine ⟨hi, ?_⟩
        have := i.isLt
        have : i.val ≠ w := fun h => hne (Fin.ext (by simpa using h))
        omega
    have h2 : (Z.cols.filter (fun i => i.val < w)) = Z.cols.erase (Fin.last w) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hi, hlt⟩
        exact ⟨fun h => by subst h; simp at hlt, hi⟩
      · rintro ⟨hne, hi⟩
        refine ⟨hi, ?_⟩
        have := i.isLt
        have : i.val ≠ w := fun h => hne (Fin.ext (by simpa using h))
        omega
    rw [h1, h2, Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hc, hsq]
  · -- the last square component
    set S : Finset ℕ := Z.rows.map Fin.valEmbedding with hS
    set T : Finset ℕ := Z.cols.map Fin.valEmbedding with hT
    have hwS : w ∈ S := Finset.mem_map.mpr ⟨Fin.last w, hr, by simp⟩
    have hwT : w ∉ T := by
      intro h
      obtain ⟨i, hi, hie⟩ := Finset.mem_map.mp h
      apply hc
      have : i = Fin.last w := Fin.ext (by simpa using hie)
      exact this ▸ hi
    have hSle : ∀ x ∈ S, x ≤ w := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      exact Nat.lt_succ_iff.mp i.isLt
    have hTle : ∀ x ∈ T, x ≤ w := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      exact Nat.lt_succ_iff.mp i.isLt
    have hcard : S.card = T.card := by simp [hS, hT, hsq]
    obtain ⟨c, hcw, -, -, hbal, -⟩ := LastComponent.exists_last_component hwS hwT hSle hTle hcard
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · exact ⟨w, le_rfl, fun b hb => by omega⟩
    refine key c hcw.le hc0 ?_
    unfold LastComponent.bal at hbal
    have hS1 := Finset.card_filter_add_card_filter_not (s := S) (fun x => c ≤ x)
    have hT1 := Finset.card_filter_add_card_filter_not (s := T) (fun x => c ≤ x)
    have hrow : (S.filter (fun x => c ≤ x)).card = (Z.rows.filter (fun i => c ≤ i.val)).card := by
      rw [hS, Finset.filter_map, Finset.card_map]; rfl
    have hcol : (T.filter (fun x => c ≤ x)).card = (Z.cols.filter (fun i => c ≤ i.val)).card := by
      rw [hT, Finset.filter_map, Finset.card_map]; rfl
    have hr1 := Finset.card_filter_add_card_filter_not (s := Z.rows) (fun i => c ≤ i.val)
    have hc1 := Finset.card_filter_add_card_filter_not (s := Z.cols) (fun i => c ≤ i.val)
    have hlt (A : Finset (Fin (w + 1))) : A.filter (fun i => i.val < c) = A.filter (fun i => ¬ c ≤ i.val) := by
      ext i; simp
    rw [hlt, hlt]
    omega

end SkewRestorationBash
