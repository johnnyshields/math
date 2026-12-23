/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralBandSupport

/-!
# The physical adjacent-block Laurent bound

The whole shifted column from `eq:central-laurent-R1` has two lower
crossings. Only its proper part is confined to terminal outputs of the
high child. Its pole part sees the entire crossed raw matrix and the
entire inverse-gauge crossing.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField cohLetters)
open SkewCoframeRigidity.FixedCap (letterField)
open WithZero (exp)

noncomputable section

private theorem central_sum_mul_bound {I : Type*} [Fintype I]
    (v : Valuation CohField ℤᵐ⁰) (f g : I → CohField) (b : ℤᵐ⁰)
    (hf : ∀ i, v (f i) ≤ 1) (hg : ∀ i, v (g i) ≤ b) :
    v (∑ i, f i * g i) ≤ b := by
  apply v.map_sum_le
  intro i _
  rw [map_mul]
  exact (mul_le_of_le_one_left (show 0 ≤ v (g i) from zero_le) (hf i)).trans (hg i)

private theorem central_mul_vec_bound {I J : Type*} [Fintype J]
    (v : Valuation CohField ℤᵐ⁰) (M : Matrix I J CohField) (x : J → CohField) (b : ℤᵐ⁰)
    (hM : ∀ i j, v (M i j) ≤ 1) (hx : ∀ j, v (x j) ≤ b) (i : I) :
    v ((M *ᵥ x) i) ≤ b := by
  rw [Matrix.mulVec, dotProduct]
  exact central_sum_mul_bound v (M i) x b (hM i) hx

private theorem central_cross_bound {I J K : Type*} [Fintype J]
    (v : Valuation CohField ℤᵐ⁰) (M : Matrix I J CohField) (X : Matrix J K CohField)
    (hM : ∀ i j, v (M i j) ≤ 1) (k : K) (b : ℤᵐ⁰) (hX : ∀ j, v (X j k) ≤ b) (i : I) :
    v ((M * X) i k) ≤ b := by
  rw [Matrix.mul_apply]
  exact central_sum_mul_bound v (M i) (fun j => X j k) b (hM i) hX

private theorem central_toeplitz_entry_bound {n : ℕ} (v : Valuation CohField ℤᵐ⁰)
    (a : ℕ → CohField) (i j : Fin n) (b : ℤᵐ⁰) (h : v (a (i.val - j.val)) ≤ b) :
    v (Shields.toeplitzLower a n i j) ≤ b := by
  rw [Shields.toeplitzLower_apply]
  split_ifs
  · exact h
  · simp

private theorem low_letter_regular {p S : ℕ} (hp : p ≤ S) {x : CohField}
    (hx : x ∈ letterField p) : centralInfinity S x ≤ 1 := by
  apply central_infinity_other
  apply Subfield.closure_mono _ hx
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, ne_of_lt (hk.trans_le hp), rfl⟩

theorem physical_raw_omits_top {S : ℕ} (i j : Fin (S + 1))
    (h : i ≠ Fin.last S ∨ j ≠ 0) :
    physicalRawMatrix (S + 1) i j ∈ centralOtherRaws S := by
  let F := centralOtherRaws S
  rw [physicalRawMatrix, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left hij, physicalLetters]
    by_cases hz : i.val - j.val = 0
    · rw [ite_eq_left hz]
      exact F.one_mem
    · rw [ite_eq_right hz]
      apply Subfield.subset_closure
      refine ⟨i.val - j.val, ?_, rfl⟩
      intro hdiff
      have hi := i.isLt
      have he₁ : i = Fin.last S := Fin.ext (by rw [Fin.val_last]; omega)
      have he₂ : j = 0 := Fin.ext (by change j.val = 0; omega)
      exact h.elim (fun h1 => h1 he₁) (fun h2 => h2 he₂)
  · rw [ite_eq_right hij]
    exact F.zero_mem

/-- For the actual anchored physical matrix, removing the only `h_S` seat
leaves both bordering vectors and the proper inverse in the omitted-raw
field. The whole numerator, including the actual terminal input, is
therefore independent of `h_S`. The same computation produces the monic
affine scalar from that very border. -/
theorem actual_anchor_laurent_data {I : Type*} [Fintype I] [DecidableEq I]
    (S : ℕ) (hp : 0 < S)
    (rows cols : (I ⊕ Unit) ↪ Fin (S + 1))
    (hrow : rows (Sum.inr ()) = Fin.last S) (hcol : cols (Sum.inr ()) = 0)
    (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    let H := physicalRawMatrix (S + 1)
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    let χ := anchorSchur B b v (H (rows (Sum.inr ())) (cols (Sum.inr ())))
    let R := windowSeries (placedAnchorOutput cols B b)
    let L := windowSeries (fun j => placedAnchorInput rows B v j.rev)
    (∃ γ : CohField, γ ∈ centralOtherRaws S ∧ χ = cohLetters S + γ) ∧
      (∀ i j, coframeTensor S R L i j ∈ centralOtherRaws S) := by
  let F := centralOtherRaws S
  let H := physicalRawMatrix (S + 1)
  let A := H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)
  let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
  have hR (i : I) : rows (Sum.inl i) ≠ Fin.last S := by
    intro he
    have hx := rows.injective (he.trans hrow.symm)
    cases hx
  have hC (j : I) : cols (Sum.inl j) ≠ 0 := by
    intro he
    have hx := cols.injective (he.trans hcol.symm)
    cases hx
  have hA (i j : I) : A i j ∈ F := physical_raw_omits_top _ _ (Or.inl (hR i))
  have hB (i j : I) : B i j ∈ F := by
    have he : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
    rw [← he]
    exact subfield_inverse_entries F A hA i j
  have hb (i : I) : b i ∈ F := physical_raw_omits_top _ _ (Or.inl (hR i))
  have hv (i : I) : v i ∈ F := physical_raw_omits_top _ _ (Or.inr (hC i))
  have hBb (i : I) : (B *ᵥ b) i ∈ F := by
    rw [Matrix.mulVec, dotProduct]
    exact F.sum_mem fun j _ => F.mul_mem (hB i j) (hb j)
  have hvB (j : I) : (v ᵥ* B) j ∈ F := by
    rw [Matrix.vecMul, dotProduct]
    exact F.sum_mem fun i _ => F.mul_mem (hv i) (hB i j)
  constructor
  · refine ⟨-(v ⬝ᵥ (B *ᵥ b)), ?_, ?_⟩
    · apply F.neg_mem
      unfold dotProduct
      exact F.sum_mem fun i _ => F.mul_mem (hv i) (hBb i)
    · change anchorSchur B b v (physicalRawMatrix (S + 1) (rows (Sum.inr ()))
        (cols (Sum.inr ()))) = _
      rw [anchorSchur, hrow, hcol, physicalRawMatrix, Shields.toeplitzLower_apply]
      simp only [Fin.val_last, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero, sub_eq_add_neg]
      rw [physicalLetters, ite_eq_right (Nat.ne_of_gt hp)]
  · intro i j
    change coframeTensor S (windowSeries (placedAnchorOutput cols B b))
      (windowSeries (fun z => placedAnchorInput rows B v z.rev)) i j ∈ F
    rw [coframeTensor, coframe_column_window_series, coframe_row_window_series_rev,
      Matrix.vecMulVec_apply]
    apply F.mul_mem
    · change (∑ k : I ⊕ Unit, (1 : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField)
        (cols k) i * anchorOutput B b k) ∈ F
      refine F.sum_mem fun k _ => F.mul_mem ?_ ?_
      · rw [Matrix.one_apply]
        split_ifs <;> first | exact F.one_mem | exact F.zero_mem
      · cases k with
        | inl k => exact F.neg_mem (hBb k)
        | inr k => exact F.one_mem
    · change (∑ k : I ⊕ Unit, anchorInput B v k *
        (1 : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField) (rows k) j) ∈ F
      refine F.sum_mem fun k _ => F.mul_mem ?_ ?_
      · cases k with
        | inl k => exact F.neg_mem (hvB k)
        | inr k => exact F.one_mem
      · rw [Matrix.one_apply]
        split_ifs <;> first | exact F.one_mem | exact F.zero_mem

/-- Bound the exact selected two-block column. `P₀` and `G` are respectively
its actual proper inverse and whole-pole numerator on the high child; the
support assumptions state the private terminal cut in physical coordinates.
The later square `R` is its actual negative inverse, not an auxiliary cap. -/
theorem central_two_block_column_regular {I : Type*} [Fintype I] [DecidableEq I]
    {n p S w : ℕ} (hsize : n + 1 = 2 * p) (hpS : p ≤ S)
    (rows cols : I ↪ Fin (n + 1))
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (p + w + 1))
    (χ : CohField) (hχ : centralInfinity S χ = exp 1)
    (a r : ℕ → CohField)
    (ha : ∀ k < p, centralInfinity S (a k) ≤ 1)
    (hr : ∀ k < 2 * p, centralInfinity S (r k) ≤ exp (if k < p then 0 else 1 : ℤ))
    (u : Fin (n + 1)) (hu : p ≤ u.val) :
    let v := centralInfinity S
    let L := p + w + 1
    let row := fun i => (rows i).val
    let J₀ := BeforeCut row L
    let A := (physicalRawMatrix (n + 1)).submatrix rows cols
    ∀ (P₀ G : Matrix J₀ J₀ CohField),
      -(A.toSquareBlockProp (fun j => row j < L))⁻¹ = P₀ - χ⁻¹ • G →
      (∀ i j : J₀, u.val ≤ (rows j.val).val → p ≤ (cols i.val).val → v (P₀ i j) ≤ 1) →
      (∀ i j : J₀, u.val ≤ (rows j.val).val → (cols i.val).val < p → P₀ i j = 0) →
      (∀ i j, v (G i j) ≤ 1) →
      ∀ i, v (centralTwoBlockColumn rows cols L
        (Shields.toeplitzLower r (n + 1)) (Shields.toeplitzLower a (n + 1)) u i) ≤ 1 := by
  let v := centralInfinity S
  let L := p + w + 1
  let row := fun i => (rows i).val
  let J₀ := BeforeCut row L
  let J₁ := FromCut row L
  let A := (physicalRawMatrix (n + 1)).submatrix rows cols
  let R := -(A.toSquareBlockProp (fun j => ¬row j < L))⁻¹
  let P := -(A.toSquareBlockProp (fun j => row j < L))⁻¹
  let K := A.toBlock (fun j => ¬row j < L) (fun j => row j < L)
  let U := Shields.toeplitzLower r (n + 1)
  let V := Shields.toeplitzLower a (n + 1)
  let U₀ : Matrix (Fin (n + 1)) J₀ CohField := U.submatrix id (cols ∘ Subtype.val)
  let U₁ : Matrix (Fin (n + 1)) J₁ CohField := U.submatrix id (cols ∘ Subtype.val)
  let v₀ : J₀ → CohField := fun j => V (rows j.val) u
  let v₁ : J₁ → CohField := fun j => V (rows j.val) u
  let inputBand (j : J₀) := u.val ≤ (rows j.val).val
  let outputBand (j : J₀) := p ≤ (cols j.val).val
  dsimp only
  intro P₀ G hborder hProper hCut hPole
  have hc (j : J₁) : p ≤ (cols j.val).val := by
    have hL : L ≤ (cols j.val).val := (row_col_from_cut_iff hcut j.val).mp
      (Nat.le_of_not_gt j.property)
    omega
  have hRraw (i j : J₁) :
      (A.toSquareBlockProp (fun k => ¬row k < L)) i j ∈ letterField p := by
    have hi := (rows i.val).isLt
    have hj := hc j
    exact raw_short_mem (rows i.val) (cols j.val) (by omega)
  have hR (i j : J₁) : v (R i j) ≤ 1 := by
    change centralInfinity S (-((A.toSquareBlockProp (fun k => ¬row k < L))⁻¹) i j) ≤ 1
    apply low_letter_regular hpS ((letterField p).neg_mem _)
    exact subfield_inverse_entries (letterField p) _ hRraw i j
  have hrLo (i j : Fin (n + 1)) (hj : p ≤ j.val) : v (U i j) ≤ 1 := by
    apply central_toeplitz_entry_bound
    have hi := i.isLt
    have hl : i.val - j.val < p := by omega
    simpa only [ite_eq_left hl, WithZero.exp_zero] using hr (i.val - j.val) (by omega)
  have hrHi (i j : Fin (n + 1)) : v (U i j) ≤ exp 1 := by
    apply central_toeplitz_entry_bound
    have hi := i.isLt
    refine (hr _ (by omega)).trans ?_
    rw [WithZero.exp_le_exp]
    split_ifs <;> omega
  have hV (i : Fin (n + 1)) : v (V i u) ≤ 1 := by
    apply central_toeplitz_entry_bound
    have hi := i.isLt
    exact ha _ (by omega)
  have hU₁ (i : Fin (n + 1)) (j : J₁) : v (U₁ i j) ≤ 1 := hrLo i (cols j.val) (hc j)
  have hM (i : Fin (n + 1)) (j : J₁) : v ((U₁ * R) i j) ≤ 1 :=
    central_cross_bound v U₁ R hU₁ j 1 (fun k => hR k j) i
  have hdiag (i : Fin (n + 1)) : v ((U₁ *ᵥ (R *ᵥ v₁)) i) ≤ 1 :=
    central_mul_vec_bound v U₁ _ 1 hU₁
      (fun j => central_mul_vec_bound v R v₁ 1 hR (fun k => hV (rows k.val)) j) i
  obtain ⟨hK, hKlo⟩ := central_physical_crossing_bounds S p hpS
    (fun j : J₁ => rows j.val) (fun j : J₀ => cols j.val) outputBand (by
      intro i j hj
      have hi := (rows i.val).isLt
      dsimp only [outputBand] at hj
      omega)
  have hbefore (j : J₀) (hj : ¬inputBand j) : v₀ j = 0 := by
    change ¬u.val ≤ (rows j.val).val at hj
    change Shields.toeplitzLower a (n + 1) (rows j.val) u = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right hj]
  have hbound := central_terminal_column_of_cut v χ hχ (fun i => (U₁ *ᵥ (R *ᵥ v₁)) i)
    U₀ (U₁ * R * K) P₀ G v₀ inputBand outputBand hdiag
    (fun i j => hrHi i (cols j.val))
    (fun i j => central_cross_bound v (U₁ * R) K hM j _ (fun k => hK k j) i)
    (fun i j hj => hrLo i (cols j.val) hj)
    (fun i j hj => central_cross_bound v (U₁ * R) K hM j _ (fun k => hKlo k j hj) i)
    (fun j => hV (rows j.val)) hbefore hProper
    (fun i j hj hi => hCut i j hj (Nat.lt_of_not_ge hi)) hPole
  intro i
  change v ((U₁ *ᵥ (R *ᵥ v₁)) i + ((U₀ + U₁ * R * K) *ᵥ (P *ᵥ v₀)) i) ≤ 1
  rw [show P = P₀ - χ⁻¹ • G from hborder]
  exact hbound i

end

end SkewRestorationBash
