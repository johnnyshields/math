/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LeastCrossing
import SkewRestorationBash.GlobalWholeQ
import SkewRestorationBash.MaximalPacketProjection
import SkewRestorationBash.PhysicalPoleTensor
import SkewRibbonRecognition.Endpoints.LambdaBridge

/-!
# The original occupied and vacant grid cuts

The mirror count reads a tied physical raw of the original paired coframe.
The zero- and one-occupancy comparisons are different: a vacant reference
pair uses the whole-gradient cut theorem, while a singly occupied pair first
subtracts the entire occupied northeast rectangle. The terminal input is
included in that rectangle.
-/

open scoped Matrix Polynomial BigOperators

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap (CutAt letterDeriv letterDeriv_one letterDeriv_mul)

/-- The selected count is attached to the actual positively placed full
component, not to a possible flag in a translated native pattern. -/
noncomputable def cellStart {n : ℕ} (D : BetaDiagram (n + 1)) (S q : ℕ) : ℕ := by
  classical
  exact if PlacedPositiveComponent D q (q + S) then 1 else 0

private theorem proper_col_le_row {n : ℕ} {D : BetaDiagram (n + 1)} (hD : D.Connected)
    (i : Fin n) : colPos D i ≤ rowPos D i := by
  have h := hD.2 i.castSucc (by simp)
  change D.col i.castSucc ≤ D.row i.succ at h
  have hh := rowPos_sub_colPos D i i
  omega

private theorem coefficient_below_start_fixed {n S q k : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (hN : IsNorm D) (hS : 0 < S)
    (hb : ∀ a b, PlacedPositiveComponent D a b → b ≤ a + S) (hk : k < q) :
    letterDeriv (q + S) ((coframe D).coeff k) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [coframe_coeff_zero, letterDeriv_one]
  by_cases hcol : k ∈ colSet D
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcol
    rcases proper_flag_in_canonical_block hD hN i with ⟨hu, hcut⟩ | ⟨a, b, hB, ha, hb'⟩
    · exact unit_coframe_derivative_at_far_letter hD i hu hcut (by omega)
    · have he := hb a b hB
      have hm := proper_col_le_row hD i
      obtain ⟨m, E, _, _, _, _, hc, _⟩ := hB
      exact coframe_derivative_zero_before_actual_cut hD hc (by omega) (by omega)
  · exact coframe_derivative_zero_of_missing_column hD hk0 hcol

/-- The exact derivative receipt for a synchronized cell reading. The only nonzero
contribution at degree `q` is the true full component at `q`; at smaller degrees
it is zero even when the actual intervening rows are unequal. `W` is the common
monic inverse corner value, paid at each actual full occurrence. -/
theorem cell_start_coframe_response {n S q : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (hN : IsNorm D) (hS : 0 < S) (hq : 0 < q)
    (hb : ∀ a b, PlacedPositiveComponent D a b → b ≤ a + S) (W : CohField)
    (hfull : ∀ {m : ℕ} (E : BetaDiagram (m + 1)), E.Connected → IsNorm E →
      q + S = q + span E →
      ∀ (e : Fin (m + 1) ≃ {j : Fin n // q ≤ colPos D j ∧ colPos D j ≤ q + span E}),
      (∀ i, (rowPos D (e i).val : ℤ) = q + E.row i) →
      (∀ i, (colPos D (e i).val : ℤ) = q + E.col i) → -(topQuotient E)⁻¹ = W) :
    letterDeriv (q + S) ((coframe D).coeff q) = (cellStart D S q : CohField) * W := by
  classical
  by_cases hc : PlacedPositiveComponent D q (q + S)
  · have hr : cellStart D S q = 1 := by simp [cellStart, hc]
    rw [hr, Nat.cast_one, one_mul]
    obtain ⟨m, E, hE, hEn, heq, hbefore, _, e, hrow, hcol⟩ := hc
    rw [heq, coframe_derivative_at_placed_component hD E hE hEn q hbefore e hrow hcol]
    exact hfull E hE hEn heq e hrow hcol
  · have hr : cellStart D S q = 0 := by simp [cellStart, hc]
    rw [hr, Nat.cast_zero, zero_mul]
    by_cases hm : q ∈ colSet D
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      rw [← hi]
      rcases proper_flag_in_canonical_block hD hN i with ⟨hu, hcut⟩ | ⟨a, b, hB, ha, hb'⟩
      · exact unit_coframe_derivative_at_far_letter hD i hu hcut (by omega)
      · have hceil := hb a b hB
        have hlt : b < q + S := by
          by_contra! hn
          have haa : a = q := by omega
          have hbb : b = q + S := by omega
          subst b
          subst a
          exact hc hB
        have hm' := proper_col_le_row hD i
        obtain ⟨m, E, _, _, _, _, hcut, _⟩ := hB
        exact coframe_derivative_zero_before_actual_cut hD hcut (by omega) (by omega)
    · exact coframe_derivative_zero_of_missing_column hD hq hm

private theorem paired_coframe_response {G C : CohField[X]} {q t : ℕ}
    (hG : G.coeff 0 = 1) (hC : C.coeff 0 = 1)
    (hg : ∀ k < q, letterDeriv t (G.coeff k) = 0)
    (hc : ∀ k < q, letterDeriv t (C.coeff k) = 0) :
    letterDeriv t ((G * C).coeff q) = letterDeriv t (G.coeff q) + letterDeriv t (C.coeff q) := by
  rw [Polynomial.coeff_mul, map_sum]
  simp_rw [letterDeriv_mul]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  · rw [Finset.sum_eq_single (q, 0)]
    · rw [hC, one_mul]
    · intro x hx hne
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hlt : x.1 < q := by
        by_contra! hn
        exact hne (Prod.ext (by omega) (by omega))
      rw [hg _ hlt, mul_zero]
    · simp
  · rw [Finset.sum_eq_single (0, q)]
    · rw [hG, one_mul]
    · intro x hx hne
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hlt : x.2 < q := by
        by_contra! hn
        exact hne (Prod.ext (by omega) (by omega))
      rw [hc _ hlt, mul_zero]
    · simp

/-- The mirror count of `a27position:mirror-count`. Every response is evaluated
in the same physical raw field, and the common nonzero corner is canceled only
after differentiating the original product. -/
theorem mirror_count_of_original_coframe_response {H Hr F Fr : CohField[X]}
    {q t : ℕ} {mH mHr mF mFr : ℕ} (W : CohField) (hW : W ≠ 0)
    (hprod : (H * Hr).coeff q = (F * Fr).coeff q)
    (hu : H.coeff 0 = 1 ∧ Hr.coeff 0 = 1 ∧ F.coeff 0 = 1 ∧ Fr.coeff 0 = 1)
    (hlo : ∀ k < q, letterDeriv t (H.coeff k) = 0 ∧ letterDeriv t (Hr.coeff k) = 0 ∧
      letterDeriv t (F.coeff k) = 0 ∧ letterDeriv t (Fr.coeff k) = 0)
    (hHi : letterDeriv t (H.coeff q) = (mH : CohField) * W)
    (hHri : letterDeriv t (Hr.coeff q) = (mHr : CohField) * W)
    (hFi : letterDeriv t (F.coeff q) = (mF : CohField) * W)
    (hFri : letterDeriv t (Fr.coeff q) = (mFr : CohField) * W) :
    mH + mHr = mF + mFr := by
  have h := congrArg (letterDeriv t) hprod
  rw [paired_coframe_response hu.1 hu.2.1 (fun k hk => (hlo k hk).1)
      (fun k hk => (hlo k hk).2.1),
    paired_coframe_response hu.2.2.1 hu.2.2.2 (fun k hk => (hlo k hk).2.2.1)
      (fun k hk => (hlo k hk).2.2.2), hHi, hHri, hFi, hFri, ← add_mul, ← add_mul,
    ← Nat.cast_add, ← Nat.cast_add] at h
  exact Nat.cast_inj.mp (mul_right_cancel₀ hW h)

/-- In the true whole frame `N = p*M+w`, half-turn sends a start at `a*p`
to `(M-1-a)*p`, without an order match between different occurrences. -/
theorem rotated_cell_start_grid {N p M w a : ℕ}
    (hN : N = p * M + w) (ha : a + 1 ≤ M) :
    N - (a * p + (p + w)) = (M - 1 - a) * p := by
  have hM : M = (M - 1 - a) + (a + 1) := by omega
  have hmul : p * M = (M - 1 - a) * p + (a * p + p) := by
    conv_lhs => rw [hM]
    ring
  omega

/-- At either physical grid boundary there is only one possible phased full
start. A child beginning on the boundary itself belongs to the later side. -/
theorem crossing_cell_at_unique_grid_start {p w c a l : ℕ} (hw : w < p)
    (hc : p ∣ c) (ha : p ∣ a) (hl : l = p ∨ l = w + 1) :
    (a < c + l ∧ c + l ≤ a + (p + w)) ↔ a = c := by
  have gap {x y : ℕ} (hx : p ∣ x) (hy : p ∣ y) (hlt : x < y) : x + p ≤ y := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hij : i < j := by
      by_contra! hf
      exact (not_lt_of_ge (Nat.mul_le_mul_left p hf)) hlt
    have h := Nat.mul_le_mul_left p (show i + 1 ≤ j by omega)
    rwa [Nat.mul_add, Nat.mul_one] at h
  constructor
  · rintro ⟨hbefore, hafter⟩
    rcases lt_trichotomy a c with h | h | h
    · have hh := gap ha hc h
      rcases hl with hL | hL <;> omega
    · exact h
    · have hh := gap hc ha h
      rcases hl with hL | hL <;> omega
  · rintro rfl
    rcases hl with hL | hL <;> omega

section Rectangles

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) CohField

private theorem normalized_sub (G : Matˣ) (P T : Mat) :
    normalizedInverse G (P - T) = normalizedInverse G P - normalizedInverse G T := by
  simp only [normalizedInverse, Matrix.mul_sub, Matrix.sub_mul]

private theorem lower_toeplitz (a : ℕ → CohField) (s : ℕ) :
    (Shields.toeplitzLower a s).IsLowerTriangular := by
  intro i j h
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from h))]

private theorem inverse_lower (G : Matˣ) (hG : (G : Mat).IsLowerTriangular) :
    (↑G⁻¹ : Mat).IsLowerTriangular := by
  let := G.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hG

private theorem denormalized_inverse (G : Matˣ) (P : Mat) :
    normalizedInverse G⁻¹ (normalizedInverse G P) = P := by
  change (G : Mat) * (((↑G⁻¹ : Mat) * P) * (G : Mat)) * (↑G⁻¹ : Mat) = _
  calc
    _ = ((G : Mat) * (↑G⁻¹ : Mat)) * P * ((G : Mat) * (↑G⁻¹ : Mat)) := by
      simp only [Matrix.mul_assoc]
    _ = P := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

private theorem projected_inverse_entry {I : Type*} [Fintype I]
    (r c : I ↪ Fin n) (B : Matrix I I CohField) (i j : I) :
    embeddedNegativeInverse r c B (c i) (r j) = -B i j := by
  classical
  let U := ((1 : Mat).submatrix c id).transpose
  let V := (1 : Mat).submatrix r id
  change -(U * B * V) (c i) (r j) = _
  have hv (k : I) : (B * V) k (r j) = B k j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · change B k j * (1 : Mat) (r j) (r j) = _
      rw [Matrix.one_apply_eq, mul_one]
    · intro l _ hl
      change B k l * (1 : Mat) (r l) (r j) = 0
      rw [Matrix.one_apply_ne (fun e => hl (r.injective e)), mul_zero]
    · simp
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
  · change -((1 : Mat) (c i) (c i) * (B * V) i (r j)) = _
    rw [Matrix.one_apply_eq, one_mul, hv]
  · intro l _ hl
    change (1 : Mat) (c l) (c i) * (B * V) l (r j) = 0
    rw [Matrix.one_apply_ne (fun e => hl (c.injective e)), zero_mul]
  · simp

private noncomputable def earlyProjector {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℕ) (L : ℕ) : Matrix I I CohField :=
  Matrix.diagonal fun i => if f i < L then 1 else 0

private theorem trace_earlyProjector {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℕ) (L : ℕ) :
    (earlyProjector f L).trace = ((Finset.univ.filter (fun i => f i < L)).card : CohField) := by
  rw [earlyProjector, Matrix.trace_diagonal, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f i < L <;> simp [hi]

/-- A zero northeast rectangle of the actual complete normalized inverse gives
the genuine matched flag cut. The rank argument counts both lists with their
units; it does not use a zero test on just positive cells. -/
theorem square_cut_of_normalized_rectangle_zero {I : Type*} [Fintype I] [DecidableEq I]
    (r c : I ↪ Fin n) (B : Matrix I I CohField) (L : ℕ)
    (hflags : ∀ i, (c i).val ≤ (r i).val)
    (hAB : (physicalRawMatrix n).submatrix r c * B = 1)
    (hBA : B * (physicalRawMatrix n).submatrix r c = 1)
    (G : Matˣ) (hG : (G : Mat).IsLowerTriangular)
    (hz : HasPhysicalInverseCut (normalizedInverse G (embeddedNegativeInverse r c B)) L) :
    HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) L := by
  let A := (physicalRawMatrix n).submatrix r c
  let R := earlyProjector (fun i => (r i).val) L
  let C := earlyProjector (fun i => (c i).val) L
  have hzero := normalized_physical_cut G⁻¹ (inverse_lower G hG) _ hz
  rw [denormalized_inverse] at hzero
  have hA : R * A * C = R * A := by
    apply Matrix.ext
    intro i j
    simp only [R, C, earlyProjector, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hx : (r i).val < L
    · by_cases hy : (c j).val < L
      · simp [hx, hy]
      · have ha : A i j = 0 := by
          change physicalRawMatrix n (r i) (c j) = 0
          rw [physical_raw_matrix_apply]
          exact letterOf_of_neg _ (by omega)
        simp [hx, hy, ha]
    · simp [hx]
  have hB : C * B * R = C * B := by
    apply Matrix.ext
    intro i j
    simp only [R, C, earlyProjector, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hx : (c i).val < L
    · by_cases hy : (r j).val < L
      · simp [hx, hy]
      · have hh := hzero (c i) (r j) hx (by omega)
        rw [projected_inverse_entry] at hh
        simp [hx, hy, neg_eq_zero.mp hh]
    · simp [hx]
  have traced : R.trace = C.trace := calc
    _ = Matrix.trace ((R * A) * (C * B)) := by
      rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, show A * B = 1 from hAB, Matrix.mul_one]
    _ = Matrix.trace ((C * B) * (R * A)) := Matrix.trace_mul_comm _ _
    _ = _ := by
      rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc, show B * A = 1 from hBA, Matrix.mul_one]
  have hc : (Finset.univ.filter (fun i : I => (r i).val < L)).card =
      (Finset.univ.filter (fun i : I => (c i).val < L)).card :=
    Nat.cast_inj.mp (by simpa only [R, C, trace_earlyProjector] using traced)
  have hset : Finset.univ.filter (fun i : I => (r i).val < L) =
      Finset.univ.filter (fun i : I => (c i).val < L) := by
    apply Finset.eq_of_subset_of_card_le _ hc.ge
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hflags i).trans_lt (Finset.mem_filter.mp hi).2⟩
  intro i
  have he : i ∈ Finset.univ.filter (fun i : I => (r i).val < L) ↔
      i ∈ Finset.univ.filter (fun i : I => (c i).val < L) :=
    hset ▸ Iff.rfl
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using he

/-- At two true surrounding cuts the retained original inverse on the exact
matched window is the inverse of that window's complete raw submatrix.
Earlier-to-later crossings are retained in the original matrices, but do not
enter this diagonal block of their product. -/
theorem inverse_submatrix_of_original_window {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (r c : I ↪ Fin n) (e : J ↪ I)
    (B : Matrix I I CohField) {lo hi : ℕ}
    (hlo : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) lo)
    (hhi : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) hi)
    (hwin : ∀ i : I, (lo ≤ (c i).val ∧ (c i).val < hi) ↔ i ∈ Set.range e)
    (hAB : (physicalRawMatrix n).submatrix r c * B = 1)
    (hBA : B * (physicalRawMatrix n).submatrix r c = 1) :
    B.submatrix e e = (((physicalRawMatrix n).submatrix r c).submatrix e e)⁻¹ := by
  classical
  let A := (physicalRawMatrix n).submatrix r c
  have hP := physical_embedded_inverse_has_cut r c B lo hlo hAB hBA
  have hmid (j : J) : lo ≤ (r (e j)).val ∧ (r (e j)).val < hi := by
    obtain ⟨hl, hh⟩ := (hwin (e j)).mpr (Set.mem_range_self j)
    exact ⟨by by_contra! hn; exact (not_lt_of_ge hl) ((hlo (e j)).mp hn), (hhi (e j)).mpr hh⟩
  have hlocal : A.submatrix e e * B.submatrix e e = 1 := by
    apply Matrix.ext
    intro i j
    let f (k : I) := A (e i) k * B k (e j)
    have hex (k : I) (hk : k ∉ Finset.univ.map e) : f k = 0 := by
      have hout : ¬ (lo ≤ (c k).val ∧ (c k).val < hi) := by
        intro h
        obtain ⟨u, hu⟩ := (hwin k).mp h
        exact hk (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, hu⟩)
      by_cases hk₀ : (c k).val < lo
      · have hz := hP (c k) (r (e j)) hk₀ (hmid j).1
        rw [projected_inverse_entry] at hz
        simp only [f, neg_eq_zero.mp hz, mul_zero]
      · have hk₁ : hi ≤ (c k).val := by omega
        have hz : A (e i) k = 0 := by
          change physicalRawMatrix n (r (e i)) (c k) = 0
          rw [physical_raw_matrix_apply]
          exact letterOf_of_neg _ (by have := (hmid i).2; omega)
        simp only [f, hz, zero_mul]
    have hsum : (∑ k : J, f (e k)) = ∑ k : I, f k := calc
      _ = ∑ k ∈ Finset.univ.map e, f k := (Finset.sum_map _ _ _).symm
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hex k hk)
    have hentry := congrArg (fun M : Matrix I I CohField => M (e i) (e j)) hAB
    change (A * B) (e i) (e j) = _ at hentry
    rw [Matrix.mul_apply] at hentry
    rw [Matrix.mul_apply]
    change (∑ k : J, f (e k)) = _
    rw [hsum, hentry]
    by_cases h : i = j
    · subst j
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne (fun he => h (e.injective he)), Matrix.one_apply_ne h]
  exact (Matrix.inv_eq_right_inv hlocal).symm

private theorem embedded_inverse_entry_off_flags {I : Type*} [Fintype I]
    (r c : I ↪ Fin n) (B : Matrix I I CohField) (i j : Fin n)
    (h : i ∉ Set.range c ∨ j ∉ Set.range r) : embeddedNegativeInverse r c B i j = 0 := by
  classical
  let U := ((1 : Mat).submatrix c id).transpose
  let V := (1 : Mat).submatrix r id
  change -(U * B * V) i j = _
  rw [Matrix.mul_assoc]
  apply neg_eq_zero.mpr
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  change (1 : Mat) (c k) i * (B * V) k j = 0
  rcases h with hc | hr
  · rw [Matrix.one_apply_ne (fun h => hc ⟨k, h⟩), zero_mul]
  · have hv : (B * V) k j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      change B k l * (1 : Mat) (r l) j = 0
      rw [Matrix.one_apply_ne (fun h => hr ⟨l, h⟩), mul_zero]
    rw [hv, mul_zero]

/-- Project the ambient inverse on the actual child flag window, keeping
vacancies zero and retaining both terminal flags. -/
theorem embedded_inverse_of_original_window {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {lo k : ℕ} (hw : lo + k ≤ n)
    (r c : I ↪ Fin n) (R C : J ↪ Fin k) (e : J ↪ I) (B : Matrix I I CohField)
    (hlo : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) lo)
    (hhi : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (lo + k))
    (hwin : ∀ i : I, (lo ≤ (c i).val ∧ (c i).val < lo + k) ↔ i ∈ Set.range e)
    (hR : ∀ j, strideWindow hw (R j) = r (e j))
    (hC : ∀ j, strideWindow hw (C j) = c (e j))
    (hAB : (physicalRawMatrix n).submatrix r c * B = 1)
    (hBA : B * (physicalRawMatrix n).submatrix r c = 1) :
    (embeddedNegativeInverse r c B).submatrix (strideWindow hw) (strideWindow hw) =
      embeddedNegativeInverse R C ((physicalRawMatrix k).submatrix R C)⁻¹ := by
  let A := (physicalRawMatrix k).submatrix R C
  have hM : ((physicalRawMatrix n).submatrix r c).submatrix e e = A := by
    apply Matrix.ext
    intro i j
    change physicalRawMatrix n (r (e i)) (c (e j)) = physicalRawMatrix k (R i) (C j)
    rw [← hR, ← hC, physical_raw_matrix_apply, physical_raw_matrix_apply]
    congr 1
    change ((lo + (R i).val : ℕ) : ℤ) - (lo + (C j).val : ℕ) = (R i).val - ((C j).val : ℤ)
    push_cast
    ring
  have hi := inverse_submatrix_of_original_window r c e B hlo hhi hwin hAB hBA
  rw [hM] at hi
  have inj : Function.Injective (strideWindow hw) := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change lo + i.val = lo + j.val at he
    omega
  have inWindow (i : Fin k) : lo ≤ (strideWindow hw i).val ∧ (strideWindow hw i).val < lo + k := by
    change lo ≤ lo + i.val ∧ lo + i.val < lo + k
    have := i.isLt
    omega
  have hr (j : Fin k) (h : j ∉ Set.range R) : strideWindow hw j ∉ Set.range r := by
    rintro ⟨i, hi⟩
    have hob := inWindow j
    rw [← hi] at hob
    have hci : lo ≤ (c i).val :=
      le_of_not_gt (fun hn => (not_lt_of_ge hob.1) ((hlo i).mpr hn))
    obtain ⟨u, rfl⟩ := (hwin i).mp ⟨hci, (hhi i).mp hob.2⟩
    exact h ⟨u, inj ((hR u).trans hi)⟩
  have hc (j : Fin k) (h : j ∉ Set.range C) : strideWindow hw j ∉ Set.range c := by
    rintro ⟨i, hi⟩
    have hob := inWindow j
    rw [← hi] at hob
    obtain ⟨u, rfl⟩ := (hwin i).mp hob
    exact h ⟨u, inj ((hC u).trans hi)⟩
  apply Matrix.ext
  intro i j
  change embeddedNegativeInverse r c B (strideWindow hw i) (strideWindow hw j) =
    embeddedNegativeInverse R C A⁻¹ i j
  by_cases hci : i ∈ Set.range C
  · by_cases hrj : j ∈ Set.range R
    · obtain ⟨i', rfl⟩ := hci
      obtain ⟨j', rfl⟩ := hrj
      rw [hC, hR, projected_inverse_entry, projected_inverse_entry, ← hi]
      rfl
    · rw [embedded_inverse_entry_off_flags _ _ _ _ _ (Or.inr (hr j hrj)),
        embedded_inverse_entry_off_flags _ _ _ _ _ (Or.inr hrj)]
  · rw [embedded_inverse_entry_off_flags _ _ _ _ _ (Or.inl (hc i hci)),
      embedded_inverse_entry_off_flags _ _ _ _ _ (Or.inl hci)]

end Rectangles

section OccupiedWindow

private theorem coeff_mul_prefix_left {R : PowerSeries CohField} {g h : PowerSeries CohField}
    {p k : ℕ} (hk : k < p)
    (hgh : ∀ i < p, PowerSeries.coeff i g = PowerSeries.coeff i h) :
    PowerSeries.coeff k (R * g) = PowerSeries.coeff k (R * h) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hgh _ (by omega)]

/-- The retained full cell inverse at the true ambient window, separated only
at its genuine exterior cuts. The rank-one term is its actual bordered inverse.
The input row is reversed around `S`, including the input at `S` itself. -/
structure CellBorderWindow {N c S l : ℕ} (h : c + (S + 1) ≤ N)
    (P : Matrix (Fin N) (Fin N) CohField) (R L : PowerSeries CohField) (χ : CohField) where
  before : HasPhysicalInverseCut P c
  after : HasPhysicalInverseCut P (c + (S + 1))
  proper : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField
  private_cut : HasPhysicalInverseCut proper l
  border : P.submatrix (strideWindow h) (strideWindow h) =
    proper - χ⁻¹ • coframeTensor S R L

/-- Build the occupied rectangle from the actual local full matrix, rather than
postulating its rank-one term. The ambient-to-local equality is the diagonal
inverse restriction at the two exterior cuts. -/
noncomputable def cellBorderWindowOfFlags {N q S l : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hw : q + (S + 1) ≤ N) (P : Matrix (Fin N) (Fin N) CohField)
    (rows cols : (I ⊕ Unit) ↪ Fin (S + 1)) (B : Matrix I I CohField)
    (hor : HasPhysicalInverseCut P q) (hot : HasPhysicalInverseCut P (q + (S + 1)))
    (hlocal : P.submatrix (strideWindow hw) (strideWindow hw) =
      embeddedNegativeInverse rows cols ((physicalRawMatrix (S + 1)).submatrix rows cols)⁻¹)
    (hAB : (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hBA : B * (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) = 1)
    (hcut : HasSquareCutBefore (fun i => (rows (Sum.inl i)).val)
      (fun i => (cols (Sum.inl i)).val) l)
    (χ : CohField) (hχ : χ ≠ 0)
    (heq : anchorSchur B
      (fun i => physicalRawMatrix (S + 1) (rows (Sum.inl i)) (cols (Sum.inr ())))
      (fun j => physicalRawMatrix (S + 1) (rows (Sum.inr ())) (cols (Sum.inl j)))
      (physicalRawMatrix (S + 1) (rows (Sum.inr ())) (cols (Sum.inr ()))) = χ) :
    let b := fun i => physicalRawMatrix (S + 1) (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => physicalRawMatrix (S + 1) (rows (Sum.inr ())) (cols (Sum.inl j))
    CellBorderWindow (l := l) hw P (windowSeries (placedAnchorOutput cols B b))
      (windowSeries (fun j => placedAnchorInput rows B v j.rev)) χ := by
  intro b v
  let proper := embeddedNegativeInverse
    (Function.Embedding.inl.trans rows) (Function.Embedding.inl.trans cols) B
  let t := physicalRawMatrix (S + 1) (rows (Sum.inr ())) (cols (Sum.inr ()))
  have hχ' : anchorSchur B b v t ≠ 0 := by
    rw [show anchorSchur B b v t = χ from heq]
    exact hχ
  refine ⟨hor, hot, proper, ?_, ?_⟩
  · exact physical_embedded_inverse_has_cut _ _ B l hcut hAB hBA
  · rw [hlocal]
    have e := embedded_negative_anchor_inverse (RingHom.id CohField) (physicalRawMatrix (S + 1))
      rows cols B hAB hχ'
    change embeddedNegativeInverse rows cols ((physicalRawMatrix (S + 1)).submatrix rows cols)⁻¹ =
      proper - (anchorSchur B b v t)⁻¹ •
        Matrix.vecMulVec (placedAnchorOutput cols B b) (placedAnchorInput rows B v) at e
    rw [show anchorSchur B b v t = χ from heq] at e
    rw [coframeTensor, coframe_column_window_series, coframe_row_window_series_rev]
    exact e

private theorem normalize_tensor {S : ℕ} (g : (PowerSeries CohField)ˣ)
    (R L : PowerSeries CohField) :
    normalizedInverse (Units.map (powerSeriesToeplitz S).toMonoidHom g)
      (coframeTensor S R L) =
    coframeTensor S ((↑g⁻¹ : PowerSeries CohField) * R) (L * (g : PowerSeries CohField)) := by
  exact power_series_toeplitz_mul_coframe_tensor S (↑g⁻¹ : PowerSeries CohField) R L ↑g

/-- The complete northeast stencil at an occupied grid boundary. The only
prefix measured here is the whole child's own directed prefix, not a native
central word. The input at the terminal row `c+S` uses coefficient zero of
the common product and is not deleted. -/
theorem occupied_cell_rectangle_stencil {N c S l p : ℕ}
    (hw : c + (S + 1) ≤ N) {P : Matrix (Fin N) (Fin N) CohField}
    {R L T : PowerSeries CohField} {χ : CohField}
    (B : CellBorderWindow (l := l) hw P R L χ)
    (G : (Matrix (Fin N) (Fin N) CohField)ˣ) (g : (PowerSeries CohField)ˣ)
    (hG : (G : Matrix (Fin N) (Fin N) CohField).IsLowerTriangular)
    (hgauge : regularWindowGauge hw G hG = Units.map (powerSeriesToeplitz S).toMonoidHom g)
    (hl : l ≤ p) (hlw : l ≤ S + 1) (hlS : S - l < p)
    (hown : ∀ i < p, PowerSeries.coeff i (g : PowerSeries CohField) = PowerSeries.coeff i R)
    (hprod : ∀ i < p, PowerSeries.coeff i (R * L) = PowerSeries.coeff i T) :
    ∀ i j : Fin N, i.val < c + l → c + l ≤ j.val →
      normalizedInverse G P i j =
        if i.val = c ∧ j.val ≤ c + S then -χ⁻¹ * PowerSeries.coeff (c + S - j.val) T else 0 := by
  let U := Units.map (powerSeriesToeplitz S).toMonoidHom g
  have hUl : (U : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField).IsLowerTriangular :=
    lower_toeplitz (fun k => PowerSeries.coeff k (g : PowerSeries CohField)) (S + 1)
  have hlocal := normalized_regular_window hw G P hG B.before B.after
  rw [B.border, hgauge, normalized_sub] at hlocal
  have hup := normalized_physical_cut U hUl B.proper B.private_cut
  have hout (i : ℕ) (hi : i < p) :
      PowerSeries.coeff i ((↑g⁻¹ : PowerSeries CohField) * R) =
        PowerSeries.coeff i (1 : PowerSeries CohField) := by
    have h := coeff_mul_prefix_left (R := (↑g⁻¹ : PowerSeries CohField)) hi
      (fun j hj => (hown j hj).symm)
    simpa only [Units.inv_mul] using h
  have hin (j : ℕ) (hj : j < p) :
      PowerSeries.coeff j (L * (g : PowerSeries CohField)) = PowerSeries.coeff j T := by
    have h := coeff_mul_prefix_left (R := L) hj hown
    rw [mul_comm L R] at h
    exact h.trans (hprod j hj)
  intro i j hi hj
  by_cases hic : i.val < c
  · have hz := normalized_physical_cut G hG P B.before i j hic (by omega)
    simp [hz, show i.val ≠ c by omega]
  by_cases hjc : c + S < j.val
  · have hil : i.val < c + (S + 1) := by omega
    have hjl : c + (S + 1) ≤ j.val := by omega
    have hz := normalized_physical_cut G hG P B.after i j hil hjl
    simp [hz, show ¬ j.val ≤ c + S by omega]
  let a : Fin (S + 1) := ⟨i.val - c, by omega⟩
  let b : Fin (S + 1) := ⟨j.val - c, by omega⟩
  have hai : strideWindow hw a = i := Fin.ext (by change c + (i.val - c) = i.val; omega)
  have hbj : strideWindow hw b = j := Fin.ext (by change c + (j.val - c) = j.val; omega)
  have ha : a.val < l := by change i.val - c < l; omega
  have hb : l ≤ b.val := by change l ≤ j.val - c; omega
  have hdeg : b.rev.val < p := by
    rw [Fin.val_rev]
    omega
  have hcoef := congrArg (fun A : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField => A a b) hlocal
  have hscale : normalizedInverse U (χ⁻¹ • coframeTensor S R L) =
      χ⁻¹ • normalizedInverse U (coframeTensor S R L) := by
    simp only [normalizedInverse, Matrix.mul_smul, Matrix.smul_mul]
  change normalizedInverse G P (strideWindow hw a) (strideWindow hw b) =
    (normalizedInverse U B.proper - normalizedInverse U (χ⁻¹ • coframeTensor S R L)) a b at hcoef
  rw [hai, hbj, Matrix.sub_apply, hup a b ha hb, zero_sub, hscale, normalize_tensor,
    Matrix.smul_apply, smul_eq_mul, coframeTensor, Matrix.vecMulVec_apply] at hcoef
  simp only [coframeRow, coframeColumn, hout a.val (ha.trans_le hl),
    hin b.rev.val hdeg] at hcoef
  have hrev : b.rev.val = c + S - j.val := by
    rw [Fin.val_rev]
    change S + 1 - (j.val - c + 1) = c + S - j.val
    omega
  rw [hrev, PowerSeries.coeff_one] at hcoef
  have hjb : j.val ≤ c + S := by omega
  by_cases he : i.val = c
  · have ha0 : a.val = 0 := by change i.val - c = 0; omega
    simpa [he, hjb, ha0, neg_mul] using hcoef
  · have hane : a.val ≠ 0 := by change i.val - c ≠ 0; omega
    simpa [he, hjb, hane, Ne.symm hane] using hcoef

end OccupiedWindow

section PairedGrid

open SkewGluing
open SkewAreaInduction (profileBetaDiagram)

local notation "QMat" n => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField

/-- Native normalized beta lists of the unchanged reading. -/
noncomputable def chartBeta (D : Diagram) := profileBetaDiagram (cellProfile D).2

/-- The original common-corner receipt at a selected full slot, in the same
coherent embedding used by the exact physical coframe. -/
def CellSlotCorner {n : ℕ} (D : BetaDiagram (n + 1)) (q S : ℕ) (W : CohField) : Prop :=
  ∀ {m : ℕ} (E : BetaDiagram (m + 1)), E.Connected → IsNorm E →
    q + S = q + span E →
    ∀ (e : Fin (m + 1) ≃ {j : Fin n // q ≤ colPos D j ∧ colPos D j ≤ q + span E}),
    (∀ i, (rowPos D (e i).val : ℤ) = q + E.row i) →
    (∀ i, (colPos D (e i).val : ℤ) = q + E.col i) → -(topQuotient E)⁻¹ = W

/-- Mirror count for the actual four directed reads of the unchanged pair.
The span ceiling and selected whole-corner receipts refer to actual placed
components. No equality of the cap pairs is assumed. -/
theorem actual_cell_mirror_count {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) {q S : ℕ}
    (hq : 0 < q) (hS : 0 < S) (hspan : q < SkewGluing.span F) (W : CohField) (hW : W ≠ 0)
    (hb : ∀ D : Diagram, D = F ∨ D = rotate F ∨ D = H ∨ D = rotate H →
      ∀ a b, PlacedPositiveComponent (chartBeta D) a b → b ≤ a + S)
    (hslot : ∀ D : Diagram, D = F ∨ D = rotate F ∨ D = H ∨ D = rotate H →
      CellSlotCorner (chartBeta D) q S W) :
    cellStart (chartBeta H) S q + cellStart (chartBeta (rotate H)) S q =
      cellStart (chartBeta F) S q + cellStart (chartBeta (rotate F)) S q := by
  have hc (D : Diagram) : (chartBeta D).Connected :=
    SkewAreaInduction.profileBetaDiagram_connected _
  have hn (D : Diagram) : IsNorm (chartBeta D) := (cellProfile D).2.zeta_last
  have ho (D : Diagram) (hD : D = F ∨ D = rotate F ∨ D = H ∨ D = rotate H) :
      letterDeriv (q + S) ((coframe (chartBeta D)).coeff q) =
        (cellStart (chartBeta D) S q : CohField) * W :=
    cell_start_coframe_response (hc D) (hn D) hS hq (hb D hD) W (hslot D hD)
  have hl (D : Diagram) (hD : D = F ∨ D = rotate F ∨ D = H ∨ D = rotate H) (k : ℕ)
      (hk : k < q) : letterDeriv (q + S) ((coframe (chartBeta D)).coeff k) = 0 :=
    coefficient_below_start_fixed (hc D) (hn D) hS (hb D hD) hk
  have h₁ : H = F ∨ H = rotate F ∨ H = H ∨ H = rotate H := Or.inr (Or.inr (Or.inl rfl))
  have h₂ : rotate H = F ∨ rotate H = rotate F ∨ rotate H = H ∨ rotate H = rotate H :=
    Or.inr (Or.inr (Or.inr rfl))
  have h₃ : F = F ∨ F = rotate F ∨ F = H ∨ F = rotate H := Or.inl rfl
  have h₄ : rotate F = F ∨ rotate F = rotate F ∨ rotate F = H ∨ rotate F = rotate H :=
    Or.inr (Or.inl rfl)
  have hp := original_paired_product_in_derivative_field hF hH hwhole
    (L := SkewGluing.span F) le_rfl q hspan
  have hprod : (coframe (chartBeta H) * coframe (chartBeta (rotate H))).coeff q =
      (coframe (chartBeta F) * coframe (chartBeta (rotate F))).coeff q := by
    simpa only [chartBeta, SkewAreaInduction.cellPhysicalCoframe,
      SkewAreaInduction.physicalCoframe_map, mul_comm] using hp
  exact mirror_count_of_original_coframe_response W hW hprod
    ⟨coframe_coeff_zero _, coframe_coeff_zero _, coframe_coeff_zero _, coframe_coeff_zero _⟩
    (fun k hk => ⟨hl H h₁ k hk, hl (rotate H) h₂ k hk, hl F h₃ k hk, hl (rotate F) h₄ k hk⟩)
    (ho H h₁) (ho (rotate H) h₂) (ho F h₃) (ho (rotate F) h₄)

/-- A single actual placed start has multiplicity zero or one. -/
def countBit (b : Bool) : ℕ := if b then 1 else 0

private theorem source_grid_rectangle {n L : ℕ} {Q T : QMat n} {b : Bool}
    (hfull : b = true → ∀ i j : Fin (n + 1), i.val < L → L ≤ j.val → Q i j = T i j)
    (hzero : b = false → HasPhysicalInverseCut Q L)
    (i j : Fin (n + 1)) (hi : i.val < L) (hj : L ≤ j.val) :
    Q i j = (countBit b : CohField) * T i j := by
  cases b
  · simpa [countBit] using hzero rfl i j hi hj
  · simpa [countBit] using hfull rfl i j hi hj

/-- Cancel one full occupied stencil from the exact original paired operator
identity. The two source readings need not have the same orientation as the
two mate readings. The surviving zero is a full northeast rectangle. -/
theorem other_rectangle_zero_of_single_occupied {n L : ℕ}
    {H Hr F Fr T : QMat n} {bH bHr bF bFr : Bool}
    (hsum : H + Hr = F + Fr)
    (hcount : countBit bH + countBit bHr = countBit bF + countBit bFr)
    (hv : bH = false) (ho : bHr = true)
    (hfull : ∀ i j : Fin (n + 1), i.val < L → L ≤ j.val → Hr i j = T i j)
    (hF : ∀ i j : Fin (n + 1), i.val < L → L ≤ j.val → F i j = (countBit bF : CohField) * T i j)
    (hFr : ∀ i j : Fin (n + 1), i.val < L → L ≤ j.val →
      Fr i j = (countBit bFr : CohField) * T i j) :
    HasPhysicalInverseCut H L := by
  have hc : countBit bF + countBit bFr = 1 := by simpa [hv, ho, countBit] using hcount.symm
  intro i j hi hj
  have he := congrArg (fun A : QMat n => A i j) hsum
  simp only [Matrix.add_apply, hfull i j hi hj, hF i j hi hj, hFr i j hi hj, ← add_mul,
    ← Nat.cast_add, hc, Nat.cast_one, one_mul] at he
  exact add_right_cancel (he.trans (zero_add _).symm)

/-- Count zero reads both cuts from the original coframes. Count one first
subtracts the full stencil in the opposite read. Count two uses the two
private cuts of the occupied children, not a square cut on either inverse. -/
theorem grid_cuts_of_original_pair {n L : ℕ} {H Hr F Fr T : QMat n}
    {bH bHr bF bFr : Bool} {cutH cutHr childH childHr : Prop}
    (hcount : countBit bH + countBit bHr = countBit bF + countBit bFr)
    (hsum : H + Hr = F + Fr)
    (hzero : bF = false → bFr = false → cutH ∧ cutHr)
    (hH : bH = true → childH) (hHr : bHr = true → childHr)
    (hHv : HasPhysicalInverseCut H L → cutH) (hHrv : HasPhysicalInverseCut Hr L → cutHr)
    (hHs : bH = true → ∀ i j, i.val < L → L ≤ j.val → H i j = T i j)
    (hHrs : bHr = true → ∀ i j, i.val < L → L ≤ j.val → Hr i j = T i j)
    (hFs : bF = true → ∀ i j, i.val < L → L ≤ j.val → F i j = T i j)
    (hFrs : bFr = true → ∀ i j, i.val < L → L ≤ j.val → Fr i j = T i j)
    (hFv : bF = false → HasPhysicalInverseCut F L)
    (hFrv : bFr = false → HasPhysicalInverseCut Fr L) :
    (if bH then childH else cutH) ∧ (if bHr then childHr else cutHr) := by
  have hFrct := source_grid_rectangle hFs hFv
  have hFrrct := source_grid_rectangle hFrs hFrv
  cases bH <;> cases bHr
  · have h0 : bF = false ∧ bFr = false := by
      cases bF <;> cases bFr <;> simp_all [countBit]
    exact hzero h0.1 h0.2
  · exact ⟨hHv (other_rectangle_zero_of_single_occupied hsum hcount rfl rfl
      (hHrs rfl) hFrct hFrrct), hHr rfl⟩
  · have he : Hr + H = F + Fr := (add_comm _ _).trans hsum
    have hc : countBit false + countBit true = countBit bF + countBit bFr :=
      (Nat.add_comm _ _).trans hcount
    exact ⟨hH rfl, hHrv (other_rectangle_zero_of_single_occupied he hc rfl rfl
      (hHs rfl) hFrct hFrrct)⟩
  · exact ⟨hH rfl, hHr rfl⟩

/-- The original whole's retained negative inverse uses every actual proper row
and column in its physical frame, including both flags of every strict unit. -/
theorem grid_whole_inverse_eq {r n : ℕ} (P : Profile r) (h : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap P h).negativeInverse =
      embeddedNegativeInverse (wholeProperRows P h) (wholeProperCols P h) (wholeProperInverse P) :=
  (physical_coframe_cap_of_embeddings_preserves _ _ _
    (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero P h i hi)
    (fun ⟨i, hi⟩ => whole_proper_cols_ne_zero P h i hi)
    (whole_proper_inverse_laws P h).1 (whole_proper_inverse_laws P h).2).2.2

/-- The embedded row coordinate is the original normalized proper row beta;
the largest whole row has already been removed. -/
theorem grid_row_coordinates {r n : ℕ} (P : Profile r) (h : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (i : Fin r) : (wholeProperRows P h i).val = rowPos (profileBetaDiagram P) i := by
  have h₁ := whole_proper_row_int P h i
  have h₂ := rowPos_cast (profileBetaDiagram P) i
  change (_ : ℤ) = P.xi i.succ at h₁
  change (_ : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at h₂
  rw [P.zeta_last, sub_zero] at h₂
  omega

/-- The embedded column coordinate is the original normalized proper column beta;
the exterior column zero has already been removed. -/
theorem grid_col_coordinates {r n : ℕ} (P : Profile r) (h : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (i : Fin r) : (wholeProperCols P h i).val = colPos (profileBetaDiagram P) i := by
  have h₁ := whole_proper_col_int P h i
  have h₂ := colPos_cast (profileBetaDiagram P) i
  change (_ : ℤ) = P.zeta i.castSucc at h₁
  change (_ : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at h₂
  rw [P.zeta_last, sub_zero] at h₂
  omega

private theorem whole_gauge_lower {n : ℕ} (B : PhysicalCoframeCap n) :
    (B.gauge : QMat n).IsLowerTriangular := lower_toeplitz B.coefficients (n + 1)

private theorem whole_grid_cut_iff {D : Diagram} {n L : ℕ}
    (h : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    HasPhysicalInverseCut (wholePhysicalCoframeCap (cellProfile D).2 h).normalized L ↔
      HasPhysicalSquareCutBefore D L := by
  let P := (cellProfile D).2
  let r := wholeProperRows P h
  let c := wholeProperCols P h
  let V := wholeProperInverse P
  let B := wholePhysicalCoframeCap P h
  have hr := grid_row_coordinates P h
  have hc := grid_col_coordinates P h
  have hu := whole_proper_inverse_laws P h
  have hproper : HasPhysicalSquareCutBefore D L ↔
      HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) L := by
    change (∀ i, rowPos (profileBetaDiagram P) i < L ↔ colPos (profileBetaDiagram P) i < L) ↔ _
    simp only [r, c, hr, hc, HasSquareCutBefore]
  change HasPhysicalInverseCut (normalizedInverse B.gauge B.negativeInverse) L ↔ _
  rw [grid_whole_inverse_eq P h, hproper]
  refine ⟨square_cut_of_normalized_rectangle_zero r c V L
    (fun i => ?_) hu.1 hu.2 B.gauge (whole_gauge_lower B), ?_⟩
  · rw [show (r i).val = rowPos (profileBetaDiagram P) i from hr i,
      show (c i).val = colPos (profileBetaDiagram P) i from hc i]
    exact proper_col_le_row (SkewAreaInduction.profileBetaDiagram_connected P) i
  · intro hcut
    exact normalized_physical_cut B.gauge (whole_gauge_lower B) _
      (physical_embedded_inverse_has_cut r c V L hcut hu.1 hu.2)

/-- The missed crossing alternative for a vacant source boundary is geometric:
if every crossing would be the selected actual cell, vacancy is a true cut. -/
theorem vacant_grid_cut_of_crossing_geometry {n L c S : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (hN : IsNorm D) (hv : ¬ PlacedPositiveComponent D c (c + S))
    (hgeo : ∀ a b, PlacedPositiveComponent D a b → a < L → L ≤ b → a = c ∧ b = c + S) :
    HasSquareCutBefore (rowPos D) (colPos D) L := by
  intro i
  have hle := proper_col_le_row hD i
  refine ⟨fun h => hle.trans_lt h, fun hi => ?_⟩
  by_contra! hj
  rcases proper_flag_in_canonical_block hD hN i with ⟨he, _⟩ | ⟨a, b, hB, ha, hb⟩
  · omega
  · obtain ⟨rfl, rfl⟩ := hgeo a b hB (ha.trans_lt hi) (hj.trans hb)
    exact hv hB

private noncomputable def occupiedSlot {n : ℕ} (D : BetaDiagram (n + 1)) (c S : ℕ) : Bool := by
  classical
  exact decide (PlacedPositiveComponent D c (c + S))

private theorem occupied_slot_true {n : ℕ} (D : BetaDiagram (n + 1)) (c S : ℕ) :
    occupiedSlot D c S = true ↔ PlacedPositiveComponent D c (c + S) := by
  classical
  simp [occupiedSlot]

private theorem occupied_slot_false {n : ℕ} (D : BetaDiagram (n + 1)) (c S : ℕ) :
    occupiedSlot D c S = false ↔ ¬ PlacedPositiveComponent D c (c + S) := by
  classical
  simp [occupiedSlot]

private theorem occupied_slot_count {n : ℕ} (D : BetaDiagram (n + 1)) (c S : ℕ) :
    countBit (occupiedSlot D c S) = cellStart D S c := by
  classical
  by_cases h : PlacedPositiveComponent D c (c + S) <;> simp [occupiedSlot, cellStart, countBit, h]

/-- Private square receipt on the actual selected cell, not on its full bordered inverse. -/
def CellSlotPrivateCut {n : ℕ} (D : BetaDiagram (n + 1)) (q S l : ℕ) : Prop :=
  ∀ {m : ℕ} (E : BetaDiagram (m + 1)), E.Connected → IsNorm E →
    q + S = q + span E →
    ∀ (e : Fin (m + 1) ≃ {j : Fin n // q ≤ colPos D j ∧ colPos D j ≤ q + span E}),
    (∀ i, (rowPos D (e i).val : ℤ) = q + E.row i) →
    (∀ i, (colPos D (e i).val : ℤ) = q + E.col i) →
    HasSquareCutBefore (rowPos E) (colPos E) l

/-- The original whole creation series as a unit, with fixed constant
coefficient one. -/
noncomputable def gridCoframeUnit {n : ℕ} (B : PhysicalCoframeCap n) :
    (PowerSeries CohField)ˣ :=
  normalizedSeriesUnit (PowerSeries.mk B.coefficients) (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact embedded_creation_coefficient_zero B.rowEmbedding B.colEmbedding B.inverse
      B.colEmbedding_ne_zero)

/-- Restrict the original whole gauge to a physical cell window.
The restricted unit is the Toeplitz multiplier of the same whole series. -/
theorem grid_window_gauge {n c S : ℕ} (hw : c + (S + 1) ≤ n + 1)
    (B : PhysicalCoframeCap n) :
    regularWindowGauge hw B.gauge (whole_gauge_lower B) =
      Units.map (powerSeriesToeplitz S).toMonoidHom (gridCoframeUnit B) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower B.coefficients (n + 1) (strideWindow hw i) (strideWindow hw j) =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k (PowerSeries.mk B.coefficients)) (S + 1) i j
  simp only [Shields.toeplitzLower_apply, PowerSeries.coeff_mk]
  change (if c + j.val ≤ c + i.val then B.coefficients (c + i.val - (c + j.val)) else 0) = _
  by_cases hij : j.val ≤ i.val
  · have h : c + j.val ≤ c + i.val := Nat.add_le_add_left hij c
    rw [ite_eq_left h, ite_eq_left hij,
      show c + i.val - (c + j.val) = i.val - j.val by omega]
  · have h : ¬ c + j.val ≤ c + i.val := by omega
    rw [ite_eq_right h, ite_eq_right hij]

/-- Exact occupied-input interface. It keeps both complete actual coframes,
the physical bordered inverse, and the synchronized whole prefix. -/
structure ActualGridCell {n q S l p : ℕ} (hw : q + (S + 1) ≤ n + 1)
    (B : PhysicalCoframeCap n) (T : PowerSeries CohField) (χ : CohField) where
  forward : PowerSeries CohField
  backward : PowerSeries CohField
  window : CellBorderWindow (l := l) hw B.negativeInverse forward backward χ
  own_prefix : ∀ i < p, B.coefficients i = PowerSeries.coeff i forward
  paired_product : ∀ i < p, PowerSeries.coeff i (forward * backward) = PowerSeries.coeff i T

/-- The full northeast stencil of an actual placed cell, including its
terminal input at `q + S`. Every row except the start row is zero. -/
noncomputable def gridStencil {n : ℕ} (q S : ℕ) (χ : CohField) (T : PowerSeries CohField) :
    QMat n :=
  Matrix.of fun i j => if i.val = q ∧ j.val ≤ q + S then
    -χ⁻¹ * PowerSeries.coeff (q + S - j.val) T else 0

/-- Read the complete stencil at an occupied child from its actual bordered
window and synchronized whole prefix. This is not a square cut of the cell. -/
theorem actual_grid_cell_stencil {n q S l p : ℕ} {hw : q + (S + 1) ≤ n + 1}
    {B : PhysicalCoframeCap n} {T : PowerSeries CohField} {χ : CohField}
    (C : ActualGridCell (l := l) (p := p) hw B T χ)
    (hl : l ≤ p) (hlw : l ≤ S + 1) (hSl : S - l < p) :
    ∀ i j : Fin (n + 1), i.val < q + l → q + l ≤ j.val →
      B.normalized i j = gridStencil q S χ T i j := by
  refine occupied_cell_rectangle_stencil hw C.window B.gauge (gridCoframeUnit B)
    (whole_gauge_lower B) (grid_window_gauge hw B) hl hlw hSl ?_ C.paired_product
  intro i hi
  change PowerSeries.coeff i (PowerSeries.mk B.coefficients) = _
  rw [PowerSeries.coeff_mk]
  exact C.own_prefix i hi

private theorem grid_normalized_rotate {D : Diagram} (hD : IsConnectedSkew D) {n : ℕ}
    (h : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hr : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile (rotate D)).2 hr).normalized =
      (wholePhysicalCoframeCap (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans h)).normalized := by
  have hP := cellProfile_rotate hD
  generalize cellProfile (rotate D) = P at hP hr ⊢
  subst P
  rfl

/-- The candidate's output is a parent square cut on vacancy and the actual
child's proper cut on occupancy. -/
def GridBoundaryReturn (D : Diagram) (q S l : ℕ) : Prop :=
  if occupiedSlot (chartBeta D) q S then CellSlotPrivateCut (chartBeta D) q S l
  else HasPhysicalSquareCutBefore D (q + l)

set_option maxHeartbeats 950000 in
-- The four dependent whole profiles enter one typed normalized inverse comparison.
/-- The full original grid-cut consumer. The only local input to the occupied
rectangle is the actual bordered cell window and synchronized own prefix.
The source vacant geometry and the original mirror count are independent
receipts. No central flags of `H` are assumed native. -/
theorem pure_cell_grid_cut_from_original {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) {n p q S l : ℕ}
    (hFtop : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHtop : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrtop : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrtop : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hl : l ≤ p) (hlw : l ≤ S + 1) (hSl : S - l < p) (hL : q + l ≤ SkewGluing.span F)
    (T : PowerSeries CohField) (χ : CohField)
    (hcount : cellStart (chartBeta H) S q + cellStart (chartBeta (rotate H)) S q =
      cellStart (chartBeta F) S q + cellStart (chartBeta (rotate F)) S q)
    (source : ∀ D, D = F ∨ D = rotate F →
      ∀ a b, PlacedPositiveComponent (chartBeta D) a b →
        a < q + l → q + l ≤ b → a = q ∧ b = q + S)
    (cell : ∀ D, D = F ∨ D = rotate F ∨ D = H ∨ D = rotate H →
      ∀ htop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ),
      PlacedPositiveComponent (chartBeta D) q (q + S) →
      CellSlotPrivateCut (chartBeta D) q S l ∧
        ∃ hw : q + (S + 1) ≤ n + 1, Nonempty (ActualGridCell (l := l) (p := p) hw
          (wholePhysicalCoframeCap (cellProfile D).2 htop) T χ)) :
    GridBoundaryReturn H q S l ∧ GridBoundaryReturn (rotate H) q S l := by
  let F₀ := wholePhysicalCoframeCap (cellProfile F).2 hFtop
  let F₁ := wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrtop
  let H₀ := wholePhysicalCoframeCap (cellProfile H).2 hHtop
  let H₁ := wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrtop
  let b (D : Diagram) := occupiedSlot (chartBeta D) q S
  let K := gridStencil (n := n) q S χ T
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hF, cellSchur_of_isConnectedSkew hH] using hwhole
  have hsum : H₀.normalized + H₁.normalized = F₀.normalized + F₁.normalized := by
    have hFr : F₁.normalized = (wholePhysicalCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hFtop)).normalized :=
      grid_normalized_rotate hF hFtop hFrtop
    have hHr : H₁.normalized = (wholePhysicalCoframeCap (cellProfile H).2.rotate
        ((profile_rotate_top (cellProfile H).2).trans hHtop)).normalized :=
      grid_normalized_rotate hH hHtop hHrtop
    rw [hFr, hHr]
    exact (whole_global_normalized_sum (cellProfile F).2 (cellProfile H).2 hFtop hHtop hs).symm
  have hcounts : countBit (b H) + countBit (b (rotate H)) =
      countBit (b F) + countBit (b (rotate F)) := by
    simpa only [b, occupied_slot_count] using hcount
  have vacant (D : Diagram) (hD : D = F ∨ D = rotate F) (hb : b D = false) :
      HasPhysicalSquareCutBefore D (q + l) :=
    vacant_grid_cut_of_crossing_geometry (SkewAreaInduction.profileBetaDiagram_connected _)
      (cellProfile D).2.zeta_last ((occupied_slot_false _ _ _).mp hb) (source D hD)
  have hof (D : Diagram) (hD : D = F ∨ D = rotate F ∨ D = H ∨ D = rotate H)
      (htop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hb : b D = true) :
      CellSlotPrivateCut (chartBeta D) q S l ∧
      ∀ i j : Fin (n + 1), i.val < q + l → q + l ≤ j.val →
        (wholePhysicalCoframeCap (cellProfile D).2 htop).normalized i j = K i j := by
    obtain ⟨hp, hw, ⟨A⟩⟩ := cell D hD htop ((occupied_slot_true _ _ _).mp hb)
    exact ⟨hp, actual_grid_cell_stencil A hl hlw hSl⟩
  have h₀ : F = F ∨ F = rotate F ∨ F = H ∨ F = rotate H := Or.inl rfl
  have h₁ : rotate F = F ∨ rotate F = rotate F ∨ rotate F = H ∨ rotate F = rotate H :=
    Or.inr (Or.inl rfl)
  have h₂ : H = F ∨ H = rotate F ∨ H = H ∨ H = rotate H := Or.inr (Or.inr (Or.inl rfl))
  have h₃ : rotate H = F ∨ rotate H = rotate F ∨ rotate H = H ∨ rotate H = rotate H :=
    Or.inr (Or.inr (Or.inr rfl))
  exact grid_cuts_of_original_pair (T := K) hcounts hsum
    (fun hx hy => paired_physical_square_cut_of_whole hF hH hwhole hL
      (vacant F (Or.inl rfl) hx) (vacant (rotate F) (Or.inr rfl) hy))
    (fun hx => (hof H h₂ hHtop hx).1) (fun hx => (hof (rotate H) h₃ hHrtop hx).1)
    (whole_grid_cut_iff hHtop).mp (whole_grid_cut_iff hHrtop).mp
    (fun hx => (hof H h₂ hHtop hx).2) (fun hx => (hof (rotate H) h₃ hHrtop hx).2)
    (fun hx => (hof F h₀ hFtop hx).2) (fun hx => (hof (rotate F) h₁ hFrtop hx).2)
    (fun hx => (whole_grid_cut_iff hFtop).mpr (vacant F (Or.inl rfl) hx))
    (fun hx => (whole_grid_cut_iff hFrtop).mpr (vacant (rotate F) (Or.inr rfl) hx))

private theorem placed_slot_misses_exterior {r q S : ℕ} {D : BetaDiagram (r + 1)}
    (hB : PlacedPositiveComponent D q (q + S)) : 0 < q ∧ q + S < span D := by
  obtain ⟨m, E, _, hnorm, ht, _, _, e, hx, hy⟩ := hB
  have hlast := hy (Fin.last m)
  have hzero : E.col (Fin.last m) = 0 := hnorm
  have hfirst := hx 0
  have htop := row_zero_eq E hnorm
  have ha := colPos_pos D (e (Fin.last m)).val
  have hb := rowPos_lt_span D (e 0).val
  omega

/-- Endpoint positions do not contribute a phantom cell or a zero-th derivative. -/
theorem cell_start_zero_outside {r q S : ℕ} (D : BetaDiagram (r + 1))
    (h : q = 0 ∨ span D ≤ q + S) : cellStart D S q = 0 := by
  classical
  have hn : ¬ PlacedPositiveComponent D q (q + S) := by
    intro hB
    have hh := placed_slot_misses_exterior hB
    omega
  simp only [cellStart, ite_eq_right hn]

private theorem hwd_one_if_no_interior_content {D : Diagram} (hD : IsConnectedSkew D)
    {j : ℤ} (hj₀ : 0 ≤ j) (hj : j < (SkewGluing.span D : ℤ))
    (hv : ∀ x ∈ SkewRibbonPeriod.interior D, content x ≠ minContent D + j) :
    hwd D j = 1 := by
  rw [hwd_eq_height hD hj₀ hj]
  have hspan := span_eq_of_isConnectedSkew hD
  have hmem : minContent D + j ∈ contents D :=
    (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨by omega, by omega⟩
  have hpos := diagLo_le_diagHi hmem
  have hsmall : ¬ 2 ≤ SkewGluing.height D (minContent D + j) := by
    intro h
    obtain ⟨x, hx, hc⟩ := SkewRibbonPeriod.exists_interior_of_height hD.1 hmem h
    exact hv x hx hc
  unfold SkewGluing.height at hsmall ⊢
  omega

/-- The source compiler reads both original cuts bordering a vacant coarse
seat. The absence is actual absence from the coarse interior at that content;
an equal row and column flag is not counted as an occupied coarse cell. -/
theorem source_grid_cuts_at_vacant_coarse_seat {η : MarkedInner} {D : Diagram}
    (hη : η.IsLegal) (hp : 2 ≤ η.period) (hD : IsConnectedSkew D)
    {j : ℤ} (hj₀ : 0 ≤ j) (hj : j < (SkewGluing.span D : ℤ))
    (hv : ∀ x ∈ SkewRibbonPeriod.interior D, content x ≠ minContent D + j) :
    hwd (η.compose D) (j * η.period + η.widthZ) = 1 ∧
      hwd (η.compose D) (j * η.period + η.period - 1) = 1 := by
  have hh := hwd_one_if_no_interior_content hD hj₀ hj hv
  have e := hη.hwd_compose_private hp hD hj₀ hj
  exact ⟨e.1.trans hh, e.2.trans hh⟩

private theorem rotate_interior_exact (D : Diagram) :
    SkewRibbonPeriod.interior (rotate D) =
      translate (-eCell) (rotate (SkewRibbonPeriod.interior D)) := by
  ext x
  simp only [SkewRibbonPeriod.interior, Finset.mem_filter, SkewGluing.mem_translate, mem_rotate]
  rw [show -(x - -eCell) = -(x + eCell) by abel,
    show -(x + eCell) + eCell = -x by abel]
  exact and_comm

/-- The original actual component, not an auxiliary copy, goes to a component
of the original reflected interior. Its span is unchanged, and its normalized
start is precisely `N-S-q`. -/
theorem rotate_original_cell_occurrence {D Y : Diagram} (hD : IsConnectedSkew D)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior D)) :
    let Yr := translate (-eCell) (rotate Y)
    Yr ∈ edgeComponents (SkewRibbonPeriod.interior (rotate D)) ∧
    SkewGluing.span Yr = SkewGluing.span Y ∧
    minContent Yr - minContent (rotate D) =
      (SkewGluing.span D : ℤ) - (SkewGluing.span Y : ℤ) - (minContent Y - minContent D) := by
  intro Yr
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  refine ⟨?_, ?_, ?_⟩
  · rw [rotate_interior_exact, SkewGluing.edgeComponents_translate, edgeComponents_rotate]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hY)
  · change SkewGluing.span (translate (-eCell) (rotate Y)) = _
    rw [span_translate, span_rotate]
  · have hyN := span_eq_of_isConnectedSkew hy
    have hdN := span_eq_of_isConnectedSkew hD
    change minContent (translate (-eCell) (rotate Y)) - minContent (rotate D) = _
    rw [minContent_translate (isConnectedSkew_rotate hy).2.1,
      minContent_rotate hy.2.1, minContent_rotate hD.2.1]
    have he : content (-eCell) = 0 := by decide
    rw [he, add_zero]
    omega

private theorem grid_profile_beta_schur {r : ℕ} (P : Profile r) :
    (profileBetaDiagram P).schur = P.schur := by
  simp only [BetaDiagram.schur, BetaDiagram.matrix, profileBetaDiagram, Profile.schur,
    SkewRibbonRecognition.Endpoints.complete_eq_hh]

/-- Actual connected coequal children share their fresh monic quotient in the
coherent embedding used for the mirror derivative. No same-placement or
matching end coefficients are assumed. -/
theorem actual_cell_top_quotient_of_whole {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (h : cellSchur X = cellSchur Y) :
    topQuotient (chartBeta X) = topQuotient (chartBeta Y) := by
  have hrow := cellProfile_fst_eq_of_cellSchur_eq hX hY h
  rw [cellSchur_of_isConnectedSkew hX, cellSchur_of_isConnectedSkew hY] at h
  unfold chartBeta
  generalize cellProfile X = A at h hrow ⊢
  generalize cellProfile Y = B at h hrow ⊢
  obtain ⟨r, P⟩ := A
  obtain ⟨s, Q⟩ := B
  change r = s at hrow
  subst s
  have hsch : (profileBetaDiagram P).schur = (profileBetaDiagram Q).schur := by
    rw [grid_profile_beta_schur, grid_profile_beta_schur]
    exact h
  exact (coequal_data (SkewAreaInduction.profileBetaDiagram_connected P) hsch).2.2.2.1

/-- Retained actual parent coefficients in the physical inverse field agree
with its complete own coframe. This is the field bridge for supplying the
prefix of an `ActualGridCell` from an original synchronization. -/
theorem grid_parent_coeff_eq_original_profile {r n : ℕ} (P : Profile r)
    (h : P.xi 0 = ((n + 1 : ℕ) : ℤ)) (k : Fin (n + 1)) :
    (wholePhysicalCoframeCap P h).coefficients k.val =
      positiveRawEmbedding ((profileForwardCoframe P).coeff k.val) := by
  have hcreate := congrFun (retained_coefficients_eq_creation P h) k.val
  rw [truncated_coefficient_fin] at hcreate
  change (Shields.toeplitzLower (wholePhysicalCoframeCap P h).coefficients (n + 1) *ᵥ
    Pi.single 0 1) k = wholeCreationCoefficients P h k.val at hcreate
  rw [toeplitz_lower_mulVec_first] at hcreate
  exact hcreate.trans (by simpa only [Polynomial.coeff_map] using
    whole_creation_coefficients_eq P h k)

end PairedGrid


end SkewRestorationBash
