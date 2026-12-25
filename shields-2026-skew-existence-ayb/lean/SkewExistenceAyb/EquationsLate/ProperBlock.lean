/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LowerIdentities

/-!
# The proper block of a lower triangular comparison

`eq:proper-block` and `eq:proper-period` of `shields-2026-skew-existence-ayb.tex`
(`subsec:local-borders`) for `[X]_{ij} = X_{i,N-j}` itself, the entries of the comparison on both
sides: the block of `[X]` at a matched item is the conjugate by `M_ν` of its initial block.
-/

namespace SkewExistenceAyb.EquationsLate

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N a l : ℕ} {F G D D' : Diagram}

/-- `[X]_{ij} = X_{i,N-j}`. -/
noncomputable def brX (h : Coequal F G N) (i j : ℕ) : HField := ent h.xM i (N - j)

/-- A row of the raw difference is the row of `[X]` times `M_W`. -/
theorem raw_row (h : Coequal F G N) (hl : h.Lower) {p j : ℕ} (hp : p ≤ N) (hj : j ≤ N) :
    ent h.dQ p j = ∑ r ∈ Icc j p, brX h p r * coeff (r - j) (wS h.left) := by
  have hp' : p < N + 1 := by omega
  have hj' : j < N + 1 := by omega
  rw [ent_of_lt _ hp' hj', ← h.xM_mul_hankelW, mul_apply]
  have term : ∀ k : Fin (N + 1),
      h.xM ⟨p, hp'⟩ k * hankelW N (wS h.left) k ⟨j, hj'⟩
        = (fun r => if j ≤ r then brX h p r * coeff (r - j) (wS h.left) else 0) k.rev.val := by
    intro k
    have hk := k.isLt
    have e : brX h p k.rev.val = h.xM ⟨p, hp'⟩ k := by
      have h1 : N - k.rev.val < N + 1 := by omega
      rw [brX, ent_of_lt _ hp' h1]
      congr 1
      exact Fin.ext (by have := Fin.val_rev k; change N - k.rev.val = k.val; omega)
    simp only [hankelW, submatrix_apply, id_eq, toep, of_apply, Fin.le_def, e]
    rw [mul_ite, mul_zero]
  simp only [term]
  refine (Fintype.sum_equiv Fin.revPerm _ (fun r : Fin (N + 1) =>
    if j ≤ r.val then brX h p r.val * coeff (r.val - j) (wS h.left) else 0) (fun k => rfl)).trans ?_
  rw [Fin.sum_univ_eq_sum_range
      (fun r => if j ≤ r then brX h p r * coeff (r - j) (wS h.left) else 0), ← sum_filter]
  refine (sum_subset (fun r hr => ?_) (fun r hr hn => ?_)).symm
  · rw [mem_Icc] at hr
    rw [mem_filter, mem_range]
    omega
  · rw [mem_filter, mem_range] at hr
    rw [mem_Icc] at hn
    have : brX h p r = 0 := hl p r (by omega) (by omega)
    rw [this, zero_mul]

/-- Right multiplication by an invertible lower Toeplitz block can be cancelled. -/
private theorem cancel_toeplitz {f g : ℕ → HField} {w : PowerSeries HField}
    (hw : coeff 0 w ≠ 0) {i : ℕ}
    (h : ∀ j, 0 < j → j ≤ i →
      ∑ r ∈ Icc j i, f r * coeff (r - j) w = ∑ r ∈ Icc j i, g r * coeff (r - j) w)
    {j : ℕ} (hj : 0 < j) (hji : j ≤ i) : f j = g j := by
  obtain ⟨n, hn⟩ : ∃ n, i - j = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    have e := h j hj hji
    rw [← insert_Icc_add_one_left_eq_Icc hji, sum_insert (by simp), sum_insert (by simp),
      Nat.sub_self] at e
    have rest : ∑ r ∈ Icc (j + 1) i, f r * coeff (r - j) w
        = ∑ r ∈ Icc (j + 1) i, g r * coeff (r - j) w := by
      refine sum_congr rfl fun r hr => ?_
      rw [mem_Icc] at hr
      rw [ih (i - r) (by omega) (by omega) (by omega) rfl]
    rw [rest] at e
    exact mul_right_cancel₀ hw (add_right_cancel e)

private theorem toep_apply_eq_zero {n : ℕ} (f : PowerSeries HField) {i j : Fin (n + 1)}
    (h : i < j) : toep n f i j = 0 := by
  simp only [toep, of_apply]
  exact ite_eq_right (not_le.mpr h)

variable {h : Coequal F G N}

/-- **`eq:proper-block`.**  `[X]_{a+i,a+j} = (M_ν [X] M_{1/ν})_{ij}` for `0 < j ≤ i < l`. -/
theorem proper_block_X (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) {i j : ℕ}
    (hj : 0 < j) (hji : j ≤ i) (hi : i < l) :
    brX h (a + i) (a + j)
      = ent (toep l (M.left.nu h.left) * of (fun p r : Fin (l + 1) => brX h p r)
          * toep l (M.left.nu h.left)⁻¹) i j := by
  have hN := M.lt_top
  set ν := M.left.nu h.left with hν
  set w := wS h.left with hw
  set T : Matrix (Fin (l + 1)) (Fin (l + 1)) HField := of (fun p r => brX h p r) with hT
  set A := toep l ν with hA
  set B := toep l ν⁻¹ with hB
  set W := toep l w with hW
  set Q := M.coequal.dQ with hQ
  have i' : i < l + 1 := by omega
  -- the raw rows of the comparison, as a lower triangular array
  have rawAT : ∀ p r : Fin (l + 1), p.val < l → 0 < r.val → (T * W) p r = ent h.dQ p r := by
    intro p r hp hr
    have hrl := r.isLt
    rw [mul_apply, raw_row h hl (by omega) (by omega)]
    have term : ∀ k : Fin (l + 1), T p k * W k r
        = (fun k : ℕ => if r.val ≤ k then brX h p k * coeff (k - r.val) w else 0) k.val := by
      intro k
      simp only [hT, hW, toep, of_apply, Fin.le_def]
      rw [mul_ite, mul_zero]
    simp only [term]
    rw [Fin.sum_univ_eq_sum_range (fun k => if r.val ≤ k then brX h p k * coeff (k - r.val) w
      else 0), ← sum_filter]
    refine (sum_subset (fun k hk => ?_) (fun k hk hn => ?_)).symm
    · rw [mem_Icc] at hk
      rw [mem_filter, mem_range]
      omega
    · rw [mem_filter, mem_range] at hk
      rw [mem_Icc] at hn
      have : brX h p k = 0 := hl _ _ (by omega) (by omega)
      rw [this, zero_mul]
  have Qlow : ∀ p r : Fin (l + 1), p < r → Q p r = 0 := by
    intro p r hpr
    rw [hQ, ← M.coequal.xM_mul_hankelW, mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : r.val ≤ k.rev.val
    swap
    · have : hankelW l (wS M.coequal.left) k r = 0 := by
        simp only [hankelW, submatrix_apply, id_eq, toep, of_apply, Fin.le_def]
        exact ite_eq_right hk
      rw [this, mul_zero]
    have h1 : l - k.rev.val < l + 1 := by omega
    have e : M.coequal.xM p k = ent M.coequal.xM p (l - k.rev.val) := by
      have := k.isLt
      rw [ent_of_lt _ p.isLt h1]
      congr 1
      exact Fin.ext (by have := Fin.val_rev k; change k.val = l - k.rev.val; omega)
    have hpr' : p.val < r.val := hpr
    rw [e, M.lower_intrinsic hl p k.rev.val (by omega) (by omega), zero_mul]
  -- the block of `eq:proper-block` on the raw rows, commuted past `M_W`
  have block : ∀ r : ℕ, 0 < r → r ≤ i → (hr : r < l + 1) →
      ent h.dQ (a + i) (a + r) = (A * T * B * W) ⟨i, i'⟩ ⟨r, hr⟩ := by
    intro r hr0 hri hr
    have h1 := SkewExistenceAyb.Matched.proper_block M hl (i := i) (j := r) hr0 hri hi
    rw [h1, ent_of_lt _ i' hr]
    have swap : A * T * B * W = A * (T * W) * B := by
      have c : B * W = W * B := by rw [hB, hW, toep_mul, toep_mul, mul_comm]
      rw [Matrix.mul_assoc (A * T), c, ← Matrix.mul_assoc, Matrix.mul_assoc A T W]
    rw [swap, ← hν, ← hA, ← hB, ← hQ, mul_apply, mul_apply]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : r ≤ s.val
    swap
    · have : B s ⟨r, hr⟩ = 0 := toep_apply_eq_zero _ (by rw [Fin.lt_def]; change s.val < r; omega)
      rw [this, mul_zero, mul_zero]
    congr 1
    rw [mul_apply, mul_apply]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.val ≤ i
    swap
    · have : A ⟨i, i'⟩ p = 0 := toep_apply_eq_zero _ (by rw [Fin.lt_def]; change i < p.val; omega)
      rw [this, zero_mul, zero_mul]
    congr 1
    rw [rawAT p s (by omega) (by omega)]
    by_cases hps : p.val < s.val
    · rw [Qlow p s hps]
      have h2 := s.isLt
      rw [raw_row h hl (by omega) (by omega), Icc_eq_empty (by omega), sum_empty]
    have hsl := s.isLt
    have := M.raw_agree hl (p := p.val) (by omega) (by omega) (j := s.val) (by omega) (by omega)
    rwa [ent_of_lt _ p.isLt s.isLt] at this
  have Mlow : ∀ r s : Fin (l + 1), r < s → (A * T * B) r s = 0 := by
    intro r s hrs
    have tlow : T.BlockTriangular OrderDual.toDual := fun p t hpt => by
      have hpt' : p < t := hpt
      have := t.isLt
      exact hl p.val t.val hpt' (by omega)
    have alow : ∀ f : PowerSeries HField, (toep l f).BlockTriangular OrderDual.toDual :=
      fun f p t hpt => toep_apply_eq_zero f hpt
    exact (((alow ν).mul tlow).mul (alow ν⁻¹)) (i := r) (j := s) hrs
  -- cancel `M_W`
  have key := cancel_toeplitz (w := w) (i := i)
    (f := fun k => brX h (a + i) (a + k)) (g := fun k => ent (A * T * B) i k)
    (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hw]; exact constantCoeff_wS h.left)
    (fun r hr0 hri => by
      have hr : r < l + 1 := by omega
      have lhs : ∑ k ∈ Icc r i, brX h (a + i) (a + k) * coeff (k - r) w
          = ent h.dQ (a + i) (a + r) := by
        rw [raw_row h hl (by omega) (by omega), ← hw, add_comm a r, add_comm a i,
          ← map_add_right_Icc, sum_map]
        refine sum_congr rfl fun k _ => ?_
        rw [addRightEmbedding_apply, add_comm a k, Nat.add_sub_add_right]
      rw [lhs, block r hr0 hri hr, mul_apply]
      have term : ∀ k : Fin (l + 1), (A * T * B) ⟨i, i'⟩ k * W k ⟨r, hr⟩
          = (fun k : ℕ => if r ≤ k then ent (A * T * B) i k * coeff (k - r) w else 0) k.val := by
        intro k
        simp only [hW, toep, of_apply, Fin.le_def]
        rw [ent_of_lt _ i' k.isLt, mul_ite, mul_zero]
      simp only [term]
      rw [Fin.sum_univ_eq_sum_range (fun k => if r ≤ k then ent (A * T * B) i k * coeff (k - r) w
        else 0), ← sum_filter]
      refine (sum_subset (fun k hk => ?_) (fun k hk hn => ?_)).symm
      · rw [mem_Icc] at hk
        rw [mem_filter, mem_range]
        omega
      · rw [mem_filter, mem_range] at hk
        rw [mem_Icc] at hn
        have hk' : k < l + 1 := hk.1
        rw [ent_of_lt _ i' hk', Mlow ⟨i, i'⟩ ⟨k, hk'⟩ (by rw [Fin.lt_def]; change i < k; omega),
          zero_mul])
    hj hji
  exact key

/-- **`eq:proper-period`.**  With `F_v(j) = [X]_{j+v,j}`,
`∑_{s ≤ v} ν[s] (F_{v-s}(a+j+s) - F_{v-s}(j)) = 0` for `0 < j ≤ j + v < l`. -/
theorem proper_period_X (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) {j v : ℕ}
    (hj : 0 < j) (hv : j + v < l) :
    ∑ s ∈ range (v + 1), coeff s (M.left.nu h.left)
      * (brX h (a + j + v) (a + j + s) - brX h (j + v - s) j) = 0 := by
  set ν := M.left.nu h.left with hν
  set T : Matrix (Fin (l + 1)) (Fin (l + 1)) HField := of (fun p r => brX h p r) with hT
  have c1 : PowerSeries.constantCoeff ν ≠ 0 := by
    rw [hν, (constantCoeff_nu M.left h.left).1]; exact one_ne_zero
  have i' : j + v < l + 1 := by omega
  have j' : j < l + 1 := by omega
  have key : (toep l ν * T * toep l ν⁻¹ * toep l ν) ⟨j + v, i'⟩ ⟨j, j'⟩
      = (toep l ν * T) ⟨j + v, i'⟩ ⟨j, j'⟩ := by
    rw [Matrix.mul_assoc, toep_mul, PowerSeries.inv_mul_cancel _ c1, toep_one, Matrix.mul_one]
  have lhs : (toep l ν * T * toep l ν⁻¹ * toep l ν) ⟨j + v, i'⟩ ⟨j, j'⟩
      = ∑ s ∈ range (v + 1), coeff s ν * brX h (a + j + v) (a + j + s) := by
    rw [mul_apply]
    have term : ∀ r : Fin (l + 1),
        (toep l ν * T * toep l ν⁻¹) ⟨j + v, i'⟩ r * toep l ν r ⟨j, j'⟩
          = (fun r : ℕ => if j ≤ r ∧ r ≤ j + v then
              coeff (r - j) ν * brX h (a + j + v) (a + r) else 0) r.val := by
      intro r
      dsimp only
      by_cases h1 : j ≤ r.val
      swap
      · rw [toep_apply_eq_zero ν (i := r) (j := ⟨j, j'⟩)
          (by rw [Fin.lt_def]; change r.val < j; omega), mul_zero, ite_eq_right fun c => h1 c.1]
      have hν' : toep l ν r ⟨j, j'⟩ = coeff (r.val - j) ν := by
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_left h1
      by_cases h2 : r.val ≤ j + v
      · have pb := proper_block_X M hl (i := j + v) (j := r.val) (by omega) h2 hv
        rw [ent_of_lt _ i' r.isLt, ← Nat.add_assoc] at pb
        rw [ite_eq_left ⟨h1, h2⟩, hν', pb, mul_comm]
      · have tlow : T.BlockTriangular OrderDual.toDual := fun p t hpt => by
          have hpt' : p < t := hpt
          have := t.isLt
          have := M.lt_top
          exact hl p.val t.val hpt' (by omega)
        have alow : ∀ f : PowerSeries HField, (toep l f).BlockTriangular OrderDual.toDual :=
          fun f p t hpt => toep_apply_eq_zero f hpt
        have z : (toep l ν * T * toep l ν⁻¹) ⟨j + v, i'⟩ r = 0 :=
          (((alow ν).mul tlow).mul (alow ν⁻¹)) (i := ⟨j + v, i'⟩) (j := r)
            (show (⟨j + v, i'⟩ : Fin (l + 1)) < r from by
              rw [Fin.lt_def]; exact not_le.mp h2)
        rw [z, zero_mul, ite_eq_right fun c => h2 c.2]
    simp only [term]
    rw [Fin.sum_univ_eq_sum_range (fun r => if j ≤ r ∧ r ≤ j + v then
        coeff (r - j) ν * brX h (a + j + v) (a + r) else 0), ← sum_filter]
    have s1 : (range (l + 1)).filter (fun r => j ≤ r ∧ r ≤ j + v)
        = (range (v + 1)).image (j + ·) := by
      ext r
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨r - j, by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩; omega
    rw [s1, sum_image fun x _ y _ e => by omega]
    refine sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_cancel_left, Nat.add_assoc a j s]
  have rhs : (toep l ν * T) ⟨j + v, i'⟩ ⟨j, j'⟩
      = ∑ s ∈ range (v + 1), coeff s ν * brX h (j + v - s) j := by
    rw [mul_apply]
    have term : ∀ p : Fin (l + 1), toep l ν ⟨j + v, i'⟩ p * T p ⟨j, j'⟩
        = (fun p : ℕ => if j ≤ p ∧ p ≤ j + v then
            coeff (j + v - p) ν * brX h p j else 0) p.val := by
      intro p
      dsimp only
      by_cases h2 : p.val ≤ j + v
      swap
      · rw [toep_apply_eq_zero ν (i := ⟨j + v, i'⟩) (j := p)
          (by rw [Fin.lt_def]; change j + v < p.val; omega), zero_mul,
          ite_eq_right fun c => h2 c.2]
      have hν' : toep l ν ⟨j + v, i'⟩ p = coeff (j + v - p.val) ν := by
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_left h2
      by_cases h1 : j ≤ p.val
      · rw [ite_eq_left ⟨h1, h2⟩, hν']
        rfl
      · have : brX h p.val j = 0 := hl _ _ (by omega) (by have := M.lt_top; omega)
        rw [ite_eq_right fun c => h1 c.1]
        change toep l ν ⟨j + v, i'⟩ p * brX h p.val j = 0
        rw [this, mul_zero]
    simp only [term]
    rw [Fin.sum_univ_eq_sum_range (fun p => if j ≤ p ∧ p ≤ j + v then
        coeff (j + v - p) ν * brX h p j else 0), ← sum_filter]
    have s1 : (range (l + 1)).filter (fun p => j ≤ p ∧ p ≤ j + v)
        = (range (v + 1)).image (j + v - ·) := by
      ext p
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨j + v - p, by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩; omega
    rw [s1, sum_image fun x hx y hy e => by
      simp only [coe_range, Set.mem_Iio] at hx hy
      omega]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [show j + v - (j + v - s) = s by omega]
  simp only [mul_sub, sum_sub_distrib]
  rw [← lhs, ← rhs, key, sub_self]

end SkewExistenceAyb.EquationsLate
