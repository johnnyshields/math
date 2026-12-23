/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.EmbeddedInverse
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Replacing one column flag of a board

If two boards have the same row flags and column flags that agree except at one slot, their
embedded negative inverses differ by a rank-one matrix.  The inverse of the raw submatrix changes
by \(-V_1u\,(e_{j^*}^{\mathsf T}V_0)\), where \(u\) is the difference of the two raw columns at the
slot, and the output coordinate of the slot moves from the old flag to the new one.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {ι s K : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s] [CommRing K]

/-- Inverses of two raw submatrices that differ in one column. -/
theorem inverse_column_replace (H : Matrix ι ι K) (r c0 c1 : s ↪ ι) (js : s)
    (hrest : ∀ j, j ≠ js → c1 j = c0 j) (V0 V1 : Matrix s s K)
    (h0 : H.submatrix r c0 * V0 = 1) (h1 : V1 * H.submatrix r c1 = 1) :
    let u : s → K := fun i => H (r i) (c1 js) - H (r i) (c0 js)
    V1 - V0 = -Matrix.vecMulVec (V1 *ᵥ u) (Pi.single js 1 ᵥ* V0) := by
  intro u
  have hM : H.submatrix r c1 = H.submatrix r c0 + Matrix.vecMulVec u (Pi.single js 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, u,
      Pi.single_apply]
    by_cases hj : j = js
    · subst hj; simp
    · simp [hj, hrest j hj]
  have : V1 - V0 = V1 * (H.submatrix r c0 - H.submatrix r c1) * V0 := by
    have e : V1 * (H.submatrix r c0 - H.submatrix r c1) * V0 =
        V1 * (H.submatrix r c0 * V0) - (V1 * H.submatrix r c1) * V0 := by noncomm_ring
    rw [e, h0, h1, Matrix.mul_one, Matrix.one_mul]
  rw [this, hM, sub_add_cancel_left, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul]

/-- The entries of the embedded negative inverse. -/
theorem embeddedNegativeInverse_entry (r c : s ↪ ι) (V : Matrix s s K) (a b : ι) :
    embeddedNegativeInverse r c V a b =
      -∑ j, ∑ i, (if c j = a then 1 else 0) * V j i * (if r i = b then 1 else 0) := by
  classical
  change (-(((1 : Matrix ι ι K).submatrix c id)ᵀ * V * (1 : Matrix ι ι K).submatrix r id)) a b = _
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id, Matrix.one_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]

/-- **Replacing one column flag changes the embedded negative inverse by a rank-one matrix.** -/
theorem embedded_column_replace (H : Matrix ι ι K) (r c0 c1 : s ↪ ι) (js : s)
    (hrest : ∀ j, j ≠ js → c1 j = c0 j) (V0 V1 : Matrix s s K)
    (h0 : H.submatrix r c0 * V0 = 1) (h1 : V1 * H.submatrix r c1 = 1) :
    let u : s → K := fun i => H (r i) (c1 js) - H (r i) (c0 js)
    embeddedNegativeInverse r c1 V1 - embeddedNegativeInverse r c0 V0 =
      Matrix.vecMulVec
        (fun a => (∑ j, (if c1 j = a then 1 else 0) * (V1 *ᵥ u) j) -
          (if c1 js = a then 1 else 0) + (if c0 js = a then 1 else 0))
        (fun b => ∑ i, (if r i = b then 1 else 0) * V0 js i) := by
  intro u
  have hA := inverse_column_replace H r c0 c1 js hrest V0 V1 h0 h1
  have hV : ∀ j i, V1 j i = V0 j i - (V1 *ᵥ u) j * V0 js i := by
    intro j i
    have := congrFun (congrFun hA j) i
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.vecMulVec_apply, Matrix.vecMul,
      dotProduct, Pi.single_apply] at this
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    linear_combination this
  ext a b
  rw [Matrix.sub_apply, embeddedNegativeInverse_entry, embeddedNegativeInverse_entry,
    Matrix.vecMulVec_apply]
  have hterm : ∀ j i,
      -((if c1 j = a then (1 : K) else 0) * V1 j i * (if r i = b then 1 else 0)) -
        -((if c0 j = a then (1 : K) else 0) * V0 j i * (if r i = b then 1 else 0)) =
      (if r i = b then 1 else 0) * V0 js i *
        ((if c1 j = a then 1 else 0) * (V1 *ᵥ u) j -
          (if j = js then (if c1 js = a then 1 else 0) - (if c0 js = a then 1 else 0) else 0)) := by
    intro j i
    rw [hV j i]
    by_cases hj : j = js
    · subst hj; simp only [if_true]; ring
    · rw [hrest j hj]; simp only [hj, if_false]; ring
  have e : (-∑ j, ∑ i, (if c1 j = a then (1 : K) else 0) * V1 j i * (if r i = b then 1 else 0)) -
      (-∑ j, ∑ i, (if c0 j = a then (1 : K) else 0) * V0 j i * (if r i = b then 1 else 0)) =
      ∑ j, ∑ i, (-((if c1 j = a then (1 : K) else 0) * V1 j i * (if r i = b then 1 else 0)) -
        -((if c0 j = a then (1 : K) else 0) * V0 j i * (if r i = b then 1 else 0))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [e]
  simp only [hterm]
  have e2 : ∀ j, ∑ i, (if r i = b then (1 : K) else 0) * V0 js i *
      ((if c1 j = a then 1 else 0) * (V1 *ᵥ u) j -
        (if j = js then (if c1 js = a then 1 else 0) - (if c0 js = a then 1 else 0) else 0)) =
      (∑ i, (if r i = b then 1 else 0) * V0 js i) *
      ((if c1 j = a then 1 else 0) * (V1 *ᵥ u) j -
        (if j = js then (if c1 js = a then 1 else 0) - (if c0 js = a then 1 else 0) else 0)) := by
    intro j
    rw [Finset.sum_mul]
  simp only [e2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

/-- The action of the embedded negative inverse. -/
theorem embeddedNegativeInverse_mulVec (r c : s ↪ ι) (V : Matrix s s K) (x : ι → K) (a : ι) :
    (embeddedNegativeInverse r c V *ᵥ x) a =
      -∑ j, (if c j = a then 1 else 0) * (V *ᵥ (x ∘ r)) j := by
  classical
  change (-(((1 : Matrix ι ι K).submatrix c id)ᵀ * V * (1 : Matrix ι ι K).submatrix r id) *ᵥ x) a
    = _
  rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  have hx : ((1 : Matrix ι ι K).submatrix r id *ᵥ x) = x ∘ r := by
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hx]
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- A function supported on the column flags: its sum is the sum over the slots. -/
theorem sum_over_flags (c : s ↪ ι) (f : ι → K) (hf : ∀ a, a ∉ Set.range c → f a = 0) :
    ∑ a, f a = ∑ j, f (c j) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image c))]
  · rw [Finset.sum_image (fun a _ b _ h => c.injective h)]
  · intro a _ ha
    exact hf a fun ⟨j, hj⟩ => ha (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)

theorem mulVec_inc (H : Matrix ι ι K) (c : s ↪ ι) (w : s → K) (ρ : ι) :
    (H *ᵥ fun a => ∑ j, (if c j = a then (1 : K) else 0) * w j) ρ = ∑ j, H ρ (c j) * w j := by
  classical
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_left_comm]

theorem mulVec_ind (H : Matrix ι ι K) (b ρ : ι) :
    (H *ᵥ fun a => if b = a then (1 : K) else 0) ρ = H ρ b := by
  classical
  simp [Matrix.mulVec, dotProduct]

/-- **The replacement vector is the creation column of the board with the replaced flag.**
If position \(z_0\) is a column flag of the first board only (at the slot `js`), the left vector of
the rank-one difference is \(e_{z_0}+E_1He_{z_0}\). -/
theorem column_replace_vector_eq_creation (H : Matrix ι ι K) (r c0 c1 : s ↪ ι) (js : s) (z0 : ι)
    (hrest : ∀ j, j ≠ js → c1 j = c0 j) (hc0 : c0 js = z0) (hz : ∀ j, c1 j ≠ z0)
    (V1 : Matrix s s K) (h1 : V1 * H.submatrix r c1 = 1) :
    let u : s → K := fun i => H (r i) (c1 js) - H (r i) (c0 js)
    (fun a => (∑ j, (if c1 j = a then 1 else 0) * (V1 *ᵥ u) j) -
        (if c1 js = a then 1 else 0) + (if c0 js = a then 1 else 0)) =
      fun a => (Pi.single z0 1 : ι → K) a +
        (embeddedNegativeInverse r c1 V1 *ᵥ (H *ᵥ (Pi.single z0 1 : ι → K))) a := by
  classical
  intro u
  have hM1V1 : H.submatrix r c1 * V1 = 1 := mul_eq_one_comm.mp h1
  set L : ι → K := fun a => (∑ j, (if c1 j = a then 1 else 0) * (V1 *ᵥ u) j) -
        (if c1 js = a then 1 else 0) + (if c0 js = a then 1 else 0) with hL
  set x : ι → K := H *ᵥ (Pi.single z0 1 : ι → K) with hx
  set g : ι → K := fun a => (Pi.single z0 1 : ι → K) a +
        (embeddedNegativeInverse r c1 V1 *ᵥ x) a with hg
  have hLdec : L = ((fun a => ∑ j, (if c1 j = a then (1 : K) else 0) * (V1 *ᵥ u) j) -
      fun a => if c1 js = a then (1 : K) else 0) + fun a => if c0 js = a then (1 : K) else 0 := by
    funext a; rfl
  have hHL : ∀ i, (H *ᵥ L) (r i) = 0 := by
    intro i
    rw [hLdec, Matrix.mulVec_add, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [mulVec_inc, mulVec_ind, mulVec_ind]
    have e2 : ∑ j, H (r i) (c1 j) * (V1 *ᵥ u) j = u i := by
      have := congrFun (show H.submatrix r c1 *ᵥ (V1 *ᵥ u) = u by
        rw [Matrix.mulVec_mulVec, hM1V1, Matrix.one_mulVec]) i
      simpa [Matrix.mulVec, dotProduct] using this
    rw [e2]; simp only [u]; ring
  have hEx : embeddedNegativeInverse r c1 V1 *ᵥ x =
      -(fun a => ∑ j, (if c1 j = a then (1 : K) else 0) * (V1 *ᵥ (x ∘ r)) j) := by
    funext a
    rw [embeddedNegativeInverse_mulVec]; rfl
  have hHg : ∀ i, (H *ᵥ g) (r i) = 0 := by
    intro i
    have hgdec : g = (fun a => (Pi.single z0 1 : ι → K) a) +
        (embeddedNegativeInverse r c1 V1 *ᵥ x) := by funext a; rfl
    rw [hgdec, Matrix.mulVec_add, hEx, Matrix.mulVec_neg]
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [mulVec_inc]
    have e2 : ∑ j, H (r i) (c1 j) * (V1 *ᵥ (x ∘ r)) j = x (r i) := by
      have := congrFun (show H.submatrix r c1 *ᵥ (V1 *ᵥ (x ∘ r)) = x ∘ r by
        rw [Matrix.mulVec_mulVec, hM1V1, Matrix.one_mulVec]) i
      simpa [Matrix.mulVec, dotProduct] using this
    rw [e2]
    have : (H *ᵥ fun a => (Pi.single z0 1 : ι → K) a) (r i) = x (r i) := rfl
    rw [this]; ring
  set y : ι → K := fun a => g a - L a with hy
  have hoff : ∀ a, a ∉ Set.range c1 → y a = 0 := by
    intro a ha
    have hnone : ∀ j, (if c1 j = a then (1 : K) else 0) = 0 := fun j =>
      if_neg fun h => ha ⟨j, h⟩
    have hga : g a = (Pi.single z0 1 : ι → K) a := by
      simp only [hg]
      rw [embeddedNegativeInverse_mulVec]
      simp [hnone]
    have hLa : L a = (if c0 js = a then 1 else 0) := by
      simp only [hL]
      have : (if c1 js = a then (1 : K) else 0) = 0 := hnone js
      simp [hnone, this]
    simp only [hy, hga, hLa, hc0, Pi.single_apply]
    by_cases haz : a = z0
    · subst haz; simp
    · simp [haz, Ne.symm haz]
  have hHy : ∀ i, ∑ j, H (r i) (c1 j) * y (c1 j) = 0 := by
    intro i
    have h := hHg i
    have h' := hHL i
    have hsplit : (H *ᵥ y) (r i) = (H *ᵥ g) (r i) - (H *ᵥ L) (r i) := by
      simp only [Matrix.mulVec, dotProduct, hy, mul_sub, Finset.sum_sub_distrib]
    rw [h, h', sub_zero] at hsplit
    have hs := sum_over_flags c1 (fun a => H (r i) a * y a)
      (fun a ha => by rw [hoff a ha, mul_zero])
    simp only [Matrix.mulVec, dotProduct] at hsplit
    rw [← hs]; exact hsplit
  have hyc : (fun j => y (c1 j)) = 0 := by
    have hm : H.submatrix r c1 *ᵥ (fun j => y (c1 j)) = 0 := by
      funext i
      simpa [Matrix.mulVec, dotProduct] using hHy i
    calc (fun j => y (c1 j)) = (V1 * H.submatrix r c1) *ᵥ (fun j => y (c1 j)) := by
          rw [h1, Matrix.one_mulVec]
      _ = V1 *ᵥ (H.submatrix r c1 *ᵥ (fun j => y (c1 j))) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hm, Matrix.mulVec_zero]
  funext a
  by_cases ha : a ∈ Set.range c1
  · obtain ⟨j, rfl⟩ := ha
    have := congrFun hyc j
    simp only [hy, Pi.zero_apply] at this
    exact (sub_eq_zero.mp this).symm
  · exact (sub_eq_zero.mp (hoff a ha)).symm

/-- **Uniqueness of the creation column.**  A vector with value one at \(z_0\), supported on the
column flags and \(z_0\), and killed by \(H\) on every row flag, is the creation column
\(e_{z_0}+E\,H e_{z_0}\) of the board. -/
theorem creation_column_unique (H : Matrix ι ι K) (r c : s ↪ ι) (z0 : ι)
    (hz : ∀ j, c j ≠ z0) (V : Matrix s s K) (h1 : V * H.submatrix r c = 1)
    (y : ι → K) (hy0 : y z0 = 1) (hsupp : ∀ a, a ∉ Set.range c → a ≠ z0 → y a = 0)
    (hrows : ∀ i, (H *ᵥ y) (r i) = 0) :
    y = fun a => (Pi.single z0 1 : ι → K) a +
        (embeddedNegativeInverse r c V *ᵥ (H *ᵥ (Pi.single z0 1 : ι → K))) a := by
  classical
  have hMV : H.submatrix r c * V = 1 := mul_eq_one_comm.mp h1
  set x : ι → K := H *ᵥ (Pi.single z0 1 : ι → K) with hx
  set g : ι → K := fun a => (Pi.single z0 1 : ι → K) a +
        (embeddedNegativeInverse r c V *ᵥ x) a with hg
  have hEx : embeddedNegativeInverse r c V *ᵥ x =
      -(fun a => ∑ j, (if c j = a then (1 : K) else 0) * (V *ᵥ (x ∘ r)) j) := by
    funext a
    rw [embeddedNegativeInverse_mulVec]; rfl
  have hHg : ∀ i, (H *ᵥ g) (r i) = 0 := by
    intro i
    have hgdec : g = (fun a => (Pi.single z0 1 : ι → K) a) +
        (embeddedNegativeInverse r c V *ᵥ x) := by funext a; rfl
    rw [hgdec, Matrix.mulVec_add, hEx, Matrix.mulVec_neg]
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [mulVec_inc]
    have e2 : ∑ j, H (r i) (c j) * (V *ᵥ (x ∘ r)) j = x (r i) := by
      have := congrFun (show H.submatrix r c *ᵥ (V *ᵥ (x ∘ r)) = x ∘ r by
        rw [Matrix.mulVec_mulVec, hMV, Matrix.one_mulVec]) i
      simpa [Matrix.mulVec, dotProduct] using this
    rw [e2]
    have : (H *ᵥ fun a => (Pi.single z0 1 : ι → K) a) (r i) = x (r i) := rfl
    rw [this]; ring
  set d : ι → K := fun a => y a - g a with hd
  have hoff : ∀ a, a ∉ Set.range c → d a = 0 := by
    intro a ha
    have hnone : ∀ j, (if c j = a then (1 : K) else 0) = 0 := fun j =>
      if_neg fun h => ha ⟨j, h⟩
    have hga : g a = (Pi.single z0 1 : ι → K) a := by
      simp only [hg]
      rw [embeddedNegativeInverse_mulVec]
      simp [hnone]
    by_cases haz : a = z0
    · subst haz; simp [hd, hga, hy0]
    · simp [hd, hga, hsupp a ha haz, Pi.single_apply, haz]
  have hHd : ∀ i, ∑ j, H (r i) (c j) * d (c j) = 0 := by
    intro i
    have hsplit : (H *ᵥ d) (r i) = (H *ᵥ y) (r i) - (H *ᵥ g) (r i) := by
      simp only [Matrix.mulVec, dotProduct, hd, mul_sub, Finset.sum_sub_distrib]
    rw [hrows i, hHg i, sub_zero] at hsplit
    have hs := sum_over_flags c (fun a => H (r i) a * d a)
      (fun a ha => by rw [hoff a ha, mul_zero])
    simp only [Matrix.mulVec, dotProduct] at hsplit
    rw [← hs]; exact hsplit
  have hdc : (fun j => d (c j)) = 0 := by
    have hm : H.submatrix r c *ᵥ (fun j => d (c j)) = 0 := by
      funext i
      simpa [Matrix.mulVec, dotProduct] using hHd i
    calc (fun j => d (c j)) = (V * H.submatrix r c) *ᵥ (fun j => d (c j)) := by
          rw [h1, Matrix.one_mulVec]
      _ = V *ᵥ (H.submatrix r c *ᵥ (fun j => d (c j))) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hm, Matrix.mulVec_zero]
  funext a
  by_cases ha : a ∈ Set.range c
  · obtain ⟨j, rfl⟩ := ha
    have := congrFun hdc j
    simp only [hd, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  · exact sub_eq_zero.mp (hoff a ha)

/-- The gauge-normalized difference of two boards whose column flags agree except at one slot is
rank one, with left vector the pushed-forward \(L\) and right vector the row \(\rho\) normalized
by the gauge. -/
theorem normalized_column_replace {n : ℕ} (G : (Matrix (Fin n) (Fin n) K)ˣ)
    (H : Matrix (Fin n) (Fin n) K) (r c0 c1 : s ↪ Fin n) (js : s)
    (hrest : ∀ j, j ≠ js → c1 j = c0 j) (V0 V1 : Matrix s s K)
    (h0 : H.submatrix r c0 * V0 = 1) (h1 : V1 * H.submatrix r c1 = 1) :
    let u : s → K := fun i => H (r i) (c1 js) - H (r i) (c0 js)
    normalizedInverse G (embeddedNegativeInverse r c1 V1) -
        normalizedInverse G (embeddedNegativeInverse r c0 V0) =
      Matrix.vecMulVec
        ((↑G⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ
          fun a => (∑ j, (if c1 j = a then 1 else 0) * (V1 *ᵥ u) j) -
            (if c1 js = a then 1 else 0) + (if c0 js = a then 1 else 0))
        ((fun b => ∑ i, (if r i = b then 1 else 0) * V0 js i) ᵥ* (↑G : Matrix (Fin n) (Fin n) K)) := by
  intro u
  have h := embedded_column_replace H r c0 c1 js hrest V0 V1 h0 h1
  have e : normalizedInverse G (embeddedNegativeInverse r c1 V1) -
      normalizedInverse G (embeddedNegativeInverse r c0 V0) =
      normalizedInverse G (embeddedNegativeInverse r c1 V1 - embeddedNegativeInverse r c0 V0) := by
    simp only [normalizedInverse, Matrix.mul_sub, Matrix.sub_mul]
  rw [e, h]
  simp only [normalizedInverse, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  rfl

/-- **The e₀ form.**  If the position \(0\) is a column flag of the second board only, and the gauge
\(G\) has first column the creation column \(e_0+E_1He_0\) of the first board, the normalized
difference of the two boards has left vector \(e_0\): only the first output row changes. -/
theorem normalized_column_replace_e0 {w : ℕ} (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (H : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (r c0 c1 : s ↪ Fin (w + 1)) (js : s)
    (hrest : ∀ j, j ≠ js → c1 j = c0 j) (hc0 : c0 js = 0) (hz : ∀ j, c1 j ≠ 0)
    (V0 V1 : Matrix s s K) (h0 : H.submatrix r c0 * V0 = 1) (h1 : V1 * H.submatrix r c1 = 1)
    (hG : (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) K) *ᵥ (Pi.single 0 1 : Fin (w + 1) → K) =
      fun a => (Pi.single 0 1 : Fin (w + 1) → K) a +
        (embeddedNegativeInverse r c1 V1 *ᵥ (H *ᵥ (Pi.single 0 1 : Fin (w + 1) → K))) a) :
    normalizedInverse G (embeddedNegativeInverse r c1 V1) -
        normalizedInverse G (embeddedNegativeInverse r c0 V0) =
      Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → K)
        ((fun b => ∑ i, (if r i = b then 1 else 0) * V0 js i) ᵥ*
          (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) K)) := by
  have h := normalized_column_replace G H r c0 c1 js hrest V0 V1 h0 h1
  have hL := column_replace_vector_eq_creation H r c0 c1 js 0 hrest hc0 hz V1 h1
  simp only at h hL
  rw [h, hL, ← hG, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

end SkewRestorationBash
