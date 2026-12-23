/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailBlockInverse

/-!
# The middle block between two cuts

If a matrix is block lower triangular with square diagonal blocks at two nested cuts, the block
between the cuts of the inverse is the inverse of the block between the cuts.
-/

namespace SkewRestorationBash

open Matrix

namespace BlockInverse

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K]

theorem sum_ite_subtype {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (g : α → K) :
    ∑ a, (if P a then g a else 0) = ∑ x : {a // P a}, g x.val := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (by simp) g

theorem sum_three_split {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a, P a → Q a) (g : α → K) :
    ∑ a, g a = (∑ x : {a // P a}, g x.val) + (∑ x : {a // ¬ P a ∧ Q a}, g x.val) +
      ∑ x : {a // ¬ Q a}, g x.val := by
  classical
  rw [← sum_ite_subtype P, ← sum_ite_subtype (fun a => ¬ P a ∧ Q a), ← sum_ite_subtype (fun a => ¬ Q a),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : P a
  · have hq := hPQ a hp
    simp [hp, hq]
  · by_cases hq : Q a <;> simp [hp, hq]

theorem middle_block_inverse (M : Matrix ι κ K) (N : Matrix κ ι K) (h1 : M * N = 1)
    (h2 : N * M = 1) (pa pb : ι → Prop) (qa qb : κ → Prop)
    [DecidablePred pa] [DecidablePred pb] [DecidablePred qa] [DecidablePred qb]
    (hza : ∀ i j, pa i → ¬ qa j → M i j = 0)
    (hcarda : Fintype.card {i // pa i} = Fintype.card {j // qa j})
    (hzb : ∀ i j, pb i → ¬ qb j → M i j = 0)
    (hcardb : Fintype.card {i // pb i} = Fintype.card {j // qb j})
    (hpab : ∀ i, pa i → pb i) (hqab : ∀ j, qa j → qb j) :
    M.submatrix (fun i : {i // ¬ pa i ∧ pb i} => i.val) (fun j : {j // ¬ qa j ∧ qb j} => j.val) *
        N.submatrix (fun j : {j // ¬ qa j ∧ qb j} => j.val)
          (fun i : {i // ¬ pa i ∧ pb i} => i.val) = 1 ∧
      N.submatrix (fun j : {j // ¬ qa j ∧ qb j} => j.val)
          (fun i : {i // ¬ pa i ∧ pb i} => i.val) *
        M.submatrix (fun i : {i // ¬ pa i ∧ pb i} => i.val)
          (fun j : {j // ¬ qa j ∧ qb j} => j.val) = 1 := by
  classical
  have hNa := inverse_zero_block M N h1 h2 pa qa hza hcarda
  have hNb := inverse_zero_block M N h1 h2 pb qb hzb hcardb
  constructor
  · ext r r'
    have h := congrFun (congrFun h1 r.val) r'.val
    simp only [Matrix.mul_apply, Matrix.submatrix_apply] at h ⊢
    rw [sum_three_split qa qb hqab] at h
    have e1 : ∑ x : {j // qa j}, M r.val x.val * N x.val r'.val = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hNa x.val r'.val x.property r'.property.1, mul_zero]
    have e3 : ∑ x : {j // ¬ qb j}, M r.val x.val * N x.val r'.val = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzb r.val x.val r.property.2 x.property, zero_mul]
    rw [e1, e3, zero_add, add_zero] at h
    rw [h]
    simp only [Matrix.one_apply, Subtype.ext_iff]
  · ext c c'
    have h := congrFun (congrFun h2 c.val) c'.val
    simp only [Matrix.mul_apply, Matrix.submatrix_apply] at h ⊢
    rw [sum_three_split pa pb hpab] at h
    have e1 : ∑ x : {i // pa i}, N c.val x.val * M x.val c'.val = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hza x.val c'.val x.property c'.property.1, mul_zero]
    have e3 : ∑ x : {i // ¬ pb i}, N c.val x.val * M x.val c'.val = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hNb c.val x.val c.property.2 x.property, zero_mul]
    rw [e1, e3, zero_add, add_zero] at h
    rw [h]
    simp only [Matrix.one_apply, Subtype.ext_iff]

end BlockInverse

end SkewRestorationBash
