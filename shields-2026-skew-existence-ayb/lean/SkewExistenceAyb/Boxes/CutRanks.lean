/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# The flag ranks of the individual kernel

`eq:flag-count`: the rank of the rows `0, …, i` of `[C_A]_{x,j}` on the columns `j ≥ k`,
`k ∈ {i, i + 1}`, counts the inputs through `i` minus the tests below `k` (`flag_count`).  Hence
the letters of the words are differences of these ranks (`wordY_eq_rank`, `wordX_eq_rank`), and a
position all of whose crossing entries vanish is a cut (`cut_of_zero`).  `rk` is the rank of a
block of an arbitrary array; it is unchanged by a translation and by rows and columns that carry
zero, and a new first row raises it by `0` or `1`, monotonically.
-/

namespace SkewExistenceAyb.Boxes

open Finset Matrix Module Submodule SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

/-! ## Ranks of blocks -/

/-- The row `x` of an array, on the columns `[t, β]`. -/
noncomputable def rowv (κ : ℕ → ℕ → HField) (t β x : ℕ) : ℕ → HField :=
  fun j => if t ≤ j ∧ j ≤ β then κ x j else 0

/-- The rows `[α, i]` on the columns `[t, β]`. -/
noncomputable def rowSpan (κ : ℕ → ℕ → HField) (α i t β : ℕ) : Submodule HField (ℕ → HField) :=
  span HField (rowv κ t β '' Set.Icc α i)

/-- The rank of the block `[α, i] × [t, β]`. -/
noncomputable def rk (κ : ℕ → ℕ → HField) (α i t β : ℕ) : ℕ := finrank HField (rowSpan κ α i t β)

variable {κ : ℕ → ℕ → HField} {α i t β : ℕ}

instance : Module.Finite HField (rowSpan κ α i t β) :=
  Module.Finite.span_of_finite HField ((Set.finite_Icc α i).image _)

/-- A translation of the block does not change its rank. -/
theorem rk_translate {d : ℕ}
    (e : ∀ x j, α ≤ x → x ≤ i → t ≤ j → j ≤ β → κ x j = κ (x + d) (j + d)) :
    rk κ (α + d) (i + d) (t + d) (β + d) = rk κ α i t β := by
  let E : (ℕ → HField) →ₗ[HField] (ℕ → HField) :=
    { toFun := fun f j => if d ≤ j then f (j - d) else 0
      map_add' := fun f g => by
        funext j
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a f => by
        funext j
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  have inj : Function.Injective E := fun f g h => by
    funext j
    have := congrFun h (j + d)
    simpa only [E, LinearMap.coe_mk, AddHom.coe_mk, Nat.le_add_left, ite_true,
      Nat.add_sub_cancel] using this
  have row : ∀ x, α ≤ x → x ≤ i → rowv κ (t + d) (β + d) (x + d) = E (rowv κ t β x) := by
    intro x x1 x2
    funext j
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, rowv]
    by_cases dj : d ≤ j
    swap
    · rw [ite_eq_right dj, ite_eq_right (by omega : ¬(t + d ≤ j ∧ j ≤ β + d))]
    rw [ite_eq_left dj]
    by_cases p : t ≤ j - d ∧ j - d ≤ β
    · rw [ite_eq_left p, ite_eq_left (by omega : t + d ≤ j ∧ j ≤ β + d),
        e x (j - d) x1 x2 p.1 p.2, Nat.sub_add_cancel dj]
    · rw [ite_eq_right p, ite_eq_right (by omega : ¬(t + d ≤ j ∧ j ≤ β + d))]
  have img : rowSpan κ (α + d) (i + d) (t + d) (β + d) = (rowSpan κ α i t β).map E := by
    unfold rowSpan
    rw [map_span, ← Set.image_comp]
    congr 1
    ext f
    constructor
    · rintro ⟨x, ⟨x1, x2⟩, rfl⟩
      refine ⟨x - d, ⟨by omega, by omega⟩, ?_⟩
      rw [Function.comp_apply, ← row (x - d) (by omega) (by omega),
        Nat.sub_add_cancel (by omega : d ≤ x)]
    · rintro ⟨x, ⟨x1, x2⟩, rfl⟩
      exact ⟨x + d, ⟨by omega, by omega⟩, row x x1 x2⟩
  unfold rk
  rw [img]
  exact (equivMapOfInjective E inj _).finrank_eq.symm

/-- Rows and columns carrying zero do not count. -/
theorem rk_block {N : ℕ} (αt : α ≤ t) (iβ : i ≤ β) (βN : β ≤ N)
    (low : ∀ x j, x < α → α ≤ j → j ≤ N → κ x j = 0)
    (high : ∀ x j, x ≤ β → β < j → j ≤ N → κ x j = 0) :
    rk κ 0 i t N = rk κ α i t β := by
  have row : ∀ x ≤ i, rowv κ t N x = rowv κ t β x := by
    intro x xi
    funext j
    unfold rowv
    by_cases p : t ≤ j ∧ j ≤ β
    · rw [ite_eq_left p, ite_eq_left ⟨p.1, p.2.trans βN⟩]
    rw [ite_eq_right p]
    split_ifs with q
    · exact high x j (by omega) (by omega) q.2
    · rfl
  have zero : ∀ x, x < α → rowv κ t N x = 0 := by
    intro x xα
    funext j
    unfold rowv
    split_ifs with q
    · exact low x j xα (by omega) q.2
    · rfl
  have e : rowSpan κ 0 i t N = rowSpan κ α i t β := by
    unfold rowSpan
    refine le_antisymm (span_le.2 ?_) (span_mono ?_)
    · rintro f ⟨x, ⟨-, xi⟩, rfl⟩
      rcases lt_or_ge x α with p | p
      · rw [zero x p]
        exact zero_mem _
      rw [row x xi]
      exact subset_span ⟨x, ⟨p, xi⟩, rfl⟩
    · rintro f ⟨x, ⟨x1, xi⟩, rfl⟩
      exact ⟨x, ⟨Nat.zero_le _, xi⟩, row x xi⟩
  unfold rk
  rw [e]

/-- Whether a new first row raises the rank. -/
noncomputable def jump (κ : ℕ → ℕ → HField) (α i t β : ℕ) : ℕ := by
  classical exact if rowv κ t β α ∈ rowSpan κ (α + 1) i t β then 0 else 1

theorem rk_first_row (αi : α ≤ i) : rk κ α i t β = rk κ (α + 1) i t β + jump κ α i t β := by
  classical
  have e : rowSpan κ α i t β = rowSpan κ (α + 1) i t β ⊔ span HField {rowv κ t β α} := by
    unfold rowSpan
    rw [← span_union]
    congr 1
    ext f
    constructor
    · rintro ⟨x, ⟨x1, x2⟩, rfl⟩
      rcases x1.lt_or_eq with p | p
      · exact Or.inl ⟨x, ⟨p, x2⟩, rfl⟩
      · exact Or.inr (by rw [p]; rfl)
    · rintro (⟨x, ⟨x1, x2⟩, rfl⟩ | h)
      · exact ⟨x, ⟨by omega, x2⟩, rfl⟩
      · rw [Set.mem_singleton_iff] at h
        exact ⟨α, ⟨le_rfl, αi⟩, h.symm⟩
  unfold rk jump
  rw [e]
  split_ifs with m
  · rw [sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 m)]
    rfl
  · have : (span HField {rowv κ t β α}) ⊓ rowSpan κ (α + 1) i t β = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 h1
      rcases eq_or_ne a 0 with a0 | a0
      · simp [a0]
      exact absurd (by simpa [smul_smul, inv_mul_cancel₀ a0] using smul_mem _ a⁻¹ h2) m
    have s := finrank_sup_add_finrank_inf_eq (rowSpan κ (α + 1) i t β)
      (span HField {rowv κ t β α})
    have v0 : rowv κ t β α ≠ 0 := fun z => m (z ▸ zero_mem _)
    rw [inf_comm, this, finrank_bot, finrank_span_singleton v0, Nat.add_zero] at s
    exact s

/-- The jump decreases with more rows and fewer columns. -/
theorem jump_anti {i' t' : ℕ} (ii : i ≤ i') (tt : t ≤ t') :
    jump κ α i' t' β ≤ jump κ α i t β := by
  classical
  unfold jump
  by_cases h2 : rowv κ t β α ∈ rowSpan κ (α + 1) i t β
  swap
  · rw [ite_eq_right h2]
    split_ifs <;> omega
  rw [ite_eq_left h2, ite_eq_left]
  let π : (ℕ → HField) →ₗ[HField] (ℕ → HField) :=
    { toFun := fun f j => if t' ≤ j then f j else 0
      map_add' := fun f g => by
        funext j
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a f => by
        funext j
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  have row : ∀ x, π (rowv κ t β x) = rowv κ t' β x := by
    intro x
    funext j
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, rowv]
    by_cases p : t' ≤ j
    · rw [ite_eq_left p]
      by_cases q : j ≤ β
      · rw [ite_eq_left ⟨tt.trans p, q⟩, ite_eq_left ⟨p, q⟩]
      · rw [ite_eq_right fun h => q h.2, ite_eq_right fun h => q h.2]
    · rw [ite_eq_right p, ite_eq_right fun h => p h.1]
  have le : (rowSpan κ (α + 1) i t β).map π ≤ rowSpan κ (α + 1) i' t' β := by
    unfold rowSpan
    rw [map_span, span_le]
    rintro f ⟨g, ⟨x, ⟨x1, x2⟩, rfl⟩, rfl⟩
    exact subset_span ⟨x, ⟨x1, x2.trans ii⟩, (row x).symm⟩
  have := le (Submodule.mem_map_of_mem (f := π) h2)
  rwa [row] at this

theorem rk_zero (z : ∀ x j, x ≤ i → t ≤ j → j ≤ β → κ x j = 0) : rk κ α i t β = 0 := by
  have e : rowSpan κ α i t β = ⊥ := by
    unfold rowSpan
    rw [span_eq_bot]
    rintro f ⟨x, ⟨-, xi⟩, rfl⟩
    funext j
    unfold rowv
    split_ifs with q
    · exact z x j xi q.1 q.2
    · rfl
  unfold rk
  rw [e, finrank_bot]

theorem rk_eq_rank (N : ℕ) :
    rk κ 0 i t N = (Matrix.of fun (a : Fin (i + 1)) (b : Fin (N + 1 - t)) =>
      κ a (t + b)).rank := by
  set M := Matrix.of fun (a : Fin (i + 1)) (b : Fin (N + 1 - t)) => κ a (t + b) with hM
  let E : (Fin (N + 1 - t) → HField) →ₗ[HField] (ℕ → HField) :=
    { toFun := fun f j => if h : t ≤ j ∧ j ≤ N then f ⟨j - t, by omega⟩ else 0
      map_add' := fun f g => by
        funext j
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a f => by
        funext j
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  have inj : Function.Injective E := fun f g h => by
    funext ⟨b, hb⟩
    have := congrFun h (t + b)
    simpa only [E, LinearMap.coe_mk, AddHom.coe_mk,
      dite_eq_left (show t ≤ t + b ∧ t + b ≤ N by omega),
      Nat.add_sub_cancel_left] using this
  have row : ∀ a : Fin (i + 1), E (M.row a) = rowv κ t N a := by
    intro a
    funext j
    simp only [E, LinearMap.coe_mk, AddHom.coe_mk, rowv]
    split_ifs with p
    · change κ a (t + (j - t)) = κ a j
      rw [Nat.add_sub_cancel' p.1]
    · rfl
  have img : rowSpan κ 0 i t N = (span HField (Set.range M.row)).map E := by
    unfold rowSpan
    rw [map_span, ← Set.range_comp]
    congr 1
    ext f
    constructor
    · rintro ⟨x, ⟨-, x2⟩, rfl⟩
      exact ⟨⟨x, by omega⟩, row ⟨x, by omega⟩⟩
    · rintro ⟨a, rfl⟩
      have := a.isLt
      exact ⟨a, ⟨Nat.zero_le _, by omega⟩, (row a).symm⟩
  rw [rank_eq_finrank_span_row]
  unfold rk
  rw [img]
  exact (equivMapOfInjective E inj _).finrank_eq.symm

/-! ## The count of the flags -/

variable {A : Diagram} {N : ℕ}

/-- The individual entry `[C_A]_{x,j}`. -/
noncomputable def kap (hA : IsConnectedSkew A) (hN : span A = N) (x j : ℕ) : HField :=
  SkewExistenceAyb.ent (cM hA hN) x (N - j)

/-- The inputs through `i`. -/
def inputsTo (A : Diagram) (i : ℕ) : Finset ℕ :=
  (range (i + 1)).filter fun y => y ∈ boundaryY A ∧ y ≠ 0

/-- The tests below `k`. -/
def testsBelow (A : Diagram) (N k : ℕ) : Finset ℕ :=
  (range k).filter fun x => x ∈ boundaryX A ∧ x ≠ N

/-- The kernel block has the rank of the block of the proper inverse. -/
theorem rk_kap (hA : IsConnectedSkew A) (hN : span A = N) {i k : ℕ} (iN : i ≤ N) (kN : k ≤ N) :
    rk (kap hA hN) 0 i k N = (Matrix.of fun (a : Fin (i + 1)) (b : Fin (N + 1 - k)) =>
      lM hA hN ⟨a, by omega⟩ ⟨k + b, by omega⟩).rank := by
  rw [rk_eq_rank]
  set K := Matrix.of fun (a : Fin (i + 1)) (b : Fin (N + 1 - k)) => kap hA hN a (k + b) with hK
  set E := Matrix.of fun (a : Fin (i + 1)) (b : Fin (N + 1 - k)) =>
    lM hA hN ⟨a, by omega⟩ ⟨k + b, by omega⟩ with hE
  set hA' := isConnectedSkew_rotate hA with hrot
  -- `L = -M_U C M_{U*}` on the whole square
  set Kf : Matrix (Fin (N + 1)) (Fin (N + 1)) HField :=
    (cM hA hN).submatrix id Fin.rev with hKf
  have L : lM hA hN = -(toep N (uS hA) * Kf * toep N (uS hA')) := by
    have c : Kf = -(toep N (uS hA)⁻¹ * lM hA hN * toep N (uS hA')⁻¹) := by
      rw [hKf, cM_eq hA hN]
      ext a b
      simp only [Matrix.neg_apply, submatrix_apply, id_eq, Fin.rev_rev]
    have i1 : toep N (uS hA) * toep N (uS hA)⁻¹ = 1 := by
      rw [toep_mul, uS_mul_inv, toep_one]
    have i2 : toep N (uS hA')⁻¹ * toep N (uS hA') = 1 := by
      rw [toep_mul, mul_comm, uS_mul_inv, toep_one]
    rw [c, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i1,
      Matrix.one_mul, Matrix.mul_assoc, i2, Matrix.mul_one]
  have kv : ∀ (x j : Fin (N + 1)), Kf x j = kap hA hN x j := by
    intro x j
    have := j.isLt
    rw [hKf, submatrix_apply, id_eq, kap, ent_of_lt _ x.isLt (by omega)]
    exact congrArg _ (Fin.ext (by simp only [Fin.val_rev]; omega))
  set P : Matrix (Fin (i + 1)) (Fin (i + 1)) HField :=
    Matrix.of fun a x => toep N (uS hA) ⟨a, by omega⟩ ⟨x, by omega⟩ with hP
  set Q : Matrix (Fin (N + 1 - k)) (Fin (N + 1 - k)) HField :=
    Matrix.of fun j b => toep N (uS hA') ⟨k + j, by omega⟩ ⟨k + b, by omega⟩ with hQ
  have EK : E = -(P * K * Q) := by
    ext a b
    have ai := a.isLt
    have bi := b.isLt
    rw [hE, of_apply, L, Matrix.neg_apply, Matrix.neg_apply, neg_inj, mul_apply]
    -- the columns below `k` carry nothing
    have col : ∑ j : Fin (N + 1), (toep N (uS hA) * Kf) ⟨a, by omega⟩ j
          * toep N (uS hA') j ⟨k + b, by omega⟩
        = ∑ j ∈ range (N + 1 - k), (∑ x ∈ range (i + 1),
            (if x ≤ (a : ℕ) then coeff (a - x) (uS hA) else 0) * kap hA hN x (k + j))
          * (if (b : ℕ) ≤ j then coeff (j - b) (uS hA') else 0) := by
      have inner : ∀ j : Fin (N + 1), (toep N (uS hA) * Kf) ⟨a, by omega⟩ j
          = ∑ x ∈ range (i + 1),
            (if x ≤ (a : ℕ) then coeff (a - x) (uS hA) else 0) * kap hA hN x j := by
        intro j
        rw [mul_apply]
        have : ∀ x : Fin (N + 1), toep N (uS hA) ⟨a, by omega⟩ x * Kf x j
            = (if (x : ℕ) ≤ a then coeff (a - x) (uS hA) else 0) * kap hA hN x j := by
          intro x
          rw [kv]
          rfl
        rw [sum_congr rfl fun x _ => this x, Fin.sum_univ_eq_sum_range
          (fun x => (if x ≤ (a : ℕ) then coeff (a - x) (uS hA) else 0) * kap hA hN x j),
          show range (N + 1) = range ((i + 1) + (N - i)) from congrArg range (by omega),
          sum_range_add]
        refine add_eq_left.2 (sum_eq_zero fun x _ => ?_)
        rw [ite_eq_right (by omega : ¬i + 1 + x ≤ (a : ℕ)), zero_mul]
      rw [sum_congr rfl fun j _ => by rw [inner j]]
      have v : ∀ j : Fin (N + 1), toep N (uS hA') j ⟨k + b, by omega⟩
          = if k + (b : ℕ) ≤ j then coeff (j - (k + b)) (uS hA') else 0 := fun j => rfl
      rw [sum_congr rfl fun j _ => by rw [v j], Fin.sum_univ_eq_sum_range
        (fun j => (∑ x ∈ range (i + 1),
            (if x ≤ (a : ℕ) then coeff (a - x) (uS hA) else 0) * kap hA hN x j)
          * (if k + (b : ℕ) ≤ j then coeff (j - (k + b)) (uS hA') else 0)),
        show range (N + 1) = range (k + (N + 1 - k)) from congrArg range (by omega), sum_range_add,
        sum_eq_zero (s := range k) (fun j hj => by
          rw [mem_range] at hj
          rw [ite_eq_right (by omega : ¬k + (b : ℕ) ≤ j), mul_zero]), zero_add]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      by_cases p : (b : ℕ) ≤ j
      · rw [ite_eq_left p, ite_eq_left (by omega : k + (b : ℕ) ≤ k + j),
          show k + j - (k + b) = j - b by omega]
      · rw [ite_eq_right p, ite_eq_right (by omega : ¬k + (b : ℕ) ≤ k + j)]
    rw [col, mul_apply, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [mul_apply, ← Fin.sum_univ_eq_sum_range]
      rfl
    · have q : Q j b = if k + (b : ℕ) ≤ k + j then coeff (k + j - (k + b)) (uS hA') else 0 := rfl
      rw [q]
      by_cases p : (b : ℕ) ≤ j
      · rw [ite_eq_left p, ite_eq_left (by omega : k + (b : ℕ) ≤ k + j),
          show k + (j : ℕ) - (k + b) = j - b by omega]
      · rw [ite_eq_right p, ite_eq_right (by omega : ¬k + (b : ℕ) ≤ k + j)]
  have detP : IsUnit P.det := by
    have low : P.BlockTriangular OrderDual.toDual := by
      intro x y xy
      exact ite_eq_right (show ¬(⟨y, by omega⟩ : Fin (N + 1)) ≤ ⟨x, by omega⟩ from
        not_le.2 (show x < y from xy))
    have diag : ∀ x, P x x = 1 := by
      intro x
      change (if _ ≤ _ then coeff _ (uS hA) else 0) = 1
      rw [ite_eq_left le_rfl, Nat.sub_self, uS, PowerSeries.coeff_mk, uA_zero]
    rw [det_of_isLowerTriangular P low, prod_congr rfl fun x _ => diag x, prod_const_one]
    exact isUnit_one
  have detQ : IsUnit Q.det := by
    have low : Q.BlockTriangular OrderDual.toDual := by
      intro x y xy
      refine ite_eq_right (show ¬(⟨k + (y : ℕ), by omega⟩ : Fin (N + 1)) ≤ ⟨k + x, by omega⟩ from
        not_le.2 ?_)
      change k + (x : ℕ) < k + (y : ℕ)
      have : x < y := xy
      omega
    have diag : ∀ x, Q x x = 1 := by
      intro x
      change (if _ ≤ _ then coeff _ (uS hA') else 0) = 1
      rw [ite_eq_left le_rfl, Nat.sub_self, uS, PowerSeries.coeff_mk, uA_zero]
    rw [det_of_isLowerTriangular Q low, prod_congr rfl fun x _ => diag x, prod_const_one]
    exact isUnit_one
  have neg : E.rank = (P * K * Q).rank := by
    have : E = (-1 : Matrix (Fin (i + 1)) (Fin (i + 1)) HField) * (P * K * Q) := by
      rw [EK, Matrix.neg_mul, Matrix.one_mul]
    rw [this]
    refine rank_mul_eq_right_of_isUnit_det _ _ ?_
    rw [det_neg, det_one, mul_one]
    exact (isUnit_one.neg).pow _
  rw [neg, rank_mul_eq_left_of_isUnit_det Q _ detQ, rank_mul_eq_right_of_isUnit_det P _ detP]

/-- **`eq:flag-count`**: the rank of the rows `[0, i]` on the columns `[k, N]`, `k ∈ {i, i + 1}`,
with the tests below `k`, counts the inputs through `i`. -/
theorem flag_count (hA : IsConnectedSkew A) (hN : span A = N) {i k : ℕ} (iN : i ≤ N) (kN : k ≤ N)
    (ik : k = i ∨ k = i + 1) :
    rk (kap hA hN) 0 i k N + (testsBelow A N k).card = (inputsTo A i).card := by
  rw [rk_kap hA hN iN kN]
  set E := Matrix.of fun (a : Fin (i + 1)) (b : Fin (N + 1 - k)) =>
    lM hA hN ⟨a, by omega⟩ ⟨k + b, by omega⟩ with hE
  have P := isProperInv_lM hA hN
  set L := lM hA hN with hL
  set S := inputsTo A i with defS
  set T := testsBelow A N k with defT
  have Sm : ∀ y ∈ S, y ≤ i ∧ y ∈ boundaryY A ∧ y ≠ 0 := by
    intro y hy
    rw [defS, inputsTo, mem_filter, mem_range] at hy
    exact ⟨by omega, hy.2⟩
  have Tm : ∀ x ∈ T, x < k ∧ x ∈ boundaryX A ∧ x ≠ N := by
    intro x hx
    rw [defT, testsBelow, mem_filter, mem_range] at hx
    exact hx
  set ιS : S → Fin (N + 1) := fun y => ⟨y.1, by have := (Sm y.1 y.2).1; omega⟩ with hιS
  set ιT : T → Fin (N + 1) := fun x => ⟨x.1, by have := (Tm x.1 x.2).1; omega⟩ with hιT
  set Q : Finset (Fin (N + 1)) :=
    univ.filter fun q => k ≤ q.val ∧ q.val ∈ boundaryX A ∧ q.val ≠ N with hQ
  have mQ : ∀ p : Fin (N + 1), p ∈ Q ↔ k ≤ p.val ∧ p.val ∈ boundaryX A ∧ p.val ≠ N := by
    intro p
    simp only [hQ, mem_filter, mem_univ, true_and]
  set H := toep N SkewExistenceAyb.hS with hH
  have H0 : ∀ x y : Fin (N + 1), x < y → H x y = 0 := by
    intro x y h
    exact ite_eq_right (not_le.2 h)
  set M1 : Matrix T S HField := Matrix.of fun x y => H (ιT x) (ιS y) with hM1
  set M2 : Matrix Q S HField := Matrix.of fun q y => H q.1 (ιS y) with hM2
  set E' : Matrix S Q HField := Matrix.of fun y q => L (ιS y) q.1 with hE'
  set X : Matrix S T HField := Matrix.of fun y x => L (ιS y) (ιT x) with hX
  -- a sum over all positions against a column of the proper inverse runs over the inputs in `S`
  have overS : ∀ (x : Fin (N + 1)), x.val ≤ i → ∀ q : Fin (N + 1),
      ∑ p, H x p * L p q = ∑ y : S, H x (ιS y) * L (ιS y) q := by
    intro x xi q
    have inj : Function.Injective ιS := fun a b h => Subtype.ext (by simpa [ιS] using h)
    rw [← sum_image (g := ιS) (f := fun p => H x p * L p q) (s := univ) inj.injOn]
    refine (sum_subset (subset_univ _) fun p _ np => ?_).symm
    by_contra nz
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 nz
    have inp := (P.support p q b).1
    have px : p ≤ x := by
      by_contra c
      exact a (H0 x p (not_le.1 c))
    refine np (mem_image.2 ⟨⟨p.val, ?_⟩, mem_univ _, Fin.ext rfl⟩)
    rw [defS, inputsTo, mem_filter, mem_range]
    exact ⟨by have : p.val ≤ x.val := px; omega, inp⟩
  -- and against a row of it over the tests in `T` and `Q`
  have overTQ : ∀ (y : Fin (N + 1)) (z : Fin (N + 1)),
      ∑ p, L y p * H p z = (∑ x : T, L y (ιT x) * H (ιT x) z) + ∑ q : Q, L y q.1 * H q.1 z := by
    intro y z
    have inj : Function.Injective ιT := fun a b h => Subtype.ext (by simpa [ιT] using h)
    have disj : Disjoint (univ.image ιT) Q := by
      rw [disjoint_left]
      intro p hp hq
      obtain ⟨x, -, rfl⟩ := mem_image.1 hp
      have := (Tm x.1 x.2).1
      exact absurd ((mQ _).1 hq).1 (not_le.2 this)
    rw [← sum_image (g := ιT) (f := fun p => L y p * H p z) (s := univ) inj.injOn,
      sum_coe_sort Q (fun p => L y p * H p z), ← sum_union disj]
    refine (sum_subset (subset_univ _) fun p _ np => ?_).symm
    by_contra nz
    obtain ⟨a, -⟩ := mul_ne_zero_iff.1 nz
    have tst := (P.support y p a).2
    refine np (mem_union.2 ?_)
    rcases lt_or_ge p.val k with c | c
    · refine Or.inl (mem_image.2 ⟨⟨p.val, ?_⟩, mem_univ _, Fin.ext rfl⟩)
      rw [defT, testsBelow, mem_filter, mem_range]
      exact ⟨c, tst⟩
    · exact Or.inr ((mQ p).2 ⟨c, tst⟩)
  have Ti : ∀ x : T, (ιT x).val ≤ i := fun x => by
    have := (Tm x.1 x.2).1
    change x.1 ≤ i
    omega
  have TB : ∀ x : T, (ιT x).val ∈ boundaryX A ∧ (ιT x).val ≠ N := fun x => (Tm x.1 x.2).2
  have SB : ∀ y : S, (ιS y).val ∈ boundaryY A ∧ (ιS y).val ≠ 0 := fun y => (Sm y.1 y.2).2
  have AE : M1 * E' = 0 := by
    ext x q
    have hq := (mQ q.1).1 q.2
    have r := P.right (ιT x) q.1 (TB x).1 (TB x).2 hq.2.1 hq.2.2
    rw [mul_apply, overS _ (Ti x), one_apply_ne] at r
    · rw [mul_apply, Matrix.zero_apply]
      exact r
    intro e
    have := congrArg Fin.val e
    have h1 := (Tm x.1 x.2).1
    change x.1 = q.1.val at this
    have := hq.1
    omega
  have AX : M1 * X = 1 := by
    ext x x'
    have r := P.right (ιT x) (ιT x') (TB x).1 (TB x).2 (TB x').1 (TB x').2
    rw [mul_apply, overS _ (Ti x)] at r
    rw [mul_apply]
    refine r.trans ?_
    rw [one_apply, one_apply]
    exact if_congr ⟨fun h => Subtype.ext (by simpa [ιT] using h), fun h => by rw [h]⟩ rfl rfl
  have I : X * M1 + E' * M2 = 1 := by
    ext y y'
    have r := P.left (ιS y) (ιS y') (SB y).1 (SB y).2 (SB y').1 (SB y').2
    rw [mul_apply, overTQ] at r
    rw [Matrix.add_apply, mul_apply, mul_apply]
    refine r.trans ?_
    rw [one_apply, one_apply]
    exact if_congr ⟨fun h => Subtype.ext (by simpa [ιS] using h), fun h => by rw [h]⟩ rfl rfl
  -- the rank of the block `S × Q`
  have rankM1 : M1.rank = T.card := by
    refine le_antisymm (by simpa using M1.rank_le_card_height) ?_
    have := rank_mul_le_left M1 X
    rw [AX, rank_one] at this
    simpa using this
  have upper : E'.rank + T.card ≤ S.card := by
    have := rank_add_rank_le_card_of_mul_eq_zero AE
    rw [rankM1, Fintype.card_coe] at this
    omega
  have lower : S.card ≤ E'.rank + T.card := by
    have split := E'ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_coe] at split
    have rT : finrank HField (LinearMap.range E'ᵀ.mulVecLin) = E'.rank := by
      rw [← rank_transpose]
      rfl
    have ker : finrank HField (LinearMap.ker E'ᵀ.mulVecLin) ≤ T.card := by
      have inj : Function.Injective
          ((Xᵀ.mulVecLin).domRestrict (LinearMap.ker E'ᵀ.mulVecLin)) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨v, hv⟩ h
        rw [LinearMap.mem_ker, mulVecLin_apply] at hv
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, mulVecLin_apply] at h
        have e := congrArg (fun m : Matrix S S HField => mᵀ *ᵥ v) I
        simp only [transpose_add, transpose_mul, add_mulVec, ← mulVec_mulVec, hv, h,
          mulVec_zero, add_zero, transpose_one, one_mulVec] at e
        rw [mem_bot]
        exact Subtype.ext e.symm
      have := LinearMap.finrank_le_finrank_of_injective inj
      rwa [finrank_pi, Fintype.card_coe] at this
    omega
  -- the block of the statement has the same rank
  have same : E.rank = E'.rank := by
    have le1 : E'.rank ≤ E.rank := by
      have q1 : ∀ q : Q, k ≤ q.1.val := fun q => ((mQ q.1).1 q.2).1
      have : E' = E.submatrix (fun y : S => ⟨y.1, by have := (Sm y.1 y.2).1; omega⟩)
          (fun q : Q => ⟨q.1.val - k, by have := q.1.isLt; have := q1 q; omega⟩) := by
        ext y q
        have := q1 q
        change L (ιS y) q.1 = L _ _
        exact congrArg _ (Fin.ext (by simp only; omega))
      rw [this]
      exact rank_submatrix_le _ _ _
    have le2 : E.rank ≤ E'.rank := by
      set U : Matrix (Fin (i + 1)) S HField :=
        Matrix.of fun a y => if (a : ℕ) = y.1 then 1 else 0 with hU
      set V : Matrix Q (Fin (N + 1 - k)) HField :=
        Matrix.of fun q b => if q.1.val = k + (b : ℕ) then 1 else 0 with hV
      have : E = U * (E' * V) := by
        ext a b
        have ai := a.isLt
        have bi := b.isLt
        rw [mul_apply]
        have inner : ∀ y : S, (E' * V) y b = L (ιS y) ⟨k + b, by omega⟩ := by
          intro y
          rw [mul_apply]
          by_cases m : (⟨k + b, by omega⟩ : Fin (N + 1)) ∈ Q
          · rw [sum_eq_single ⟨_, m⟩]
            · rw [hV, of_apply, ite_eq_left rfl, mul_one]
              rfl
            · intro q _ ne
              rw [hV, of_apply, ite_eq_right fun e => ne (Subtype.ext (Fin.ext e)), mul_zero]
            · exact fun h => absurd (mem_univ _) h
          · rw [sum_eq_zero]
            · by_contra nz
              have tst := (P.support _ _ (Ne.symm nz)).2
              exact m ((mQ _).2 ⟨Nat.le_add_right _ _, tst⟩)
            intro q _
            rw [hV, of_apply, ite_eq_right fun e => m ?_, mul_zero]
            rw [show (⟨k + b, by omega⟩ : Fin (N + 1)) = q.1 from Fin.ext e.symm]
            exact q.2
        rw [sum_congr rfl fun y _ => by rw [inner y], hE, of_apply]
        by_cases m : (a : ℕ) ∈ S
        · rw [sum_eq_single ⟨_, m⟩]
          · rw [hU, of_apply, ite_eq_left rfl, one_mul]
          · intro y _ ne
            rw [hU, of_apply, ite_eq_right fun e => ne (Subtype.ext e.symm), zero_mul]
          · exact fun h => absurd (mem_univ _) h
        · rw [sum_eq_zero]
          · by_contra nz
            have inp := (P.support _ _ nz).1
            refine m ?_
            rw [defS, inputsTo, mem_filter, mem_range]
            exact ⟨ai, inp⟩
          intro y _
          rw [hU, of_apply, ite_eq_right fun e => m ?_, zero_mul]
          rw [e]
          exact y.2
      rw [this]
      exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
    exact le_antisymm le2 le1
  rw [same]
  omega

/-! ## The letters -/

theorem inputsTo_succ (i : ℕ) :
    ((inputsTo A (i + 1)).card : ℤ)
      = (inputsTo A i).card + if i + 1 ∈ boundaryY A then 1 else 0 := by
  unfold inputsTo
  rw [range_add_one, filter_insert]
  by_cases m : i + 1 ∈ boundaryY A
  · rw [ite_eq_left ⟨m, Nat.succ_ne_zero i⟩, card_insert_of_notMem (by simp), ite_eq_left m]
    push_cast
    ring
  · rw [ite_eq_right fun h => m h.1, ite_eq_right m, add_zero]

theorem testsBelow_succ (k : ℕ) :
    ((testsBelow A N (k + 1)).card : ℤ)
      = (testsBelow A N k).card + if k ∈ boundaryX A ∧ k ≠ N then 1 else 0 := by
  unfold testsBelow
  rw [range_add_one, filter_insert]
  by_cases m : k ∈ boundaryX A ∧ k ≠ N
  · rw [ite_eq_left m, card_insert_of_notMem (by simp), ite_eq_left m]
    push_cast
    ring
  · rw [ite_eq_right m, ite_eq_right m, add_zero]

theorem wordY_ite (hA : IsConnectedSkew A) (hN : span A = N) {k : ℕ} (kN : k ≤ N) :
    wordY A k = if k ∈ boundaryY A then 1 else 0 := by
  have b := ((closedWord_wordX_wordY hA).binary_le (k := k) (by omega)).2
  have m : k ∈ boundaryY A ↔ wordY A k = 1 := by
    rw [boundaryY, mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  by_cases p : k ∈ boundaryY A
  · rw [ite_eq_left p, m.1 p]
  · rw [ite_eq_right p]
    exact b.resolve_right fun e => p (m.2 e)

theorem wordX_ite (hA : IsConnectedSkew A) (hN : span A = N) {k : ℕ} (kN : k < N) :
    wordX A k = if k ∈ boundaryX A ∧ k ≠ N then 1 else 0 := by
  have b := ((closedWord_wordX_wordY hA).binary_le (k := k) (by omega)).1
  have m : k ∈ boundaryX A ∧ k ≠ N ↔ wordX A k = 1 := by
    rw [boundaryX, mem_filter, mem_range]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨by omega, h⟩, by omega⟩⟩
  by_cases p : k ∈ boundaryX A ∧ k ≠ N
  · rw [ite_eq_left p, m.1 p]
  · rw [ite_eq_right p]
    exact b.resolve_right fun e => p (m.2 e)

/-- The letter `Y` as a difference of flag ranks. -/
theorem wordY_eq_rank (hA : IsConnectedSkew A) (hN : span A = N) {p : ℕ} (p0 : 0 < p)
    (pN : p < N) :
    wordY A p = (rk (kap hA hN) 0 p p N : ℤ) - rk (kap hA hN) 0 (p - 1) p N := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have a := flag_count hA hN (i := q + 1) (k := q + 1) (by omega) (by omega) (Or.inl rfl)
  have b := flag_count hA hN (i := q) (k := q + 1) (by omega) (by omega) (Or.inr rfl)
  have s := inputsTo_succ (A := A) q
  rw [wordY_ite hA hN (by omega : q + 1 ≤ N), Nat.add_sub_cancel]
  omega

/-- The letter `X` as a difference of flag ranks. -/
theorem wordX_eq_rank (hA : IsConnectedSkew A) (hN : span A = N) {p : ℕ} (pN : p < N) :
    wordX A p = (rk (kap hA hN) 0 p p N : ℤ) - rk (kap hA hN) 0 p (p + 1) N := by
  have a := flag_count hA hN (i := p) (k := p) (by omega) (by omega) (Or.inl rfl)
  have b := flag_count hA hN (i := p) (k := p + 1) (by omega) (by omega) (Or.inr rfl)
  have s := testsBelow_succ (A := A) (N := N) p
  rw [wordX_ite hA hN pN]
  omega

/-- **A position whose crossing entries vanish is a cut.** -/
theorem cut_of_zero (hA : IsConnectedSkew A) (hN : span A = N) {i : ℕ} (iN : i < N)
    (z : ∀ x j, x ≤ i → i < j → j ≤ N → kap hA hN x j = 0) : heightB A i = 1 := by
  have r : rk (kap hA hN) 0 i (i + 1) N = 0 :=
    rk_zero fun x j xi ij jN => z x j xi (by omega) jN
  have f := flag_count hA hN (i := i) (k := i + 1) (by omega) (by omega) (Or.inr rfl)
  rw [r, Nat.zero_add] at f
  have h : ∀ m, m < N → heightB A m
      = 1 + ((inputsTo A m).card : ℤ) - (testsBelow A N (m + 1)).card := by
    intro m
    induction m with
    | zero =>
      intro _
      have cw := closedWord_wordX_wordY hA
      have i0 : inputsTo A 0 = ∅ := by
        rw [inputsTo, filter_eq_empty_iff]
        intro y hy h
        rw [mem_range] at hy
        exact h.2 (by omega)
      have t0 : testsBelow A N (0 + 1) = ∅ := by
        rw [testsBelow, filter_eq_empty_iff]
        intro x hx h
        rw [mem_range] at hx
        rw [show x = 0 by omega, boundaryX, mem_filter, cw.cap_zero.2] at h
        exact zero_ne_one h.1.2
      rw [i0, t0, heightB, wordHeight_zero, cw.cap_zero.1, cw.cap_zero.2]
      simp
    | succ m ih =>
      intro mN
      have s1 := inputsTo_succ (A := A) m
      have s2 := testsBelow_succ (A := A) (N := N) (m + 1)
      unfold heightB at ih ⊢
      rw [wordHeight_succ, ih (by omega), wordY_ite hA hN (by omega : m + 1 ≤ N),
        wordX_ite hA hN mN, s1, s2]
      ring
  rw [h i iN, f]
  ring

end SkewExistenceAyb.Boxes
