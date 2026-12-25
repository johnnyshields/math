/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Rank flags and visible ranks

`eq:flag-count` and `lem:visible` (the bounds on gains and losses).

A *weak square* is a pair `S` (allowed inputs), `P` (tests) for which the block of a lower
triangular matrix `T` on rows `P` and columns `S` is invertible; `IsPaddedInverse T S P L` says
that `L` is that inverse, padded by zero.

* `rectRank_weak_inverse`: `eq:flag-count`.
* `gains_le_rank`, `losses_le_rank`: `lem:visible`.
-/

namespace SkewExistenceAyb

open Finset Matrix

variable {K : Type*} [Field K]

section Rect

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The rank of the block of `M` on the rows `R` and the columns `C`. -/
noncomputable def rectRank (M : Matrix m n K) (R : Finset m) (C : Finset n) : ℕ :=
  (M.submatrix (Subtype.val : R → m) (Subtype.val : C → n)).rank

omit [Fintype m] in
theorem rectRank_congr {M N : Matrix m n K} {R : Finset m} {C : Finset n}
    (h : ∀ i ∈ R, ∀ j ∈ C, M i j = N i j) : rectRank M R C = rectRank N R C := by
  unfold rectRank
  congr 1
  ext i j
  exact h i i.2 j j.2

private theorem rank_add_dyad_le_of_col {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n K} {a : m → K} (b : n → K) (h : a ∈ LinearMap.range A.mulVecLin) :
    (A + vecMulVec a b).rank ≤ A.rank := by
  obtain ⟨x, hx⟩ := h
  refine Submodule.finrank_mono ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨y + (b ⬝ᵥ y) • x, ?_⟩
  rw [mulVecLin_apply] at hx
  simp only [mulVecLin_apply, mulVec_add, mulVec_smul, add_mulVec, hx, vecMulVec_mulVec,
    op_smul_eq_smul]

/-- Adding a dyad raises the rank only if it raises both the column space and the row space. -/
private theorem rank_add_dyad_le {M : Matrix m n K} {u : m → K} {v : n → K}
    (h : u ∈ LinearMap.range M.mulVecLin ∨ v ∈ LinearMap.range Mᵀ.mulVecLin) :
    (M + vecMulVec u v).rank ≤ M.rank := by
  rcases h with h | h
  · exact rank_add_dyad_le_of_col v h
  · have h1 := rank_add_dyad_le_of_col u h
    rwa [← transpose_vecMulVec, ← transpose_add, rank_transpose, rank_transpose] at h1

/-- A vector outside the row space of `M` yields `u` in the column space of `M + u vᵀ`, with a
witness killed by `M`. -/
private theorem exists_mulVec_eq_zero {M : Matrix m n K} {v : n → K}
    (hv : v ∉ LinearMap.range Mᵀ.mulVecLin) : ∃ x, M *ᵥ x = 0 ∧ v ⬝ᵥ x = 1 := by
  classical
  obtain ⟨φ, hφv, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  set x : n → K := fun j => φ (Pi.single j 1) with hxdef
  have hφx : ∀ w : n → K, φ w = w ⬝ᵥ x := fun w => by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [dotProduct, hxdef]
  have hMx : M *ᵥ x = 0 := by
    funext i
    have h1 : φ (Mᵀ *ᵥ Pi.single i 1) = 0 := by
      have h2 : φ (Mᵀ *ᵥ Pi.single i 1) ∈
          (LinearMap.range Mᵀ.mulVecLin).map φ := ⟨_, ⟨_, rfl⟩, rfl⟩
      rwa [hφ, Submodule.mem_bot] at h2
    rw [hφx, mulVec_single_one] at h1
    exact h1
  refine ⟨(φ v)⁻¹ • x, by rw [mulVec_smul, hMx, smul_zero], ?_⟩
  rw [dotProduct_smul, smul_eq_mul, ← hφx, inv_mul_cancel₀ hφv]

private theorem add_dyad_mulVec {M : Matrix m n K} {u : m → K} {v x : n → K} (hx : M *ᵥ x = 0)
    (hvx : v ⬝ᵥ x = 1) : (M + vecMulVec u v) *ᵥ x = u := by
  rw [add_mulVec, hx, zero_add, vecMulVec_mulVec, hvx]
  simp

private theorem rank_lt_add_dyad {M : Matrix m n K} {u : m → K} {v : n → K}
    (hu : u ∉ LinearMap.range M.mulVecLin) (hv : v ∉ LinearMap.range Mᵀ.mulVecLin) :
    M.rank < (M + vecMulVec u v).rank := by
  obtain ⟨x, hx, hvx⟩ := exists_mulVec_eq_zero hv
  have hux := add_dyad_mulVec (u := u) hx hvx
  have hle : LinearMap.range M.mulVecLin ⊔ Submodule.span K {u} ≤
      LinearMap.range (M + vecMulVec u v).mulVecLin := by
    refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨x, hux⟩)
    rintro _ ⟨y, rfl⟩
    refine ⟨y - (v ⬝ᵥ y) • x, ?_⟩
    simp only [mulVecLin_apply]
    rw [mulVec_sub, mulVec_smul, hux, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      add_sub_cancel_right]
  have hlt : LinearMap.range M.mulVecLin <
      LinearMap.range M.mulVecLin ⊔ Submodule.span K {u} :=
    lt_of_le_of_ne le_sup_left fun e =>
      hu (e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
  exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_le (Submodule.finrank_mono hle)

/-- A dyad lowers the rank only if it lies in both the column space and the row space. -/
private theorem mem_of_rank_add_dyad_lt {M : Matrix m n K} {u : m → K} {v : n → K}
    (h : (M + vecMulVec u v).rank < M.rank) :
    u ∈ LinearMap.range M.mulVecLin ∧ v ∈ LinearMap.range Mᵀ.mulVecLin := by
  set N := M + vecMulVec u v with hN
  have hback : N + vecMulVec (-u) v = M := by
    rw [hN, neg_vecMulVec, add_neg_cancel_right]
  have hu : -u ∉ LinearMap.range N.mulVecLin := fun c => by
    have := rank_add_dyad_le (v := v) (Or.inl c)
    rw [hback] at this
    exact absurd h (not_lt.2 this)
  have hv : v ∉ LinearMap.range Nᵀ.mulVecLin := fun c => by
    have := rank_add_dyad_le (u := -u) (Or.inr c)
    rw [hback] at this
    exact absurd h (not_lt.2 this)
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hvx⟩ := exists_mulVec_eq_zero hv
    have h1 : -u ∈ LinearMap.range M.mulVecLin :=
      ⟨x, by rw [mulVecLin_apply, ← hback, add_dyad_mulVec hx hvx]⟩
    simpa using Submodule.neg_mem _ h1
  · have hu' : -u ∉ LinearMap.range Nᵀᵀ.mulVecLin := by rwa [transpose_transpose]
    obtain ⟨x, hx, hux⟩ := exists_mulVec_eq_zero hu'
    refine ⟨x, ?_⟩
    rw [mulVecLin_apply, ← hback, transpose_add, transpose_vecMulVec, add_dyad_mulVec hx hux]

/-- The total of the upward jumps of `f` over `0, …, T`. -/
def posVar (f : ℕ → ℤ) (T : ℕ) : ℤ := ∑ t ∈ range T, max (f (t + 1) - f t) 0

theorem posVar_add_le (f g : ℕ → ℤ) (T : ℕ) :
    posVar (f + g) T ≤ posVar f T + posVar g T := by
  rw [posVar, posVar, posVar, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  simp only [Pi.add_apply]
  omega

/-- A function with values `0` and `c`, `|c| = 1`, taking the value `c` on an interval, jumps
upward at most once. -/
private theorem posVar_le_one {f : ℕ → ℤ} {T : ℕ} {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hval : ∀ t ≤ T, f t = 0 ∨ f t = c)
    (hconv : ∀ a b d, a ≤ b → b ≤ d → d ≤ T → f a = c → f d = c → f b = c) :
    posVar f T ≤ 1 := by
  have hup : ∀ t < T, 0 < f (t + 1) - f t →
      f (t + 1) - f t = 1 ∧ ((c = 1 ∧ f t = 0 ∧ f (t + 1) = c) ∨
        (c = -1 ∧ f t = c ∧ f (t + 1) = 0)) := by
    intro t ht h
    rcases hval t ht.le with h1 | h1 <;> rcases hval (t + 1) ht with h2 | h2 <;>
      rcases hc with rfl | rfl <;> omega
  have huniq : ∀ s t, s < t → t < T → 0 < f (s + 1) - f s → 0 < f (t + 1) - f t → False := by
    intro s t hst ht hs' ht'
    obtain ⟨-, h1⟩ := hup s (by omega) hs'
    obtain ⟨-, h2⟩ := hup t ht ht'
    rcases h1 with ⟨c1, -, b1⟩ | ⟨c1, a1, b1⟩ <;> rcases h2 with ⟨c2, a2, b2⟩ | ⟨c2, a2, -⟩
    · have := hconv (s + 1) t (t + 1) (by omega) (by omega) (by omega) b1 b2
      omega
    · omega
    · omega
    · have := hconv s (s + 1) t (by omega) (by omega) (by omega) a1 a2
      omega
  unfold posVar
  by_cases h : ∃ t < T, 0 < f (t + 1) - f t
  · obtain ⟨t, ht, hpos⟩ := h
    rw [sum_eq_single t]
    · have := (hup t ht hpos).1
      omega
    · intro s hs hst
      rw [mem_range] at hs
      by_contra c'
      rcases lt_or_gt_of_ne hst with h | h
      · exact huniq s t h ht (by omega) hpos
      · exact huniq t s h hs hpos (by omega)
    · exact fun c' => absurd (mem_range.2 ht) c'
  · rw [sum_eq_zero fun t ht => ?_]
    · exact zero_le_one
    by_contra c'
    exact h ⟨t, mem_range.1 ht, by omega⟩

/-- Along a chain of blocks which gains rows and loses columns, adding one dyad makes at most one
upward jump in the rank difference. -/
theorem posVar_dyad_le (M : Matrix m n K) (u : m → K) (v : n → K) (R : ℕ → Finset m)
    (C : ℕ → Finset n) (hR : Monotone R) (hC : Antitone C) (T : ℕ) :
    posVar (fun t => (rectRank (M + vecMulVec u v) (R t) (C t) : ℤ) - rectRank M (R t) (C t)) T
      ≤ 1 := by
  classical
  -- column membership persists to earlier blocks, row membership to later ones
  have colMem : ∀ (M : Matrix m n K) (u : m → K) (a b : ℕ), a ≤ b →
      (fun i : R b => u i) ∈ LinearMap.range
        (M.submatrix (Subtype.val : R b → m) (Subtype.val : C b → n)).mulVecLin →
      (fun i : R a => u i) ∈ LinearMap.range
        (M.submatrix (Subtype.val : R a → m) (Subtype.val : C a → n)).mulVecLin := by
    rintro M u a b hab ⟨x, hx⟩
    set x' : n → K := fun j => if h : j ∈ C b then x ⟨j, h⟩ else 0 with hx'
    refine ⟨fun j => x' j, funext fun i => ?_⟩
    have e := congrFun hx ⟨i, hR hab i.2⟩
    have h1 : ∑ j ∈ C a, M i j * x' j = ∑ j ∈ C b, M i j * x' j :=
      (sum_subset (hC hab) fun j _ hj => by rw [hx']; simp only [dite_eq_right hj, mul_zero]).symm
    have h2 : ∑ j : C b, M i j * x j = ∑ j : C b, M i j * x' j :=
      sum_congr rfl fun j _ => by rw [hx']; simp only [dite_eq_left j.2, Subtype.coe_eta]
    change ∑ j : C a, M i j * x' j = u i
    change ∑ j : C b, M i j * x j = u i at e
    rw [sum_coe_sort (C a) fun j => M i j * x' j, h1, ← sum_coe_sort (C b) fun j => M i j * x' j,
      ← h2, e]
  have rowMem : ∀ (M : Matrix m n K) (v : n → K) (b d : ℕ), b ≤ d →
      (fun j : C b => v j) ∈ LinearMap.range
        (M.submatrix (Subtype.val : R b → m) (Subtype.val : C b → n))ᵀ.mulVecLin →
      (fun j : C d => v j) ∈ LinearMap.range
        (M.submatrix (Subtype.val : R d → m) (Subtype.val : C d → n))ᵀ.mulVecLin := by
    rintro M v b d hbd ⟨y, hy⟩
    set y' : m → K := fun i => if h : i ∈ R b then y ⟨i, h⟩ else 0 with hy'
    refine ⟨fun i => y' i, funext fun j => ?_⟩
    have e := congrFun hy ⟨j, hC hbd j.2⟩
    have h1 : ∑ i ∈ R d, M i j * y' i = ∑ i ∈ R b, M i j * y' i :=
      (sum_subset (hR hbd) fun i _ hi => by rw [hy']; simp only [dite_eq_right hi, mul_zero]).symm
    have h2 : ∑ i : R b, M i j * y i = ∑ i : R b, M i j * y' i :=
      sum_congr rfl fun i _ => by rw [hy']; simp only [dite_eq_left i.2, Subtype.coe_eta]
    change ∑ i : R d, M i j * y' i = v j
    change ∑ i : R b, M i j * y i = v j at e
    rw [sum_coe_sort (R d) fun i => M i j * y' i, h1, ← sum_coe_sort (R b) fun i => M i j * y' i,
      ← h2, e]
  have sub : ∀ (M : Matrix m n K) (u : m → K) (v : n → K) (t : ℕ),
      (M + vecMulVec u v).submatrix (Subtype.val : R t → m) (Subtype.val : C t → n) =
        M.submatrix Subtype.val Subtype.val +
          vecMulVec (fun i : R t => u i) (fun j : C t => v j) := fun _ _ _ _ => rfl
  have both : ∀ (M : Matrix m n K) (u : m → K) (v : n → K) (t : ℕ),
      rectRank M (R t) (C t) < rectRank (M + vecMulVec u v) (R t) (C t) →
      (fun i : R t => u i) ∉ LinearMap.range
        (M.submatrix (Subtype.val : R t → m) (Subtype.val : C t → n)).mulVecLin ∧
      (fun j : C t => v j) ∉ LinearMap.range
        (M.submatrix (Subtype.val : R t → m) (Subtype.val : C t → n))ᵀ.mulVecLin := by
    intro M u v t h
    unfold rectRank at h
    rw [sub] at h
    exact ⟨fun c => not_le.2 h (rank_add_dyad_le (Or.inl c)),
      fun c => not_le.2 h (rank_add_dyad_le (Or.inr c))⟩
  -- the blocks on which a dyad raises the rank form an interval
  have interval : ∀ (M : Matrix m n K) (u : m → K) (v : n → K) (a b d : ℕ), a ≤ b → b ≤ d →
      rectRank M (R a) (C a) < rectRank (M + vecMulVec u v) (R a) (C a) →
      rectRank M (R d) (C d) < rectRank (M + vecMulVec u v) (R d) (C d) →
      rectRank M (R b) (C b) < rectRank (M + vecMulVec u v) (R b) (C b) := by
    intro M u v a b d hab hbd ha hd
    unfold rectRank
    rw [sub]
    exact rank_lt_add_dyad (fun c => (both M u v a ha).1 (colMem M u a b hab c))
      (fun c => (both M u v d hd).2 (rowMem M v b d hbd c))
  set N := M + vecMulVec u v with hN
  have hback : N + vecMulVec (-u) v = M := by
    rw [hN, neg_vecMulVec, add_neg_cancel_right]
  -- the rank changes by at most one
  have hbound : ∀ (A : Matrix m n K) (u : m → K) (v : n → K) (t : ℕ),
      rectRank (A + vecMulVec u v) (R t) (C t) ≤ rectRank A (R t) (C t) + 1 := by
    intro A u v t
    have e : (A + vecMulVec u v).submatrix (Subtype.val : R t → m) (Subtype.val : C t → n) =
        A.submatrix Subtype.val Subtype.val +
          vecMulVec (fun i : R t => u i) (fun j : C t => v j) := rfl
    unfold rectRank
    rw [e]
    set B := A.submatrix (Subtype.val : R t → m) (Subtype.val : C t → n)
    have h1 : LinearMap.range (B + vecMulVec (fun i : R t => u i)
        (fun j : C t => v j)).mulVecLin ≤
        LinearMap.range B.mulVecLin ⊔ Submodule.span K {fun i : R t => u i} := by
      rintro _ ⟨y, rfl⟩
      rw [mulVecLin_apply, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
      exact Submodule.add_mem_sup ⟨y, rfl⟩
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    refine (Submodule.finrank_mono h1).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_)
    exact Nat.add_le_add_left (finrank_span_le_card (R := K) _ |>.trans (by simp)) _
  have up : ∀ t, rectRank N (R t) (C t) ≤ rectRank M (R t) (C t) + 1 := fun t => by
    exact hbound M u v t
  have down : ∀ t, rectRank M (R t) (C t) ≤ rectRank N (R t) (C t) + 1 := fun t => by
    have := hbound N (-u) v t
    rwa [hback] at this
  by_cases hinc : ∃ t ≤ T, rectRank M (R t) (C t) < rectRank N (R t) (C t)
  · obtain ⟨t0, -, ht0⟩ := hinc
    have nodec : ∀ t, rectRank M (R t) (C t) ≤ rectRank N (R t) (C t) := by
      intro t
      by_contra hdec
      have hdec' : rectRank N (R t) (C t) < rectRank M (R t) (C t) := not_le.1 hdec
      unfold rectRank at hdec'
      rw [hN, sub] at hdec'
      obtain ⟨hcol, hrow⟩ := mem_of_rank_add_dyad_lt hdec'
      obtain ⟨h0u, h0v⟩ := both M u v t0 ht0
      rcases le_total t0 t with h | h
      exacts [h0u (colMem M u t0 t h hcol), h0v (rowMem M v t t0 h hrow)]
    refine posVar_le_one (c := 1) (Or.inl rfl) (fun t _ => ?_) fun a b d hab hbd _ ha hd => ?_
    · have := up t
      have := nodec t
      omega
    · have h := interval M u v a b d hab hbd (by rw [← hN]; omega) (by rw [← hN]; omega)
      rw [← hN] at h
      have := up b
      omega
  · push Not at hinc
    refine posVar_le_one (c := -1) (Or.inr rfl) (fun t ht => ?_) fun a b d hab hbd _ ha hd => ?_
    · have := hinc t ht
      have := down t
      omega
    · have h := interval N (-u) v a b d hab hbd (by rw [hback]; omega) (by rw [hback]; omega)
      rw [hback] at h
      have := down b
      omega

end Rect

end SkewExistenceAyb
