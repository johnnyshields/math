/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OddCore.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OddCofactor

/-!
# No odd column is selected: the rational core

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "If `i > 1` is the first odd selected column, row `i` of `A` equals
that of `L M_v` ... Let `y` be the last row of its weak component ... so `A_{i,y} = L_{i,y} ≠ 0`
and `y` is even by `eq:parity`.  ... `A_{y-1,y-1} = 1`, impossible.  Otherwise `i < y - 1` and
`A_{i,y-1} ≠ 0`.  This contradicts the same-parity zero."

`Core p` bundles the rational data: a padded inverse `L₁` of `Mq p` on `(C₁, I₁)` with `0 ∉ C₁`, a
signal `u` with `u_0 ≠ 0`, `u_1 = 0` supported on `{0} ∪ C₁`, and a matrix `A` with
`T_u A = L₁ T_v` (`T_g` the Toeplitz matrix of `g`, `v = exp · u`) whose diagonal and same-parity
upper entries are those of `eq:parity`.  `Core.no_odd`: no odd positive column lies in `C₁`.
The cut `y` of the weak height replaces the paper's last row of the weak component, and the
nonvanishing of `A_{i,y-1}` is the Cramer coefficient `proj_ne_zero`, positive by feasibility.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Finset Matrix SkewRestorationClock.Operators

/-- The series `exp · u` on coefficients. -/
noncomputable def vv (u : ℕ → ℚ) (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), hq j * u (n - j)

theorem hq_zero : hq 0 = 1 := by simp [hq]
theorem hq_one : hq 1 = 1 := by simp [hq]

theorem vv_zero (u : ℕ → ℚ) : vv u 0 = u 0 := by simp [vv, hq_zero]

theorem vv_one (u : ℕ → ℚ) (h1 : u 1 = 0) : vv u 1 = u 0 := by
  simp [vv, Finset.sum_range_succ, hq_zero, hq_one, h1]

/-- The rational data of the first-odd-column argument. -/
structure Core (p : ℕ) where
  hp : 0 < p
  L₁ : Matrix (Fin p) (Fin p) ℚ
  C₁ : Finset (Fin p)
  I₁ : Finset (Fin p)
  hL₁ : IsPaddedInverse (Mq p) L₁ C₁ I₁
  h0 : (⟨0, hp⟩ : Fin p) ∉ C₁
  u : ℕ → ℚ
  hu0 : u 0 ≠ 0
  hu1 : u 1 = 0
  hsupp : ∀ n, u n ≠ 0 → n = 0 ∨ ∃ h : n < p, (⟨n, h⟩ : Fin p) ∈ C₁
  A : Matrix (Fin p) (Fin p) ℚ
  hrel : ∀ x y : Fin p, ∑ k : Fin p, (if (k : ℕ) ≤ x then u (x - k) else 0) * A k y =
    ∑ i : Fin p, L₁ x i * (if (y : ℕ) ≤ i then vv u (i - y) else 0)
  hd : ∀ i : Fin p, 0 < (i : ℕ) → A i i = if Even (i : ℕ) then 1 else 0
  hz : ∀ i j : Fin p, 0 < (i : ℕ) → i < j → Even ((i : ℕ) + j) → A i j = 0

namespace Core

variable {p : ℕ} (K : Core p)

/-- The right side `(L₁ T_v)_{x y}`. -/
noncomputable def rhs (x y : Fin p) : ℚ :=
  ∑ i : Fin p, K.L₁ x i * (if (y : ℕ) ≤ i then vv K.u (i - y) else 0)

theorem rhs_zero_of_notMem {x : Fin p} (hx : x ∉ K.C₁) (y : Fin p) : K.rhs x y = 0 := by
  unfold rhs
  exact Finset.sum_eq_zero fun i _ => by rw [K.hL₁.row_eq_zero x hx i, zero_mul]

/-- Row `x` of `T_u A = L₁ T_v`: `u₀ A_{xy} + Σ_{k<x} u_{x-k} A_{ky} = (L₁ T_v)_{xy}`. -/
theorem row_eq (x y : Fin p) :
    K.u 0 * K.A x y + ∑ k ∈ univ.filter (fun k : Fin p => (k : ℕ) < x), K.u (x - k) * K.A k y =
      K.rhs x y := by
  unfold rhs
  rw [← K.hrel x y]
  have : ∀ k : Fin p, (if (k : ℕ) ≤ x then K.u (x - k) else 0) * K.A k y =
      (if k = x then K.u 0 * K.A x y else 0) +
        (if (k : ℕ) < x then K.u (x - k) * K.A k y else 0) := by
    intro k
    by_cases h1 : k = x
    · subst h1; simp
    · by_cases h2 : (k : ℕ) < x
      · have : (k : ℕ) ≤ x := h2.le
        simp [h1, h2, this]
      · have : ¬ (k : ℕ) ≤ x := by
          intro h; apply h1; apply Fin.ext; omega
        simp [h1, h2, this]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_filter]

theorem A_zero_row (y : Fin p) : K.A ⟨0, K.hp⟩ y = 0 := by
  have h := K.row_eq ⟨0, K.hp⟩ y
  rw [K.rhs_zero_of_notMem K.h0] at h
  have : ∑ k ∈ univ.filter (fun k : Fin p => (k : ℕ) < (⟨0, K.hp⟩ : Fin p)), K.u (0 - k) * K.A k y
      = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [mem_filter] at hk
    exact absurd hk.2 (by simp)
  rw [this, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left K.hu0

/-- `i` is the first odd selected column. -/
def FirstOdd (i : Fin p) : Prop :=
  Odd (i : ℕ) ∧ i ∈ K.C₁ ∧ ∀ k : Fin p, Odd (k : ℕ) → k ∈ K.C₁ → i ≤ k

variable {K} {i : Fin p}

/-- **Odd rows below the first odd selected column vanish.** -/
theorem A_odd_below (hi : K.FirstOdd i) :
    ∀ n : ℕ, ∀ x : Fin p, (x : ℕ) = n → (x : ℕ) < i → Odd (x : ℕ) → ∀ y, K.A x y = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hxn hxi hxo y
    have hxC : x ∉ K.C₁ := fun h => absurd (hi.2.2 x hxo h) (not_le.mpr hxi)
    have hrow := K.row_eq x y
    rw [K.rhs_zero_of_notMem hxC] at hrow
    have hsum : ∑ k ∈ univ.filter (fun k : Fin p => (k : ℕ) < x), K.u (x - k) * K.A k y = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [mem_filter, mem_univ, true_and] at hk
      by_cases hu : K.u (x - k) = 0
      · rw [hu, zero_mul]
      · rcases K.hsupp _ hu with h | ⟨hlt, hmem⟩
        · omega
        · by_cases hodd : Odd ((x : ℕ) - k)
          · exfalso
            have := hi.2.2 ⟨(x : ℕ) - k, hlt⟩ hodd hmem
            have := Fin.le_def.mp this
            simp only at this
            omega
          · have hko : Odd (k : ℕ) := by
              rw [Nat.odd_iff] at hxo ⊢
              rw [Nat.odd_iff] at hodd
              omega
            rw [ih k (by omega) k rfl (by omega) hko y, mul_zero]
    rw [hsum, add_zero] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left K.hu0

/-- **Row `i`**: `u₀ A_{iy} = (L₁ T_v)_{iy}`. -/
theorem row_first (hi : K.FirstOdd i) (y : Fin p) : K.u 0 * K.A i y = K.rhs i y := by
  have hrow := K.row_eq i y
  have hsum : ∑ k ∈ univ.filter (fun k : Fin p => (k : ℕ) < i), K.u (i - k) * K.A k y = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [mem_filter, mem_univ, true_and] at hk
    by_cases hu : K.u (i - k) = 0
    · rw [hu, zero_mul]
    · by_cases hk0 : (k : ℕ) = 0
      · have : k = ⟨0, K.hp⟩ := Fin.ext hk0
        rw [this, K.A_zero_row, mul_zero]
      · rcases K.hsupp _ hu with h | ⟨hlt, hmem⟩
        · omega
        · by_cases hodd : Odd ((i : ℕ) - k)
          · exfalso
            have := hi.2.2 ⟨(i : ℕ) - k, hlt⟩ hodd hmem
            have := Fin.le_def.mp this
            simp only at this
            omega
          · have hko : Odd (k : ℕ) := by
              have hio := hi.1
              rw [Nat.odd_iff] at hio ⊢
              rw [Nat.odd_iff] at hodd
              omega
            rw [A_odd_below hi k k rfl hk hko y, mul_zero]
  rw [hsum, add_zero] at hrow
  exact hrow

/-- Counting after replacing the column `i` by `j`. -/
theorem cnt_insert_erase {S : Finset (Fin p)} {i j : Fin p} (hi : i ∈ S) (hj : j ∉ S) (x : ℕ) :
    cnt (insert j (S.erase i)) x + (if (i : ℕ) ≤ x then 1 else 0) =
      cnt S x + (if (j : ℕ) ≤ x then 1 else 0) := by
  classical
  unfold cnt
  have hjT : j ∉ S.erase i := fun h => hj (mem_erase.mp h).2
  rw [Finset.filter_insert, Finset.filter_erase]
  by_cases hjx : (j : ℕ) ≤ x <;> by_cases hix : (i : ℕ) ≤ x
  · have hjn : j ∉ (S.filter fun c : Fin p => (c : ℕ) ≤ x).erase i := fun h =>
      hj (mem_filter.mp (mem_erase.mp h).2).1
    have hmem : i ∈ S.filter fun c : Fin p => (c : ℕ) ≤ x := mem_filter.mpr ⟨hi, hix⟩
    rw [if_pos hjx, Finset.card_insert_of_notMem hjn, Finset.card_erase_of_mem hmem,
      if_pos hix, if_pos hjx]
    have := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · have hjn : j ∉ (S.filter fun c : Fin p => (c : ℕ) ≤ x).erase i := fun h =>
      hj (mem_filter.mp (mem_erase.mp h).2).1
    have hnm : i ∉ S.filter fun c : Fin p => (c : ℕ) ≤ x := fun h => hix (mem_filter.mp h).2
    rw [if_pos hjx, Finset.card_insert_of_notMem hjn, Finset.erase_eq_of_notMem hnm,
      if_neg hix, if_pos hjx]
  · have hmem : i ∈ S.filter fun c : Fin p => (c : ℕ) ≤ x := mem_filter.mpr ⟨hi, hix⟩
    rw [if_neg hjx, Finset.card_erase_of_mem hmem, if_pos hix, if_neg hjx]
    have := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · have hnm : i ∉ S.filter fun c : Fin p => (c : ℕ) ≤ x := fun h => hix (mem_filter.mp h).2
    rw [if_neg hjx, Finset.erase_eq_of_notMem hnm, if_neg hix, if_neg hjx]

/-- **The cut `y`** of the weak height: the least `y ≥ i` at which the weak height of `(C₁, I₁)`
vanishes. -/
theorem exists_cut (hi : K.FirstOdd i) :
    ∃ y : ℕ, (i : ℕ) ≤ y ∧ y < p ∧ cnt K.I₁ y = cnt K.C₁ y ∧
      ∀ x : ℕ, (i : ℕ) ≤ x → x < y → cnt K.I₁ x < cnt K.C₁ x := by
  classical
  have hF := feas_of_padded K.hL₁
  have hP : ∃ y : ℕ, (i : ℕ) ≤ y ∧ cnt K.I₁ y = cnt K.C₁ y := by
    refine ⟨p - 1, by have := i.2; omega, ?_⟩
    have hall : ∀ S : Finset (Fin p), cnt S (p - 1) = S.card := by
      intro S
      unfold cnt
      rw [Finset.filter_true_of_mem]
      intro c _
      have := c.2; omega
    rw [hall, hall]; exact hF.1.symm
  refine ⟨Nat.find hP, (Nat.find_spec hP).1, ?_, (Nat.find_spec hP).2, fun x hx hxy => ?_⟩
  · have hle : Nat.find hP ≤ p - 1 := Nat.find_min' hP ⟨by have := i.2; omega, by
      have hall : ∀ S : Finset (Fin p), cnt S (p - 1) = S.card := by
        intro S
        unfold cnt
        rw [Finset.filter_true_of_mem]
        intro c _
        have := c.2; omega
      rw [hall, hall]; exact hF.1.symm⟩
    have := K.hp; omega
  · have h1 := hF.2 x
    have h2 : ¬ ((i : ℕ) ≤ x ∧ cnt K.I₁ x = cnt K.C₁ x) := Nat.find_min hP hxy
    have : cnt K.I₁ x ≠ cnt K.C₁ x := fun h => h2 ⟨hx, h⟩
    omega

/-- **After the cut** the rows `c ≤ y` of `L₁` vanish beyond `y`. -/
theorem L1_after {y : ℕ} (hy : cnt K.I₁ y = cnt K.C₁ y) {c i' : Fin p} (hc : (c : ℕ) ≤ y)
    (hyi : y < (i' : ℕ)) : K.L₁ c i' = 0 := by
  by_cases hi' : i' ∈ K.I₁
  · exact L_eq_zero_of_cut K.hL₁ hi' hc hyi hy
  · exact K.hL₁.col_eq_zero c i' hi'

/-- **Columns `y - 1` and `y` of `L₁ T_v` are `u₀` times those of `L₁ Mq`.** -/
theorem rhs_eq_proj {y : ℕ} (hy : cnt K.I₁ y = cnt K.C₁ y) {j : Fin p} (hj1 : y ≤ (j : ℕ) + 1)
    (hj2 : (j : ℕ) ≤ y) {k : Fin p} (hk : (k : ℕ) ≤ j) :
    K.rhs k j = K.u 0 * (K.L₁ * Mq p) k j := by
  unfold rhs
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  by_cases h1 : y < (i' : ℕ)
  · rw [K.L1_after hy (by omega) h1]; ring
  · by_cases h2 : (j : ℕ) ≤ i'
    · have hd : (i' : ℕ) - j = 0 ∨ (i' : ℕ) - j = 1 := by omega
      rw [Mq_apply, if_pos h2, if_pos h2]
      rcases hd with hd | hd
      · rw [hd, vv_zero, hq_zero]; ring
      · rw [hd, vv_one _ K.hu1, hq_one]; ring
    · rw [Mq_apply, if_neg h2, if_neg h2]; ring

/-- **`A_{jj} = 1`** for a selected column `j` with `y - 1 ≤ j ≤ y`. -/
theorem A_diag {y : ℕ} (hy : cnt K.I₁ y = cnt K.C₁ y) {j : Fin p} (hj : j ∈ K.C₁)
    (hj1 : y ≤ (j : ℕ) + 1) (hj2 : (j : ℕ) ≤ y) : K.A j j = 1 := by
  have hcol : ∀ x : Fin p, (x : ℕ) ≤ j → K.rhs x j = K.u 0 * (if x = j then 1 else 0) := by
    intro x hx
    rw [K.rhs_eq_proj hy hj1 hj2 hx, Matrix.mul_apply]
    congr 1
    by_cases hxC : x ∈ K.C₁
    · have := K.hL₁.mul_apply_left x j
      rw [Matrix.mul_apply] at this
      rw [this, K.hL₁.left x hxC j hj]
    · rw [if_neg (fun h : x = j => hxC (h ▸ hj))]
      exact Finset.sum_eq_zero fun i' _ => by rw [K.hL₁.row_eq_zero x hxC i', zero_mul]
  have key : ∀ n : ℕ, ∀ x : Fin p, (x : ℕ) = n → (x : ℕ) ≤ j →
      K.A x j = if x = j then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxn hxj
      have hrow := K.row_eq x j
      rw [hcol x hxj] at hrow
      have hsum : ∑ k ∈ univ.filter (fun k : Fin p => (k : ℕ) < x), K.u (x - k) * K.A k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [mem_filter, mem_univ, true_and] at hk
        have := ih k (by omega) k rfl (by omega)
        have hkj : k ≠ j := fun h => by subst h; omega
        rw [this, if_neg hkj, mul_zero]
      rw [hsum, add_zero] at hrow
      have := mul_left_cancel₀ K.hu0 hrow
      exact this
  have := key j j rfl le_rfl
  simpa using this

/-- **Replacing the column `i` by a later column `j` below the cut keeps the pair feasible.** -/
theorem feas_replace {y : ℕ} {j : Fin p} (hi : i ∈ K.C₁) (hjC : j ∉ K.C₁) (hij : (i : ℕ) < j)
    (hjy : (j : ℕ) ≤ y)
    (hgap : ∀ x : ℕ, (i : ℕ) ≤ x → x < y → cnt K.I₁ x < cnt K.C₁ x) :
    Feas (insert j (K.C₁.erase i)) K.I₁ := by
  have hF := feas_of_padded K.hL₁
  refine ⟨?_, fun x => ?_⟩
  · have hjn : j ∉ K.C₁.erase i := fun h => hjC (mem_erase.mp h).2
    rw [Finset.card_insert_of_notMem hjn, Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩
    have := hF.1
    omega
  · have h1 := cnt_insert_erase hi hjC x
    have h2 := hF.2 x
    by_cases hx1 : (i : ℕ) ≤ x
    · by_cases hx2 : (j : ℕ) ≤ x
      · rw [if_pos hx1, if_pos hx2] at h1; omega
      · have := hgap x hx1 (by omega)
        rw [if_pos hx1, if_neg hx2] at h1; omega
    · have hx2 : ¬ (j : ℕ) ≤ x := by omega
      rw [if_neg hx1, if_neg hx2] at h1; omega

/-- **No odd positive column is selected.** -/
theorem no_odd : ∀ i : Fin p, 0 < (i : ℕ) → Odd (i : ℕ) → i ∉ K.C₁ := by
  classical
  intro i0 hi0 hodd hmem
  set S := K.C₁.filter (fun k : Fin p => Odd (k : ℕ)) with hS
  have hne : S.Nonempty := ⟨i0, mem_filter.mpr ⟨hmem, hodd⟩⟩
  set i := S.min' hne with hi_def
  have hiS : i ∈ S := S.min'_mem hne
  have hFirst : K.FirstOdd i :=
    ⟨(mem_filter.mp hiS).2, (mem_filter.mp hiS).1, fun k hk hkC =>
      S.min'_le k (mem_filter.mpr ⟨hkC, hk⟩)⟩
  have hiodd : Odd (i : ℕ) := hFirst.1
  have hi1 : 1 ≤ (i : ℕ) := by rw [Nat.odd_iff] at hiodd; omega
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := exists_cut hFirst
  -- the odd index `j ∈ {y - 1, y}`
  have hjex : ∃ j : Fin p, Odd (j : ℕ) ∧ (i : ℕ) ≤ j ∧ y ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ y := by
    by_cases hyo : Odd y
    · exact ⟨⟨y, hy2⟩, hyo, hy1, by simp, by simp⟩
    · have hyi : (i : ℕ) ≠ y := by
        intro h; rw [Nat.odd_iff] at hiodd hyo; omega
      refine ⟨⟨y - 1, by omega⟩, ?_, by simp; omega, by simp; omega, by simp⟩
      simp only
      rw [Nat.odd_iff] at hiodd hyo ⊢
      omega
  obtain ⟨j, hjodd, hij, hj1, hj2⟩ := hjex
  have hj0 : 0 < (j : ℕ) := by omega
  by_cases hA : j = i ∨ j ∈ K.C₁
  · have hjC : j ∈ K.C₁ := by
      rcases hA with h | h
      · rw [h]; exact hFirst.2.1
      · exact h
    have h1 := K.A_diag hy3 hjC hj1 hj2
    have h2 := K.hd j hj0
    rw [h1] at h2
    have : ¬ Even (j : ℕ) := Nat.not_even_iff_odd.mpr hjodd
    rw [if_neg this] at h2
    exact one_ne_zero h2
  · push Not at hA
    have hjC := hA.2
    have hij' : (i : ℕ) < j := lt_of_le_of_ne hij (fun h => hA.1 (Fin.ext h.symm))
    have hrow := K.row_first hFirst j
    rw [K.rhs_eq_proj hy3 hj1 hj2 (by exact_mod_cast hij)] at hrow
    have hAij : K.A i j = (K.L₁ * Mq p) i j := mul_left_cancel₀ K.hu0 hrow
    have hF := K.feas_replace (y := y) hFirst.2.1 hjC hij' hj2 hy4
    have hne := proj_ne_zero K.hL₁ hFirst.2.1 hjC hF
    have hz := K.hz i j (by omega) (by exact_mod_cast hij') (by
      have h3 := hFirst.1
      rw [Nat.odd_iff] at hjodd h3
      rw [Nat.even_iff]; omega)
    exact hne (hAij ▸ hz)

end Core

end SkewRestorationClock.Domino
