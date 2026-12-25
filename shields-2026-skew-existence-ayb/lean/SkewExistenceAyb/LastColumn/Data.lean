/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Kernel
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# `subsec:column-input`: the column data

The numbers of `eq:column-data`, the chain of sources `d = t_0 | … | t_k = q | t_{k+1} = b`, the
column lists of `eq:column-lists`, the column differences `c_y` of a free head and their ratios.
-/

namespace SkewExistenceAyb.LastColumn

open Finset Matrix SkewGluing

/-! ### The numbers -/

/-- **`eq:column-data`**: `N ≡ c (mod b)`, `0 ≤ e < d ≤ c < b` and the chain of sources
`d = t_0 | t_1 | … | t_k = q | t_{k+1} = b` with `t_i < t_{i+1}`.  `q > c` is allowed. -/
structure ColumnData where
  /-- The span. -/
  N : ℕ
  /-- The period below which the positive lists are periodic. -/
  b : ℕ
  /-- The residue of the span. -/
  c : ℕ
  /-- The displacement. -/
  e : ℕ
  /-- The first source. -/
  d : ℕ
  /-- The number of steps before `b`. -/
  k : ℕ
  /-- The sources, used at indices `0, …, k + 1`. -/
  t : ℕ → ℕ
  span_mod : N % b = c
  e_lt : e < d
  d_le : d ≤ c
  c_lt : c < b
  t_zero : t 0 = d
  t_last : t (k + 1) = b
  dvd_succ : ∀ i ≤ k, t i ∣ t (i + 1)
  lt_succ : ∀ i ≤ k, t i < t (i + 1)

namespace ColumnData

variable (C : ColumnData)

/-- The last step before `b`. -/
def q : ℕ := C.t C.k

/-- The center `r = c - e`. -/
def r : ℕ := C.c - C.e

/-- The exceptional grade `u_* = b - r`. -/
def uStar : ℕ := C.b - C.r

/-- The remainder `R_z = c mod z`. -/
def rem (z : ℕ) : ℕ := C.c % z

/-- The position `A_z = c - R_z`. -/
def site (z : ℕ) : ℕ := C.c - C.rem z

theorem site_dvd (z : ℕ) : z ∣ C.site z := by
  rw [site, rem]
  exact Nat.dvd_sub_mod C.c

theorem t_dvd {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.k + 1) : C.t i ∣ C.t j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => exact (ih (by omega)).trans (C.dvd_succ j (by omega))

theorem t_strictMono {i j : ℕ} (hij : i < j) (hj : j ≤ C.k + 1) : C.t i < C.t j := by
  induction j, hij using Nat.le_induction with
  | base => exact C.lt_succ i (by omega)
  | succ j _ ih => exact (ih (by omega)).trans (C.lt_succ j (by omega))

theorem d_dvd_t {i : ℕ} (hi : i ≤ C.k + 1) : C.d ∣ C.t i := C.t_zero ▸ C.t_dvd (Nat.zero_le i) hi

theorem t_dvd_b {i : ℕ} (hi : i ≤ C.k + 1) : C.t i ∣ C.b := C.t_last ▸ C.t_dvd hi le_rfl

theorem d_pos : 0 < C.d := lt_of_le_of_lt (Nat.zero_le _) C.e_lt

theorem t_pos {i : ℕ} (hi : i ≤ C.k + 1) : 0 < C.t i :=
  Nat.pos_of_dvd_of_pos (C.t_dvd_b hi) (lt_of_le_of_lt (Nat.zero_le _) C.c_lt)

/-- `z` is the last source dividing `x`. -/
def IsLastSource (x z : ℕ) : Prop :=
  ∃ i ≤ C.k + 1, C.t i = z ∧ z ∣ x ∧ ∀ j ≤ C.k + 1, C.t j ∣ x → j ≤ i

/-- Every multiple of `d` has a last source. -/
theorem exists_lastSource {x : ℕ} (hx : C.d ∣ x) : ∃ z, C.IsLastSource x z := by
  classical
  set s := (range (C.k + 2)).filter fun i => C.t i ∣ x with hs
  have hne : s.Nonempty := ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), C.t_zero.symm ▸ hx⟩⟩
  obtain ⟨hi1, hi2⟩ := mem_filter.1 (s.max'_mem hne)
  refine ⟨_, s.max' hne, Nat.lt_succ_iff.1 (mem_range.1 hi1), rfl, hi2, fun j hj h => ?_⟩
  exact s.le_max' j (mem_filter.2 ⟨mem_range.2 (by omega), h⟩)

end ColumnData

/-! ### The lists and the column differences -/

variable {K : Type*} [Field K]

/-- **`eq:column-lists`**: `P_u(h) = [Y]_{h+u, h+e}`, at fitting positive exponents. -/
def columnList (Y : ℕ → ℕ → K) (e u h : ℕ) : K := Y (h + u) (h + e)

/-- The individual entry `[C_A]_{ij}` of a word of span `N`, in exponent coordinates. -/
noncomputable def kernelEntry {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (i j : ℕ) : HField :=
  ent (cM hA hN) i (N - j)

/-- The column difference `c_y = [C]_{G+y, G+c} - [C]_{y, c}` of the head with origin `G`
against the initial head. -/
def columnDiff (X : ℕ → ℕ → K) (G c y : ℕ) : K := X (G + y) (G + c) - X y c

/-- The column ratio `α_w = c_{T+w} / c_T`. -/
def columnRatio (c : ℕ → K) (T w : ℕ) : K := c (T + w) / c T

theorem columnRatio_zero {c : ℕ → K} {T : ℕ} (h : c T ≠ 0) : columnRatio c T 0 = 1 := by
  rw [columnRatio, add_zero, div_self h]

/-! ### A check on a small instance -/

/-- `N = 10`, `b = 4`, `c = 2`, `e = 1`, `d = q = 2`, one step `2 → 4`. -/
def smallData : ColumnData where
  N := 10
  b := 4
  c := 2
  e := 1
  d := 2
  k := 0
  t i := if i = 0 then 2 else 4
  span_mod := rfl
  e_lt := by decide
  d_le := le_rfl
  c_lt := by decide
  t_zero := rfl
  t_last := rfl
  dvd_succ i hi := by
    obtain rfl : i = 0 := by omega
    decide
  lt_succ i hi := by
    obtain rfl : i = 0 := by omega
    decide

example : smallData.q = 2 ∧ smallData.r = 1 ∧ smallData.uStar = 3 ∧ smallData.rem 2 = 0
    ∧ smallData.site 4 = 0 := by decide

end SkewExistenceAyb.LastColumn
