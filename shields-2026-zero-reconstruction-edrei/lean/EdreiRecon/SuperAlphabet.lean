/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.PolyaFrequency
import Shields.Combinatorics.Young.LGVOddPaths

/-!
# The rational Schoenberg--Edrei coefficients are the two-alphabet specialization

`EdreiRecon.PolyaFrequency` builds the coefficient sequence of a rational Schoenberg--Edrei
symbol

`D(z) = ∏_{i < a}(1 + α_i z) / ∏_{j < b}(1 - β_j z)`

by convolution: `edreiSeq` folds the Cauchy product over the root factors `rootSeq` and the
geometric factors `geomSeq`.  `Shields.Combinatorics.Young.JacobiTrudi` builds the same sequence
combinatorially, as `Shields.superHom b a m β α = ∑_{p+q=m} h_p(β) e_q(α)`, with the factors
defined as the one-row and one-column Schur polynomials they are.  This module proves the two
agree, which is what lets the shared library's supersymmetric machinery -- skew Jacobi--Trudi and
the hook criterion -- speak about *this* paper's symbols.

* **The two factors.**  `completeHom_eq_homSeq` is `h_p(β_0, …, β_{b-1})` as the `p`-th
  coefficient of `∏_{j<b}(1 - β_j z)⁻¹`, and `elemHom_eq_elemSeq` is `e_q(α_0, …, α_{a-1})` as
  the `q`-th coefficient of `∏_{i<a}(1 + α_i z)`.  Both go by induction on the number of
  variables, peeling the largest letter.
* **The peel is a path fiber.**  A one-row tableau is awkward to cut; the path model of
  `Shields.Combinatorics.Young.LGVPaths` is not.  `Shields.hPaths_sum_eq_completeHom` presents
  `h_p` as a sum over monotone profiles `q` with `q 0 = 0` and `q i = p` from height `b` on, and
  the abscissa `q b` fibers that set: below height `b` the profile is a path across `b` heights
  ending at `q b`, and the last step contributes `β_b^{p - q b}`.  The truncation is `truncPath`,
  `n ↦ min (q n) j`, whose monotonicity is free, and `extendPath` is its inverse.
  `sum_hPaths_filter` is that fiber and `sum_ePaths_filter` its unit-step counterpart, where the
  fiber runs over the two abscissae a single step can reach.
* **The product.**  `superHom_eq_edreiSeq` folds the two together: `superHom` is the Cauchy
  product of the factors by definition, and `edreiSeq` is the same product of the same power
  series, so `PowerSeries.mk` identifies them.

Sorry-free.
-/

namespace EdreiRecon

open Finset

/-! ## Peeling the last factor off a convolution -/

section Convolution

variable {R : Type*} [CommRing R]

/-- A coefficient sequence is determined by its power series. -/
theorem seq_eq_of_mk_eq {f g : ℕ → R} (h : PowerSeries.mk f = PowerSeries.mk g) : f = g := by
  funext n
  simpa using congrArg (PowerSeries.coeff n) h

/-- The convolution fold splits at any point: through the power series it is a product. -/
theorem convSeqList_append (l₁ l₂ : List (ℕ → R)) :
    convSeqList (l₁ ++ l₂) = convCoeff (convSeqList l₁) (convSeqList l₂) := by
  refine seq_eq_of_mk_eq ?_
  rw [mk_convSeqList, mk_convCoeff, mk_convSeqList, mk_convSeqList, List.map_append,
    List.prod_append]

/-- The convolution fold peels from the front by definition; through the power series it peels
from the back as well. -/
theorem convSeqList_append_singleton (l : List (ℕ → R)) (f : ℕ → R) :
    convSeqList (l ++ [f]) = convCoeff f (convSeqList l) := by
  refine seq_eq_of_mk_eq ?_
  rw [mk_convSeqList, mk_convCoeff, mk_convSeqList, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, mul_comm]

/-- The coefficient sequence of `∏_{i < a} (1 + α_i z)`. -/
def elemSeq (α : ℕ → R) (a : ℕ) : ℕ → R := listSeq ((List.range a).map α)

/-- The coefficient sequence of `∏_{j < b} (1 - β_j z)⁻¹`. -/
def homSeq (β : ℕ → R) (b : ℕ) : ℕ → R :=
  convSeqList (((List.range b).map β).map geomSeq)

theorem elemSeq_zero (α : ℕ → R) : elemSeq α 0 = rootSeq 0 := by
  rw [elemSeq, List.range_zero, List.map_nil, listSeq_nil]

theorem homSeq_zero (β : ℕ → R) : homSeq β 0 = rootSeq 0 := by
  rw [homSeq, List.range_zero, List.map_nil, List.map_nil, convSeqList_nil]

theorem elemSeq_succ (α : ℕ → R) (a : ℕ) :
    elemSeq α (a + 1) = convCoeff (rootSeq (α a)) (elemSeq α a) := by
  rw [elemSeq, elemSeq, listSeq, listSeq, List.range_succ, List.map_append, List.map_singleton,
    List.map_append, List.map_singleton, convSeqList_append_singleton]

theorem homSeq_succ (β : ℕ → R) (b : ℕ) :
    homSeq β (b + 1) = convCoeff (geomSeq (β b)) (homSeq β b) := by
  rw [homSeq, homSeq, List.range_succ, List.map_append, List.map_singleton,
    List.map_append, List.map_singleton, convSeqList_append_singleton]

end Convolution

/-! ## Truncating and extending a profile -/

section Profiles

/-- A profile cut off at an abscissa: the path that follows `q` until it reaches `j` and stands
there.  Monotonicity is free, which is why the fiber bijection is stated with `min` rather than
with a case split. -/
def truncPath (j : ℕ) (q : ℕ → ℕ) : ℕ → ℕ := fun n => min (q n) j

/-- A profile continued past its last height to `e`, the inverse of `truncPath`. -/
def extendPath (b e : ℕ) (q : ℕ → ℕ) : ℕ → ℕ := fun n => if n ≤ b then q n else e

@[simp] theorem truncPath_apply (j : ℕ) (q : ℕ → ℕ) (n : ℕ) :
    truncPath j q n = min (q n) j := rfl

@[simp] theorem extendPath_apply (b e : ℕ) (q : ℕ → ℕ) (n : ℕ) :
    extendPath b e q n = if n ≤ b then q n else e := rfl

theorem monotone_truncPath {q : ℕ → ℕ} (h : Monotone q) (j : ℕ) : Monotone (truncPath j q) :=
  fun _ _ hnm => min_le_min (h hnm) le_rfl

/-- The truncation lands in the even paths one height shorter. -/
theorem truncPath_mem_hPaths {b e j : ℕ} {q : ℕ → ℕ} (hq : q ∈ Shields.hPaths (b + 1) 0 e)
    (hb : q b = j) : truncPath j q ∈ Shields.hPaths b 0 j := by
  refine Shields.mem_hPaths.mpr ⟨?_, monotone_truncPath (Shields.hPaths_mono hq) j, ?_⟩
  · rw [truncPath_apply, Shields.hPaths_zero hq]
    exact Nat.zero_min j
  · intro i hi
    rw [truncPath_apply]
    refine min_eq_right ?_
    rw [← hb]
    exact Shields.hPaths_mono hq hi

/-- The extension lands in the even paths one height longer. -/
theorem extendPath_mem_hPaths {b e j : ℕ} {q : ℕ → ℕ} (hq : q ∈ Shields.hPaths b 0 j)
    (hj : j ≤ e) : extendPath b e q ∈ Shields.hPaths (b + 1) 0 e := by
  refine Shields.mem_hPaths.mpr ⟨?_, ?_, ?_⟩
  · rw [extendPath_apply, ite_eq_left (Nat.zero_le b)]
    exact Shields.hPaths_zero hq
  · intro n m hnm
    rw [extendPath_apply, extendPath_apply]
    by_cases hm : m ≤ b
    · rw [ite_eq_left (le_trans hnm hm), ite_eq_left hm]
      exact Shields.hPaths_mono hq hnm
    · rw [ite_eq_right hm]
      by_cases hn : n ≤ b
      · rw [ite_eq_left hn]
        calc q n ≤ q b := Shields.hPaths_mono hq hn
          _ = j := Shields.hPaths_top hq le_rfl
          _ ≤ e := hj
      · rw [ite_eq_right hn]
  · intro i hi
    rw [extendPath_apply, ite_eq_right (by omega)]

theorem extendPath_top {b e j : ℕ} {q : ℕ → ℕ} (hq : q ∈ Shields.hPaths b 0 j) :
    extendPath b e q b = j := by
  rw [extendPath_apply, ite_eq_left le_rfl]
  exact Shields.hPaths_top hq le_rfl

theorem truncPath_extendPath {b e j : ℕ} {q : ℕ → ℕ} (hq : q ∈ Shields.hPaths b 0 j)
    (hj : j ≤ e) : truncPath j (extendPath b e q) = q := by
  funext n
  rw [truncPath_apply, extendPath_apply]
  by_cases hn : n ≤ b
  · rw [ite_eq_left hn]
    exact min_eq_left (le_trans (Shields.hPaths_mono hq hn)
      (le_of_eq (Shields.hPaths_top hq le_rfl)))
  · rw [ite_eq_right hn, Shields.hPaths_top hq (by omega)]
    exact min_eq_right hj

theorem extendPath_truncPath {b e j : ℕ} {q : ℕ → ℕ} (hq : q ∈ Shields.hPaths (b + 1) 0 e)
    (hb : q b = j) : extendPath b e (truncPath j q) = q := by
  funext n
  rw [extendPath_apply, truncPath_apply]
  by_cases hn : n ≤ b
  · rw [ite_eq_left hn]
    refine min_eq_left ?_
    rw [← hb]
    exact Shields.hPaths_mono hq hn
  · rw [ite_eq_right hn, Shields.hPaths_top hq (by omega)]

/-- Below the top height the truncation has not moved, so the two weights differ by the last
step alone. -/
theorem pathWeight_truncPath {R : Type*} [CommRing R] (β : ℕ → R) {b e j : ℕ} {q : ℕ → ℕ}
    (hq : q ∈ Shields.hPaths (b + 1) 0 e) (hb : q b = j) :
    Shields.pathWeight (b + 1) β q = β b ^ (e - j) * Shields.pathWeight b β (truncPath j q) := by
  rw [Shields.pathWeight, Shields.pathWeight, Finset.prod_range_succ,
    Shields.hPaths_top hq (le_refl (b + 1)), hb, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hib : i < b := Finset.mem_range.mp hi
  have h1 : min (q i) j = q i := by
    refine min_eq_left ?_
    rw [← hb]
    exact Shields.hPaths_mono hq (by omega)
  have h2 : min (q (i + 1)) j = q (i + 1) := by
    refine min_eq_left ?_
    rw [← hb]
    exact Shields.hPaths_mono hq (by omega)
  rw [truncPath_apply, truncPath_apply, h1, h2]

end Profiles

/-! ## The even factor: peeling the top height off a path -/

section Even

variable {R : Type*} [CommRing R]

/-- **The fiber of the top abscissa.**  An even path across `b + 1` heights from `0` to `e` that
stands at `j` when it reaches height `b` is an even path across `b` heights from `0` to `j`,
followed by one step of length `e - j`, which contributes `β_b^{e-j}`. -/
theorem sum_hPaths_filter (β : ℕ → R) {b e j : ℕ} (hj : j ≤ e) :
    ∑ q ∈ (Shields.hPaths (b + 1) 0 e).filter (fun q => q b = j),
        Shields.pathWeight (b + 1) β q
      = β b ^ (e - j) * ∑ q ∈ Shields.hPaths b 0 j, Shields.pathWeight b β q := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (i := truncPath j) (j := extendPath b e) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact truncPath_mem_hPaths hq.1 hq.2
  · intro q hq
    exact Finset.mem_filter.mpr ⟨extendPath_mem_hPaths hq hj, extendPath_top hq⟩
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact extendPath_truncPath hq.1 hq.2
  · intro q hq
    exact truncPath_extendPath hq hj
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact pathWeight_truncPath β hq.1 hq.2

/-- **`h_p` in one more variable.**  The complete homogeneous polynomial in `b + 1` variables is
the sum over the number of copies of the last letter. -/
theorem completeHom_succ (β : ℕ → R) (b p : ℕ) :
    Shields.completeHom (b + 1) p β
      = ∑ j ∈ Finset.range (p + 1), β b ^ (p - j) * Shields.completeHom b j β := by
  classical
  have hsum := Shields.hPaths_sum_eq_completeHom (b + 1) 0 p β
  rw [zero_add] at hsum
  rw [← hsum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun q : ℕ → ℕ => q b) (t := Finset.range (p + 1)) (f := Shields.pathWeight (b + 1) β)
    (fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (Shields.hPaths_le hq b).2))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := Shields.hPaths_sum_eq_completeHom b 0 j β
  rw [zero_add] at h
  rw [sum_hPaths_filter β hjp, h]

end Even

/-! ## The odd factor: peeling the top height off a unit-step path -/

section Odd

variable {R : Type*} [CommRing R]

theorem truncPath_mem_ePaths {a e j : ℕ} {q : ℕ → ℕ} (hq : q ∈ Shields.ePaths (a + 1) 0 e)
    (ha : q a = j) : truncPath j q ∈ Shields.ePaths a 0 j := by
  have hq' := Shields.ePaths_mem hq
  refine Shields.mem_ePaths.mpr ⟨truncPath_mem_hPaths hq' ha, ?_⟩
  intro i hi
  have h1 : min (q i) j = q i := by
    refine min_eq_left ?_
    rw [← ha]
    exact Shields.hPaths_mono hq' (by omega)
  have h2 : min (q (i + 1)) j = q (i + 1) := by
    refine min_eq_left ?_
    rw [← ha]
    exact Shields.hPaths_mono hq' (by omega)
  rw [truncPath_apply, truncPath_apply, h1, h2]
  exact Shields.ePaths_step hq (by omega)

theorem extendPath_mem_ePaths {a e j : ℕ} {q : ℕ → ℕ} (hq : q ∈ Shields.ePaths a 0 j)
    (hj : j ≤ e) (hstep : e ≤ j + 1) : extendPath a e q ∈ Shields.ePaths (a + 1) 0 e := by
  have hq' := Shields.ePaths_mem hq
  refine Shields.mem_ePaths.mpr ⟨extendPath_mem_hPaths hq' hj, ?_⟩
  intro i hi
  rw [extendPath_apply, extendPath_apply]
  by_cases hia : i + 1 ≤ a
  · rw [ite_eq_left hia, ite_eq_left (by omega)]
    exact Shields.ePaths_step hq (by omega)
  · rw [ite_eq_right hia]
    have hia' : i = a := by omega
    rw [hia', ite_eq_left le_rfl, Shields.hPaths_top hq' le_rfl]
    omega

/-- **The fiber of the top abscissa, with unit steps.**  A unit-step path across `a + 1` heights
from `0` to `e` standing at `j` at height `a` is a unit-step path across `a` heights from `0` to
`j`; the last step contributes `α_a^{e-j}`, and `e - j ≤ 1`. -/
theorem sum_ePaths_filter (α : ℕ → R) {a e j : ℕ} (hj : j ≤ e) (hstep : e ≤ j + 1) :
    ∑ q ∈ (Shields.ePaths (a + 1) 0 e).filter (fun q => q a = j),
        Shields.pathWeight (a + 1) α q
      = α a ^ (e - j) * ∑ q ∈ Shields.ePaths a 0 j, Shields.pathWeight a α q := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (i := truncPath j) (j := extendPath a e) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact truncPath_mem_ePaths hq.1 hq.2
  · intro q hq
    exact Finset.mem_filter.mpr ⟨extendPath_mem_ePaths hq hj hstep,
      extendPath_top (Shields.ePaths_mem hq)⟩
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact extendPath_truncPath (Shields.ePaths_mem hq.1) hq.2
  · intro q hq
    exact truncPath_extendPath (Shields.ePaths_mem hq) hj
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact pathWeight_truncPath α (Shields.ePaths_mem hq.1) hq.2

/-- A unit-step path across `a + 1` heights reaching `e` stands at `e` or `e - 1` at height
`a`. -/
private theorem ePaths_top_cases {a e : ℕ} {q : ℕ → ℕ} (hq : q ∈ Shields.ePaths (a + 1) 0 e) :
    e ≤ q a + 1 ∧ q a ≤ e := by
  have hq' := Shields.ePaths_mem hq
  have h1 : q (a + 1) = e := Shields.hPaths_top hq' le_rfl
  have h2 := Shields.ePaths_step hq (Nat.lt_succ_self a)
  have h3 : q a ≤ q (a + 1) := Shields.hPaths_mono hq' (Nat.le_succ a)
  omega

/-- **`e_q` in one more variable.**  Either the last letter appears once or it does not appear:
a column is a subset. -/
theorem elemHom_succ (α : ℕ → R) (a q : ℕ) :
    Shields.elemHom (a + 1) (q + 1) α
      = Shields.elemHom a (q + 1) α + α a * Shields.elemHom a q α := by
  classical
  have hsum := Shields.ePaths_sum_eq_elemHom (a + 1) 0 (q + 1) α
  rw [zero_add] at hsum
  have hmaps : ∀ x ∈ Shields.ePaths (a + 1) 0 (q + 1), x a ∈ ({q, q + 1} : Finset ℕ) := by
    intro x hx
    have hx' := ePaths_top_cases hx
    have hxa : x a = q ∨ x a = q + 1 := by omega
    rcases hxa with h | h <;> simp [h]
  rw [← hsum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : ℕ → ℕ => x a) (t := ({q, q + 1} : Finset ℕ))
    (f := Shields.pathWeight (a + 1) α) hmaps]
  have hne : q ≠ q + 1 := by omega
  rw [Finset.sum_pair hne]
  have e1 := Shields.ePaths_sum_eq_elemHom a 0 q α
  have e2 := Shields.ePaths_sum_eq_elemHom a 0 (q + 1) α
  rw [zero_add] at e1 e2
  rw [sum_ePaths_filter α (by omega) (by omega), sum_ePaths_filter α (le_refl (q + 1)) (by omega),
    e1, e2]
  have hp1 : q + 1 - q = 1 := by omega
  have hp2 : q + 1 - (q + 1) = 0 := by omega
  rw [hp1, hp2, pow_one, pow_zero, one_mul, add_comm]

end Odd

/-! ## The identification -/

section Identify

variable {R : Type*} [CommRing R]

/-- With no letters a one-row tableau exists only for the empty row. -/
theorem completeHom_zero_height (β : ℕ → R) (p : ℕ) :
    Shields.completeHom 0 p β = if p = 0 then 1 else 0 := by
  match p with
  | 0 => rw [ite_eq_left rfl, Shields.completeHom_zero]
  | (n + 1) =>
      rw [ite_eq_right (by omega), Shields.completeHom, Shields.skewSchur_bot]
      exact Shields.schur_eq_zero_of_lt_colLen (j := 0) β
        (by rw [Shields.colLen_rect_of_lt (show 0 < n + 1 by omega)]; omega)

/-- With no letters a one-column tableau exists only for the empty column. -/
theorem elemHom_zero_height (α : ℕ → R) (q : ℕ) :
    Shields.elemHom 0 q α = if q = 0 then 1 else 0 := by
  match q with
  | 0 => rw [ite_eq_left rfl, Shields.elemHom_zero]
  | (n + 1) =>
      rw [ite_eq_right (by omega), Shields.elemHom, Shields.skewSchur_bot]
      exact Shields.schur_eq_zero_of_lt_colLen (j := 0) α
        (by rw [Shields.colLen_rect_of_lt (show 0 < 1 by omega)]; omega)

/-- **`h_p(β_0, …, β_{b-1})` is the `p`-th coefficient of `∏_{j<b}(1 - β_j z)⁻¹`.** -/
theorem completeHom_eq_homSeq (β : ℕ → R) (b p : ℕ) :
    Shields.completeHom b p β = homSeq β b p := by
  induction b generalizing p with
  | zero =>
      rw [homSeq_zero, rootSeq_zero_eq_delta, completeHom_zero_height]
  | succ b ih =>
      rw [homSeq_succ, convCoeff, completeHom_succ]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [geomSeq_apply, ih]

/-- **`e_q(α_0, …, α_{a-1})` is the `q`-th coefficient of `∏_{i<a}(1 + α_i z)`.** -/
theorem elemHom_eq_elemSeq (α : ℕ → R) (a q : ℕ) :
    Shields.elemHom a q α = elemSeq α a q := by
  induction a generalizing q with
  | zero =>
      rw [elemSeq_zero, rootSeq_zero_eq_delta, elemHom_zero_height]
  | succ a ih =>
      rw [elemSeq_succ]
      match q with
      | 0 => rw [convCoeff_rootSeq_zero, Shields.elemHom_zero, ← ih 0, Shields.elemHom_zero]
      | (n + 1) =>
          rw [convCoeff_rootSeq_succ, elemHom_succ, ih (n + 1), ih n]

end Identify

/-! ## The whole alphabet -/

section Super

variable {R : Type*} [CommRing R]

/-- The coefficient sequence of the rational Schoenberg--Edrei symbol at parameters read off two
functions: `b` denominator parameters `β_0, …, β_{b-1}` and `a` numerator parameters
`α_0, …, α_{a-1}`. -/
noncomputable def superSeq (β α : ℕ → R) (b a : ℕ) : ℕ → R :=
  convCoeff (elemSeq α a) (homSeq β b)

/-- **The two-alphabet coefficient is the rational symbol's coefficient.**  `superHom` is the
Cauchy product `∑_{p+q=m} h_p(β) e_q(α)` by definition; `superSeq` is the Cauchy product of the
same two factors. -/
theorem superHom_eq_superSeq (β α : ℕ → R) (b a m : ℕ) :
    Shields.superHom b a m β α = superSeq β α b a m := by
  rw [Shields.superHom, superSeq, convCoeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [completeHom_eq_homSeq, elemHom_eq_elemSeq, mul_comm]

end Super

section SuperReal

/-- `superSeq` is `edreiSeq` at the parameter lists the two functions enumerate. -/
theorem superSeq_eq_edreiSeq (β α : ℕ → ℝ) (b a : ℕ) :
    superSeq β α b a = edreiSeq ((List.range a).map α) ((List.range b).map β) := by
  rw [superSeq, edreiSeq, convSeqList_append, elemSeq, listSeq, homSeq]

/-- **The rational Schoenberg--Edrei coefficients are the two-alphabet specialization.**  This is
the identification the shared library's supersymmetric machinery needs in order to speak about
this paper's symbols: `edreiSeq` is built by convolution and `superHom` combinatorially, and they
are the same sequence. -/
theorem edreiSeq_eq_superHom (β α : ℕ → ℝ) (b a : ℕ) (m : ℕ) :
    edreiSeq ((List.range a).map α) ((List.range b).map β) m = Shields.superHom b a m β α := by
  rw [← superSeq_eq_edreiSeq, superHom_eq_superSeq]

end SuperReal

end EdreiRecon
