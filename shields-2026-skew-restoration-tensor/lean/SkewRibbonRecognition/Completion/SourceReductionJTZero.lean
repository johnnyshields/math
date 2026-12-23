-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionJTZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionJTZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionJTZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionJTInsert

/-!
# A private cut of negative height

Formalizes the vanishing clause of `shields-2026-skew-ribbon-recognition.tex`
(`rt:principal-star`, "The actual source blocks and endpoint records"): for `x < y` the bordered
determinant with inserted row `r x + s` and column `r y + t` is zero, because the rows at or
below `r x + v` (the first `2 x + 1` native blocks and the inserted row) are supported on the
columns at or below `r x + v`, one fewer.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {R : Type*} [CommRing R]

/-- A square matrix having a set `S` of rows supported on a smaller set `T` of columns has
determinant zero. -/
theorem det_eq_zero_of_support {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R)
    (S T : Finset n) (hST : T.card < S.card) (hz : ∀ i ∈ S, ∀ j ∉ T, M i j = 0) :
    M.det = 0 := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have : ∃ i ∈ S, σ i ∉ T := by
    by_contra hcon
    push Not at hcon
    have hsub : S.image σ ⊆ T := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact hcon i hi
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective] at this
    omega
  obtain ⟨i, hi, hσ⟩ := this
  rw [Finset.prod_eq_zero (Finset.mem_univ i)]
  · simp
  · simpa using hz i hi _ hσ

/-- The number of sorted positions whose value is at most `c` is the number of elements of the
set that are at most `c`. -/
theorem card_pos_le {I : Finset ℤ} {k : ℕ} (hI : I.card = k) (c : ℤ) :
    (Finset.univ.filter fun i : Fin k => I.orderEmbOfFin hI i ≤ c).card =
      (I.filter (· ≤ c)).card := by
  have : (Finset.univ.filter fun i : Fin k => I.orderEmbOfFin hI i ≤ c).image
      (I.orderEmbOfFin hI) = I.filter (· ≤ c) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨I.orderEmbOfFin_mem hI i, hi⟩
    · rintro ⟨hx, hxc⟩
      have : x ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, hxc, rfl⟩
  rw [← this, Finset.card_image_of_injective _ (I.orderEmbOfFin hI).injective]

/-- A sorted Jacobi--Trudi determinant vanishes when the rows at most `c` outnumber the columns at
most `c`, the rest of the rows being unconstrained and `h` vanishing on negative integers. -/
theorem jtDetK_eq_zero_of_count (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {k : ℕ}
    {I C : Finset ℤ} (hI : I.card = k) (hC : C.card = k) (c : ℤ)
    (hcount : (C.filter (· ≤ c)).card < (I.filter (· ≤ c)).card) : jtDetK h k I C hI hC = 0 := by
  unfold jtDetK
  refine det_eq_zero_of_support _ (Finset.univ.filter fun i : Fin k => I.orderEmbOfFin hI i ≤ c)
    (Finset.univ.filter fun j : Fin k => C.orderEmbOfFin hC j ≤ c) ?_ ?_
  · rwa [card_pos_le, card_pos_le]
  · intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hj
    exact hneg _ (sub_neg.2 (lt_of_le_of_lt hi hj))

section negative

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

theorem chain_le_top {Sp Sm : Finset ℤ} (hv : v < r) (hv0 : 0 ≤ v)
    (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1) (x : ℕ) :
    ∀ y ∈ chainUnion (nativeBlock r Sp Sm) (2 * x + 1), y ≤ r * (x : ℤ) + v := by
  intro y hy
  obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy
  have ha' := Finset.mem_range.1 ha
  have h1 := (nativeBlock_bounds hv hp hm a y hya).2
  have hr : 0 < r := by linarith
  rcases Nat.mod_two_eq_zero_or_one a with e | e
  · simp only [e, if_true] at h1
    have : ((a / 2 : ℕ) : ℤ) ≤ x := by exact_mod_cast (by omega : a / 2 ≤ x)
    nlinarith
  · simp only [e, one_ne_zero, if_false] at h1
    have : ((a / 2 : ℕ) : ℤ) + 1 ≤ x := by exact_mod_cast (by omega : a / 2 + 1 ≤ x)
    nlinarith

include d hs0 hs hsp ht0 ht htp in
/-- For `x < y` the bordered determinant vanishes (`rt:principal-star`: a private cut of negative
height). -/
theorem insDet_neg (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {x y M : ℕ} (hxy : x < y)
    (hyM : y ≤ M) : insDet h r Bp Bm Cp Cm s t x y M = 0 := by
  unfold insDet
  have hc := card_ins d hs0 hs hsp ht0 ht htp x y (2 * M + 1)
  rw [jtDet_eq h (k := _) rfl hc.symm]
  refine jtDetK_eq_zero_of_count h hneg _ _ (r * (x : ℤ) + v) ?_
  have hr : 0 < r := by linarith [d.hv, d.hv0]
  have n1 : r * (x : ℤ) + s ∉ chainUnion (nativeBlock r Bp Bm) (2 * x + 1) := by
    intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hmem
    exact rho_notmem_block d.hv d.hv0 d.hp d.hm hs0 hs hsp x a ha
  -- columns at most `c` lie in the first `2 x + 1` blocks
  have hsubC : (insert (r * (y : ℤ) + t) (chainUnion (nativeBlock r Cp Cm) (2 * M + 1))).filter
      (· ≤ r * (x : ℤ) + v) ⊆ chainUnion (nativeBlock r Cp Cm) (2 * x + 1) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    rcases Finset.mem_insert.1 hz1 with rfl | hz1
    · exfalso
      have h1 : (x : ℤ) + 1 ≤ y := by exact_mod_cast hxy
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      linarith [d.hv]
    · obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.1 hz1
      refine Finset.mem_biUnion.2 ⟨a, Finset.mem_range.2 ?_, hza⟩
      by_contra hcon
      have := rho_lt_block d.hv d.hv0 d.hp' d.hm' (s := v) le_rfl (x := x) (b := a)
        (by omega) z hza
      linarith
  have hsupI : insert (r * (x : ℤ) + s) (chainUnion (nativeBlock r Bp Bm) (2 * x + 1)) ⊆
      (insert (r * (x : ℤ) + s) (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))).filter
        (· ≤ r * (x : ℤ) + v) := by
    intro z hz
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ?_)
        obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.1 hz
        exact ⟨a, Finset.mem_range.2 (by have := Finset.mem_range.1 ha; omega), hza⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · linarith
      · exact chain_le_top d.hv d.hv0 d.hp d.hm x z hz
  have c1 := Finset.card_le_card hsubC
  have c2 := Finset.card_le_card hsupI
  rw [Finset.card_insert_of_notMem n1] at c2
  have c3 : (chainUnion (nativeBlock r Bp Bm) (2 * x + 1)).card =
      (chainUnion (nativeBlock r Cp Cm) (2 * x + 1)).card := by
    rw [chainUnion_card _ (fun a b hab => d.rr hab), chainUnion_card _ (fun a b hab => d.cc hab)]
    exact Finset.sum_congr rfl fun a _ => d.card_block a
  omega

end negative

end SkewRibbonRecognition
