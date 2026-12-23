-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/PoleOrder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/PoleOrder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/PoleOrder.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import SkewRibbonPeriod.Coincident.Entry.PathSum

/-!
# Regularity and residues at a transcendental element

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Each actual internal block has one simple `φ` pole
... The actual cap cofactors have smaller span and are `φ`-units."

Over a field `F` and an element `ε` of an `F`-field `K`, transcendental over `F`, an element `x` is
regular at `ε = 0` when `x Q(ε) = P(ε)` for polynomials `P`, `Q` over `F` with `Q(0) ≠ 0`
(`IsRegAt`).  Its residue is `P(0) / Q(0)` (`resAt`); by transcendence this does not depend on the
pair (`resAt_eq`).  Regular elements form a subring containing `F` and `ε`, and the residue is a
ring homomorphism on them that kills `ε` (`IsRegAt.add`, `resAt_mul`, `resAt_self`).  A regular
element with nonzero residue is a unit whose inverse is regular (`IsRegAt.inv`).

`resAt_top` is the coefficient extraction: if `∑_i ε^{e_i} V_i` vanishes with every `V_i` regular,
then the residue of the sum over the indices with `e_i = 0` vanishes.  For `φ = c h + d` affine in a
transcendental `h` with `c ≠ 0`, `φ` is transcendental as well (`transcendental_affine`).

Sorry-free.
-/

namespace SkewRibbonPeriod.PoleOrder

open Polynomial Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (ε : K)

/-- `x` is regular at `ε = 0`: `x Q(ε) = P(ε)` with `Q(0) ≠ 0`. -/
def IsRegAt (x : K) : Prop :=
  ∃ P Q : F[X], Q.eval 0 ≠ 0 ∧ x * aeval ε Q = aeval ε P

open Classical in
/-- The residue `P(0) / Q(0)` of a regular element, and `0` otherwise. -/
noncomputable def resAt (x : K) : F :=
  if h : IsRegAt (F := F) ε x then
    (Classical.choose h).eval 0 / (Classical.choose (Classical.choose_spec h)).eval 0
  else 0

variable {ε}

theorem aeval_ne_zero (hε : Transcendental F ε) {Q : F[X]} (hQ : Q.eval 0 ≠ 0) :
    aeval ε Q ≠ 0 := by
  intro h
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  exact hε ⟨Q, hQ0, h⟩

theorem aeval_injective (hε : Transcendental F ε) : Function.Injective (aeval (R := F) ε) :=
  (transcendental_iff_injective).mp hε

/-- **The residue does not depend on the pair.** -/
theorem resAt_eq (hε : Transcendental F ε) {x : K} {P Q : F[X]} (hQ : Q.eval 0 ≠ 0)
    (hx : x * aeval ε Q = aeval ε P) : resAt (F := F) ε x = P.eval 0 / Q.eval 0 := by
  have hr : IsRegAt (F := F) ε x := ⟨P, Q, hQ, hx⟩
  unfold resAt
  simp only [hr, ↓reduceDIte]
  set P' := Classical.choose hr
  obtain ⟨hQ', hx'⟩ := Classical.choose_spec (Classical.choose_spec hr)
  set Q' := Classical.choose (Classical.choose_spec hr)
  have e : P' * Q = P * Q' := by
    apply aeval_injective hε
    rw [map_mul, map_mul, ← hx, ← hx']
    ring
  have e0 := congrArg (Polynomial.eval 0) e
  rw [eval_mul, eval_mul] at e0
  rw [div_eq_div_iff hQ' hQ]
  exact e0

theorem isRegAt_algebraMap (c : F) : IsRegAt (F := F) ε (algebraMap F K c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem resAt_algebraMap (hε : Transcendental F ε) (c : F) :
    resAt ε (algebraMap F K c) = c := by
  rw [resAt_eq hε (P := C c) (Q := 1) (by simp) (by simp)]
  simp

theorem isRegAt_zero : IsRegAt (F := F) ε 0 := by simpa using isRegAt_algebraMap (ε := ε) (0 : F)

theorem isRegAt_one : IsRegAt (F := F) ε 1 := by simpa using isRegAt_algebraMap (ε := ε) (1 : F)

theorem isRegAt_self : IsRegAt (F := F) ε ε := ⟨X, 1, by simp, by simp⟩

theorem resAt_self (hε : Transcendental F ε) : resAt (F := F) ε ε = 0 := by
  rw [resAt_eq hε (P := X) (Q := 1) (by simp) (by simp)]
  simp

theorem resAt_zero (hε : Transcendental F ε) : resAt (F := F) ε 0 = 0 := by
  simpa using resAt_algebraMap (K := K) hε (0 : F)

theorem resAt_one (hε : Transcendental F ε) : resAt (F := F) ε 1 = 1 := by
  simpa using resAt_algebraMap (K := K) hε (1 : F)

theorem IsRegAt.add {x y : K} (hx : IsRegAt (F := F) ε x) (hy : IsRegAt (F := F) ε y) :
    IsRegAt (F := F) ε (x + y) := by
  obtain ⟨P, Q, hQ, ex⟩ := hx
  obtain ⟨P', Q', hQ', ey⟩ := hy
  refine ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], ?_⟩
  simp only [map_mul, map_add]
  rw [← ex, ← ey]; ring

theorem IsRegAt.mul {x y : K} (hx : IsRegAt (F := F) ε x) (hy : IsRegAt (F := F) ε y) :
    IsRegAt (F := F) ε (x * y) := by
  obtain ⟨P, Q, hQ, ex⟩ := hx
  obtain ⟨P', Q', hQ', ey⟩ := hy
  refine ⟨P * P', Q * Q', by simp [hQ, hQ'], ?_⟩
  simp only [map_mul]
  rw [← ex, ← ey]; ring

theorem IsRegAt.neg {x : K} (hx : IsRegAt (F := F) ε x) : IsRegAt (F := F) ε (-x) := by
  obtain ⟨P, Q, hQ, ex⟩ := hx
  exact ⟨-P, Q, hQ, by rw [map_neg, ← ex]; ring⟩

theorem IsRegAt.sub {x y : K} (hx : IsRegAt (F := F) ε x) (hy : IsRegAt (F := F) ε y) :
    IsRegAt (F := F) ε (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem IsRegAt.pow {x : K} (hx : IsRegAt (F := F) ε x) (k : ℕ) : IsRegAt (F := F) ε (x ^ k) := by
  induction k with
  | zero => simpa using isRegAt_one
  | succ k ih => rw [pow_succ]; exact ih.mul hx

theorem isRegAt_sum {ι : Type*} (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, IsRegAt (F := F) ε (f i)) :
    IsRegAt (F := F) ε (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegAt_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem isRegAt_prod {ι : Type*} (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, IsRegAt (F := F) ε (f i)) : IsRegAt (F := F) ε (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegAt_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (hf a (mem_insert_self _ _)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem IsRegAt.choose_pair {x : K} (hx : IsRegAt (F := F) ε x) :
    ∃ P Q : F[X], Q.eval 0 ≠ 0 ∧ x * aeval ε Q = aeval ε P := hx

theorem resAt_add (hε : Transcendental F ε) {x y : K} (hx : IsRegAt (F := F) ε x)
    (hy : IsRegAt (F := F) ε y) : resAt (F := F) ε (x + y) = resAt ε x + resAt ε y := by
  obtain ⟨P, Q, hQ, ex⟩ := hx
  obtain ⟨P', Q', hQ', ey⟩ := hy
  rw [resAt_eq hε hQ ex, resAt_eq hε hQ' ey,
    resAt_eq hε (P := P * Q' + P' * Q) (Q := Q * Q') (by simp [hQ, hQ'])
      (by simp only [map_mul, map_add]; rw [← ex, ← ey]; ring)]
  simp only [eval_add, eval_mul]
  field_simp

theorem resAt_mul (hε : Transcendental F ε) {x y : K} (hx : IsRegAt (F := F) ε x)
    (hy : IsRegAt (F := F) ε y) : resAt (F := F) ε (x * y) = resAt ε x * resAt ε y := by
  obtain ⟨P, Q, hQ, ex⟩ := hx
  obtain ⟨P', Q', hQ', ey⟩ := hy
  rw [resAt_eq hε hQ ex, resAt_eq hε hQ' ey,
    resAt_eq hε (P := P * P') (Q := Q * Q') (by simp [hQ, hQ'])
      (by simp only [map_mul]; rw [← ex, ← ey]; ring)]
  simp only [eval_mul]
  field_simp

theorem resAt_neg (hε : Transcendental F ε) {x : K} (hx : IsRegAt (F := F) ε x) :
    resAt (F := F) ε (-x) = -resAt ε x := by
  obtain ⟨P, Q, hQ, ex⟩ := hx
  rw [resAt_eq hε hQ ex, resAt_eq hε (P := -P) (Q := Q) hQ (by rw [map_neg, ← ex]; ring)]
  simp [neg_div]

theorem resAt_sub (hε : Transcendental F ε) {x y : K} (hx : IsRegAt (F := F) ε x)
    (hy : IsRegAt (F := F) ε y) : resAt (F := F) ε (x - y) = resAt ε x - resAt ε y := by
  rw [sub_eq_add_neg, resAt_add hε hx hy.neg, resAt_neg hε hy, sub_eq_add_neg]

theorem resAt_pow (hε : Transcendental F ε) {x : K} (hx : IsRegAt (F := F) ε x) (k : ℕ) :
    resAt (F := F) ε (x ^ k) = resAt ε x ^ k := by
  induction k with
  | zero => simpa using resAt_one hε
  | succ k ih => rw [pow_succ, resAt_mul hε (hx.pow k) hx, ih, pow_succ]

theorem resAt_sum (hε : Transcendental F ε) {ι : Type*} (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, IsRegAt (F := F) ε (f i)) :
    resAt (F := F) ε (∑ i ∈ s, f i) = ∑ i ∈ s, resAt ε (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using resAt_zero hε
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsRegAt (F := F) ε (f i) := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, resAt_add hε (hf a (mem_insert_self _ _)) (isRegAt_sum s hs),
      ih hs]

theorem resAt_prod (hε : Transcendental F ε) {ι : Type*} (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, IsRegAt (F := F) ε (f i)) :
    resAt (F := F) ε (∏ i ∈ s, f i) = ∏ i ∈ s, resAt ε (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using resAt_one hε
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsRegAt (F := F) ε (f i) := fun i hi => hf i (mem_insert_of_mem hi)
    rw [prod_insert ha, prod_insert ha,
      resAt_mul hε (hf a (mem_insert_self _ _)) (isRegAt_prod s hs), ih hs]

/-- **A `φ`-unit**: a regular element with nonzero residue is invertible with regular inverse, and
the residue of the inverse is the inverse of the residue. -/
theorem IsRegAt.inv (hε : Transcendental F ε) {x : K} (hx : IsRegAt (F := F) ε x)
    (h0 : resAt (F := F) ε x ≠ 0) :
    x ≠ 0 ∧ IsRegAt (F := F) ε x⁻¹ ∧ resAt (F := F) ε x⁻¹ = (resAt ε x)⁻¹ := by
  obtain ⟨P, Q, hQ, ex⟩ := hx
  rw [resAt_eq hε hQ ex] at h0 ⊢
  have hP : P.eval 0 ≠ 0 := by intro h; apply h0; rw [h, zero_div]
  have hPe := aeval_ne_zero hε hP
  have hQe := aeval_ne_zero hε hQ
  have hx0 : x ≠ 0 := by intro h; rw [h, zero_mul] at ex; exact hPe ex.symm
  have ex' : x⁻¹ * aeval ε P = aeval ε Q := by
    rw [← ex]; field_simp
  refine ⟨hx0, ⟨Q, P, hP, ex'⟩, ?_⟩
  rw [resAt_eq hε hP ex', inv_div]

/-- **Coefficient extraction.**  If `∑_i ε^{e_i} V_i = 0` with every `V_i` regular, the residue of
the sum of the `V_i` with `e_i = 0` vanishes. -/
theorem resAt_top (hε : Transcendental F ε) {ι : Type*} (s : Finset ι) (e : ι → ℕ) (V : ι → K)
    (hV : ∀ i ∈ s, IsRegAt (F := F) ε (V i)) (h : ∑ i ∈ s, ε ^ e i * V i = 0) :
    resAt (F := F) ε (∑ i ∈ s.filter (fun i => e i = 0), V i) = 0 := by
  classical
  have hreg : ∀ i ∈ s, IsRegAt (F := F) ε (ε ^ e i * V i) :=
    fun i hi => (isRegAt_self.pow _).mul (hV i hi)
  have h1 := congrArg (resAt (F := F) ε) h
  rw [resAt_sum hε s hreg, resAt_zero hε] at h1
  rw [resAt_sum hε _ fun i hi => hV i (mem_filter.mp hi).1, ← h1, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [resAt_mul hε (isRegAt_self.pow _) (hV i hi), resAt_pow hε isRegAt_self, resAt_self hε]
  split_ifs with he
  · rw [he]; simp
  · rw [zero_pow he, zero_mul]

/-- An element affine in a transcendental `h` with nonzero slope is transcendental. -/
theorem transcendental_affine {h : K} (hh : Transcendental F h) {c d : F} (hc : c ≠ 0) :
    Transcendental F (algebraMap F K c * h + algebraMap F K d) := by
  rintro ⟨P, hP, hev⟩
  apply hh
  refine ⟨P.comp (C c * X + C d), ?_, ?_⟩
  · intro h0
    have := congrArg natDegree h0
    rw [natDegree_comp, natDegree_zero] at this
    have hdeg : (C c * X + C d).natDegree = 1 := by
      rw [natDegree_add_C, natDegree_C_mul_X c hc]
    rw [hdeg, mul_one] at this
    obtain ⟨a, ha⟩ := natDegree_eq_zero.mp this
    rw [← ha] at h0
    have : (C a).comp (C c * X + C d) = C a := C_comp
    rw [this, C_eq_zero] at h0
    subst h0
    rw [← ha] at hev hP
    simp at hP
  · rw [aeval_comp]
    simp [hev]

end SkewRibbonPeriod.PoleOrder
