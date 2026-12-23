-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/SeamRecursion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/SeamRecursion.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/SeamRecursion.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.SeamPolynomial
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# First-run recursion of the weighted seam polynomial

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:weighted-seam-ribbon`).

For weights `x, q` in a commutative ring, `seamSum x q p L` is the sum over cut sets
`T ⊆ (p, L)` of `(-1)^{|T|} ∏_{i ∈ T} q_i ∏_{runs} x_{run length}`, the runs being measured from
the left end `p`.  The seam polynomial `W_L(x; q)` evaluates to `seamSum x q 0 L`
(`seamPoly_eval`), and conditioning on the first cut gives
`W(p, L) = x_{L-p} - ∑_{m ∈ (p, L)} q_m x_{m-p} W(m, L)` (`seamSum_first_cut`).  This is the
recursion by which the ordered block inverse of the marked-band matrix is expanded: one first
port, then the inverse of the remaining chain.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial Finset

variable {A : Type*} [CommRing A]

/-- The seam sum over cut sets of the open interval `(p, L)`. -/
def seamSum (x q : ℕ → A) (p L : ℕ) : A :=
  ∑ T ∈ (Finset.Ioo p L).powerset,
    (-1 : A) ^ T.card * (∏ i ∈ T, q i) * ((runsAux L p (T.sort (· ≤ ·))).map x).prod

/-- The weighted seam polynomial evaluates to the seam sum from `0`. -/
theorem seamPoly_eval (x q : ℕ → A) (L : ℕ) :
    aeval (Sum.elim x q) (seamPoly L) = seamSum x q 0 L := by
  have hI : Finset.Icc 1 (L - 1) = Finset.Ioo 0 L := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  unfold seamPoly seamSum
  rw [hI, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [monomial_cut, map_mul, map_mul, aeval_C, map_prod, map_list_prod, List.map_map]
  simp only [Sum.elim_inr, Sum.elim_inl, aeval_X, Function.comp_def, runLens, eq_intCast]
  simp

theorem seamSum_empty (x q : ℕ → A) (p L : ℕ) :
    (-1 : A) ^ (∅ : Finset ℕ).card * (∏ i ∈ (∅ : Finset ℕ), q i) *
        ((runsAux L p ((∅ : Finset ℕ).sort (· ≤ ·))).map x).prod = x (L - p) := by
  simp [runsAux]

theorem sum_powerset_first_cut (s : Finset ℕ) (g : Finset ℕ → A) :
    ∑ T ∈ s.powerset, g T = g ∅ +
      ∑ m ∈ s, ∑ T ∈ (s.filter (m < ·)).powerset, g (insert m T) := by
  classical
  have h1 : ∑ T ∈ s.powerset, g T = g ∅ + ∑ T ∈ s.powerset.erase ∅, g T := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s)]
  rw [h1, Finset.sum_sigma']
  congr 1
  symm
  refine Finset.sum_bij (fun a _ => insert a.1 a.2) ?_ ?_ ?_ ?_
  · rintro ⟨m, T⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter] at h
    simp only [Finset.mem_erase, Finset.mem_powerset]
    refine ⟨Finset.insert_ne_empty _ _, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h.1
    · exact (h.2 hi).1
  · rintro ⟨m, T⟩ h ⟨m', T'⟩ h' e
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter] at h h'
    simp only at e
    have hm : m = m' := by
      have a1 : m ∈ insert m' T' := e ▸ Finset.mem_insert_self m T
      have a2 : m' ∈ insert m T := e ▸ Finset.mem_insert_self m' T'
      rcases Finset.mem_insert.mp a1 with h3 | h3
      · exact h3
      · rcases Finset.mem_insert.mp a2 with h4 | h4
        · exact h4.symm
        · have := (h'.2 h3).2; have := (h.2 h4).2; omega
    subst hm
    have : T = T' := by
      ext i
      constructor
      · intro hi
        have : i ∈ insert m T' := e ▸ Finset.mem_insert_of_mem hi
        rcases Finset.mem_insert.mp this with rfl | h5
        · exact absurd (h.2 hi).2 (lt_irrefl _)
        · exact h5
      · intro hi
        have : i ∈ insert m T := e ▸ Finset.mem_insert_of_mem hi
        rcases Finset.mem_insert.mp this with rfl | h5
        · exact absurd (h'.2 hi).2 (lt_irrefl _)
        · exact h5
    rw [this]
  · intro T hT
    simp only [Finset.mem_erase, Finset.mem_powerset] at hT
    have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT.1
    refine ⟨⟨T.min' hne, T.erase (T.min' hne)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter,
        Finset.mem_erase]
      refine ⟨hT.2 (Finset.min'_mem T hne), fun i hi => ⟨hT.2 hi.2, ?_⟩⟩
      exact lt_of_le_of_ne (Finset.min'_le _ _ hi.2) (Ne.symm hi.1)
    · exact Finset.insert_erase (Finset.min'_mem T hne)
  · intro a _; rfl

/-- First-cut recursion: `W(p, L) = x_{L-p} - ∑_{m ∈ (p, L)} q_m x_{m-p} W(m, L)`. -/
theorem seamSum_first_cut (x q : ℕ → A) (p L : ℕ) :
    seamSum x q p L =
      x (L - p) - ∑ m ∈ Finset.Ioo p L, q m * x (m - p) * seamSum x q m L := by
  classical
  unfold seamSum
  rw [sum_powerset_first_cut, seamSum_empty x q p L, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hfilt : (Finset.Ioo p L).filter (m < ·) = Finset.Ioo m L := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm ⊢
    omega
  rw [hfilt, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT' : T ⊆ Finset.Ioo m L := Finset.mem_powerset.mp hT
  have hmT : m ∉ T := fun h => lt_irrefl _ (Finset.mem_Ioo.mp (hT' h)).1
  have hmin : ∀ b ∈ T, m ≤ b := fun b hb => (Finset.mem_Ioo.mp (hT' hb)).1.le
  rw [Finset.card_insert_of_notMem hmT, Finset.prod_insert hmT,
    Finset.sort_insert (r := fun a b : ℕ => a ≤ b) hmin hmT]
  simp only [runsAux, List.map_cons, List.prod_cons, pow_succ]
  ring

/-- The strictly upper triangular coupling `U_{p,m} = q_m x_{m-p}` (`p < m`) of the ports. -/
def seamCoupling (x q : ℕ → A) (L : ℕ) : Matrix (Fin L) (Fin L) A :=
  Matrix.of fun p m => if p < m then q m * x (m - p) else 0

/-- The seam sums from the successive left ends solve the unitriangular system
`(1 + U) W = (x_{L-p})_p`: the ordered block inverse of the port chain. -/
theorem seamSum_linear_system (x q : ℕ → A) (L : ℕ) :
    (1 + seamCoupling x q L).mulVec (fun p : Fin L => seamSum x q p L) =
      fun p : Fin L => x (L - p) := by
  funext p
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, seamSum_first_cut x q p L]
  simp only [Matrix.mulVec, dotProduct, seamCoupling, Matrix.of_apply, ite_mul, zero_mul,
    Fin.lt_def]
  have := Fin.sum_univ_eq_sum_range
    (fun m => if p.val < m then q m * x (m - p.val) * seamSum x q m L else 0) L
  rw [this, ← Finset.sum_filter]
  have hf : (Finset.range L).filter (fun m => p.val < m) = Finset.Ioo p.val L := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; have := p.2; omega
  rw [hf]; ring

/-- The coupling matrix is strictly upper triangular, so `1 + U` has determinant one and the
linear system determines the seam sums. -/
theorem det_one_add_seamCoupling (x q : ℕ → A) (L : ℕ) :
    (1 + seamCoupling x q L).det = 1 := by
  have h : (1 + seamCoupling x q L).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    have : ¬ i < j := not_lt.mpr hij.le
    simp [seamCoupling, hne, this]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [seamCoupling]

end SkewRibbonPeriod
