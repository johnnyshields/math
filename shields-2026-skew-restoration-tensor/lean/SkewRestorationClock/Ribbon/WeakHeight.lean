/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WeakHeight.lean (prime occurrences)
import SkewRestorationClock.Ribbon.SortedPairing
import SkewRestorationClock.Ribbon.SortedSquare
import SkewRestorationClock.Ribbon.ColorCounts

/-!
# The weak height is nonnegative

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "A balanced interval of the proper lists gives a weak square if the
cumulative column count minus row count is nonnegative."

For the increasing pairing of the selected columns and rows of a padded inverse of `M_H` (lower
triangular), each column is at most its row (`padded_col_le_row`).  If `r_t < c_t`, the `t + 1` rows
`r_0, …, r_t` of the invertible selected square are supported on the `t` columns `c_0, …, c_{t-1}`,
and a `(t+1) × t` times `t × (t+1)` product cannot be the identity.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators

/-- A product `X * Y = 1` forces the inner dimension to be at least the outer one. -/
theorem card_le_of_mul_eq_one {K : Type*} [Field K] {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] (X : Matrix p q K) (Y : Matrix q p K) (h : X * Y = 1) :
    Fintype.card p ≤ Fintype.card q := by
  have := Matrix.rank_mul_le_left X Y
  rw [h, Matrix.rank_one] at this
  exact this.trans (Matrix.rank_le_card_width X)

section General

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- **Each column is at most its row** for the increasing pairing of a padded inverse. -/
theorem padded_col_le_row (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) (c : C) :
    ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ) := by
  classical
  by_contra hlt
  push Not at hlt
  have hrow : ∀ x y : C, ((x : Fin (m + 1)) : ℕ) ≤ (y : Fin (m + 1)) →
      ((e x : Fin (m + 1)) : ℕ) ≤ ((e y : Fin (m + 1)) : ℕ) := by
    intro x y hxy
    rcases Nat.lt_or_ge ((x : Fin (m + 1)) : ℕ) ((y : Fin (m + 1)) : ℕ) with h | h
    · exact (he x y h).le
    · have : x = y := Subtype.ext (Fin.ext (by omega))
      rw [this]
  let A := {d : C // ((d : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1))}
  let T := {d : C // ((d : Fin (m + 1)) : ℕ) < (c : Fin (m + 1))}
  have hcard : Fintype.card A = Fintype.card T + 1 := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have : Finset.univ.filter (fun d : C => ((d : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1))) =
        insert c (Finset.univ.filter fun d : C => ((d : Fin (m + 1)) : ℕ) < (c : Fin (m + 1))) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases Nat.lt_or_ge ((d : Fin (m + 1)) : ℕ) ((c : Fin (m + 1)) : ℕ) with h' | h'
        · exact Or.inr h'
        · exact Or.inl (Subtype.ext (Fin.ext (by omega)))
      · rintro (rfl | h)
        · exact le_rfl
        · exact h.le
    rw [this, Finset.card_insert_of_notMem]
    simp
  have hS : (Matrix.of fun d d' : C => mulMat m H (e d) d') *
      (Matrix.of fun d' d'' : C => L d' (e d'')) = 1 := by
    exact mul_eq_one_comm.mp (hL.squareInv_mul e)
  let X' : Matrix A T K := Matrix.of fun d d' => mulMat m H (e d.1) d'.1
  let Y' : Matrix T A K := Matrix.of fun d' d'' => L d'.1 (e d''.1)
  have hXY : X' * Y' = 1 := by
    ext d d''
    have h1 := congrFun (congrFun hS d.1) d''.1
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at h1
    simp only [X', Y', Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hz : ∀ d' : C, ¬ (((d' : Fin (m + 1)) : ℕ) < (c : Fin (m + 1))) →
        mulMat m H (e d.1) d' * L d' (e d''.1) = 0 := by
      intro d' hd'
      have h2 := hrow d.1 c d.2
      have : mulMat m H (e d.1) d' = 0 := by
        simp only [mulMat_apply, show ¬ ((d' : Fin (m + 1)) : ℕ) ≤ ((e d.1 : Fin (m + 1)) : ℕ) by
          omega, ↓reduceIte]
      rw [this, zero_mul]
    have hsum : ∑ d' : C, mulMat m H (e d.1) d' * L d' (e d''.1) =
        ∑ d' : T, mulMat m H (e d.1) d'.1 * L d'.1 (e d''.1) := by
      rw [← Finset.sum_filter_of_ne (p := fun d' : C =>
        ((d' : Fin (m + 1)) : ℕ) < (c : Fin (m + 1))) (fun d' _ hne => by
          by_contra hd'; exact hne (hz d' hd'))]
      exact Finset.sum_subtype _ (fun x => by simp) _
    rw [← hsum, h1]
    have hiff : (d.1 = d''.1) ↔ (d = d'') := Subtype.ext_iff.symm
    simp only [hiff]
  have := card_le_of_mul_eq_one X' Y' hXY
  omega

end General

variable {m : ℕ}

/-- **A padded inverse of `M_H`, `H = jtSeries`, has an increasingly paired selected square whose
determinant factors into connected whole functions and units.** -/
theorem exists_weakFactor {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) :
    ∃ e : C ≃ I, WeakFactor e := by
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hL)
  exact ⟨e, weakFactor_of_sorted he (padded_col_le_row hL e he)⟩

/-- **The paired counts of connected whole functions for two boards with equal terminal Schur
complement** (`lem:paired`): with the increasing pairings of the four selected squares there are
factorizations into irreducibles whose associate classes, over the two readings together, agree
between source and mate. -/
theorem color_counts_boards {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) :
    ∃ (eF : CF ≃ IF) (eF' : IF.map Fin.revPerm.toEmbedding ≃ CF.map Fin.revPerm.toEmbedding)
      (eH : CH ≃ IH) (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
      (S1 S2 S3 S4 : Multiset Lambda), detΛ eF = S1.prod ∧ detΛ eF' = S2.prod ∧
        detΛ eH = S3.prod ∧ detΛ eH' = S4.prod ∧ (∀ x ∈ S1 + S2 + (S3 + S4), Irreducible x) ∧
        (S1 + S2).map Associates.mk = (S3 + S4).map Associates.mk := by
  obtain ⟨hF', -, -⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', -, -⟩ := board_antiT hH h0H hlastH
  obtain ⟨eF, hwF⟩ := exists_weakFactor hF
  obtain ⟨eF', hwF'⟩ := exists_weakFactor hF'
  obtain ⟨eH, hwH⟩ := exists_weakFactor hH
  obtain ⟨eH', hwH'⟩ := exists_weakFactor hH'
  have hs := paired_detΛ_scalar hF hH h0F h0H hlastF hlastH hχ eF eF' eH eH'
  obtain ⟨S1, i1, d1⟩ := hwF
  obtain ⟨S2, i2, d2⟩ := hwF'
  obtain ⟨S3, i3, d3⟩ := hwH
  obtain ⟨S4, i4, d4⟩ := hwH'
  refine ⟨eF, eF', eH, eH', S1, S2, S3, S4, d1, d2, d3, d4, ?_, ?_⟩
  · intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · rcases Multiset.mem_add.mp h with h | h
      exacts [i1 x h, i2 x h]
    · rcases Multiset.mem_add.mp h with h | h
      exacts [i3 x h, i4 x h]
  · obtain ⟨κ, hκ, hk⟩ := hs
    refine associates_eq_of_prod ?_ ?_ ?_
    · intro x hx; rcases Multiset.mem_add.mp hx with h | h
      exacts [i1 x h, i2 x h]
    · intro x hx; rcases Multiset.mem_add.mp hx with h | h
      exacts [i3 x h, i4 x h]
    · rw [Multiset.prod_add, Multiset.prod_add, ← d1, ← d2, ← d3, ← d4, hk]
      have hu : IsUnit (MvPolynomial.C κ : Lambda) :=
        (isUnit_iff_ne_zero.mpr hκ).map MvPolynomial.C
      exact (associated_isUnit_mul_left_iff hu).mpr (Associated.refl _)

end SkewRestorationClock.Ribbon
