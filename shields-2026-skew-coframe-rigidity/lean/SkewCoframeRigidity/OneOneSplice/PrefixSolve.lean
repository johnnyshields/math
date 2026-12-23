/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.Cofactor

/-!
# The prefix solve

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-prefix-solve`), in the proof of `sc:11-two-cap`.  If two connected normalized diagrams
agree on their first `q ≥ 1` proper rows and columns, the difference `Q = G_B - G_{B'}` of their
right coframes satisfies on the prefix columns
`P Q_P = -(∑_{p<b} h_{x-p} Q_p)_x`, where `P` is the leading `q × q` block of `T_B` and `b` is
the position of the last prefix column (`prefix_solve`).  The descent of `Step` does not use it;
it is the identity the paper uses to reach `Q = 0` once the zero range passes `b`.  Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

/-- A nonzero coefficient of a right coframe at a positive position is a column position. -/
theorem exists_colPos_of_coeff_ne_zero (D : BetaDiagram (n + 1)) {p : ℕ} (hp : 0 < p)
    (h : (coframe D).coeff p ≠ 0) : ∃ j, colPos D j = p := by
  by_contra hne
  push Not at hne
  apply h
  unfold coframe coframeOf
  exact uniPoly_coeff_of_ne _ _ _ hp hne

/-- **The prefix solve** (`sc:11-prefix-solve`): for the two diagrams with a common prefix of
`q ≥ 1` proper rows and columns, for every prefix row `i`,
`∑_{j<q} P_{ij} Q_{y_j} = -∑_{p<b} h_{x_i - p} Q_p`, where `Q = G_B - G_{B'}`, `y_j` are the prefix
column positions, `x_i` the prefix rows and `b` the position of the last prefix column. -/
theorem prefix_solve {B B' : BetaDiagram (n + 1)} (hBn : IsNorm B) (hB'n : IsNorm B')
    (hBc : B.Connected) (hB'c : B'.Connected) {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (hpre : PrefEq B B' q) (i : Fin q) :
    ∑ j : Fin q, prefixBlock B q hqn i j *
        (coframe B - coframe B').coeff (colPos B ⟨j.val, by omega⟩) =
      -∑ p ∈ Finset.range (colPos B ⟨q - 1, by omega⟩),
        (coframe B - coframe B').coeff p *
          letterOf cohLetters ((rowPos B ⟨i.val, by omega⟩ : ℤ) - p) := by
  classical
  set Q : CohField[X] := coframe B - coframe B' with hQ
  set x := rowPos B ⟨i.val, by omega⟩ with hx
  set b := colPos B ⟨q - 1, by omega⟩ with hb
  have hx' : rowPos B' ⟨i.val, by omega⟩ = x := (hpre.rowPos hBn hB'n _ i.2).symm
  -- the row equation of the difference
  have hrow : ∑ p ∈ Finset.range (x + 1), Q.coeff p * cohLetters (x - p) = 0 := by
    have h1 := coeff_rowPos_coframe hBc ⟨i.val, by omega⟩
    have h2 := coeff_rowPos_coframe hB'c ⟨i.val, by omega⟩
    rw [hx'] at h2
    have h3 : PowerSeries.coeff x (letterSeries * (Q : PowerSeries CohField)) = 0 := by
      rw [hQ, Polynomial.coe_sub, mul_sub, map_sub, h1, h2, sub_zero]
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [letterSeries, seriesOf, Polynomial.coeff_coe]
  have hspan : x < span B := rowPos_lt_span B ⟨i.val, by omega⟩
  have hbs : b < span B := colPos_lt_span B ⟨q - 1, by omega⟩
  -- extend the sum to `span B`
  have hfull : ∑ p ∈ Finset.range (span B), Q.coeff p * letterOf cohLetters ((x : ℤ) - p) = 0 := by
    rw [← hrow]
    rw [← Finset.sum_range_add_sum_Ico _ (show x + 1 ≤ span B by omega)]
    have h0 : ∑ p ∈ Finset.Ico (x + 1) (span B), Q.coeff p * letterOf cohLetters ((x : ℤ) - p) =
        0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [letterOf_neg_eq _ (by have := (Finset.mem_Ico.1 hp).1; omega), mul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [letterOf_nonneg_eq _ (by have := Finset.mem_range.1 hp; omega)]
    congr 2
    have := Finset.mem_range.1 hp
    omega
  -- split at `b`
  rw [← Finset.sum_range_add_sum_Ico _ (show b ≤ span B by omega)] at hfull
  -- the tail is supported on the prefix columns
  have hsupp : ∀ p ∈ Finset.Ico b (span B), p ∉ Finset.univ.image
      (fun j : Fin q => colPos B ⟨j.val, by omega⟩) →
      Q.coeff p * letterOf cohLetters ((x : ℤ) - p) = 0 := by
    intro p hp hpn
    have hb1 : 0 < b := colPos_pos B _
    have hp1 := (Finset.mem_Ico.1 hp).1
    have hQp : Q.coeff p = 0 := by
      by_contra hne
      have hne' : (coframe B).coeff p ≠ 0 ∨ (coframe B').coeff p ≠ 0 := by
        by_contra hh
        push Not at hh
        exact hne (by rw [hQ, Polynomial.coeff_sub, hh.1, hh.2, sub_zero])
      rcases hne' with h | h
      · obtain ⟨j, hj⟩ := exists_colPos_of_coeff_ne_zero B (by omega) h
        refine hpn (Finset.mem_image.2 ⟨⟨j.val, ?_⟩, Finset.mem_univ _, ?_⟩)
        · by_contra hjq
          have : B.col j.castSucc < B.col (⟨q - 1, by omega⟩ : Fin n).castSucc :=
            B.col_strictAnti (by rw [Fin.lt_def]; simp; omega)
          have e1 := colPos_cast B j
          have e2 := colPos_cast B ⟨q - 1, by omega⟩
          omega
        · exact hj
      · obtain ⟨j, hj⟩ := exists_colPos_of_coeff_ne_zero B' (by omega) h
        have hjq : j.val < q := by
          by_contra hjq
          have : B'.col j.castSucc < B'.col (⟨q - 1, by omega⟩ : Fin n).castSucc :=
            B'.col_strictAnti (by rw [Fin.lt_def]; simp; omega)
          have e1 := colPos_cast B' j
          have e2 := colPos_cast B' ⟨q - 1, by omega⟩
          have e3 := hpre.colPos hBn hB'n ⟨q - 1, by omega⟩ (by simp only; omega)
          omega
        refine hpn (Finset.mem_image.2 ⟨⟨j.val, hjq⟩, Finset.mem_univ _, ?_⟩)
        rw [hpre.colPos hBn hB'n j hjq] at *
        exact hj
    rw [hQp, zero_mul]
  have htail : ∑ p ∈ Finset.Ico b (span B), Q.coeff p * letterOf cohLetters ((x : ℤ) - p) =
      ∑ j : Fin q, prefixBlock B q hqn i j * Q.coeff (colPos B ⟨j.val, by omega⟩) := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.image
      (fun j : Fin q => colPos B ⟨j.val, by omega⟩)) (fun p hp => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
        refine Finset.mem_Ico.2 ⟨?_, colPos_lt_span B _⟩
        have : B.col (⟨q - 1, by omega⟩ : Fin n).castSucc ≤ B.col (⟨j.val, by omega⟩ : Fin n).castSucc :=
          B.col_strictAnti.antitone (by rw [Fin.le_def]; simp; omega)
        have e1 := colPos_cast B ⟨j.val, by omega⟩
        have e2 := colPos_cast B ⟨q - 1, by omega⟩
        omega) hsupp]
    rw [Finset.sum_image (fun i _ j _ h => Fin.ext (by
      have := colPos_injective B h
      simpa using congrArg Fin.val this))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [prefixBlock, properMatrixOf, Matrix.of_apply]
    rw [mul_comm]
    congr 2
    have := rowPos_sub_colPos B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    rw [hx]
    exact this
  rw [htail] at hfull
  linear_combination hfull

end SkewCoframeRigidity.OneOneSplice
