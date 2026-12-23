/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChiTop.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.Low

/-!
# The top coefficient of the signal of a diagram is monic in the top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "a row
of length `j` has monic `α_L c_j`", and the monic of a board (`lem:windows`).

`coeff_diagU_span`: the top coefficient `U_B[m]` of the input of a connected diagram of span `m`
vanishes (the column flags lie below `m`).  `deriv_chi_top`: for a derivation `D` killing the letters
`h_i`, `i < m`, the top coefficient `χ_B = [z^m] (H U_B)` satisfies `D χ_B = D h_m`: `χ_B` is `h_m`
plus an element that no letter `h_n`, `n ≥ m`, enters.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

theorem coeff_diagU_span {B : Diagram} (hB : IsConnectedSkew B) : coeff (span B) (diagU B) = 0 := by
  set P := (cellProfile B).2 with hP
  have hspan : Prof.span P = span B := span_cellProfile hB
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hnot : Fin.last (Prof.span P) ∉ Finset.univ.image (Prof.properCol P) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h
    have h1 := congrArg Fin.val h
    simp only [Prof.properCol, Prof.colIdx, Fin.val_last] at h1
    have h2 := P.xi_sub_zeta i.castSucc
    have h3 := P.r_pos i.castSucc
    have h4 := Prof.xi_le_span P i.castSucc
    have h5 := P.zeta_nonneg i.castSucc
    omega
  have h0 : ∀ j, Prof.properPaddedInverse P (Fin.last (Prof.span P)) j = 0 := fun j =>
    hL.row_eq_zero _ hnot j
  have hn : Prof.span P < Prof.span P + 1 := Nat.lt_succ_self _
  have hpos : 0 < span B := Words.span_pos hB
  rw [← hspan]
  unfold diagU unitU
  rw [map_sub, coeff_ofVec_of_lt _ hn]
  have hz : (Prof.properPaddedInverse P).mulVec (coeffVec (Prof.span P) jtSeries)
      ⟨Prof.span P, hn⟩ = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (⟨Prof.span P, hn⟩ : Fin (Prof.span P + 1)) = Fin.last _ from rfl, h0 j, zero_mul]
  rw [hz, coeff_one, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), sub_zero]

/-- **The top coefficient is monic in the top letter.**  A derivation killing `h_i`, `i < m`,
`m = span B`, has `D (χ_B) = D h_m` for `χ_B = [z^m] (H U_B)`. -/
theorem deriv_chi_top {B : Diagram} (hB : IsConnectedSkew B) (D : DerOn LambdaField)
    (hD : ∀ i, i < span B → D (coeff i jtSeries) = 0) :
    D (coeff (span B) (jtSeries * diagU B)) = D (coeff (span B) jtSeries) := by
  have hpos : 0 < span B := Words.span_pos hB
  have hU : ∀ k, k < span B → D (coeff k (diagU B)) = 0 :=
    fun k hk => deriv_diagU_low hB (q := span B - 1) (by omega) (heightB_pred hB) D
      (fun i hi => hD i (by omega)) k (by omega)
  rw [coeff_mul, map_sum]
  have : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (span B),
      D (coeff x.1 jtSeries * coeff x.2 (diagU B)) =
        if x.1 = span B then D (coeff (span B) jtSeries) else 0 := by
    intro x hx
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [derOn_mul]
    by_cases h1 : x.1 = span B
    · have h2 : x.2 = 0 := by omega
      rw [if_pos h1, h2, coeff_zero_diagU, h1]
      simp [derOn_map_one D]
    · rw [if_neg h1]
      by_cases h2 : x.2 = span B
      · rw [h2, coeff_diagU_span hB]; simp
      · rw [hU x.2 (by omega), hD x.1 (by omega)]; simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.HasAntidiagonal.antidiagonal (span B)).filter (fun x => x.1 = span B) = {(span B, 0)} := by
    ext x
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext h2 (by omega)
    · rintro rfl; simp
  rw [hfilt, Finset.sum_singleton]

end SkewRestorationClock.Strip
