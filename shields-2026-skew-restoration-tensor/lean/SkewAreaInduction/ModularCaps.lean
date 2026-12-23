-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/ModularCaps.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/ModularCaps.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import SkewCoframeRigidity.FixedCap.CapDescent
import SkewCoframeRigidity.Unshifted.Components
import SkewAreaInduction.CapMultiplier

/-!
# Divisibility and area for fixed native caps

The cap is the actual `00` splice and the divisor is the entire Schur function of the
unknown diagram. The row-cap proof uses both ordinary degree and occupied area. The
proper-block reduction clears the original polynomial identity instead of canceling in
a truncated band.
-/

namespace SkewAreaInduction

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap MvPolynomial
open scoped BigOperators Polynomial Matrix

private theorem vars_subset_of_dvd_of_ne_zero {P Q : CompleteRing} (hPQ : P ∣ Q)
    (hQ : Q ≠ 0) : P.vars ⊆ Q.vars := by
  obtain ⟨R, rfl⟩ := hPQ
  intro j hj
  have hP : P ≠ 0 := fun h => hQ (by simp [h])
  have hR : R ≠ 0 := fun h => hQ (by simp [h])
  rw [mem_vars_iff_degreeOf_ne_zero] at hj ⊢
  rw [degreeOf_mul_eq hP hR]
  omega

/-- The signed proper determinant contains only indices at most `span - 2`.
Both the top row and the last column have been removed. -/
theorem vars_cornerCoefficient_le {n : ℕ} (D : BetaDiagram (n + 1)) {j : ℕ+}
    (hj : j ∈ D.cornerCoefficient.vars) : (j.val : ℤ) ≤ D.largestLabel - 2 := by
  rcases Finset.mem_union.mp (vars_mul _ _ hj) with hs | hp
  · exfalso
    simpa only [vars_neg, vars_one, Finset.notMem_empty] using
      (vars_pow (-1 : CompleteRing) n hs)
  · by_contra! h
    apply (not_mem_vars_det D.cornerBoard j ?_) hp
    intro i l
    change j ∉ (complete (D.row i.succ - D.col l.castSucc)).vars
    rw [mem_vars_complete_iff]
    have hr := D.row_strictAnti (Fin.succ_pos i)
    have hc := D.col_strictAnti (Fin.castSucc_lt_last l)
    unfold BetaDiagram.largestLabel at h
    omega

/-- A connected whole outside the raw range of a proper determinant cannot divide it. -/
theorem not_dvd_cornerCoefficient_of_span {n m : ℕ} (D : BetaDiagram (n + 1))
    (C : BetaDiagram (m + 1)) (hD : D.Connected) (hC : C.Connected)
    (hspan : C.largestLabel - 2 < D.largestLabel) : ¬ D.schur ∣ C.cornerCoefficient := by
  intro hdvd
  have hne : C.cornerCoefficient ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (C.cornerPolynomial_ne_zero hC)
  have hv := vars_cornerCoefficient_le C
    (vars_subset_of_dvd_of_ne_zero hdvd hne (D.largest_mem_vars hD))
  change ((D.largestLabel.toNat : ℕ) : ℤ) ≤ C.largestLabel - 2 at hv
  have := D.largestLabel_pos
  omega

/-- Divisibility between connected wholes cannot increase the span of the divisor. -/
theorem largestLabel_le_of_schur_dvd {n m : ℕ} (D : BetaDiagram (n + 1))
    (E : BetaDiagram (m + 1)) (hD : D.Connected) (hdvd : D.schur ∣ E.schur) :
    D.largestLabel ≤ E.largestLabel := by
  have hv := E.vars_le_largestLabel _
    (vars_subset_of_dvd_of_ne_zero hdvd E.schur_ne_zero (D.largest_mem_vars hD))
  change ((D.largestLabel.toNat : ℕ) : ℤ) ≤ E.largestLabel at hv
  have := D.largestLabel_pos
  omega

private theorem connected_schur_eq_of_dvd {n m : ℕ} (D : BetaDiagram (n + 1))
    (E : BetaDiagram (m + 1)) (hD : D.Connected) (hE : E.Connected)
    (hdvd : D.schur ∣ E.schur) : D.schur = E.schur := by
  obtain ⟨u, hu⟩ := (D.schur_irreducible hD).associated_of_dvd (E.schur_irreducible hE) hdvd
  obtain ⟨a, ha, huC⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have he : E.schur = C a * D.schur := by rw [← hu, huC, mul_comm]
  have h1 := schur_const_mul_eq_one D E ha.ne_zero he
  simpa only [h1, map_one, one_mul] using he.symm

/-- Equality of two cross-multiplied complete head ratios recovers their entire normalized
connected numerators and their denominators, when the first ratio is reduced at its numerator. -/
theorem connected_head_ratio_eq {n m : ℕ} (D : BetaDiagram (n + 1))
    (E : BetaDiagram (m + 1)) (hD : D.Connected) (hE : E.Connected)
    {a b : CompleteRing} (hred : ¬ D.schur ∣ a) (h : D.schur * b = E.schur * a) :
    D.schur = E.schur ∧ a = b := by
  have hdvd : D.schur ∣ E.schur * a := ⟨b, h.symm⟩
  have he := connected_schur_eq_of_dvd D E hD hE
    (((D.schur_irreducible hD).prime.dvd_or_dvd hdvd).resolve_right hred)
  rw [← he] at h
  exact ⟨he, (mul_left_cancel₀ D.schur_ne_zero h).symm⟩

/-- If the first-event signed heads cross-multiply to the same polynomial, the positive
proper records have the same entire whole. -/
theorem schur_eq_of_corner_ratio_eq {n m : ℕ} (D : BetaDiagram (n + 1))
    (E : BetaDiagram (m + 1)) (hD : D.Connected) (hE : E.Connected)
    (h : D.schur * E.cornerCoefficient = E.schur * D.cornerCoefficient) :
    D.schur = E.schur :=
  (connected_head_ratio_eq D E hD hE
    (not_dvd_cornerCoefficient_of_span D D hD hD (by omega)) h).1


/-- The genuine native splice adds the two spans. -/
theorem largestLabel_splice {k n : ℕ} (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) :
    (splice K D hK hD).largestLabel = K.largestLabel + D.largestLabel := by
  have h := splice_norm K D hK hD
  unfold IsNorm at hK hD h
  simp only [BetaDiagram.largestLabel, h, hK, hD, sub_zero, splice_span]
  exact add_comm _ _

/-- A nonzero quotient uses no variable outside the support of the full cap difference.
This gives the sum-of-spans ceiling, not the stronger cap-only rectangle bound. -/
theorem vars_cap_quotient_le {k n m : ℕ} (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (J : CompleteRing)
    (hJ : (splice K D hK hD).schur - (splice K E hK hE).schur = D.schur * J)
    {j : ℕ+} (hj : j ∈ J.vars) :
    (j.val : ℤ) ≤ K.largestLabel + max D.largestLabel E.largestLabel := by
  have hJ0 : J ≠ 0 := by
    intro hz
    simp [hz] at hj
  have hd : (splice K D hK hD).schur - (splice K E hK hE).schur ≠ 0 := by
    rw [hJ]
    exact mul_ne_zero D.schur_ne_zero hJ0
  have hdvd : J ∣ (splice K D hK hD).schur - (splice K E hK hE).schur :=
    ⟨D.schur, hJ.trans (mul_comm _ _)⟩
  have hv := vars_subset_of_dvd_of_ne_zero hdvd hd hj
  rw [sub_eq_add_neg] at hv
  rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with hv | hv
  · have hh := (splice K D hK hD).vars_le_largestLabel j hv
    rw [largestLabel_splice] at hh
    exact hh.trans (add_le_add_right (le_max_left _ _) _)
  · rw [vars_neg] at hv
    have hh := (splice K E hK hE).vars_le_largestLabel j hv
    rw [largestLabel_splice] at hh
    exact hh.trans (add_le_add_right (le_max_right _ _) _)

private theorem area_eq_sum_rowLength {n : ℕ} (D : BetaDiagram n) :
    D.area = ∑ i, D.rowLength i := by
  simp only [BetaDiagram.area, BetaDiagram.rowLength, Finset.sum_sub_distrib]

/-- The full native splice adds occupied areas, including when proper entries are scalar units. -/
theorem area_splice {k n : ℕ} (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) :
    (splice K D hK hD).area = K.area + D.area := by
  classical
  rw [area_eq_sum_rowLength, area_eq_sum_rowLength, area_eq_sum_rowLength]
  change (∑ i : Fin (k + (n + 1)), (splice K D hK hD).rowLength i) = _
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc K.rowLength]
  have htop : ∀ i : Fin k, (splice K D hK hD).rowLength (i.castAdd (n + 1)) =
      K.rowLength i.castSucc := by
    intro i
    change spliceRow K D (i.castAdd (n + 1)) - spliceCol K D (i.castAdd (n + 1)) = _
    rw [spliceRow_top K D _ (Nat.lt_succ_of_lt i.isLt), spliceCol_top K D _ i.isLt]
    change D.row 0 + K.row i.castSucc - (D.row 0 + K.col i.castSucc) =
      K.row i.castSucc - K.col i.castSucc
    ring
  have hbot : ∀ i : Fin (n + 1), (splice K D hK hD).rowLength (i.natAdd k) =
      D.rowLength i + if i = 0 then K.rowLength (Fin.last k) else 0 := by
    intro i
    change spliceRow K D (i.natAdd k) - spliceCol K D (i.natAdd k) = _
    rw [spliceCol_bot K D _ (by simp only [Fin.val_natAdd]; omega)]
    have hj : (⟨(i.natAdd k).val - k, by
        have := i.isLt
        simp only [Fin.val_natAdd]
        omega⟩ : Fin (n + 1)) = i := by
      apply Fin.ext
      simp
    rw [hj]
    by_cases hi : i = 0
    · subst i
      rw [spliceRow_top K D _ (by simp only [Fin.val_natAdd, Fin.val_zero]; omega), ite_eq_left rfl]
      change D.row 0 + K.row (Fin.last k) - D.col 0 =
        D.row 0 - D.col 0 + (K.row (Fin.last k) - K.col (Fin.last k))
      rw [show K.col (Fin.last k) = 0 from hK]
      ring
    · have hi0 : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
      rw [spliceRow_bot K D _ (by simp only [Fin.val_natAdd]; omega), hj, ite_eq_right hi]
      simp [BetaDiagram.rowLength]
  simp_rw [htop, hbot]
  rw [Finset.sum_add_distrib]
  simp
  ring

private theorem area_eq_of_schur_eq {n m : ℕ} {D : BetaDiagram n} {E : BetaDiagram m}
    (h : D.schur = E.schur) : D.area = E.area := by
  have hE := E.schur_reverse_homogeneous
  rw [← h] at hE
  have he := D.schur_reverse_homogeneous.inj_right D.schur_ne_zero hE
  exact_mod_cast (neg_injective he)

/-- The ordinary complete-generator degree of the full polynomial quotient is at most the
number of proper cap rows (`c54support:thm`). This is the row-degree bound, not its transpose. -/
theorem totalDegree_cap_quotient_le {k n m : ℕ} (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hown : D.schur = E.schur) (J : CompleteRing)
    (hJ : (splice K D hK hD).schur - (splice K E hK hE).schur = D.schur * J) :
    J.totalDegree ≤ k := by
  by_cases hJne : J = 0
  · simp [hJne]
  have hrows := congrArg MvPolynomial.totalDegree hown
  rw [D.schur_totalDegree, E.schur_totalDegree] at hrows
  have hdeg := totalDegree_sub (splice K D hK hD).schur (splice K E hK hE).schur
  rw [hJ, totalDegree_mul_of_isDomain D.schur_ne_zero hJne, D.schur_totalDegree,
    BetaDiagram.schur_totalDegree, BetaDiagram.schur_totalDegree] at hdeg
  have hm : max (k + n + 1) (k + m + 1) ≤ k + n + 1 := by
    apply max_le le_rfl
    omega
  omega

/-- Correct-own divisibility implies literally equal unknowns for every nonempty row cap.
The unknowns are arbitrary connected normalized beta diagrams, with no restriction on their
proper blocks. This is not the all-connected-cap statement. -/
theorem fixed_row_cap_rigidity_of_dvd {n m : ℕ} (K : BetaDiagram 1)
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hDc : D.Connected) (hEc : E.Connected)
    (hown : D.schur = E.schur)
    (hdvd : D.schur ∣ (splice K D hK hD).schur - (splice K E hK hE).schur) :
    n = m ∧ HEq D E := by
  obtain ⟨J, hJ⟩ := hdvd
  have hcap : (splice K D hK hD).schur = (splice K E hK hE).schur := by
    by_contra hne
    have hdiff := sub_ne_zero.mpr hne
    have hdeg := totalDegree_cap_quotient_le K D E hK hD hE hown J hJ
    have hJconst := totalDegree_eq_zero_iff_eq_C.mp (show J.totalDegree = 0 by omega)
    have harea := area_eq_of_schur_eq hown
    have h₁ := (splice K D hK hD).schur_reverse_homogeneous
    have h₂ := (splice K E hK hE).schur_reverse_homogeneous
    rw [area_splice] at h₁ h₂
    rw [← harea] at h₂
    have h₃ := h₁.sub h₂
    have h₄ : IsWeightedHomogeneous reverseIndexWeight
        ((splice K D hK hD).schur - (splice K E hK hE).schur) (-(D.area : ℝ)) := by
      rw [hJ, hJconst]
      simpa using D.schur_reverse_homogeneous.mul
        (isWeightedHomogeneous_C reverseIndexWeight (J.coeff 0))
    have hKpos : 0 < K.area := by
      rw [area_eq_sum_rowLength, Fin.sum_univ_one]
      exact K.rowLength_pos 0
    have hw := h₃.inj_right hdiff h₄
    have hk : (0 : ℝ) < (K.area : ℝ) := by exact_mod_cast hKpos
    push_cast at hw
    linarith
  exact fixed_cap_rigidity_unconditional K hK ⟨Nat.one_pos, by intro i hi; omega⟩
    D E hD hE hDc hEc hown hcap

/-- Cross-multiplying the full first-event identity gives divisibility by the actual child's own
whole, provided the context proper determinant lies below its span. -/
theorem proper_block_cap_dvd_of_cross {c k n m : ℕ} (C : BetaDiagram (c + 1))
    (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1))
    (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E) (hCc : C.Connected) (hDc : D.Connected)
    (hspan : C.largestLabel - 2 < D.largestLabel) {J : CompleteRing}
    (hcross : K.cornerCoefficient * D.schur * J =
      C.cornerCoefficient * ((splice K D hK hD).schur - (splice K E hK hE).schur)) :
    D.schur ∣ (splice K D hK hD).schur - (splice K E hK hE).schur := by
  have hdvd : D.schur ∣
      C.cornerCoefficient * ((splice K D hK hD).schur - (splice K E hK hE).schur) :=
    ⟨K.cornerCoefficient * J, by rw [← hcross]; ring⟩
  exact ((D.schur_irreducible hDc).prime.dvd_or_dvd hdvd).resolve_left
    (not_dvd_cornerCoefficient_of_span D C hDc hCc hspan)

/-- A positioned positive block of the original proper matrix has strictly smaller occupied
area than the unchanged parent. This uses all weak proper diagonal entries of the parent. -/
theorem area_lt_of_blockRel {n q m : ℕ} {D : BetaDiagram (n + 1)}
    {E : BetaDiagram (m + 1)} {t : ℤ} (hDc : D.Connected) (hrel : BlockRel D q m E t) :
    E.area < D.area := by
  classical
  let e : Fin (m + 1) ↪ Fin n :=
    ⟨fun i => ⟨q + i.val, by have := hrel.hr; omega⟩, by
      intro i j h
      apply Fin.ext
      have hv := congrArg Fin.val h
      change q + i.val = q + j.val at hv
      omega⟩
  let f : Fin n → ℤ := fun i => D.row i.succ - D.col i.castSucc
  have hblock : E.area = ∑ i, f (e i) := by
    rw [area_eq_sum_rowLength]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr := hrel.row i
    have hc := hrel.col i
    have hs : (e i).succ = ⟨q + 1 + i.val, by have := hrel.hr; omega⟩ := by
      apply Fin.ext
      change q + i.val + 1 = q + 1 + i.val
      omega
    have ht : (e i).castSucc = ⟨q + i.val, by have := hrel.hr; omega⟩ := rfl
    change E.row i - E.col i = D.row (e i).succ - D.col (e i).castSucc
    rw [hs, ht, ← hr, ← hc]
    ring
  have hle : (∑ i : Fin (m + 1), f (e i)) ≤ ∑ i, f i := by
    rw [← Finset.sum_map Finset.univ e f]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    exact sub_nonneg.mpr (D.corner_diagonal_nonnegative hDc i)
  have hp : D.area = D.largestLabel + ∑ i, f i := by
    unfold BetaDiagram.area BetaDiagram.largestLabel
    rw [Fin.sum_univ_succ D.row, Fin.sum_univ_castSucc D.col]
    simp only [f, Finset.sum_sub_distrib]
    ring
  have := D.largestLabel_pos
  omega

/-- The denominator-free identity of a fixed bare observer gives divisibility of the full
same-context cap difference by the unchanged own whole. The identity is used with the entire
observer, not with just its head. -/
theorem cap_dvd_of_observer_identities {k n m r s : ℕ}
    (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1))
    (P : BetaDiagram (r + 1)) (Q : BetaDiagram (s + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hP : IsNorm P) (hQ : IsNorm Q) (hDc : D.Connected)
    (hsmall : P.largestLabel < D.largestLabel) (hown : D.schur = E.schur)
    (hnum : P.schur = Q.schur) {a O O' : CompleteRing} (hobs : O = O')
    (hleft : a * O = P.schur * (splice K D hK hD).schur -
      D.schur * (splice K P hK hP).schur)
    (hright : a * O' = Q.schur * (splice K E hK hE).schur -
      E.schur * (splice K Q hK hQ).schur) :
    D.schur ∣ (splice K D hK hD).schur - (splice K E hK hE).schur := by
  rw [← hobs, ← hown, ← hnum] at hright
  have hh : D.schur ∣ P.schur * ((splice K D hK hD).schur - (splice K E hK hE).schur) := by
    refine ⟨(splice K P hK hP).schur - (splice K Q hK hQ).schur, ?_⟩
    linear_combination hright - hleft
  exact ((D.schur_irreducible hDc).prime.dvd_or_dvd hh).resolve_left
    (fun h => (not_le_of_gt hsmall) (largestLabel_le_of_schur_dvd D P hDc h))

section CoframeBand

/-- A zero full observation with coefficients from below a fixed ceiling kills the entire
high-letter coefficient band. No coefficient of an omitted letter is specialized. -/
private theorem coeff_zero_of_low_letters {M N : ℕ} (V : CohField[X])
    (hV : ∀ s, V.coeff s ∈ letterField M)
    (hzero : PowerSeries.coeff N (letterSeries * (V : PowerSeries CohField)) = 0)
    (j : ℕ) (hj : j + M ≤ N) : V.coeff j = 0 := by
  have hsplit : PowerSeries.coeff N (letterSeries * (V : PowerSeries CohField)) =
      (∑ i ∈ Finset.range M, cohLetters i * V.coeff (N - i)) +
        ∑ i ∈ Finset.Icc M N, cohLetters i * V.coeff (N - i) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_range_add_sum_Ico _ (show M ≤ N + 1 by omega)]
    have hI : Finset.Ico M (N + 1) = Finset.Icc M N := by ext; simp
    rw [hI]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
      simp [letterSeries, seriesOf, Polynomial.coeff_coe]
  have hind := tail_letters_independent M N (fun i => V.coeff (N - i))
    (∑ i ∈ Finset.range M, cohLetters i * V.coeff (N - i)) (fun i => hV _)
    (Subfield.sum_mem _ fun i hi => Subfield.mul_mem _
      (cohLetters_mem_letterField (Finset.mem_range.1 hi)) (hV _))
    (hsplit ▸ hzero)
  have h := hind.2 (N - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  simpa only [show N - (N - j) = j by omega] using h

/-- A normalized cap response from below both endpoint ceilings determines the full coframe
band through `min (span K) (span D)`. The coefficient at `span K`, when in that band, is the
normalized multiplier itself. The premise is the whole cap identity, not a congruence. -/
theorem coframe_band_of_low_cap_response {k n : ℕ} (K : BetaDiagram (k + 1))
    (D E : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected)
    (hown : D.schur = E.schur) {δ : CohField}
    (hδ : δ ∈ letterField (max (span K) (span D)))
    (hcap : schurOf cohLetters (splice K D hK hD) - schurOf cohLetters (splice K E hK hE) =
      schurOf cohLetters D * cornerOf cohLetters K * δ) :
    ∀ j, j ≤ min (span K) (span D) →
      (coframe D - coframe E).coeff j = if j = span K then δ else 0 := by
  obtain ⟨-, hcorner, hspan, -, -, -⟩ := coequal_data hDc hown
  have hcc : cornerOf cohLetters D = cornerOf cohLetters E := by
    rw [cornerOf_cohLetters, cornerOf_cohLetters, hcorner]
  set Q : CohField[X] := coframe D - coframe E with hQ
  set T : CohField[X] := Polynomial.X ^ span K * Polynomial.C δ * coframe D with hT
  set V : CohField[X] := FixedCap.leftCoframe K * Q - T with hV
  have hsplice := hcap
  rw [splice_schur_cohLetters K hK hKc D hD hDc,
    splice_schur_cohLetters K hK hKc E hE hEc, ← hspan, ← hcc] at hsplice
  have hcapCoeff :
      PowerSeries.coeff (span D + span K)
        (letterSeries * ((FixedCap.leftCoframe K * Q : CohField[X]) : PowerSeries CohField)) =
      δ * PowerSeries.coeff (span D) (letterSeries * (coframe D : PowerSeries CohField)) := by
    apply mul_left_cancel₀ (mul_ne_zero (cornerOf_cohLetters_ne_zero hKc)
      (cornerOf_cohLetters_ne_zero hDc))
    calc
      _ = schurOf cohLetters D * cornerOf cohLetters K * δ := by
        rw [hQ, mul_sub, Polynomial.coe_sub, mul_sub, map_sub, mul_sub]
        exact hsplice
      _ = _ := by rw [← coeff_span_coframe hDc]; ring
  have hTobs : PowerSeries.coeff (span D + span K)
      (letterSeries * (T : PowerSeries CohField)) =
      δ * PowerSeries.coeff (span D) (letterSeries * (coframe D : PowerSeries CohField)) := by
    have heq : letterSeries * (T : PowerSeries CohField) =
        PowerSeries.C δ * ((letterSeries * (coframe D : PowerSeries CohField)) *
          PowerSeries.X ^ span K) := by
      rw [hT, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
        Polynomial.coe_C]
      ring
    rw [heq, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow]
  have hzero : PowerSeries.coeff (span D + span K)
      (letterSeries * (V : PowerSeries CohField)) = 0 := by
    rw [hV, Polynomial.coe_sub, mul_sub, map_sub, hcapCoeff, hTobs, sub_self]
  let M := max (span K) (span D)
  have hK0 : K.row 0 ≤ (M : ℤ) := by
    rw [row_zero_eq K hK]
    exact_mod_cast (le_max_left (span K) (span D))
  have hD₁ (i : Fin n) : D.row i.succ < (M : ℤ) := by
    have hr := D.row_strictAnti (Fin.succ_pos i)
    rw [row_zero_eq D hD] at hr
    have hh : span D ≤ M := le_max_right _ _
    omega
  have hE₁ (i : Fin n) : E.row i.succ < (M : ℤ) := by
    have hr := E.row_strictAnti (Fin.succ_pos i)
    rw [row_zero_eq E hE, ← hspan] at hr
    have hh : span D ≤ M := le_max_right _ _
    omega
  have hQmem (j : ℕ) : Q.coeff j ∈ letterField M := by
    rw [hQ, Polynomial.coeff_sub]
    exact Subfield.sub_mem _ (coframe_coeff_mem D hD hD₁ j) (coframe_coeff_mem E hE hE₁ j)
  have hTcoeff (j : ℕ) : T.coeff j =
      if span K ≤ j then δ * (coframe D).coeff (j - span K) else 0 := by
    rw [hT, mul_assoc, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C_mul]
  have hlow (j : ℕ) : V.coeff j ∈ letterField M := by
    rw [hV, Polynomial.coeff_sub, Polynomial.coeff_mul, hTcoeff]
    refine Subfield.sub_mem _ (Subfield.sum_mem _ fun i _ =>
      Subfield.mul_mem _ (leftCoframe_coeff_mem K hK hK0 i.1) (hQmem i.2)) ?_
    split_ifs
    · exact Subfield.mul_mem _ hδ (coframe_coeff_mem D hD hD₁ _)
    · exact Subfield.zero_mem _
  have hband (j : ℕ) (hj : j ≤ min (span K) (span D)) : (FixedCap.leftCoframe K * Q).coeff j =
      if j = span K then δ else 0 := by
    have hz := coeff_zero_of_low_letters V hlow hzero j (by
      dsimp [M]
      omega)
    rw [hV, Polynomial.coeff_sub, sub_eq_zero, hTcoeff] at hz
    rw [hz]
    by_cases h : j = span K
    · subst j
      simp only [le_refl, ↓reduceIte, Nat.sub_self, coframe_coeff_zero, mul_one]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hL : (FixedCap.leftCoframe K * Q).coeff j = Q.coeff j := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, j)]
      · rw [leftCoframe_coeff_zero, one_mul]
      · rintro ⟨s, t⟩ hst hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hst
        have ht : t < j := by
          by_contra! h
          have hs : s = 0 := by omega
          have ht : t = j := by omega
          exact hne (by simp [hs, ht])
        rw [ih t ht (by omega), ite_eq_right (by omega), mul_zero]
      · intro h
        exact (h (by simp)).elim
    change Q.coeff j = _
    rw [← hL]
    exact hband j hj

/-- If the fixed context is at least as wide in span as the unknown, the same low-letter
response gives equality of the whole coframes, so this branch does not need a frontier
assumption. For a shorter context the band alone does not give whole equality. -/
theorem fixed_cap_rigidity_of_low_response_of_span_le {k n : ℕ}
    (K : BetaDiagram (k + 1)) (D E : BetaDiagram (n + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected)
    (hown : D.schur = E.schur) (hspan : span D ≤ span K) {δ : CohField}
    (hδ : δ ∈ letterField (span K))
    (hcap : schurOf cohLetters (splice K D hK hD) - schurOf cohLetters (splice K E hK hE) =
      schurOf cohLetters D * cornerOf cohLetters K * δ) : D = E := by
  obtain ⟨-, -, hs, -, -, -⟩ := coequal_data hDc hown
  have hb := coframe_band_of_low_cap_response K D E hK hD hE hKc hDc hEc hown
    (show δ ∈ letterField (max (span K) (span D)) by rwa [max_eq_left hspan]) hcap
  have hcf : coframe D = coframe E := by
    apply Polynomial.ext
    intro j
    by_cases hj : j < span D
    · have h := hb j (le_min (by omega) hj.le)
      rw [ite_eq_right (by omega), Polynomial.coeff_sub, sub_eq_zero] at h
      exact h
    · have hD' := natDegree_coframe_le D
      have hE' := natDegree_coframe_le E
      have hpos := span_pos D
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (coframe D).natDegree < j),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (coframe E).natDegree < j)]
  exact eq_of_heq (eq_of_coframe_eq hD hE hDc hEc hs hcf).2

private noncomputable def capUnscale : CohRing →ₐ[ℚ] CohField :=
  aeval fun j => if j = 0 then cohLetters 0 else cohLetters j / cohLetters 0

private theorem capUnscale_thetaScale (P : CohRing) :
    capUnscale (thetaScale P) = algebraMap CohRing CohField P := by
  have h0 : cohLetters 0 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).2 (X_ne_zero 0)
  have hc : capUnscale.comp thetaScale = IsScalarTower.toAlgHom ℚ CohRing CohField := by
    apply MvPolynomial.algHom_ext
    intro j
    change capUnscale (thetaScale (X j)) = cohLetters j
    by_cases hj : j = 0
    · subst j
      simp [thetaScale, capUnscale]
    · have hx : thetaScale (X j) = X 0 * X j := by simp [thetaScale, hj]
      rw [hx, map_mul]
      simp only [capUnscale, aeval_X, ite_true, ite_eq_right hj]
      field_simp
  exact DFunLike.congr_fun hc P

private theorem thetaScale_cohSchur {r : ℕ} (D : BetaDiagram r) :
    thetaScale (cohSchur D) = (X 0 : CohRing) ^ r * physInclude D.schur := by
  have h := thetaScale_det (fullMatrixOf X D) (thetaScale_fullMatrix D)
  change thetaScale (cohSchur D) = (X 0 : CohRing) ^ r *
    physSpec (schurOf (X : ℕ → CohRing) D) at h
  rwa [physSpec_schurOf] at h

private theorem thetaScale_cohCorner {r : ℕ} (D : BetaDiagram (r + 1)) :
    thetaScale (cohCorner D) = (X 0 : CohRing) ^ r * physInclude D.cornerCoefficient := by
  unfold cohCorner cornerOf BetaDiagram.cornerCoefficient
  rw [map_mul, thetaScale_det _ (thetaScale_properMatrix D), physSpec_properDet]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

private theorem coherent_cap_diff_eq_scaled_quotient {k n : ℕ} (K : BetaDiagram (k + 1))
    (D E : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (J : CompleteRing)
    (hJ : (splice K D hK hD).schur - (splice K E hK hE).schur = D.schur * J) :
    schurOf cohLetters (splice K D hK hD) - schurOf cohLetters (splice K E hK hE) =
      schurOf cohLetters D * (cohLetters 0 ^ k * capUnscale (physInclude J)) := by
  have hscaled : thetaScale (cohSchur (splice K D hK hD) - cohSchur (splice K E hK hE)) =
      thetaScale (cohSchur D) * ((X 0 : CohRing) ^ k * physInclude J) := by
    rw [map_sub, thetaScale_cohSchur, thetaScale_cohSchur, thetaScale_cohSchur,
      ← mul_sub, ← map_sub, hJ, map_mul, show k + n + 1 = (n + 1) + k by omega, pow_add]
    ring
  have hcoherent := congrArg capUnscale hscaled
  have h0 : capUnscale (X 0) = cohLetters 0 := by simp [capUnscale]
  rw [capUnscale_thetaScale, map_mul, capUnscale_thetaScale, map_mul, map_pow, h0,
    map_sub, algebraMap_cohSchur, algebraMap_cohSchur, algebraMap_cohSchur] at hcoherent
  exact hcoherent

private theorem capUnscale_physInclude_mem {M : ℕ} (hM : 0 < M) (J : CompleteRing)
    (hJ : ∀ j ∈ J.vars, (j : ℕ) < M) : capUnscale (physInclude J) ∈ letterField M := by
  let g : ℕ+ → CohField := fun j => cohLetters (j : ℕ) / cohLetters 0
  have hmap : capUnscale.comp physInclude = aeval g := by
    apply MvPolynomial.algHom_ext
    intro j
    have hj : (j : ℕ) ≠ 0 := Nat.ne_of_gt j.pos
    change capUnscale (physInclude (X j)) = aeval g (X j)
    simp [physInclude, capUnscale, hj, g]
  change (capUnscale.comp physInclude) J ∈ letterField M
  rw [hmap, J.as_sum, map_sum]
  refine Subfield.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine Subfield.mul_mem _ (by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _) (Subfield.prod_mem _ fun j hj => ?_)
  have hj' := hJ j (support_subset_vars_of_mem_support hd hj)
  exact Subfield.pow_mem _ (Subfield.div_mem _ (cohLetters_mem_letterField hj')
    (cohLetters_mem_letterField hM)) _

/-- A polynomial quotient in the physical complete generators lifts to the normalized
coherent response without introducing any new positive-index generator. The extra zero-index
factor restores the actual row count and is not a physical letter. -/
theorem low_response_of_physical_cap_quotient {k n : ℕ} (K : BetaDiagram (k + 1))
    (D E : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (hKc : K.Connected) (J : CompleteRing)
    (hJ : (splice K D hK hD).schur - (splice K E hK hE).schur = D.schur * J)
    (hraw : ∀ j ∈ J.vars, (j : ℕ) < span K) :
    ∃ δ : CohField, δ ∈ letterField (span K) ∧
      schurOf cohLetters (splice K D hK hD) - schurOf cohLetters (splice K E hK hE) =
        schurOf cohLetters D * cornerOf cohLetters K * δ := by
  have hcoherent := coherent_cap_diff_eq_scaled_quotient K D E hK hD hE J hJ
  have hκ : cornerOf cohLetters K ∈ letterField (span K) := by
    have hrow (i : Fin k) : K.row i.succ < (span K : ℤ) := by
      rw [← row_zero_eq K hK]
      exact K.row_strictAnti (Fin.succ_pos i)
    unfold cornerOf
    exact Subfield.mul_mem _ (Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) _)
      (det_mem_subfield _ _ (properMatrix_mem K hK hrow))
  have hone := span_pos K
  let R := cohLetters 0 ^ k * capUnscale (physInclude J)
  refine ⟨R / cornerOf cohLetters K, Subfield.div_mem _ ?_ hκ, ?_⟩
  · exact Subfield.mul_mem _ (Subfield.pow_mem _ (cohLetters_mem_letterField hone) _)
      (capUnscale_physInclude_mem hone J hraw)
  · rw [hcoherent]
    have hκ0 := cornerOf_cohLetters_ne_zero hKc
    dsimp [R]
    field_simp

/-- The long-context case of correct-own divisibility, once the polynomial quotient's
support has been proved below the fixed context's span. -/
theorem fixed_cap_rigidity_of_low_quotient_of_span_le {k n : ℕ} (K : BetaDiagram (k + 1))
    (D E : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected) (hown : D.schur = E.schur)
    (hspan : span D ≤ span K) (J : CompleteRing)
    (hJ : (splice K D hK hD).schur - (splice K E hK hE).schur = D.schur * J)
    (hraw : ∀ j ∈ J.vars, (j : ℕ) < span K) : D = E := by
  obtain ⟨δ, hδ, hcap⟩ := low_response_of_physical_cap_quotient K D E hK hD hE hKc J hJ hraw
  exact fixed_cap_rigidity_of_low_response_of_span_le K D E hK hD hE hKc hDc hEc hown hspan
    hδ hcap

/-- A nonliteral coequal pair with a low physical quotient has a strictly shorter context,
and its first coframe difference is exactly at the context span. This is a statement about
the directed band; it makes no claim of complete coframe equality for a shorter context. -/
theorem first_coframe_difference_of_low_quotient {k n : ℕ} (K : BetaDiagram (k + 1))
    (D E : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected) (hown : D.schur = E.schur)
    (hne : D ≠ E) (J : CompleteRing)
    (hJ : (splice K D hK hD).schur - (splice K E hK hE).schur = D.schur * J)
    (hraw : ∀ j ∈ J.vars, (j : ℕ) < span K) :
    span K < span D ∧ ∃ δ : CohField, δ ∈ letterField (span K) ∧ δ ≠ 0 ∧
      (∀ j < span K, (coframe D - coframe E).coeff j = 0) ∧
      (coframe D - coframe E).coeff (span K) = δ := by
  obtain ⟨δ, hδ, hcap⟩ := low_response_of_physical_cap_quotient K D E hK hD hE hKc J hJ hraw
  have hspan : span K < span D := lt_of_not_ge fun h =>
    hne (fixed_cap_rigidity_of_low_response_of_span_le K D E hK hD hE
      hKc hDc hEc hown h hδ hcap)
  have hδ0 : δ ≠ 0 := by
    intro hzero
    have hf : schurOf cohLetters (splice K D hK hD) =
        schurOf cohLetters (splice K E hK hE) := by
      apply sub_eq_zero.mp
      simpa only [hzero, mul_zero] using hcap
    have hc : cohSchur (splice K D hK hD) = cohSchur (splice K E hK hE) := by
      apply IsFractionRing.injective CohRing CohField
      simpa only [algebraMap_cohSchur] using hf
    have hp := congrArg physSpec hc
    change physSpec (schurOf (X : ℕ → CohRing) (splice K D hK hD)) =
      physSpec (schurOf (X : ℕ → CohRing) (splice K E hK hE)) at hp
    rw [physSpec_schurOf, physSpec_schurOf] at hp
    exact hne (eq_of_heq (fixed_cap_rigidity_unconditional K hK hKc D E hD hE hDc hEc
      hown (physInclude_injective hp)).2)
  have hb := coframe_band_of_low_cap_response K D E hK hD hE hKc hDc hEc hown
    (letterField_mono (le_max_left _ _) hδ) hcap
  refine ⟨hspan, δ, hδ, hδ0, fun j hj => ?_, ?_⟩
  · exact (hb j (le_min hj.le (by omega))).trans (ite_eq_right hj.ne)
  · exact (hb _ (le_min le_rfl hspan.le)).trans (ite_eq_left rfl)

end CoframeBand

section FirstEvent

variable {n q : ℕ}

set_option maxHeartbeats 800000 in
/-- The native left linear solve is the right solve of the complete half-turn. -/
theorem leftCoframeOf_eq_rotated_coframeOf {L : Type*} [Field L] (h : ℕ → L)
    (D : BetaDiagram (n + 1)) (hD : (properMatrixOf h D).det ≠ 0)
    (hR : (properMatrixOf h D.rotation).det ≠ 0) :
    leftCoframeOf h D = coframeOf h D.rotation := by
  let e : Fin n ≃ Fin n := Fin.revPerm
  let v := leftVecOf h D ∘ e
  have hu := isUnit_iff_ne_zero.mpr hD
  have hvec : properMatrixOf h D.rotation *ᵥ v = -topVecOf h D.rotation := by
    rw [properMatrixOf_rotation]
    change (properMatrixOf h D).transpose.submatrix e e *ᵥ v = _
    rw [Matrix.submatrix_mulVec_equiv, show v ∘ e.symm = leftVecOf h D by
      funext i; simp [v, Function.comp_apply],
      ← Matrix.vecMul_transpose, Matrix.transpose_transpose, leftVecOf_vecMul h D hu]
    funext i
    change -(topRowOf h D (e i)) = -(topVecOf h D.rotation i)
    unfold topRowOf topVecOf
    rw [BetaDiagram.rotation_row, BetaDiagram.rotation_col, Fin.rev_succ, Fin.rev_last]
    change -letterOf h (D.row 0 - D.col i.rev.castSucc) =
      -letterOf h
        (D.largestLabel - D.col i.rev.castSucc - (D.largestLabel - D.row 0))
    congr 2
    ring
  have hv : coframeVecOf h D.rotation = v := by
    have hh := congrArg ((properMatrixOf h D.rotation)⁻¹ *ᵥ ·)
      ((properMatrix_mulVec_coframeVecOf h D.rotation hR).trans hvec.symm)
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR),
      Matrix.one_mulVec] using hh
  unfold leftCoframeOf capPoly coframeOf
  rw [hv]
  congr 1
  rw [← e.sum_comp (fun i => Polynomial.C (leftVecOf h D i) * Polynomial.X ^ leftExp D i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : colPos D.rotation i = leftExp D (e i) := by
    unfold colPos leftExp
    rw [BetaDiagram.rotation_col, BetaDiagram.rotation_col, Fin.rev_castSucc, Fin.rev_last]
    change (D.largestLabel - D.row i.rev.succ - (D.largestLabel - D.row 0)).toNat =
      (D.row 0 - D.row i.rev.succ).toNat
    congr 1
    ring
  rw [he]
  rfl

/-- The coherent native left coframe is the right coframe of the complete half-turn. -/
theorem fixed_leftCoframe_eq_rotated_coframe (D : BetaDiagram (n + 1)) (hD : D.Connected) :
    FixedCap.leftCoframe D = coframe D.rotation :=
  leftCoframeOf_eq_rotated_coframeOf cohLetters D (properDet_cohLetters_ne_zero hD)
    (properDet_cohLetters_ne_zero hD.rotation)

private theorem leftExp_pos (D : BetaDiagram (n + 1)) (i : Fin n) : 0 < leftExp D i := by
  have hp := D.row_strictAnti (Fin.succ_pos i)
  have he := leftExp_cast (K := D) i
  omega

private theorem leftExp_injective (D : BetaDiagram (n + 1)) :
    Function.Injective (leftExp D) := by
  intro i j hij
  have he : D.row i.succ = D.row j.succ := by
    have h₁ := leftExp_cast (K := D) i
    have h₂ := leftExp_cast (K := D) j
    omega
  exact Fin.succ_injective _ (D.row_strictAnti.injective he)

private theorem leftCoframe_coeff_at_leftExp (D : BetaDiagram (n + 1)) (i : Fin n) :
    (FixedCap.leftCoframe D).coeff (leftExp D i) = leftVecOf cohLetters D i :=
  uniPoly_coeff_apply _ _ (leftExp_injective D) (leftExp_pos D) i

/-- A cut makes the prefix of the full left solve agree with the solve on the actual cap.
The complement is not removed from the full coframe. -/
theorem leftVecOf_matches_cap {D : BetaDiagram (n + 1)} {K : BetaDiagram (q + 1)}
    (hD : IsNorm D) (hDc : D.Connected) (hKc : K.Connected) {t : ℤ} {hq : q ≤ n}
    (hcut : CutAt D q) (hm : CapMatches D hq t K) :
    (fun i : Fin q => leftVecOf cohLetters D (Fin.castLE hq i)) = leftVecOf cohLetters K := by
  let u : Fin q → CohField := fun i => leftVecOf cohLetters D (Fin.castLE hq i)
  have hUD := isUnit_iff_ne_zero.mpr (properDet_cohLetters_ne_zero hDc)
  have hUK := isUnit_iff_ne_zero.mpr (properDet_cohLetters_ne_zero hKc)
  have hu : u ᵥ* properMatrixOf cohLetters K = -topRowOf cohLetters K := by
    funext j
    have h := congrFun (leftVecOf_vecMul cohLetters D hUD) (Fin.castLE hq j)
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply] at h ⊢
    rw [sum_fin_lead hq _ (fun i hi => by
      rw [lowerZero_of_cutAt hcut i (Fin.castLE hq j) hi j.isLt, mul_zero])] at h
    have hs : ∑ i : Fin q, u i * properMatrixOf cohLetters K i j =
        ∑ i : Fin q, leftVecOf cohLetters D (Fin.castLE hq i) *
          properMatrixOf cohLetters D (Fin.castLE hq i) (Fin.castLE hq j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [capMatches_properMatrix hD hm i j]
      rfl
    rw [hs, h, capMatches_topRow hD hm j]
    unfold topRowOf
    rw [row_zero_eq D hD, col_castSucc_eq D hD]
    rfl
  have h := congrArg (· ᵥ* (properMatrixOf cohLetters K)⁻¹)
    (hu.trans (leftVecOf_vecMul cohLetters K hUK).symm)
  simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hUK, Matrix.vecMul_one] using h

private theorem leftExp_add_rowPos (D : BetaDiagram (n + 1)) (i : Fin n) :
    leftExp D i + rowPos D i = span D := by
  have h₁ := leftExp_cast (K := D) i
  have h₂ := rowPos_cast D i
  have h₃ := span_cast D
  unfold BetaDiagram.largestLabel at h₃
  omega

/-- No unprocessed row can influence a left coframe coefficient below its exponent. -/
theorem leftCoframe_coeff_matches_cap {D : BetaDiagram (n + 1)} {K : BetaDiagram (q + 1)}
    (hD : IsNorm D) (hDc : D.Connected) (hKc : K.Connected) {t : ℤ} {hq : q ≤ n}
    (hcut : CutAt D q) (hm : CapMatches D hq t K) {j : ℕ}
    (hbefore : ∀ i : Fin n, q ≤ i.val → j < leftExp D i) :
    (FixedCap.leftCoframe D).coeff j = (FixedCap.leftCoframe K).coeff j := by
  change (uniPoly (leftVecOf cohLetters D) (leftExp D)).coeff j =
    (uniPoly (leftVecOf cohLetters K) (leftExp K)).coeff j
  rw [uniPoly_coeff, uniPoly_coeff]
  congr 1
  rw [sum_fin_lead hq _ (fun i hi => ite_eq_right (ne_of_gt (hbefore i hi)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : leftExp D (Fin.castLE hq i) = leftExp K i := by
    have h₁ := capMatches_leftExp hD hm i
    have h₂ := leftExp_add_rowPos D (Fin.castLE hq i)
    exact Nat.add_right_cancel (h₂.trans h₁.symm)
  rw [he, congrFun (leftVecOf_matches_cap hD hDc hKc hcut hm) i]

private theorem capMatches_self (D : BetaDiagram (n + 1)) : CapMatches D le_rfl 0 D :=
  ⟨fun i => by simp, fun i => by simp⟩

/-- The next actual native row reads the first-event Cramer value already computed by
`block_info`. In particular this uses the complete incoming block solve, not a truncation
of the proper determinant. -/
theorem leftCoframe_next_coeff_eq_betaOf {D : BetaDiagram (n + 1)} {K : BetaDiagram (q + 1)}
    (hD : IsNorm D) (hDc : D.Connected) (hKc : K.Connected) {t : ℕ} (hqn : q < n)
    (hcut : CutAt D q) (hm : CapMatches D hqn.le (t : ℤ) K)
    (ht : D.row ⟨q + 1, by omega⟩ = t) :
    (FixedCap.leftCoframe D).coeff (span D - t) = betaOf K D t := by
  classical
  let i₀ : Fin n := ⟨q, hqn⟩
  let W := dCoframe t D - maskCols D (fun j => j.val < q) (dCoframe t D)
  let f : Fin n → CohField := fun i =>
    leftVecOf cohLetters D i * PowerSeries.coeff (rowPos D i) (letterSeries * W)
  have hW : SuppCols D (fun _ => True) W := by
    intro j hj
    simp only [W, map_sub, suppCols_dCoframe t D j hj,
      suppCols_maskCols D _ _ j (fun i _ => hj i trivial), sub_zero]
  have hwhole := coeff_cap_expand hD (capMatches_self D) W
  rw [coeff_cap_prefix hDc hD (capMatches_self D)
    (hW.mono fun i _ => i.isLt)] at hwhole
  change 0 = PowerSeries.coeff (span D) (letterSeries * W) + ∑ i, f i at hwhole
  have hpart := coeff_cap_expand hD hm W
  change betaOf K D t = PowerSeries.coeff (span D) (letterSeries * W) +
    ∑ i : Fin q, leftVecOf cohLetters K i *
      PowerSeries.coeff (rowPos D ⟨i.val, by omega⟩) (letterSeries * W) at hpart
  have hpref : (∑ i : Fin n, if i.val < q then f i else 0) =
      ∑ i : Fin q, leftVecOf cohLetters K i *
        PowerSeries.coeff (rowPos D ⟨i.val, by omega⟩) (letterSeries * W) := by
    rw [sum_fin_lead hqn.le _ (fun i hi => ite_eq_right (not_lt.mpr hi))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_eq_left (show (Fin.castLE hqn.le i).val < q from i.isLt)]
    change leftVecOf cohLetters D (Fin.castLE hqn.le i) * _ = _
    rw [congrFun (leftVecOf_matches_cap hD hDc hKc hcut hm) i]
    rfl
  have hpos : rowPos D i₀ = t := rowPos_eq_of_row hD hqn ht
  have htail' (i : Fin n) (hi : q ≤ i.val) :
      f i = if i = i₀ then -leftVecOf cohLetters D i₀ else 0 := by
    change leftVecOf cohLetters D i * PowerSeries.coeff (rowPos D i) (letterSeries * W) = _
    rw [show PowerSeries.coeff (rowPos D i) (letterSeries * W) =
      -(if t ≤ rowPos D i then (coframe D).coeff (rowPos D i - t) else 0) from
      mid_rows hDc hcut t i hi]
    by_cases he : i = i₀
    · subst i
      simp [hpos, coframe_coeff_zero]
    · have hv : i.val ≠ q := fun hh => he (Fin.ext hh)
      have hlt := rowPos_lt_of_lt hD hqn ht i (by omega)
      simp [he, not_le.mpr hlt]
  have htail : (∑ i : Fin n, if q ≤ i.val then f i else 0) = -leftVecOf cohLetters D i₀ := by
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left (show q ≤ i₀.val from le_rfl), htail' i₀ le_rfl, ite_eq_left rfl]
    · intro i _ hi
      by_cases h : q ≤ i.val
      · rw [ite_eq_left h, htail' i h, ite_eq_right hi]
      · rw [ite_eq_right h]
    · simp
  have hsplit : (∑ i : Fin n, f i) =
      (∑ i : Fin n, if i.val < q then f i else 0) +
        ∑ i : Fin n, if q ≤ i.val then f i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < q
    · simp [hi, not_le.mpr hi]
    · simp [hi, le_of_not_gt hi]
  rw [hsplit, hpref, htail] at hwhole
  have he : leftExp D i₀ = span D - t := by
    have := leftExp_add_rowPos D i₀
    omega
  rw [← he, leftCoframe_coeff_at_leftExp]
  linear_combination hwhole - hpart

private theorem leftCoframe_next_coeff_eq_betaOf_of_le
    {D : BetaDiagram (n + 1)} {K : BetaDiagram (q + 1)}
    (hD : IsNorm D) (hDc : D.Connected) (hKc : K.Connected) {t : ℕ} (hqn : q < n)
    (hcut : CutAt D q) (hm : CapMatches D hqn.le (t : ℤ) K)
    (ht : D.row ⟨q + 1, by omega⟩ ≤ t) (hsp : span K = span D - t) (hpos : t < span D) :
    (FixedCap.leftCoframe D).coeff (span D - t) = betaOf K D t := by
  rcases eq_or_lt_of_le ht with he | hlt
  · exact leftCoframe_next_coeff_eq_betaOf hD hDc hKc hqn hcut hm he
  · have hlow (i : Fin n) (hi : q ≤ i.val) : rowPos D i < t := by
      have hr : D.row i.succ ≤ D.row ⟨q + 1, by omega⟩ :=
        D.row_strictAnti.antitone (by rw [Fin.le_def]; simp only [Fin.val_succ]; omega)
      rw [row_succ_eq D hD] at hr
      omega
    rw [betaOf_none (K := K) hDc hcut hlow,
      leftCoframe_coeff_matches_cap hD hDc hKc hcut hm (fun i hi => by
        have := hlow i hi
        have := leftExp_add_rowPos D i
        omega), ← hsp, fixed_leftCoframe_eq_rotated_coframe K hKc]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hh := natDegree_coframe_le K.rotation
    rw [span_rotation] at hh
    have := span_pos K
    omega

/-- The common completed prefix, capped precisely at the greatest next native row. -/
structure IncomingCapAt (D E : BetaDiagram (n + 1)) where
  q : ℕ
  proper : q < n
  t : ℕ
  cap : BetaDiagram (q + 1)
  norm : IsNorm cap
  connected : cap.Connected
  commonCut : ExtendsTo D E q
  matchD : CapMatches D proper.le (t : ℤ) cap
  matchE : CapMatches E proper.le (t : ℤ) cap
  boundD : D.row ⟨q + 1, by omega⟩ ≤ (t : ℤ)
  boundE : E.row ⟨q + 1, by omega⟩ ≤ (t : ℤ)
  hit : D.row ⟨q + 1, by omega⟩ = (t : ℤ) ∨ E.row ⟨q + 1, by omega⟩ = (t : ℤ)
  below : t < span D
  span_eq : span cap = span D - t

private def incomingCapAt_of_prefix {D E : BetaDiagram (n + 1)}
    (hD : IsNorm D) (hE : IsNorm E) (hDc : D.Connected) (hspan : span D = span E)
    (hq : q < n) (hp : ExtendsTo D E q) : IncomingCapAt D E := by
  let i₀ : Fin n := ⟨q, hq⟩
  let t := max (rowPos D i₀) (rowPos E i₀)
  have hDrow : D.row ⟨q + 1, by omega⟩ = (rowPos D i₀ : ℤ) := row_succ_eq D hD i₀
  have hErow : E.row ⟨q + 1, by omega⟩ = (rowPos E i₀ : ℤ) := row_succ_eq E hE i₀
  have hbelow : t < span D := by
    have h₁ := rowPos_lt_span D i₀
    have h₂ := rowPos_lt_span E i₀
    dsimp [t]
    omega
  have hbD : D.row ⟨q + 1, by omega⟩ ≤ (t : ℤ) := by rw [hDrow]; exact_mod_cast le_max_left _ _
  have hbE : E.row ⟨q + 1, by omega⟩ ≤ (t : ℤ) := by rw [hErow]; exact_mod_cast le_max_right _ _
  have hhit : D.row ⟨q + 1, by omega⟩ = (t : ℤ) ∨ E.row ⟨q + 1, by omega⟩ = (t : ℤ) := by
    rw [hDrow, hErow]
    rcases le_total (rowPos D i₀) (rowPos E i₀) with h | h
    · exact Or.inr (by simp only [t, max_eq_right h])
    · exact Or.inl (by simp only [t, max_eq_left h])
  have hr (i : Fin (n + 1)) (hi : i.val ≤ q) : D.row i = E.row i := by
    by_cases hz : i.val = 0
    · have he : i = 0 := Fin.ext hz
      rw [he, row_zero_eq D hD, row_zero_eq E hE, hspan]
    · exact hp.2.2.1 i (by omega) hi
  have ht : (t : ℤ) < D.row ⟨q, by omega⟩ := by
    have h₁ := D.row_strictAnti (show (⟨q, by omega⟩ : Fin (n + 1)) < ⟨q + 1, by omega⟩ from by
      rw [Fin.lt_def]; simp)
    have h₂ := E.row_strictAnti (show (⟨q, by omega⟩ : Fin (n + 1)) < ⟨q + 1, by omega⟩ from by
      rw [Fin.lt_def]; simp)
    rw [← hr ⟨q, by omega⟩ le_rfl] at h₂
    rcases hhit with h | h <;> omega
  have hc (j : Fin (n + 1)) (hj : j.val < q) : (t : ℤ) < D.col j := by
    let j' : Fin n := ⟨j.val, by omega⟩
    have he : j'.castSucc = j := Fin.ext rfl
    have h₁ := hp.1 i₀ j' le_rfl (show j'.val < q from hj)
    have h₂ := hp.2.1 i₀ j' le_rfl (show j'.val < q from hj)
    rw [he] at h₁ h₂
    rw [← hp.2.2.2 j hj] at h₂
    change D.row ⟨q + 1, _⟩ < D.col j at h₁
    change E.row ⟨q + 1, _⟩ < D.col j at h₂
    rcases hhit with h | h <;> omega
  let K := capOf D q hq.le (t : ℤ) ht hc
  have hKn : IsNorm K := capOf_isNorm D q hq.le (t : ℤ) ht hc
  have hmD : CapMatches D hq.le (t : ℤ) K :=
    ⟨fun i => rfl, fun j => (capOf_col_of_lt D q hq.le (t : ℤ) ht hc j.castSucc j.isLt).symm⟩
  have hmE : CapMatches E hq.le (t : ℤ) K := by
    constructor
    · intro i
      rw [← hr (Fin.castLE (by omega : q + 1 ≤ n + 1) i) (by simp; omega)]
      exact hmD.1 i
    · intro j
      rw [← hp.2.2.2 (Fin.castLE (by omega : q + 1 ≤ n + 1) j.castSucc) (by simp)]
      exact hmD.2 j
  have hs : span K = span D - t := by
    have h := hmD.1 0
    change D.row 0 - (t : ℤ) = K.row 0 at h
    rw [row_zero_eq D hD, row_zero_eq K hKn] at h
    omega
  exact { q := q, proper := hq, t := t, cap := K, norm := hKn
          connected := capOf_connected D q hq.le (t : ℤ) ht hc hDc
          commonCut := hp, matchD := hmD, matchE := hmE, boundD := hbD, boundE := hbE
          hit := hhit, below := hbelow, span_eq := hs }

/-- Complete earlier blocks are recovered from the agreeing band. The first unequal
coefficient belongs to the actual common incoming cap at that exponent. -/
theorem first_incoming_cap_of_left_band {D E : BetaDiagram (n + 1)}
    (hD : IsNorm D) (hE : IsNorm E) (hDc : D.Connected) (hEc : E.Connected)
    (hspan : span D = span E) {p : ℕ} {δ : CohField} (hδ : δ ≠ 0)
    (hbefore : ∀ j < p, (FixedCap.leftCoframe D).coeff j = (FixedCap.leftCoframe E).coeff j)
    (hfirst : (FixedCap.leftCoframe D - FixedCap.leftCoframe E).coeff p = δ) :
    ∃ R : IncomingCapAt D E, span R.cap = p ∧
      betaOf R.cap D R.t - betaOf R.cap E R.t = δ := by
  have hne : (FixedCap.leftCoframe D).coeff p ≠ (FixedCap.leftCoframe E).coeff p := by
    intro he
    apply hδ
    rw [Polynomial.coeff_sub, he, sub_self] at hfirst
    exact hfirst.symm
  suffices aux : ∀ d q', n - q' = d → q' ≤ n → ExtendsTo D E q' →
      ∃ R : IncomingCapAt D E, span R.cap = p ∧
        betaOf R.cap D R.t - betaOf R.cap E R.t = δ by
    exact aux n 0 (Nat.sub_zero n) (Nat.zero_le _) ⟨cutAt_zero D, cutAt_zero E,
      fun _ h₁ h₂ => by omega, fun _ h => by omega⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q' hd hqn hp
    have hq : q' < n := by
      by_contra! h
      have he : q' = n := by omega
      subst q'
      exact hne (by rw [eq_of_prefEq_full hD hE hspan hp.2.2])
    let R := incomingCapAt_of_prefix hD hE hDc hspan hq hp
    have hqR : R.q = q' := rfl
    have hspE : span R.cap = span E - R.t := by rw [← hspan]; exact R.span_eq
    have hbelowE : R.t < span E := by
      have := span_pos R.cap
      omega
    have hcD := leftCoframe_next_coeff_eq_betaOf_of_le hD hDc R.connected R.proper
      R.commonCut.1 R.matchD R.boundD R.span_eq R.below
    have hcE := leftCoframe_next_coeff_eq_betaOf_of_le hE hEc R.connected R.proper
      R.commonCut.2.1 R.matchE R.boundE hspE hbelowE
    rw [← R.span_eq] at hcD
    rw [← hspE] at hcE
    have hsp : span R.cap ≤ p := by
      by_contra! hh
      apply hne
      have hleD (i : Fin n) (hi : R.q ≤ i.val) : p < leftExp D i := by
        have hr : D.row i.succ ≤ D.row ⟨R.q + 1, by have := R.proper; omega⟩ :=
          D.row_strictAnti.antitone (by rw [Fin.le_def]; simp only [Fin.val_succ]; omega)
        rw [row_succ_eq D hD] at hr
        have := R.boundD
        have := R.span_eq
        have := leftExp_add_rowPos D i
        omega
      have hleE (i : Fin n) (hi : R.q ≤ i.val) : p < leftExp E i := by
        have hr : E.row i.succ ≤ E.row ⟨R.q + 1, by have := R.proper; omega⟩ :=
          E.row_strictAnti.antitone (by rw [Fin.le_def]; simp only [Fin.val_succ]; omega)
        rw [row_succ_eq E hE] at hr
        have := R.boundE
        have := leftExp_add_rowPos E i
        omega
      exact (leftCoframe_coeff_matches_cap hD hDc R.connected R.commonCut.1 R.matchD hleD).trans
        (leftCoframe_coeff_matches_cap hE hEc R.connected R.commonCut.2.1 R.matchE hleE).symm
    rcases eq_or_lt_of_le hsp with he | hlt
    · refine ⟨R, he, ?_⟩
      rw [Polynomial.coeff_sub, ← he, hcD, hcE] at hfirst
      exact hfirst
    · have hb : betaOf R.cap D R.t = betaOf R.cap E R.t :=
        hcD.symm.trans ((hbefore _ hlt).trans hcE)
      have hmore : ∃ r, R.q < r ∧ r ≤ n ∧ ExtendsTo D E r := by
        rcases R.hit with h | h
        · exact step_blocks (fun c _ => capRigidAt c) hD hE hDc hEc rfl R.proper
            R.commonCut.1 R.commonCut.2.1 R.commonCut.2.2 h R.boundE R.norm R.connected
            R.matchD R.matchE hb
        · obtain ⟨r, h₁, h₂, hr⟩ := step_blocks (fun c _ => capRigidAt c)
            hE hD hEc hDc rfl R.proper R.commonCut.2.1 R.commonCut.1 R.commonCut.2.2.symm h
            R.boundD R.norm R.connected R.matchE R.matchD hb.symm
          exact ⟨r, h₁, h₂, hr.symm⟩
      obtain ⟨r, hr, hnr, hp'⟩ := hmore
      exact ih (n - r) (by omega) r rfl hnr hp'

/-- The first event on one side is absent, a genuine scalar site, or an entire positive
proper block. The responses are those of the original proper matrix. -/
theorem first_event_cases {D : BetaDiagram (n + 1)} {K : BetaDiagram (q + 1)}
    (hD : IsNorm D) (hDc : D.Connected) (hKn : IsNorm K) (hKc : K.Connected)
    (hqn : q < n) (hcut : CutAt D q) {t : ℕ} (hm : CapMatches D hqn.le (t : ℤ) K)
    (ht : D.row ⟨q + 1, by omega⟩ ≤ (t : ℤ)) :
    (D.row ⟨q + 1, by omega⟩ < (t : ℤ) ∧ betaOf K D t = 0) ∨
    (D.col ⟨q, by omega⟩ = (t : ℤ) ∧ CutAt D (q + 1) ∧
      betaOf K D t * (cornerOf cohLetters K * cohLetters 0) = -schurOf cohLetters K) ∨
    ∃ (a : ℕ) (A : BetaDiagram (a + 1)) (b : ℤ) (hA : IsNorm A),
      A.Connected ∧ BlockRel D q a A b ∧ CutAt D (q + a + 1) ∧
      betaOf K D t * (cornerOf cohLetters K * schurOf cohLetters A) =
        -schurOf cohLetters (splice K A hKn hA) := by
  rcases eq_or_lt_of_le ht with he | hlt
  · obtain ⟨r, -, -, hcr, hcase⟩ := block_info hKc hKn hDc hD hm hqn hcut he
    rcases hcase with ⟨rfl, hcol, hβ⟩ | ⟨a, A, b, hA, rfl, hAc, hRel, hβ⟩
    · exact Or.inr (Or.inl ⟨hcol, hcr, hβ⟩)
    · exact Or.inr (Or.inr ⟨a, A, b, hA, hAc, hRel, hcr, hβ⟩)
  · refine Or.inl ⟨hlt, betaOf_none (K := K) hDc hcut fun i hi => ?_⟩
    have hr : D.row i.succ ≤ D.row ⟨q + 1, by omega⟩ :=
      D.row_strictAnti.antitone (by rw [Fin.le_def]; simp only [Fin.val_succ]; omega)
    rw [row_succ_eq D hD] at hr
    omega

/-- At two positive first events, cross-multiplication uses the two entire connected block
wholes as denominators. No head factor is substituted for a block whole. -/
theorem positive_first_event_cross {D E : BetaDiagram (n + 1)} {k a b : ℕ}
    (K : BetaDiagram (k + 1)) (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hB : IsNorm B) {t : ℕ} {δ : CohField}
    (hδ : betaOf K D t - betaOf K E t = δ)
    (h₁ : betaOf K D t * (cornerOf cohLetters K * schurOf cohLetters A) =
      -schurOf cohLetters (splice K A hK hA))
    (h₂ : betaOf K E t * (cornerOf cohLetters K * schurOf cohLetters B) =
      -schurOf cohLetters (splice K B hK hB)) :
    cornerOf cohLetters K * schurOf cohLetters A * schurOf cohLetters B * δ =
      schurOf cohLetters A * schurOf cohLetters (splice K B hK hB) -
        schurOf cohLetters B * schurOf cohLetters (splice K A hK hA) := by
  rw [← hδ]
  linear_combination schurOf cohLetters B * h₁ - schurOf cohLetters A * h₂

/-- A physical modular quotient with low support produces the actual common cap and first
Cramer response on the whole-reflected pair. -/
theorem first_incoming_cap_of_low_quotient {k : ℕ} (K : BetaDiagram (k + 1))
    (D E : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected) (hown : D.schur = E.schur)
    (hne : D ≠ E) (J : CompleteRing)
    (hJ : (splice K D hK hD).schur - (splice K E hK hE).schur = D.schur * J)
    (hraw : ∀ j ∈ J.vars, (j : ℕ) < span K) :
    ∃ (R : IncomingCapAt D.rotation E.rotation) (δ : CohField),
      span R.cap = span K ∧ δ ∈ letterField (span K) ∧ δ ≠ 0 ∧
        cornerOf cohLetters K * δ = cohLetters 0 ^ k * capUnscale (physInclude J) ∧
        betaOf R.cap D.rotation R.t - betaOf R.cap E.rotation R.t = δ := by
  obtain ⟨-, -, hs, -, -, -⟩ := coequal_data hDc hown
  obtain ⟨hshort, δ, hδ, hδ0, hbefore, hfirst⟩ :=
    first_coframe_difference_of_low_quotient K D E hK hD hE hKc hDc hEc hown hne J hJ hraw
  obtain ⟨δ', hδ', hwhole⟩ := low_response_of_physical_cap_quotient K D E hK hD hE hKc J hJ hraw
  have hhead := coframe_band_of_low_cap_response K D E hK hD hE hKc hDc hEc hown
    (letterField_mono (le_max_left _ _) hδ') hwhole _ (le_min le_rfl hshort.le)
  rw [ite_eq_left rfl, hfirst] at hhead
  have hnorm : cornerOf cohLetters K * δ = cohLetters 0 ^ k * capUnscale (physInclude J) := by
    rw [hhead]
    apply mul_left_cancel₀ (schurOf_cohLetters_ne_zero D)
    rw [← mul_assoc, ← hwhole, coherent_cap_diff_eq_scaled_quotient K D E hK hD hE J hJ]
  have h₁ : FixedCap.leftCoframe D.rotation = coframe D := by
    rw [fixed_leftCoframe_eq_rotated_coframe D.rotation hDc.rotation, BetaDiagram.rotation_rotation]
  have h₂ : FixedCap.leftCoframe E.rotation = coframe E := by
    rw [fixed_leftCoframe_eq_rotated_coframe E.rotation hEc.rotation, BetaDiagram.rotation_rotation]
  obtain ⟨R, hR, hβ⟩ := first_incoming_cap_of_left_band
    (D.rotation_col_last hD) (E.rotation_col_last hE) hDc.rotation hEc.rotation
    (by simpa only [span_rotation] using hs) hδ0
    (by intro j hj; rw [h₁, h₂]; exact sub_eq_zero.mp (by
      simpa only [Polynomial.coeff_sub] using hbefore j hj))
    (by rwa [h₁, h₂])
  exact ⟨R, δ, hR, hδ, hδ0, hnorm, hβ⟩

private noncomputable def capScaleInto : CohRing →ₐ[ℚ] CohField :=
  (IsScalarTower.toAlgHom ℚ CohRing CohField).comp thetaScale

private theorem capScaleInto_injective : Function.Injective capScaleInto := by
  change Function.Injective ((algebraMap CohRing CohField : CohRing → CohField) ∘
    (thetaScale : CohRing → CohRing))
  exact (IsFractionRing.injective CohRing CohField).comp thetaScale_injective

private noncomputable def capScaleField : CohField →ₐ[ℚ] CohField :=
  IsFractionRing.liftAlgHom (g := capScaleInto) capScaleInto_injective

private theorem capScaleField_map (P : CohRing) :
    capScaleField (algebraMap CohRing CohField P) = algebraMap CohRing CohField (thetaScale P) :=
  IsFractionRing.lift_algebraMap (K := CohField) (g := capScaleInto.toRingHom)
    capScaleInto_injective P

private theorem capScaleField_zero : capScaleField (cohLetters 0) = cohLetters 0 := by
  unfold cohLetters
  rw [capScaleField_map]
  simp [thetaScale]

private theorem capScaleField_unscale (P : CohRing) :
    capScaleField (capUnscale P) = algebraMap CohRing CohField P := by
  have hh : capScaleField.comp capUnscale = IsScalarTower.toAlgHom ℚ CohRing CohField := by
    apply MvPolynomial.algHom_ext
    intro j
    change capScaleField (capUnscale (X j)) = cohLetters j
    by_cases hj : j = 0
    · subst j
      simp only [capUnscale, aeval_X, ite_true, capScaleField_zero]
    · simp only [capUnscale, aeval_X, ite_eq_right hj, map_div₀, capScaleField_zero]
      have hs : capScaleField (cohLetters j) = cohLetters 0 * cohLetters j := by
        unfold cohLetters
        rw [capScaleField_map]
        simp [thetaScale, hj]
      have h0 : cohLetters 0 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).2 (X_ne_zero 0)
      rw [hs]
      field_simp
  exact DFunLike.congr_fun hh P

private theorem capScaleField_schurOf {r : ℕ} (D : BetaDiagram r) :
    capScaleField (schurOf cohLetters D) =
      cohLetters 0 ^ r * algebraMap CohRing CohField (physInclude D.schur) := by
  rw [← algebraMap_cohSchur, capScaleField_map, thetaScale_cohSchur, map_mul, map_pow]
  rfl

private theorem capScaleField_cornerOf {r : ℕ} (D : BetaDiagram (r + 1)) :
    capScaleField (cornerOf cohLetters D) =
      cohLetters 0 ^ r * algebraMap CohRing CohField (physInclude D.cornerCoefficient) := by
  rw [← algebraMap_cohCorner, capScaleField_map, thetaScale_cohCorner, map_mul, map_pow]
  rfl

/-- The positive same-own first event gives the complete physical cross product. The
zero-letter powers encode row counts and cancel before the physical identity is read. -/
theorem physical_cross_of_same_own_event {c k a b : ℕ} (C : BetaDiagram (c + 1))
    (K : BetaDiagram (k + 1)) (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hB : IsNorm B) (hown : A.schur = B.schur)
    (J : CompleteRing) {δ : CohField}
    (hδ : cornerOf cohLetters C * δ = cohLetters 0 ^ c * capUnscale (physInclude J))
    (hcross : cornerOf cohLetters K * schurOf cohLetters A * δ =
      schurOf cohLetters (splice K B hK hB) - schurOf cohLetters (splice K A hK hA)) :
    K.cornerCoefficient * B.schur * J =
      C.cornerCoefficient * ((splice K B hK hB).schur - (splice K A hK hA).schur) := by
  have hrows := congrArg MvPolynomial.totalDegree hown
  rw [A.schur_totalDegree, B.schur_totalDegree] at hrows
  have hab : a = b := by omega
  subst b
  have hcoh := congrArg (cornerOf cohLetters C * ·) hcross
  have hcoh' : cornerOf cohLetters K * schurOf cohLetters A *
      (cohLetters 0 ^ c * capUnscale (physInclude J)) =
      cornerOf cohLetters C * (schurOf cohLetters (splice K B hK hB) -
        schurOf cohLetters (splice K A hK hA)) := by
    rw [← hδ]
    linear_combination hcoh
  have hs := congrArg capScaleField hcoh'
  simp only [map_mul, map_sub, map_pow, capScaleField_schurOf, capScaleField_cornerOf,
    capScaleField_zero, capScaleField_unscale] at hs
  have hp : cohLetters 0 ^ (k + a + 1) = cohLetters 0 ^ k * cohLetters 0 ^ (a + 1) := by
    rw [← pow_add, Nat.add_assoc]
  rw [hp] at hs
  have h0 : cohLetters 0 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).2 (X_ne_zero 0)
  let u := cohLetters 0 ^ k * cohLetters 0 ^ (a + 1) * cohLetters 0 ^ c
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))
    (pow_ne_zero _ h0)
  apply physInclude_injective
  apply IsFractionRing.injective CohRing CohField
  apply mul_left_cancel₀ hu
  simp only [map_mul, map_sub, ← hown]
  dsimp [u]
  linear_combination hs

/-- Equal own wholes at two positive first events give a genuine smaller modular problem.
The support of the response rules out a child no wider than the actual incoming cap. -/
theorem same_own_positive_event_descends {c k a b : ℕ} {D E : BetaDiagram (n + 1)}
    (C : BetaDiagram (c + 1)) (K : BetaDiagram (k + 1))
    (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
    (hCc : C.Connected) (hK : IsNorm K) (hKc : K.Connected)
    (hA : IsNorm A) (hB : IsNorm B) (hAc : A.Connected) (hBc : B.Connected)
    (hEc : E.Connected) {u : ℤ} (hBlockB : BlockRel E q b B u)
    (hcontext : span K = span C) (hown : A.schur = B.schur) (J : CompleteRing)
    {t : ℕ} {δ : CohField} (hδ : δ ∈ letterField (span K)) (hδ0 : δ ≠ 0)
    (hnorm : cornerOf cohLetters C * δ = cohLetters 0 ^ c * capUnscale (physInclude J))
    (hfirst : betaOf K D t - betaOf K E t = δ)
    (h₁ : betaOf K D t * (cornerOf cohLetters K * schurOf cohLetters A) =
      -schurOf cohLetters (splice K A hK hA))
    (h₂ : betaOf K E t * (cornerOf cohLetters K * schurOf cohLetters B) =
      -schurOf cohLetters (splice K B hK hB)) :
    B.area < E.area ∧ span K < span B ∧ ¬ HEq B A ∧
      B.schur ∣ (splice K B hK hB).schur - (splice K A hK hA).schur := by
  have hr := congrArg MvPolynomial.totalDegree hown
  rw [A.schur_totalDegree, B.schur_totalDegree] at hr
  have hab : a = b := by omega
  subst b
  have hwhole : schurOf cohLetters A = schurOf cohLetters B := by
    rw [← algebraMap_cohSchur, ← algebraMap_cohSchur, cohSchur_eq_of_schur_eq hown]
  have hcross : cornerOf cohLetters K * schurOf cohLetters A * δ =
      schurOf cohLetters (splice K B hK hB) - schurOf cohLetters (splice K A hK hA) := by
    rw [← hwhole] at h₂
    rw [← hfirst]
    linear_combination h₁ - h₂
  have hne : B ≠ A := by
    intro he
    subst B
    apply hδ0
    rw [sub_self] at hcross
    exact (mul_eq_zero.mp hcross).resolve_left
      (mul_ne_zero (cornerOf_cohLetters_ne_zero hKc) (schurOf_cohLetters_ne_zero A))
  have hspan : span K < span B := by
    by_contra! hb
    apply hne
    apply fixed_cap_rigidity_of_low_response_of_span_le K B A hK hB hA hKc hBc hAc
      hown.symm hb hδ
    rw [← hcross, ← hwhole, mul_comm (schurOf cohLetters A) (cornerOf cohLetters K)]
  have hraw : C.largestLabel - 2 < B.largestLabel := by
    have hC' := span_cast C
    have hB' := span_cast B
    omega
  exact ⟨area_lt_of_blockRel hEc hBlockB, hspan, fun h => hne (eq_of_heq h),
    proper_block_cap_dvd_of_cross C K B A hK hB hA hCc hBc hraw
      (physical_cross_of_same_own_event C K A B hK hA hB hown J hnorm hcross)⟩

private theorem span_splice_nat {k a : ℕ} (K : BetaDiagram (k + 1)) (A : BetaDiagram (a + 1))
    (hK : IsNorm K) (hA : IsNorm A) : span (splice K A hK hA) = span A + span K := by
  have h₁ := span_cast K
  have h₂ := span_cast A
  have h₃ := span_cast (splice K A hK hA)
  rw [largestLabel_splice] at h₃
  omega

private theorem cornerOf_mem_of_span_le {a L : ℕ} (A : BetaDiagram (a + 1))
    (hA : IsNorm A) (hL : span A ≤ L) : cornerOf cohLetters A ∈ letterField L := by
  have hrow (i : Fin a) : A.row i.succ < (L : ℤ) := by
    have := A.row_strictAnti (Fin.succ_pos i)
    have := row_zero_eq A hA
    omega
  unfold cornerOf
  exact Subfield.mul_mem _ (Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) _)
    (det_mem_subfield _ _ (properMatrix_mem A hA hrow))

private theorem coframe_coeff_mem_of_span_le {a L : ℕ} (A : BetaDiagram (a + 1))
    (hA : IsNorm A) (hL : span A ≤ L) (i : ℕ) : (coframe A).coeff i ∈ letterField L :=
  coframe_coeff_mem A hA (fun j => by
    have := A.row_strictAnti (Fin.succ_pos j)
    have := row_zero_eq A hA
    omega) i

private theorem schurOf_mem_of_span_lt {a L : ℕ} (A : BetaDiagram (a + 1))
    (hL : span A < L) : schurOf cohLetters A ∈ letterField L := by
  unfold schurOf
  refine det_mem_subfield _ _ fun i j => letterOf_mem ?_
  have hr := A.row_strictAnti.antitone (Fin.zero_le i)
  have hc := A.col_strictAnti.antitone (Fin.le_last j)
  have hs := span_cast A
  unfold BetaDiagram.largestLabel at hs
  omega

private theorem deriv_obs_at_top {L : ℕ} (P : CohField[X])
    (hP : ∀ i, P.coeff i ∈ letterField L) :
    letterDeriv L (PowerSeries.coeff L (letterSeries * (P : PowerSeries CohField))) =
      P.coeff 0 := by
  have hd : dSeries L (P : PowerSeries CohField) = 0 := by
    ext i
    rw [coeff_dSeries, Polynomial.coeff_coe, map_zero]
    exact letterDeriv_eq_zero_of_mem (hP i)
  rw [letterDeriv_coeff_mul, hd, dSeries_letterSeries, mul_zero, map_zero, add_zero,
    PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_coe]

private theorem deriv_schurOf_at_span {a : ℕ} (A : BetaDiagram (a + 1))
    (hA : IsNorm A) (hAc : A.Connected) :
    letterDeriv (span A) (schurOf cohLetters A) = cornerOf cohLetters A := by
  rw [← coeff_span_coframe hAc, letterDeriv_mul,
    letterDeriv_eq_zero_of_mem (cornerOf_mem_of_span_le A hA le_rfl),
    deriv_obs_at_top _ (coframe_coeff_mem_of_span_le A hA le_rfl), coframe_coeff_zero,
    mul_zero, zero_add, mul_one]

private theorem deriv_splice_at_span {k a : ℕ} (K : BetaDiagram (k + 1)) (A : BetaDiagram (a + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hKc : K.Connected) (hAc : A.Connected) :
    letterDeriv (span A + span K) (schurOf cohLetters (splice K A hK hA)) =
      cornerOf cohLetters K * cornerOf cohLetters A := by
  have hKL : span K ≤ span A + span K := by omega
  have hAL : span A ≤ span A + span K := by omega
  have hprod (j : ℕ) :
      (FixedCap.leftCoframe K * coframe A).coeff j ∈ letterField (span A + span K) := by
    rw [Polynomial.coeff_mul]
    refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_
      (coframe_coeff_mem_of_span_le A hA hAL i.2)
    exact leftCoframe_coeff_mem K hK (by rw [row_zero_eq K hK]; exact_mod_cast hKL) i.1
  rw [splice_schur_cohLetters K hK hKc A hA hAc, letterDeriv_mul,
    letterDeriv_eq_zero_of_mem (Subfield.mul_mem _ (cornerOf_mem_of_span_le K hK hKL)
      (cornerOf_mem_of_span_le A hA hAL)), deriv_obs_at_top _ hprod]
  simp [Polynomial.coeff_mul, leftCoframe_coeff_zero, coframe_coeff_zero]

private theorem mem_of_mul_eq {L : ℕ} {x y z : CohField}
    (hy : y ∈ letterField L) (hz : z ∈ letterField L) (hy0 : y ≠ 0) (h : x * y = z) :
    x ∈ letterField L := by
  rw [(eq_div_iff hy0).2 h]
  exact Subfield.div_mem _ hz hy

private theorem scalar_response_not_low {k : ℕ} (K : BetaDiagram (k + 1))
    (hK : IsNorm K) (hKc : K.Connected) {β : CohField}
    (hβ : β * (cornerOf cohLetters K * cohLetters 0) = -schurOf cohLetters K) :
    β ∉ letterField (span K) := by
  intro h
  have hspan := span_pos K
  have he := congrArg (letterDeriv (span K)) hβ
  rw [letterDeriv_eq_zero_of_mem (Subfield.mul_mem _ h (Subfield.mul_mem _
      (cornerOf_mem_of_span_le K hK le_rfl) (cohLetters_mem_letterField hspan))),
    map_neg, deriv_schurOf_at_span K hK hKc] at he
  exact cornerOf_cohLetters_ne_zero hKc (neg_eq_zero.mp he.symm)

private theorem positive_response_not_low {k a : ℕ} (K : BetaDiagram (k + 1))
    (A : BetaDiagram (a + 1)) (hK : IsNorm K) (hA : IsNorm A)
    (hKc : K.Connected) (hAc : A.Connected) {β : CohField}
    (hβ : β * (cornerOf cohLetters K * schurOf cohLetters A) =
      -schurOf cohLetters (splice K A hK hA)) : β ∉ letterField (span A + span K) := by
  intro h
  have hsp := span_pos K
  have he := congrArg (letterDeriv (span A + span K)) hβ
  rw [letterDeriv_eq_zero_of_mem (Subfield.mul_mem _ h (Subfield.mul_mem _
      (cornerOf_mem_of_span_le K hK (by omega)) (schurOf_mem_of_span_lt A (by omega)))),
    map_neg, deriv_splice_at_span K A hK hA hKc hAc] at he
  exact (mul_ne_zero (cornerOf_cohLetters_ne_zero hKc) (cornerOf_cohLetters_ne_zero hAc))
    (neg_eq_zero.mp he.symm)

private theorem positive_response_mem_above {k a L : ℕ} (K : BetaDiagram (k + 1))
    (A : BetaDiagram (a + 1)) (hK : IsNorm K) (hA : IsNorm A)
    (hKc : K.Connected) (hL : span A + span K < L) {β : CohField}
    (hβ : β * (cornerOf cohLetters K * schurOf cohLetters A) =
      -schurOf cohLetters (splice K A hK hA)) : β ∈ letterField L := by
  apply mem_of_mul_eq (Subfield.mul_mem _ (cornerOf_mem_of_span_le K hK (by omega))
    (schurOf_mem_of_span_lt A (by omega))) (Subfield.neg_mem _ ?_)
    (mul_ne_zero (cornerOf_cohLetters_ne_zero hKc) (schurOf_cohLetters_ne_zero A)) hβ
  exact schurOf_mem_of_span_lt _ (by rwa [span_splice_nat])

private theorem scalar_response_mem_above {k L : ℕ} (K : BetaDiagram (k + 1))
    (hK : IsNorm K) (hKc : K.Connected) (hL : span K < L) {β : CohField}
    (hβ : β * (cornerOf cohLetters K * cohLetters 0) = -schurOf cohLetters K) :
    β ∈ letterField L := by
  have h0 := span_pos K
  have hθ : cohLetters 0 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).2 (X_ne_zero 0)
  exact mem_of_mul_eq (Subfield.mul_mem _ (cornerOf_mem_of_span_le K hK hL.le)
    (cohLetters_mem_letterField (by omega))) (Subfield.neg_mem _ (schurOf_mem_of_span_lt K hL))
    (mul_ne_zero (cornerOf_cohLetters_ne_zero hKc) hθ) hβ

private theorem physSpec_cohCorner {a : ℕ} (A : BetaDiagram (a + 1)) :
    physSpec (cohCorner A) = physInclude A.cornerCoefficient := by
  unfold cohCorner cornerOf BetaDiagram.cornerCoefficient
  simp only [map_mul, map_pow, map_neg, map_one, physSpec_properDet]

private theorem same_own_of_low_positive_responses {k a b : ℕ}
    (K : BetaDiagram (k + 1)) (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hB : IsNorm B)
    (hKc : K.Connected) (hAc : A.Connected) (hBc : B.Connected)
    {x y : CohField} (hxy : x - y ∈ letterField (span K))
    (hx : x * (cornerOf cohLetters K * schurOf cohLetters A) =
      -schurOf cohLetters (splice K A hK hA))
    (hy : y * (cornerOf cohLetters K * schurOf cohLetters B) =
      -schurOf cohLetters (splice K B hK hB)) : A.schur = B.schur := by
  have hp := span_pos K
  have hspan : span A = span B := by
    rcases lt_trichotomy (span A) (span B) with hab | hab | hba
    · exfalso
      apply positive_response_not_low K B hK hB hKc hBc hy
      have hxm := positive_response_mem_above K A hK hA hKc (by omega :
        span A + span K < span B + span K) hx
      have hym := Subfield.sub_mem _ hxm (letterField_mono (by omega :
        span K ≤ span B + span K) hxy)
      simpa only [sub_sub_cancel] using hym
    · exact hab
    · exfalso
      apply positive_response_not_low K A hK hA hKc hAc hx
      have hym := positive_response_mem_above K B hK hB hKc (by omega :
        span B + span K < span A + span K) hy
      have hxm := Subfield.add_mem _ (letterField_mono (by omega :
        span K ≤ span A + span K) hxy) hym
      simpa only [sub_add_cancel] using hxm
  have hh : cornerOf cohLetters K * schurOf cohLetters A * schurOf cohLetters B * (x - y) =
      schurOf cohLetters A * schurOf cohLetters (splice K B hK hB) -
        schurOf cohLetters B * schurOf cohLetters (splice K A hK hA) := by
    linear_combination schurOf cohLetters B * hx - schurOf cohLetters A * hy
  let L := span A + span K
  have hAraw : span A < L := by dsimp [L]; omega
  have hBraw : span B < L := by omega
  have hKL : span K ≤ L := by dsimp [L]; omega
  have hderB := deriv_splice_at_span K B hK hB hKc hBc
  rw [← hspan] at hderB
  have hd := congrArg (letterDeriv L) hh
  rw [letterDeriv_eq_zero_of_mem (Subfield.mul_mem _ (Subfield.mul_mem _ (Subfield.mul_mem _
    (cornerOf_mem_of_span_le K hK hKL) (schurOf_mem_of_span_lt A hAraw))
    (schurOf_mem_of_span_lt B hBraw)) (letterField_mono hKL hxy)), map_sub,
    letterDeriv_mul, letterDeriv_mul,
    letterDeriv_eq_zero_of_mem (schurOf_mem_of_span_lt A hAraw),
    letterDeriv_eq_zero_of_mem (schurOf_mem_of_span_lt B hBraw),
    hderB, deriv_splice_at_span K A hK hA hKc hAc] at hd
  have hc : cornerOf cohLetters K *
      (schurOf cohLetters A * cornerOf cohLetters B -
        schurOf cohLetters B * cornerOf cohLetters A) = 0 := by
    linear_combination -hd
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (cornerOf_cohLetters_ne_zero hKc))
  simp only [← algebraMap_cohSchur, ← algebraMap_cohCorner, ← map_mul] at he
  have hp' := congrArg physSpec (IsFractionRing.injective CohRing CohField he)
  apply schur_eq_of_corner_ratio_eq A B hAc hBc
  apply physInclude_injective
  simpa only [map_mul, physSpec_cohCorner, cohSchur, physSpec_schurOf] using hp'

/-- At a genuine first difference with a low response, both actual events are positive and
their complete connected wholes agree. -/
theorem low_first_event_is_same_own_positive {D E : BetaDiagram (n + 1)}
    (hD : IsNorm D) (hE : IsNorm E) (hDc : D.Connected) (hEc : E.Connected)
    (R : IncomingCapAt D E) {δ : CohField} (hδ : δ ∈ letterField (span R.cap)) (hδ0 : δ ≠ 0)
    (hfirst : betaOf R.cap D R.t - betaOf R.cap E R.t = δ) :
    ∃ (a b : ℕ) (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
      (u v : ℤ) (hA : IsNorm A) (hB : IsNorm B),
      A.Connected ∧ B.Connected ∧ BlockRel D R.q a A u ∧ BlockRel E R.q b B v ∧
        A.schur = B.schur ∧
        betaOf R.cap D R.t * (cornerOf cohLetters R.cap * schurOf cohLetters A) =
          -schurOf cohLetters (splice R.cap A R.norm hA) ∧
        betaOf R.cap E R.t * (cornerOf cohLetters R.cap * schurOf cohLetters B) =
          -schurOf cohLetters (splice R.cap B R.norm hB) := by
  let x := betaOf R.cap D R.t
  let y := betaOf R.cap E R.t
  change x - y = δ at hfirst
  have hxy : x ≠ y := fun e => hδ0 (by rw [e, sub_self] at hfirst; exact hfirst.symm)
  have hmem {L : ℕ} (hL : span R.cap ≤ L) : x - y ∈ letterField L := by
    rw [hfirst]
    exact letterField_mono hL hδ
  have hx_of_y {L : ℕ} (hL : span R.cap ≤ L) (hy : y ∈ letterField L) : x ∈ letterField L := by
    simpa only [sub_add_cancel] using Subfield.add_mem _ (hmem hL) hy
  have hy_of_x {L : ℕ} (hL : span R.cap ≤ L) (hx : x ∈ letterField L) : y ∈ letterField L := by
    simpa only [sub_sub_cancel] using Subfield.sub_mem _ hx (hmem hL)
  have hKpos := span_pos R.cap
  have hθ : cohLetters 0 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).2 (X_ne_zero 0)
  rcases first_event_cases hD hDc R.norm R.connected R.proper R.commonCut.1 R.matchD R.boundD
      with ⟨_, hx⟩ | ⟨_, _, hx⟩ | ⟨a, A, u, hA, hAc, hrelA, _, hx⟩ <;>
    rcases first_event_cases hE hEc R.norm R.connected R.proper R.commonCut.2.1 R.matchE R.boundE
      with ⟨_, hy⟩ | ⟨_, _, hy⟩ | ⟨b, B, v, hB, hBc, hrelB, _, hy⟩
  · exact (hxy (hx.trans hy.symm)).elim
  · exact (scalar_response_not_low R.cap R.norm R.connected hy
      (hy_of_x le_rfl (by change betaOf R.cap D R.t ∈ _; rw [hx]; exact Subfield.zero_mem _))).elim
  · exact (positive_response_not_low R.cap B R.norm hB R.connected hBc hy
      (hy_of_x (by omega)
        (by change betaOf R.cap D R.t ∈ _; rw [hx]; exact Subfield.zero_mem _))).elim
  · exact (scalar_response_not_low R.cap R.norm R.connected hx
      (hx_of_y le_rfl (by change betaOf R.cap E R.t ∈ _; rw [hy]; exact Subfield.zero_mem _))).elim
  · exact (hxy (mul_right_cancel₀ (mul_ne_zero (cornerOf_cohLetters_ne_zero R.connected) hθ)
      (hx.trans hy.symm))).elim
  · have hBpos := span_pos B
    exact (positive_response_not_low R.cap B R.norm hB R.connected hBc hy
      (hy_of_x (by omega) (scalar_response_mem_above R.cap R.norm R.connected (by omega) hx))).elim
  · exact (positive_response_not_low R.cap A R.norm hA R.connected hAc hx
      (hx_of_y (by omega)
        (by change betaOf R.cap E R.t ∈ _; rw [hy]; exact Subfield.zero_mem _))).elim
  · have hApos := span_pos A
    exact (positive_response_not_low R.cap A R.norm hA R.connected hAc hx
      (hx_of_y (by omega) (scalar_response_mem_above R.cap R.norm R.connected (by omega) hy))).elim
  · exact ⟨a, b, A, B, u, v, hA, hB, hAc, hBc, hrelA, hrelB,
      same_own_of_low_positive_responses R.cap A B R.norm hA hB R.connected hAc hBc
        (hmem le_rfl) hx hy, hx, hy⟩

end FirstEvent

section BareObserver

variable {k n m : ℕ}

/-- Deleting a selected child row leaves all shifted rows of the exterior above the remainder. -/
private def rightBareRow (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (x : Fin (n + 1)) (i : Fin (k + n + 1)) : ℤ :=
  if hi : i.val < k + 1 then D.row 0 + K.row ⟨i.val, hi⟩
  else D.row (x.succAbove ⟨i.val - (k + 1), by omega⟩)

private theorem rightBareRow_ge (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (x : Fin (n + 1)) (i : Fin (k + n + 1)) :
    spliceRow K D i ≤ rightBareRow K D x i := by
  by_cases hi : i.val < k + 1
  · rw [spliceRow_top K D i hi, rightBareRow, dite_eq_left hi]
  · rw [spliceRow_bot K D i hi, rightBareRow, dite_eq_right hi]
    apply D.row_strictAnti.antitone
    unfold Fin.succAbove
    split <;> simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] <;> omega

/-- The full right bare observer (`cr92:dual-observer`). Its columns are those of the genuine
splice; its rows retain all child rows except the selected one, including the top row if
the selected row is not the top. -/
def rightBareObserver (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (x : Fin (n + 1)) : BetaDiagram (k + n + 1) where
  row := rightBareRow K D x
  col := (splice K D hK hD).col
  row_strictAnti := by
    intro i j hij
    have hij' : i.val < j.val := hij
    by_cases hj : j.val < k + 1
    · have hi : i.val < k + 1 := by omega
      simp only [rightBareRow, dite_eq_left hi, dite_eq_left hj]
      have hlt := K.row_strictAnti (show (⟨i.val, hi⟩ : Fin (k + 1)) <
        ⟨j.val, hj⟩ from hij')
      omega
    · by_cases hi : i.val < k + 1
      · simp only [rightBareRow, dite_eq_left hi, dite_eq_right hj]
        have hl := K.row_nonempty ⟨i.val, hi⟩
        have hz := col_nonneg K hK ⟨i.val, hi⟩
        have hD' := D.row_strictAnti.antitone
          (Fin.zero_le (x.succAbove ⟨j.val - (k + 1), by omega⟩))
        omega
      · simp only [rightBareRow, dite_eq_right hi, dite_eq_right hj]
        apply D.row_strictAnti (Fin.strictMono_succAbove x ?_)
        change i.val - (k + 1) < j.val - (k + 1)
        omega
  col_strictAnti := (splice K D hK hD).col_strictAnti
  row_nonempty := fun i =>
    ((splice K D hK hD).row_nonempty i).trans_le (rightBareRow_ge K D x i)

/-- The full row flag consists of the shifted exterior rows and the undeleted child rows.
This description retains the child top row at an interior port. -/
theorem rightBareObserver_mem_row_iff (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (x : Fin (n + 1)) (u : ℤ) :
    (∃ i, (rightBareObserver K D hK hD x).row i = u) ↔
      (∃ i, D.row 0 + K.row i = u) ∨ ∃ j, j ≠ x ∧ D.row j = u := by
  constructor
  · rintro ⟨i, hi⟩
    change rightBareRow K D x i = u at hi
    by_cases h : i.val < k + 1
    · rw [rightBareRow, dite_eq_left h] at hi
      exact Or.inl ⟨_, hi⟩
    · rw [rightBareRow, dite_eq_right h] at hi
      exact Or.inr ⟨_, Fin.succAbove_ne _ _, hi⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj, hr⟩)
    · refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
      change rightBareRow K D x ⟨i.val, _⟩ = u
      rw [rightBareRow, dite_eq_left i.isLt]
      exact hi
    · rcases Fin.eq_self_or_eq_succAbove x j with h | ⟨i, h⟩
      · exact (hj h).elim
      · refine ⟨⟨k + 1 + i.val, by have := i.isLt; omega⟩, ?_⟩
        change rightBareRow K D x ⟨k + 1 + i.val, _⟩ = u
        rw [rightBareRow, dite_eq_right (by simp only; omega)]
        have he : (⟨k + 1 + i.val - (k + 1), by have := i.isLt; omega⟩ : Fin n) = i := by
          apply Fin.ext
          change k + 1 + i.val - (k + 1) = i.val
          omega
        rw [he, ← h]
        exact hr

private theorem beta_eq_of_lists {r : ℕ} {F G : BetaDiagram r}
    (hr : F.row = G.row) (hc : F.col = G.col) : F = G := by
  cases F with
  | mk row col hr' hc' hn =>
    cases G with
    | mk row' col' hr'' hc'' hn' =>
      dsimp at hr hc
      subst row'
      subst col'
      rfl

/-- Replacing the top child row gives the genuine splice, with no port coefficient. -/
theorem rightBareObserver_top (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) :
    rightBareObserver K D hK hD 0 = splice K D hK hD := by
  have heq : (rightBareObserver K D hK hD 0).row = (splice K D hK hD).row := by
    funext i
    change rightBareRow K D 0 i = spliceRow K D i
    by_cases hi : i.val < k + 1
    · rw [rightBareRow, dite_eq_left hi, spliceRow_top K D i hi]
    · rw [rightBareRow, dite_eq_right hi, spliceRow_bot K D i hi, Fin.succAbove_zero]
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
  exact beta_eq_of_lists heq rfl

/-- The full right bare observer is connected; all its rows are at least the original splice
rows at the same native positions. -/
theorem rightBareObserver_connected (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (hKc : K.Connected) (hDc : D.Connected)
    (x : Fin (n + 1)) : (rightBareObserver K D hK hD x).Connected := by
  refine ⟨by omega, fun i hi => ?_⟩
  exact ((splice_connected K D hK hD hKc hDc).2 i hi).trans
    (rightBareRow_ge K D x ⟨i.val + 1, hi⟩)

/-- The right observer retains the true last column of the splice. -/
theorem rightBareObserver_norm (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (x : Fin (n + 1)) :
    IsNorm (rightBareObserver K D hK hD x) :=
  splice_norm K D hK hD

/-- The port displacement in the right bare observer is its exact extra occupied area. -/
theorem area_rightBareObserver (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (x : Fin (n + 1)) :
    (rightBareObserver K D hK hD x).area = K.area + D.area + (D.row 0 - D.row x) := by
  classical
  let F := rightBareObserver K D hK hD x
  let G := splice K D hK hD
  have hrows : (∑ i, F.row i) = (∑ i, G.row i) + (D.row 0 - D.row x) := by
    rw [sum_split (k := k) (b := n) F.row, sum_split (k := k) (b := n) G.row]
    have hhead : (∑ i : Fin (k + 1), F.row ⟨i.val, by omega⟩) =
        ∑ i : Fin (k + 1), G.row ⟨i.val, by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change rightBareRow K D x ⟨i.val, _⟩ = spliceRow K D ⟨i.val, _⟩
      rw [rightBareRow, dite_eq_left i.isLt, spliceRow_top K D _ i.isLt]
    have htail : (∑ i : Fin n, F.row ⟨k + 1 + i.val, by omega⟩) =
        ∑ i : Fin n, D.row (x.succAbove i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change rightBareRow K D x ⟨k + 1 + i.val, _⟩ = _
      rw [rightBareRow, dite_eq_right (by simp only; omega)]
      congr 2
      apply Fin.ext
      change k + 1 + i.val - (k + 1) = i.val
      omega
    have htail' : (∑ i : Fin n, G.row ⟨k + 1 + i.val, by omega⟩) =
        ∑ i : Fin n, D.row i.succ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change spliceRow K D ⟨k + 1 + i.val, _⟩ = _
      rw [spliceRow_bot K D _ (by simp only; omega)]
      congr 1
      apply Fin.ext
      change k + 1 + i.val - k = i.val + 1
      omega
    rw [hhead, htail, htail']
    have hx := Fin.sum_univ_succAbove D.row x
    have h0 := Fin.sum_univ_succ D.row
    linarith
  calc
    F.area = G.area + (D.row 0 - D.row x) := by
      unfold BetaDiagram.area
      have hc : F.col = G.col := rfl
      rw [hc, hrows]
      ring
    _ = K.area + D.area + (D.row 0 - D.row x) := by rw [area_splice]

private theorem area_rotation {r : ℕ} (D : BetaDiagram (r + 1)) :
    D.rotation.area = D.area := by
  have hr := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (r + 1))) D.row
  have hc := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (r + 1))) D.col
  change (∑ i : Fin (r + 1), D.row i.rev) = ∑ i, D.row i at hr
  change (∑ i : Fin (r + 1), D.col i.rev) = ∑ i, D.col i at hc
  simp only [BetaDiagram.area, BetaDiagram.rotation_row, BetaDiagram.rotation_col,
    Finset.sum_sub_distrib, hr, hc]
  ring

/-- The full left bare observer is the whole reflection of the right observer on the two
reflected inputs. The selected column becomes the corresponding reversed row. -/
def leftBareObserver (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (y : Fin (n + 1)) : BetaDiagram (k + n + 1) :=
  (rightBareObserver K.rotation D.rotation
    (K.rotation_col_last hK) (D.rotation_col_last hD) y.rev).rotation

/-- The left observer is an actual connected diagram when the two inputs are connected. -/
theorem leftBareObserver_connected (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (hKc : K.Connected) (hDc : D.Connected)
    (y : Fin (n + 1)) : (leftBareObserver K D hK hD y).Connected :=
  (rightBareObserver_connected K.rotation D.rotation
    (K.rotation_col_last hK) (D.rotation_col_last hD) hKc.rotation hDc.rotation y.rev).rotation

/-- Whole reflection fixes the native last-column normalization of the left observer. -/
theorem leftBareObserver_norm (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (y : Fin (n + 1)) :
    IsNorm (leftBareObserver K D hK hD y) :=
  (rightBareObserver K.rotation D.rotation
    (K.rotation_col_last hK) (D.rotation_col_last hD) y.rev).rotation_col_last
      (rightBareObserver_norm K.rotation D.rotation
        (K.rotation_col_last hK) (D.rotation_col_last hD) y.rev)

/-- The left bare observer adds the two occupied areas and the selected column label. -/
theorem area_leftBareObserver (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (y : Fin (n + 1)) :
    (leftBareObserver K D hK hD y).area = K.area + D.area + D.col y := by
  unfold leftBareObserver
  rw [area_rotation, area_rightBareObserver, area_rotation K, area_rotation D]
  simp only [BetaDiagram.rotation_row, Fin.rev_zero, Fin.rev_rev,
    show D.col (Fin.last n) = 0 from hD]
  ring

/-- The genuine cap fits any strict original budget already supplied by the entire left
bare observer. Its area is the sum of the occupied areas, not that of the positive-port observer. -/
theorem area_cap_lt_of_leftBareObserver_lt (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (y : Fin (n + 1))
    {N : ℤ} (hN : (leftBareObserver K D hK hD y).area < N) :
    (splice K.rotation D.rotation (K.rotation_col_last hK) (D.rotation_col_last hD)).area < N := by
  rw [area_splice, area_rotation K, area_rotation D]
  rw [area_leftBareObserver] at hN
  have := col_nonneg D hD y
  omega

/-- The full own and observer equalities force the same numerical port on a fixed left
exterior, without a span hypothesis at that port. -/
theorem leftBareObserver_port_eq (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (E : BetaDiagram (m + 1)) (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (y : Fin (n + 1)) (z : Fin (m + 1)) (hown : D.schur = E.schur)
    (hobs : (leftBareObserver K D hK hD y).schur = (leftBareObserver K E hK hE z).schur) :
    D.col y = E.col z := by
  have ha := area_eq_of_schur_eq hown
  have hb := area_eq_of_schur_eq hobs
  rw [area_leftBareObserver, area_leftBareObserver, ha] at hb
  omega

/-- On the fixed right exterior the same area argument identifies the selected row label. -/
theorem rightBareObserver_port_eq (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (E : BetaDiagram (m + 1)) (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (hDc : D.Connected) (hEc : E.Connected) (x : Fin (n + 1)) (y : Fin (m + 1))
    (hown : D.schur = E.schur)
    (hobs : (rightBareObserver K D hK hD x).schur = (rightBareObserver K E hK hE y).schur) :
    D.row x = E.row y := by
  have hrows := congrArg MvPolynomial.totalDegree hown
  rw [D.schur_totalDegree, E.schur_totalDegree] at hrows
  have hnm : n = m := by omega
  subst m
  have hspan := D.largestLabel_eq_of_schur_eq E hDc hEc hown
  simp only [BetaDiagram.largestLabel, show D.col (Fin.last n) = 0 from hD,
    show E.col (Fin.last n) = 0 from hE, sub_zero] at hspan
  have ha := area_eq_of_schur_eq hown
  have hb := area_eq_of_schur_eq hobs
  rw [area_rightBareObserver, area_rightBareObserver, ha] at hb
  omega

/-- The full right bare observers enter modular cancellation once the two original
denominator-free identities and their reduced head-ratio equality are supplied. In addition
to the cap divisibility, the own and observer equalities identify the selected row label. -/
theorem rightBareObserver_cap_dvd_of_head_identities {r s : ℕ}
    (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1))
    (P : BetaDiagram (r + 1)) (Q : BetaDiagram (s + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hP : IsNorm P) (hQ : IsNorm Q)
    (hDc : D.Connected) (hEc : E.Connected) (hPc : P.Connected) (hQc : Q.Connected)
    (x : Fin (n + 1)) (y : Fin (m + 1)) (hsmall : P.largestLabel < D.largestLabel)
    (hown : D.schur = E.schur)
    (hobs : (rightBareObserver K D hK hD x).schur = (rightBareObserver K E hK hE y).schur)
    {a b : CompleteRing} (hred : ¬ P.schur ∣ a) (hhead : P.schur * b = Q.schur * a)
    (hleft : a * (rightBareObserver K D hK hD x).schur =
      P.schur * (splice K D hK hD).schur - D.schur * (splice K P hK hP).schur)
    (hright : b * (rightBareObserver K E hK hE y).schur =
      Q.schur * (splice K E hK hE).schur - E.schur * (splice K Q hK hQ).schur) :
    D.row x = E.row y ∧
      D.schur ∣ (splice K D hK hD).schur - (splice K E hK hE).schur := by
  obtain ⟨hnum, hab⟩ := connected_head_ratio_eq P Q hPc hQc hred hhead
  rw [← hab] at hright
  exact ⟨rightBareObserver_port_eq K D E hK hD hE hDc hEc x y hown hobs,
    cap_dvd_of_observer_identities K D E P Q hK hD hE hP hQ hDc
      hsmall hown hnum hobs hleft hright⟩

/-- The left bare observer at the true zero column returns the actual unknown by the
unconditional cap-equality theorem, applied after reflecting both entire comparisons. -/
theorem fixed_left_bare_zero_port_rigidity (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hKc : K.Connected) (hDc : D.Connected)
    (hEc : E.Connected) (hown : D.schur = E.schur)
    (hobs : (leftBareObserver K D hK hD (Fin.last n)).schur =
      (leftBareObserver K E hK hE (Fin.last m)).schur) : n = m ∧ HEq D E := by
  simp only [leftBareObserver, BetaDiagram.schur_rotation, Fin.rev_last,
    rightBareObserver_top] at hobs
  have hown' : D.rotation.schur = E.rotation.schur := by
    simpa only [BetaDiagram.schur_rotation] using hown
  obtain ⟨hr, hg⟩ :=
    fixed_cap_rigidity_unconditional K.rotation (K.rotation_col_last hK) hKc.rotation
      D.rotation E.rotation (D.rotation_col_last hD) (E.rotation_col_last hE)
      hDc.rotation hEc.rotation hown' hobs
  subst m
  have h := congrArg BetaDiagram.rotation (eq_of_heq hg)
  exact ⟨rfl, heq_of_eq (by simpa only [BetaDiagram.rotation_rotation] using h)⟩

/-- Correct-own divisibility for a fixed left row exterior. The entire pair and the exterior
are reflected together to use the native `00` splice. -/
theorem fixed_left_row_cap_rigidity_of_dvd (K : BetaDiagram 1) (D : BetaDiagram (n + 1))
    (E : BetaDiagram (m + 1)) (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (hDc : D.Connected) (hEc : E.Connected) (hown : D.schur = E.schur)
    (hdvd : D.schur ∣ (leftBareObserver K D hK hD (Fin.last n)).schur -
      (leftBareObserver K E hK hE (Fin.last m)).schur) : n = m ∧ HEq D E := by
  simp only [leftBareObserver, BetaDiagram.schur_rotation, Fin.rev_last,
    rightBareObserver_top] at hdvd
  have hown' : D.rotation.schur = E.rotation.schur := by
    simpa only [BetaDiagram.schur_rotation] using hown
  rw [← D.schur_rotation] at hdvd
  obtain ⟨hr, hg⟩ := fixed_row_cap_rigidity_of_dvd
    K.rotation D.rotation E.rotation (K.rotation_col_last hK)
    (D.rotation_col_last hD) (E.rotation_col_last hE) hDc.rotation hEc.rotation hown' hdvd
  subst m
  have h := congrArg BetaDiagram.rotation (eq_of_heq hg)
  exact ⟨rfl, heq_of_eq (by simpa only [BetaDiagram.rotation_rotation] using h)⟩

end BareObserver

private theorem area_nonneg {a : ℕ} (A : BetaDiagram a) : 0 ≤ A.area := by
  rw [area_eq_sum_rowLength]
  exact Finset.sum_nonneg fun i _ => (A.rowLength_pos i).le

/-- Correct-own divisibility for one literal connected normalized native cap
(`c54mod:thm`). Every recursive input is an actual smaller connected diagram, and the
divisor is its own complete whole. -/
theorem fixed_cap_rigidity_of_dvd {k n m : ℕ} (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected)
    (hown : D.schur = E.schur)
    (hdvd : D.schur ∣ (splice K D hK hD).schur - (splice K E hK hE).schur) :
    n = m ∧ HEq D E := by
  suffices aux : ∀ d : ℕ, ∀ {c u v : ℕ} (C : BetaDiagram (c + 1))
      (U : BetaDiagram (u + 1)) (V : BetaDiagram (v + 1))
      (hC : IsNorm C) (hU : IsNorm U) (hV : IsNorm V),
      U.area.toNat = d → C.Connected → U.Connected → V.Connected → U.schur = V.schur →
        U.schur ∣ (splice C U hC hU).schur - (splice C V hC hV).schur →
        u = v ∧ HEq U V by
    exact aux D.area.toNat K D E hK hD hE rfl hKc hDc hEc hown hdvd
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro c u v C U V hC hU hV hm hCc hUc hVc hUV hdvdUV
    have hn := congrArg MvPolynomial.totalDegree hUV
    rw [U.schur_totalDegree, V.schur_totalDegree] at hn
    have huv : u = v := by omega
    subst v
    refine ⟨rfl, heq_of_eq ?_⟩
    by_contra hne
    obtain ⟨J, hJ⟩ := hdvdUV
    have hraw (j : ℕ+) (hj : j ∈ J.vars) : (j : ℕ) < span C := by
      have h := splice_multiplier_vars_le hC hU hV hCc hUc hVc hUV hJ hj
      rw [row_zero_eq C hC] at h
      omega
    obtain ⟨R, δ, hspan, hδ, hδ0, hnorm, hb⟩ :=
      first_incoming_cap_of_low_quotient C U V hC hU hV hCc hUc hVc hUV hne J hJ hraw
    have hδR : δ ∈ letterField (span R.cap) := by rwa [hspan]
    obtain ⟨a, b, A, B, i, j, hA, hB, hAc, hBc, hrelA, hrelB, hAB, hβA, hβB⟩ :=
      low_first_event_is_same_own_positive (U.rotation_col_last hU) (V.rotation_col_last hV)
        hUc.rotation hVc.rotation R hδR hδ0 hb
    obtain ⟨hsmall, -, hneAB, hdvdAB⟩ :=
      same_own_positive_event_descends C R.cap A B hCc R.norm R.connected hA hB hAc hBc
        hVc.rotation hrelB hspan hAB J hδR hδ0 hnorm hb hβA hβB
    rw [area_rotation, ← area_eq_of_schur_eq hUV] at hsmall
    have hbArea := area_nonneg B
    have hbd : B.area.toNat < d := by omega
    exact hneAB (ih B.area.toNat hbd R.cap B A R.norm hB hA rfl R.connected hBc hAc
      hAB.symm hdvdAB).2

/-- The left exterior version uses the same literal context throughout, and reflects both
entire diagrams to the native splice orientation. -/
theorem fixed_left_cap_rigidity_of_dvd {k n m : ℕ} (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1))
    (hK : IsNorm K) (hD : IsNorm D) (hE : IsNorm E)
    (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected) (hown : D.schur = E.schur)
    (hdvd : D.schur ∣ (leftBareObserver K D hK hD (Fin.last n)).schur -
      (leftBareObserver K E hK hE (Fin.last m)).schur) : n = m ∧ HEq D E := by
  simp only [leftBareObserver, BetaDiagram.schur_rotation, Fin.rev_last,
    rightBareObserver_top] at hdvd
  have hown' : D.rotation.schur = E.rotation.schur := by
    simpa only [BetaDiagram.schur_rotation] using hown
  rw [← D.schur_rotation] at hdvd
  obtain ⟨hr, hg⟩ := fixed_cap_rigidity_of_dvd K.rotation D.rotation E.rotation
    (K.rotation_col_last hK) (D.rotation_col_last hD) (E.rotation_col_last hE) hKc.rotation
    hDc.rotation hEc.rotation hown' hdvd
  subst m
  have h := congrArg BetaDiagram.rotation (eq_of_heq hg)
  exact ⟨rfl, heq_of_eq (by simpa only [BetaDiagram.rotation_rotation] using h)⟩

section ObserverHead

variable {k n m : ℕ}

/-- The selected row's proper head in the right observer's native order. The sign does not
include the selected row index: the new border occupies the top row, not the deleted row. -/
noncomputable def rightPortHead (D : BetaDiagram (n + 1)) (x : Fin (n + 1)) : CompleteRing :=
  (-1) ^ n * (betaBoard (fun i => D.row (x.succAbove i)) (fun j => D.col j.castSucc)).det

private theorem rightPortHead_ne_zero (D : BetaDiagram (n + 1)) (hD : D.Connected)
    (x : Fin (n + 1)) : rightPortHead D x ≠ 0 := by
  unfold rightPortHead
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  refine betaBoard_det_ne_zero _ _ (D.row_strictAnti.comp_strictMono (Fin.strictMono_succAbove x))
    (D.col_strictAnti.comp_strictMono Fin.strictMono_castSucc) fun i => ?_
  refine (D.corner_diagonal_nonnegative hD i).trans (D.row_strictAnti.antitone ?_)
  unfold Fin.succAbove
  split
  · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    omega
  · rfl

/-- The selected-row head is not divisible by the actual entire connected whole; removing
the last column removes that whole's highest physical generator. -/
theorem not_dvd_rightPortHead (D : BetaDiagram (n + 1)) (hD : D.Connected)
    (x : Fin (n + 1)) : ¬ D.schur ∣ rightPortHead D x := by
  intro hh
  let j : ℕ+ := ⟨D.largestLabel.toNat, by have := D.largestLabel_pos; omega⟩
  have hv : j ∈ (rightPortHead D x).vars :=
    vars_subset_of_dvd_of_ne_zero hh (rightPortHead_ne_zero D hD x) (D.largest_mem_vars hD)
  rcases Finset.mem_union.mp (vars_mul _ _ hv) with hs | hB
  · simpa only [vars_neg, vars_one, Finset.notMem_empty] using
      (vars_pow (-1 : CompleteRing) n hs)
  · apply (not_mem_vars_det _ j ?_) hB
    intro i l
    rw [show (betaBoard (fun i => D.row (x.succAbove i))
      (fun j => D.col j.castSucc)) i l = complete (D.row (x.succAbove i) - D.col l.castSucc)
      from rfl, mem_vars_complete_iff]
    have hs := D.index_lt_largestLabel (x.succAbove i) l.castSucc
      (Or.inr (Fin.castSucc_lt_last l).ne)
    have hp := D.largestLabel_pos
    change ¬ ((D.largestLabel.toNat : ℕ) : ℤ) = D.row (x.succAbove i) - D.col l.castSucc
    omega

/-- The full original observer's signed largest-generator coefficient is the fixed
exterior's corner times the actual selected row's proper head. -/
theorem cornerCoefficient_rightBareObserver (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (x : Fin (n + 1)) :
    (rightBareObserver K D hK hD x).cornerCoefficient =
      K.cornerCoefficient * rightPortHead D x := by
  classical
  let O := rightBareObserver K D hK hD x
  let P : Matrix (Fin k) (Fin n) CompleteRing :=
    O.cornerBoard.submatrix (Fin.castAdd n) (Fin.natAdd k)
  let B : Matrix (Fin n) (Fin n) CompleteRing :=
    betaBoard (fun i => D.row (x.succAbove i)) (fun j => D.col j.castSucc)
  have hr₁ (i : Fin k) : O.row (i.castAdd n).succ = D.row 0 + K.row i.succ := by
    change rightBareRow K D x (i.castAdd n).succ = _
    rw [rightBareRow, dite_eq_left (by simp only [Fin.val_castAdd, Fin.val_succ]; omega)]
    rfl
  have hr₂ (i : Fin n) : O.row (i.natAdd k).succ = D.row (x.succAbove i) := by
    change rightBareRow K D x (i.natAdd k).succ = _
    rw [rightBareRow, dite_eq_right (by simp only [Fin.val_natAdd, Fin.val_succ]; omega)]
    congr 2
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_succ]
    omega
  have hc₁ (j : Fin k) : O.col (j.castAdd n).castSucc = D.row 0 + K.col j.castSucc := by
    change spliceCol K D (j.castAdd n).castSucc = _
    rw [spliceCol_top K D _ j.isLt]
    congr 2
  have hc₂ (j : Fin n) : O.col (j.natAdd k).castSucc = D.col j.castSucc := by
    change spliceCol K D (j.natAdd k).castSucc = _
    rw [spliceCol_bot K D _ (by simp only [Fin.val_natAdd, Fin.val_castSucc]; omega)]
    congr 1
    apply Fin.ext
    simp
  have hblock : O.cornerBoard.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks K.cornerBoard P 0 B := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · change complete (O.row (i.castAdd n).succ - O.col (j.castAdd n).castSucc) =
        complete (K.row i.succ - K.col j.castSucc)
      rw [hr₁, hc₁]
      congr 1
      ring
    · rfl
    · change complete (O.row (i.natAdd k).succ - O.col (j.castAdd n).castSucc) = 0
      rw [hr₂, hc₁]
      refine complete_of_neg ?_
      have hr := D.row_strictAnti.antitone (Fin.zero_le (x.succAbove i))
      have hc := col_pos_of_ne_last K hK j.castSucc (Fin.castSucc_lt_last j).ne
      omega
    · change complete (O.row (i.natAdd k).succ - O.col (j.natAdd k).castSucc) =
        complete (D.row (x.succAbove i) - D.col j.castSucc)
      rw [hr₂, hc₂]
  have hdet := Matrix.det_submatrix_equiv_self finSumFinEquiv O.cornerBoard
  rw [hblock, Matrix.det_fromBlocks_zero₂₁] at hdet
  change O.cornerCoefficient = _
  unfold BetaDiagram.cornerCoefficient BetaDiagram.cornerPolynomial rightPortHead
  rw [← hdet, pow_add]
  change (-1 : CompleteRing) ^ k * (-1) ^ n * (K.cornerBoard.det * B.det) =
    (-1) ^ k * K.cornerBoard.det * ((-1) ^ n * B.det)
  ring

/-- At the top row, the bare observer is the whole splice. Its true signed
corner is consequently the product of the two factor corners. -/
theorem cornerCoefficient_splice (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) :
    (splice K D hK hD).cornerCoefficient = K.cornerCoefficient * D.cornerCoefficient := by
  have he := cornerCoefficient_rightBareObserver K D hK hD 0
  rw [rightBareObserver_top] at he
  unfold rightPortHead at he
  simpa only [Fin.succAbove_zero, BetaDiagram.cornerCoefficient,
    BetaDiagram.cornerPolynomial, BetaDiagram.cornerBoard] using he

/-- The signed proper corner of connected diagrams is determined by their complete
physical whole, even if their number of rows was not supplied as equal. -/
theorem cornerCoefficient_eq_of_whole_eq {a b : ℕ} {A : BetaDiagram (a + 1)}
    {B : BetaDiagram (b + 1)} (hA : A.Connected) (hB : B.Connected)
    (h : A.schur = B.schur) : A.cornerCoefficient = B.cornerCoefficient := by
  have hr := congrArg MvPolynomial.totalDegree h
  rw [A.schur_totalDegree, B.schur_totalDegree] at hr
  have he : a = b := by omega
  subst b
  exact congrArg ((-1 : CompleteRing) ^ a * ·) (A.cornerPolynomial_eq_of_schur_eq B hA hB h)

/-- Whole equality of the two original observers identifies the complete selected-row
heads without requiring that the selected rows have the same positional index. -/
theorem rightPortHead_eq_of_observer_eq (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected)
    (x : Fin (n + 1)) (y : Fin (m + 1)) (hown : D.schur = E.schur)
    (hobs : (rightBareObserver K D hK hD x).schur = (rightBareObserver K E hK hE y).schur) :
    rightPortHead D x = rightPortHead E y := by
  have hrows := congrArg MvPolynomial.totalDegree hown
  rw [D.schur_totalDegree, E.schur_totalDegree] at hrows
  have hn : n = m := by omega
  subst m
  have hh := cornerCoefficient_eq_of_schur_eq
    (rightBareObserver_connected K D hK hD hKc hDc x)
    (rightBareObserver_connected K E hK hE hKc hEc y) hobs
  rw [cornerCoefficient_rightBareObserver, cornerCoefficient_rightBareObserver] at hh
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (K.cornerPolynomial_ne_zero hKc)) hh

/-- The two original observer congruences at the two selected rows imply a literal return
and equality of the numerical port. This uses the entire observer and the entire `00` cap. -/
theorem fixed_right_bare_rigidity_of_modular_identities (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected)
    (x : Fin (n + 1)) (y : Fin (m + 1)) (hown : D.schur = E.schur)
    (hobs : (rightBareObserver K D hK hD x).schur = (rightBareObserver K E hK hE y).schur)
    (hmodD : D.schur ∣ D.cornerCoefficient * (rightBareObserver K D hK hD x).schur -
      rightPortHead D x * (splice K D hK hD).schur)
    (hmodE : E.schur ∣ E.cornerCoefficient * (rightBareObserver K E hK hE y).schur -
      rightPortHead E y * (splice K E hK hE).schur) :
    D.row x = E.row y ∧ n = m ∧ HEq D E := by
  refine ⟨rightBareObserver_port_eq K D E hK hD hE hDc hEc x y hown hobs, ?_⟩
  have hhead := rightPortHead_eq_of_observer_eq K D E hK hD hE hKc hDc hEc x y hown hobs
  have hrows := congrArg MvPolynomial.totalDegree hown
  rw [D.schur_totalDegree, E.schur_totalDegree] at hrows
  have hm : n = m := by omega
  subst m
  have hcorner := cornerCoefficient_eq_of_schur_eq hDc hEc hown
  rw [← hown, ← hcorner, ← hobs, ← hhead] at hmodE
  have h := dvd_sub hmodE hmodD
  have he : (D.cornerCoefficient * (rightBareObserver K D hK hD x).schur -
      rightPortHead D x * (splice K E hK hE).schur) -
        (D.cornerCoefficient * (rightBareObserver K D hK hD x).schur -
          rightPortHead D x * (splice K D hK hD).schur) =
        rightPortHead D x * ((splice K D hK hD).schur - (splice K E hK hE).schur) := by ring
  rw [he] at h
  exact fixed_cap_rigidity_of_dvd K D E hK hD hE hKc hDc hEc hown
    (((D.schur_irreducible hDc).prime.dvd_or_dvd h).resolve_left (not_dvd_rightPortHead D hDc x))

private noncomputable def rightPortSigned (D : BetaDiagram (n + 1))
    (x : Fin (n + 1)) : CompleteRing :=
  (-1) ^ x.val * rightPortHead D x

private theorem rightPortHead_zero (D : BetaDiagram (n + 1)) :
    rightPortHead D 0 = D.cornerCoefficient := by
  simp only [rightPortHead, BetaDiagram.cornerCoefficient, BetaDiagram.cornerPolynomial,
    BetaDiagram.cornerBoard, Fin.succAbove_zero]

/-- The signed selected-row heads form the exact last-column adjugate relation. -/
private theorem signed_child_row_sum (D : BetaDiagram (n + 1)) (l : Fin (n + 1)) :
    (∑ i, rightPortSigned D i * D.matrix i l) =
      D.schur * (if l = Fin.last n then 1 else 0) := by
  classical
  let N := D.matrix.updateCol (Fin.last n) fun i => D.matrix i l
  have hminor (i : Fin (n + 1)) :
      N.submatrix i.succAbove (Fin.last n).succAbove =
        betaBoard (fun r => D.row (i.succAbove r)) (fun c => D.col c.castSucc) := by
    apply Matrix.ext
    intro r c
    change N (i.succAbove r) ((Fin.last n).succAbove c) = D.matrix (i.succAbove r) c.castSucc
    simp only [N, Fin.succAbove_last, Matrix.updateCol_ne (Fin.castSucc_lt_last c).ne]
  calc
    _ = ∑ i, (-1 : CompleteRing) ^ (i.val + (Fin.last n).val) *
        N i (Fin.last n) * (N.submatrix i.succAbove (Fin.last n).succAbove).det := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hminor, Fin.val_last, pow_add]
      simp only [rightPortSigned, rightPortHead, N, Matrix.updateCol_self]
      ring
    _ = N.det := (Matrix.det_succ_column N (Fin.last n)).symm
    _ = _ := by
      by_cases h : l = Fin.last n
      · subst l
        simp only [ite_true, mul_one]
        have hN : N = D.matrix := Matrix.updateCol_eq_self _ _
        exact congrArg Matrix.det hN
      · rw [ite_eq_right h, mul_zero]
        exact Matrix.det_updateCol_eq_zero h

private def bareBottomIndex (k : ℕ) (i : Fin n) : Fin (k + n + 1) :=
  ⟨k + 1 + i.val, by have := i.isLt; omega⟩

/-- The original child row on the observer column set, including its strict negative block. -/
private noncomputable def extendBareChildRow (k : ℕ) (w : Fin (n + 1) → CompleteRing)
    (l : Fin (k + n + 1)) : CompleteRing :=
  if hl : l.val < k then 0 else w ⟨l.val - k, by omega⟩

private theorem rightBareObserver_bottom_matrix (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D)
    (x : Fin (n + 1)) (i : Fin n) :
    (rightBareObserver K D hK hD x).matrix (bareBottomIndex k i) =
      extendBareChildRow k (D.matrix (x.succAbove i)) := by
  funext l
  have hrow : rightBareRow K D x (bareBottomIndex k i) = D.row (x.succAbove i) := by
    have hi : ¬ (bareBottomIndex k i).val < k + 1 := by simp only [bareBottomIndex]; omega
    rw [rightBareRow, dite_eq_right hi]
    have he : (⟨(bareBottomIndex k i).val - (k + 1), by
      have := i.isLt
      simp only [bareBottomIndex]
      omega⟩ : Fin n) = i := Fin.ext (by simp [bareBottomIndex])
    rw [he]
  change complete (rightBareRow K D x (bareBottomIndex k i) - spliceCol K D l) =
    extendBareChildRow k (D.matrix (x.succAbove i)) l
  rw [hrow]
  by_cases hl : l.val < k
  · rw [extendBareChildRow, dite_eq_left hl, spliceCol_top K D l hl]
    refine complete_of_neg ?_
    have hr := D.row_strictAnti.antitone (Fin.zero_le (x.succAbove i))
    have hc := col_pos_of_ne_last K hK ⟨l.val, by omega⟩
      (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)
    omega
  · simp only [extendBareChildRow, dite_eq_right hl, spliceCol_bot K D l hl,
      BetaDiagram.matrix, Matrix.of_apply]

private theorem rightBareObserver_top_matrix (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (x y : Fin (n + 1))
    (i : Fin (k + n + 1)) (hi : i.val < k + 1) :
    (rightBareObserver K D hK hD x).matrix i = (rightBareObserver K D hK hD y).matrix i := by
  funext l
  change complete (rightBareRow K D x i - spliceCol K D l) =
    complete (rightBareRow K D y i - spliceCol K D l)
  simp only [rightBareRow, dite_eq_left hi]

/-- Consecutive deletions have the same retained rows except at a single common slot.
Changing that slot to the other actual child row gives the neighboring full observer. -/
private theorem update_rightBareObserver_adjacent (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (j : Fin n) :
    ((rightBareObserver K D hK hD j.succ).matrix.updateRow (bareBottomIndex k j)
      (extendBareChildRow k (D.matrix j.succ))) =
      (rightBareObserver K D hK hD j.castSucc).matrix := by
  apply Matrix.ext
  intro i l
  by_cases hi : i.val < k + 1
  · have hne : i ≠ bareBottomIndex k j := by
      intro he
      have hv := congrArg Fin.val he
      simp only [bareBottomIndex] at hv
      omega
    rw [Matrix.updateRow_ne hne]
    exact congrFun (rightBareObserver_top_matrix K D hK hD j.succ j.castSucc i hi) l
  · let i' : Fin n := ⟨i.val - (k + 1), by have := i.isLt; omega⟩
    have hi' : i = bareBottomIndex k i' := by
      apply Fin.ext
      change i.val = k + 1 + (i.val - (k + 1))
      omega
    rw [hi']
    by_cases h : i' = j
    · rw [h, Matrix.updateRow_self, rightBareObserver_bottom_matrix K D hK hD,
        Fin.succAbove_castSucc_self]
    · have hne : bareBottomIndex k i' ≠ bareBottomIndex k j := by
        intro he
        apply h
        have hv := congrArg Fin.val he
        apply Fin.ext
        change k + 1 + i'.val = k + 1 + j.val at hv
        omega
      have hc : j.succ.succAbove i' = j.castSucc.succAbove i' := by
        rcases lt_or_gt_of_ne h with hl | hg
        · rw [Fin.succAbove_succ_of_le _ _ hl.le, Fin.succAbove_castSucc_of_lt _ _ hl]
        · rw [Fin.succAbove_succ_of_lt _ _ hg, Fin.succAbove_castSucc_of_le _ _ hg.le]
      rw [Matrix.updateRow_ne hne, rightBareObserver_bottom_matrix K D hK hD,
        rightBareObserver_bottom_matrix K D hK hD, hc]

/-- In the unchanged physical column set, the signed child row sum has only the one
adjugate residual at the original last column. -/
private theorem sum_retained_bare_rows (k : ℕ) (D : BetaDiagram (n + 1)) (x : Fin (n + 1)) :
    (∑ i : Fin n, rightPortSigned D (x.succAbove i) •
      extendBareChildRow k (D.matrix (x.succAbove i))) =
      D.schur • extendBareChildRow k (fun j => if j = Fin.last n then 1 else 0) +
        (-rightPortSigned D x) • extendBareChildRow k (D.matrix x) := by
  classical
  funext l
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hl : l.val < k
  · simp only [extendBareChildRow, dite_eq_left hl, mul_zero, Finset.sum_const_zero, add_zero]
  · simp only [extendBareChildRow, dite_eq_right hl]
    have h := signed_child_row_sum D (⟨l.val - k, by have := l.isLt; omega⟩ : Fin (n + 1))
    rw [Fin.sum_univ_succAbove _ x] at h
    linear_combination h

set_option maxHeartbeats 800000 in
/-- The exact adjacent-port congruence is obtained by updating one row of the full original
observer. The two consecutive deletion signs cancel without assuming a common child rank
of two different diagrams. -/
private theorem rightBareObserver_adjacent_congruence (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (hDc : D.Connected)
    (j : Fin n) :
    D.schur ∣ rightPortHead D j.castSucc * (rightBareObserver K D hK hD j.succ).schur -
      rightPortHead D j.succ * (rightBareObserver K D hK hD j.castSucc).schur := by
  classical
  let M := (rightBareObserver K D hK hD j.succ).matrix
  let c : Fin (k + n + 1) → CompleteRing := fun i =>
    if h : i.val < k + 1 then 0 else rightPortSigned D
      (j.succ.succAbove ⟨i.val - (k + 1), by omega⟩)
  have hc (i : Fin n) : c (bareBottomIndex k i) = rightPortSigned D (j.succ.succAbove i) := by
    have hi : ¬ (bareBottomIndex k i).val < k + 1 := by simp only [bareBottomIndex]; omega
    dsimp only [c]
    rw [dite_eq_right hi]
    have he : (⟨(bareBottomIndex k i).val - (k + 1), by
      have := i.isLt
      simp only [bareBottomIndex]
      omega⟩ : Fin n) = i := Fin.ext (by simp [bareBottomIndex])
    rw [he]
  have hsum : (∑ i, c i • M i) =
      ∑ i : Fin n, rightPortSigned D (j.succ.succAbove i) •
        extendBareChildRow k (D.matrix (j.succ.succAbove i)) := by
    rw [sum_split (k := k) (b := n)]
    have hz : (∑ i : Fin (k + 1), c ⟨i.val, by omega⟩ • M ⟨i.val, by omega⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp only [c, dite_eq_left i.isLt, zero_smul]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c (bareBottomIndex k i) •
      (rightBareObserver K D hK hD j.succ).matrix (bareBottomIndex k i) = _
    rw [hc, rightBareObserver_bottom_matrix K D hK hD]
  let T := M.updateRow (bareBottomIndex k j)
    (extendBareChildRow k (fun l => if l = Fin.last n then 1 else 0))
  have h := Matrix.det_updateRow_sum M (bareBottomIndex k j) c
  rw [hsum, sum_retained_bare_rows, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_smul, update_rightBareObserver_adjacent K D hK hD,
    hc j, Fin.succAbove_succ_self, smul_eq_mul] at h
  change D.schur * T.det + (-rightPortSigned D j.succ) *
      (rightBareObserver K D hK hD j.castSucc).schur =
      rightPortSigned D j.castSucc * (rightBareObserver K D hK hD j.succ).schur at h
  let s : CompleteRing := (-1) ^ j.val
  have hs : IsUnit s := (isUnit_neg_one : IsUnit (-1 : CompleteRing)).pow _
  have hh : D.schur ∣ s *
      (rightPortHead D j.castSucc * (rightBareObserver K D hK hD j.succ).schur -
        rightPortHead D j.succ * (rightBareObserver K D hK hD j.castSucc).schur) := by
    refine ⟨T.det, ?_⟩
    dsimp [s]
    simp only [rightPortSigned, Fin.val_succ, Fin.val_castSucc, pow_succ] at h
    linear_combination -h
  have hp := (D.schur_irreducible hDc).prime
  exact (hp.dvd_or_dvd hh).resolve_left (fun hd => hp.not_isUnit (isUnit_of_dvd_unit hd hs))

/-- The original, full selected-row observer satisfies the modular cofactor identity.
The telescoping uses only actual adjacent deletions. At each step the selected head is
not divisible by the connected own prime, so it may be canceled in the divisibility. -/
theorem rightBareObserver_modular_identity (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (hK : IsNorm K) (hD : IsNorm D) (hDc : D.Connected)
    (x : Fin (n + 1)) :
    D.schur ∣ D.cornerCoefficient * (rightBareObserver K D hK hD x).schur -
      rightPortHead D x * (splice K D hK hD).schur := by
  let O := fun j : Fin (n + 1) => (rightBareObserver K D hK hD j).schur
  let R := rightPortHead D
  suffices h : D.schur ∣ R 0 * O x - R x * O 0 by
    simpa only [R, O, rightPortHead_zero, rightBareObserver_top] using h
  induction x using Fin.induction with
  | zero => rw [sub_self]; exact dvd_zero _
  | succ j ih =>
    have ha : D.schur ∣ R j.castSucc * O j.succ - R j.succ * O j.castSucc :=
      rightBareObserver_adjacent_congruence K D hK hD hDc j
    have hh := dvd_add (dvd_mul_of_dvd_right ha (R 0)) (dvd_mul_of_dvd_right ih (R j.succ))
    have he : R 0 * (R j.castSucc * O j.succ - R j.succ * O j.castSucc) +
        R j.succ * (R 0 * O j.castSucc - R j.castSucc * O 0) =
      R j.castSucc * (R 0 * O j.succ - R j.succ * O 0) := by ring
    rw [he] at hh
    exact ((D.schur_irreducible hDc).prime.dvd_or_dvd hh).resolve_left
      (not_dvd_rightPortHead D hDc j.castSucc)

/-- The full fixed right bare observer identifies the native unknown and its selected row. -/
theorem fixed_right_bare_observer_rigidity (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected)
    (x : Fin (n + 1)) (y : Fin (m + 1)) (hown : D.schur = E.schur)
    (hobs : (rightBareObserver K D hK hD x).schur = (rightBareObserver K E hK hE y).schur) :
    D.row x = E.row y ∧ n = m ∧ HEq D E :=
  fixed_right_bare_rigidity_of_modular_identities K D E hK hD hE hKc hDc hEc x y hown hobs
    (rightBareObserver_modular_identity K D hK hD hDc x)
    (rightBareObserver_modular_identity K E hK hE hEc y)

/-- The actual full fixed left bare observer identifies the native unknown and its selected
column (`c54mod:thm:bare`). The simultaneous whole reflection is the right observer. -/
theorem fixed_left_bare_observer_rigidity (K : BetaDiagram (k + 1))
    (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1)) (hK : IsNorm K)
    (hD : IsNorm D) (hE : IsNorm E) (hKc : K.Connected) (hDc : D.Connected) (hEc : E.Connected)
    (x : Fin (n + 1)) (y : Fin (m + 1)) (hown : D.schur = E.schur)
    (hobs : (leftBareObserver K D hK hD x).schur = (leftBareObserver K E hK hE y).schur) :
    D.col x = E.col y ∧ n = m ∧ HEq D E := by
  refine ⟨leftBareObserver_port_eq K D E hK hD hE x y hown hobs, ?_⟩
  obtain ⟨-, hm, he⟩ := fixed_right_bare_observer_rigidity K.rotation D.rotation E.rotation
      (K.rotation_col_last hK) (D.rotation_col_last hD) (E.rotation_col_last hE)
      hKc.rotation hDc.rotation hEc.rotation x.rev y.rev
      (by simpa only [BetaDiagram.schur_rotation] using hown)
      (by simpa only [leftBareObserver, BetaDiagram.schur_rotation] using hobs)
  subst m
  have hr := congrArg BetaDiagram.rotation (eq_of_heq he)
  exact ⟨rfl, heq_of_eq (by simpa only [BetaDiagram.rotation_rotation] using hr)⟩

/-- The right observer has the full genuine-cap span even when an interior port is selected. -/
theorem span_rightBareObserver (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (x : Fin (n + 1)) :
    span (rightBareObserver K D hK hD x) = span K + span D := by
  have hh : (rightBareObserver K D hK hD x).row 0 = (splice K D hK hD).row 0 := by
    change rightBareRow K D x 0 = spliceRow K D 0
    have h0 : (0 : Fin (k + n + 1)).val < k + 1 := by simp
    rw [rightBareRow, dite_eq_left h0, spliceRow_top K D 0 h0]
  have hL : (rightBareObserver K D hK hD x).largestLabel = (splice K D hK hD).largestLabel :=
    congrArg (· - (splice K D hK hD).col (Fin.last (k + n))) hh
  have h := congrArg Int.toNat hL
  change span (rightBareObserver K D hK hD x) = span (splice K D hK hD) at h
  rw [h, span_splice_nat, add_comm]

/-- The left observer has the same exact span and adds the numerical port to the occupied
area. A positive port makes the auxiliary genuine cap strictly smaller than the observer. -/
theorem positive_leftBareObserver_geometry (K : BetaDiagram (k + 1)) (D : BetaDiagram (n + 1))
    (hK : IsNorm K) (hD : IsNorm D) (x : Fin (n + 1)) (hx : 0 < D.col x) :
    span (leftBareObserver K D hK hD x) = span K + span D ∧
      (splice K.rotation D.rotation (K.rotation_col_last hK) (D.rotation_col_last hD)).area <
        (leftBareObserver K D hK hD x).area := by
  constructor
  · simp only [leftBareObserver, span_rotation, span_rightBareObserver]
  · rw [area_splice, area_rotation K, area_rotation D, area_leftBareObserver]
    omega

end ObserverHead

end SkewAreaInduction
