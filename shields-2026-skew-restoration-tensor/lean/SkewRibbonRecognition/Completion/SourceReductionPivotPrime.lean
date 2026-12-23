-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPivotPrime.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPivotPrime.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPivotPrime.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionPivotFlags
import SkewGluing.Irreducibility
import SkewRibbonRecognition.Comparison.CurrentDegree
import SkewRibbonRecognition.Boundary.CofactorRecovery

/-!
# The three hypotheses of `not_dvd_wronskian`

Formalizes the end of the Wronskian paragraph of the proof of `rt:principal-star` of
`shields-2026-skew-ribbon-recognition.tex`: at an ordinary case-(a) finer, the coefficient
`A = JT(B₊ ∪ {s}, C₊ ∪ {t})` is the skew Schur function of the connected diagram `W`
(`pivot_A_eq_schur`), hence irreducible (`SkewGluing.irreducible_schur`) and so prime in
`Λ = ℚ[h₁, h₂, …]` (`pivot_A_prime`).  The weak minor `B` is nonzero of ordinary degree at most
the cardinality of `B₊`, and the extreme cofactor `∂_{h_v} A` is nonzero of degree less than the
row count of `W`; neither is divisible by `A` (`pivot_not_dvd_B`, `pivot_not_dvd_dA`).  Therefore
`A` does not divide the Wronskian `𝒲 = B ∂A - A ∂B` (`pivot_not_dvd_wronskian`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset MvPolynomial

/-- A derivative lowers the ordinary degree by at least one. -/
theorem totalDegree_pderiv_le (i : ℕ+) (p : Lambda) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [pderiv_monomial]
  by_cases h0 : m i = 0
  · simp [h0]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have h1 : m ≤ m := le_rfl
    have hle : (m.sum fun _ => id) ≤ p.totalDegree := le_totalDegree hm
    have hsub : ((m - Finsupp.single i 1).sum fun _ => id) + 1 = m.sum fun _ => id := by
      have e : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      conv_rhs => rw [e]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    omega

/-- A nonzero multiple has at least the ordinary degree. -/
theorem totalDegree_le_of_dvd {A p : Lambda} (hp : p ≠ 0) (h : A ∣ p) :
    A.totalDegree ≤ p.totalDegree := by
  obtain ⟨c, rfl⟩ := h
  have hA : A ≠ 0 := left_ne_zero_of_mul hp
  have hc : c ≠ 0 := right_ne_zero_of_mul hp
  rw [totalDegree_mul_of_isDomain hA hc]
  omega

/-- The ordinary degree of a Jacobi--Trudi determinant is at most its size. -/
theorem totalDegree_jtDet_le (Bp Cp : Finset ℤ) :
    (jtDet hh Bp Cp).totalDegree ≤ Bp.card := by
  unfold jtDet
  split_ifs with hc
  · unfold jtDetK
    refine (totalDegree_det_le _ (fun _ => 1) fun i j => totalDegree_hh_le _).trans ?_
    simp
  · simp

/-- The Jacobi--Trudi determinant over the fraction field is the image of the one over `Λ`. -/
theorem jtDet_hΛ_eq (Bp Cp : Finset ℤ) :
    jtDet hΛ Bp Cp = algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) := by
  unfold jtDet
  split_ifs with hc
  · unfold jtDetK
    rw [RingHom.map_det]
    rfl
  · simp

section pivotPrime

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- `A = s_W` is irreducible: the lower copy is a connected diagram. -/
theorem pivot_A_irreducible :
    Irreducible (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) := by
  rw [pivot_A_eq_schur hl hc hph hW]
  exact irreducible_schur _ _

/-- `A = s_W` is prime. -/
theorem pivot_A_prime : Prime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) :=
  (pivot_A_irreducible hl hc hph hW).prime

/-- The ordinary degree of `A` is `|B₊| + 1`. -/
theorem pivot_A_degree :
    (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))).totalDegree = (cutBp μ).card + 1 := by
  rw [pivot_A_eq_schur hl hc hph hW, Comparison.totalDegree_schur]
  have h1 := congrArg Finset.card (pivot_betaX_W hl hc hph hW)
  have hsB : s ∉ cutBp μ := fun hm => by
    have := ((mem_betaX_iff_Xw hl.1.1 s).1 (Finset.mem_filter.1 hm).1).2.2
    have := (ordinary_slots hl hc hph hW).1
    omega
  rw [Finset.card_insert_of_notMem hsB] at h1
  unfold betaX at h1
  rw [Finset.card_image_of_injective _ (cellProfile μ.W).2.xi_strictAnti.injective] at h1
  simp at h1
  omega

/-- `A ∤ B`. -/
theorem pivot_not_dvd_B : ¬ jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) ∣
    jtDet hh (cutBp μ) (cutCp μ t) := by
  intro h
  have hB : jtDet hh (cutBp μ) (cutCp μ t) ≠ 0 := fun h0 => by
    have := ordinary_B_ne_zero hl hc hph hW
    rw [jtDet_hΛ_eq, h0, map_zero] at this
    exact this rfl
  have h1 := totalDegree_le_of_dvd hB h
  have h2 := totalDegree_jtDet_le (cutBp μ) (cutCp μ t)
  have h3 := pivot_A_degree hl hc hph hW
  generalize (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))).totalDegree = a at h1 h3
  generalize (jtDet hh (cutBp μ) (cutCp μ t)).totalDegree = b at h1 h2
  omega

/-- The top variable of `W` is the width of the finer. -/
theorem pivot_topVar_eq :
    (cellProfile μ.W).2.topVar = ordWidth hl hc hph hW := by
  apply PNat.eq
  have h1 := (cellProfile μ.W).2.topVar_coe
  have h2 := span_eq_xi_zero (pivot_connected_W hl hc hph hW)
  have h3 : (span μ.W : ℤ) = μ.width := rfl
  change ((cellProfile μ.W).2.topVar : ℕ) = μ.width
  omega

/-- The extreme cofactor `∂_{h_v} A` is nonzero. -/
theorem pivot_dA_ne_zero :
    dh (ordWidth hl hc hph hW) (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) ≠ 0 := by
  rw [pivot_A_eq_schur hl hc hph hW, ← pivot_topVar_eq hl hc hph hW]
  unfold dh
  rw [Profile.pderiv_schur_top]
  refine mul_ne_zero (pow_ne_zero _ (by simp)) ?_
  have := det_minor_ne_zero (cellProfile μ.W).2 (Fin.last _)
  rw [Fin.succAbove_last] at this
  exact this

/-- `A ∤ ∂_{h_v} A`. -/
theorem pivot_not_dvd_dA : ¬ jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) ∣
    dh (ordWidth hl hc hph hW) (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) := by
  intro h
  have h1 := totalDegree_le_of_dvd (pivot_dA_ne_zero hl hc hph hW) h
  have h2 := totalDegree_pderiv_le (ordWidth hl hc hph hW)
    (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
  have h3 := pivot_A_degree hl hc hph hW
  change _ ≤ (pderiv (ordWidth hl hc hph hW) _).totalDegree at h1
  generalize (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))).totalDegree = a at h1 h2 h3
  generalize (pderiv (ordWidth hl hc hph hW) (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))).totalDegree = b at h1 h2
  omega

/-- **`A ∤ 𝒲`**: the three hypotheses of `not_dvd_wronskian` hold for `A = s_W`. -/
theorem pivot_not_dvd_wronskian :
    ¬ jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) ∣
      jtDet hh (cutBp μ) (cutCp μ t) *
          dh (ordWidth hl hc hph hW) (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) -
        jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) *
          dh (ordWidth hl hc hph hW) (jtDet hh (cutBp μ) (cutCp μ t)) :=
  not_dvd_wronskian (pivot_A_prime hl hc hph hW) (pivot_not_dvd_B hl hc hph hW)
    (pivot_not_dvd_dA hl hc hph hW)

end pivotPrime

end SkewRibbonRecognition
