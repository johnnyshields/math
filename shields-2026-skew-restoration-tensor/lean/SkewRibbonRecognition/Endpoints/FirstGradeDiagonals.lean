-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/FirstGradeDiagonals.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/FirstGradeDiagonals.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/FirstGradeDiagonals.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.FirstGradeCoupling
import SkewRibbonRecognition.Endpoints.SplicePartA
import SkewRibbonRecognition.Endpoints.LambdaBridge
import SkewRibbonRecognition.Comparison.DetDerivation
import SkewCoframeRigidity.Coframe.CoequalData
import SkewCoframeRigidity.RowDegreeCoherent

/-!
# The diagonal sums and the coupled product are class invariants

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the two class invariants in the proof of
`ph:first-grade`: the vanishing of the positive diagonal sums of the adjugate difference, and the
coupled product `ord:coupled-product`.

The coherent matrix of a profile is the image of the generic coherent matrix
`(H_{ξ_i - ζ_j})` over `ℚ[ϑ, H₁, H₂, …]` under `ϑ ↦ ρ`, `H_ℓ ↦ ε x_ℓ` (`coherentMatrix_eq_map`).
For a derivation `∂ = ∂/∂H_D` with `D ≥ 1`, Jacobi's formula gives `∂ s = ∑_{j - k = D} 𝒜(j, k)`,
and differentiating `A adj A = s` gives
`adj A (∂A) adj A = (∂ s) adj A - s ∂(adj A)`, whose corner entry is
`∑_{j - k = D} 𝒜(M, k) 𝒜(j, 0) = κ ∂s - s ∂κ`.  Both right sides are fixed by the class: the whole
polynomial `s` and the corner `κ` agree for coequal profiles.

**Differs from the paper's route.**  The paper reads the coupled product off the one-return inverse
identity and the coframes.  Here it comes from the derivative of the adjugate, which needs neither;
the identity `κ² [z^{M-D}](GC) = κ ∂s - s ∂κ` is the same statement after dividing by `κ²`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison Polynomial Finset Matrix

/-! ### The generic coherent matrix -/

/-- The substitution `ϑ ↦ ρ`, `H_ℓ ↦ ε x_ℓ` from the generic coherent ring. -/
noncomputable def cohToGraded : CohRing →ₐ[ℚ] GradedRing :=
  MvPolynomial.aeval fun k => if h : k = 0 then C (MvPolynomial.X none)
    else X * C (MvPolynomial.X (some ⟨k, Nat.pos_of_ne_zero h⟩))

theorem cohToGraded_letterOf (ℓ : ℤ) :
    cohToGraded (letterOf MvPolynomial.X ℓ) = coherentLetter ℓ := by
  unfold letterOf coherentLetter cohToGraded
  by_cases hneg : ℓ < 0
  · simp [hneg]
  by_cases h0 : ℓ = 0
  · subst h0; simp
  have hn : ℓ.toNat ≠ 0 := by omega
  simp [hneg, h0, hn]

/-- The generic coherent matrix of a profile. -/
noncomputable def genMatrix {n : ℕ} (P : Profile n) : Matrix (Fin (n + 1)) (Fin (n + 1)) CohRing :=
  fullMatrixOf MvPolynomial.X (betaDiagramOf P)

theorem coherentMatrix_eq_map {n : ℕ} (P : Profile n) :
    coherentMatrix P = (cohToGraded : CohRing →+* GradedRing).mapMatrix (genMatrix P) := by
  ext i j
  simp [coherentMatrix, genMatrix, fullMatrixOf, betaDiagramOf, cohToGraded_letterOf]

theorem adjugate_coherentMatrix {n : ℕ} (P : Profile n) (c r : Fin (n + 1)) :
    adjugate (coherentMatrix P) c r = cohToGraded (adjugate (genMatrix P) c r) := by
  rw [coherentMatrix_eq_map, ← RingHom.map_adjugate]
  rfl

theorem det_coherentMatrix {n : ℕ} (P : Profile n) :
    (coherentMatrix P).det = cohToGraded (cohSchur (betaDiagramOf P)) := by
  rw [coherentMatrix_eq_map, ← RingHom.map_det]
  rfl

/-! ### Flags -/

theorem absAdj_flags {n : ℕ} (P : Profile n) (r c : Fin (n + 1)) :
    absAdj P (P.xi r) (P.zeta c) = adjugate (coherentMatrix P) c r := by
  classical
  have hx : ∃ i, P.xi i = P.xi r := ⟨r, rfl⟩
  have hy : ∃ l, P.zeta l = P.zeta c := ⟨c, rfl⟩
  unfold absAdj
  rw [dif_pos hx, dif_pos hy, P.zeta_strictAnti.injective hy.choose_spec,
    P.xi_strictAnti.injective hx.choose_spec]

theorem absAdj_eq_zero_of_row {n : ℕ} (P : Profile n) {j : ℤ} (hj : ∀ r, P.xi r ≠ j) (k : ℤ) :
    absAdj P j k = 0 := by
  classical
  unfold absAdj
  rw [dif_neg (by rintro ⟨r, hr⟩; exact hj r hr)]

theorem absAdj_eq_zero_of_col {n : ℕ} (P : Profile n) (j : ℤ) {k : ℤ} (hk : ∀ c, P.zeta c ≠ k) :
    absAdj P j k = 0 := by
  classical
  unfold absAdj
  split_ifs with h1 h2
  · exact absurd h2 (by rintro ⟨c, hc⟩; exact hk c hc)
  · rfl
  · rfl

/-- A function of a row flag and a column flag that vanishes off the flags is the sum of its
values at the flags. -/
theorem flag_expand {R : Type*} [AddCommMonoid R] {n : ℕ} (P : Profile n) (Φ : ℤ → ℤ → R)
    (hΦ : ∀ j k, (∀ r, P.xi r ≠ j) ∨ (∀ c, P.zeta c ≠ k) → Φ j k = 0) (j k : ℤ) :
    Φ j k = ∑ r, ∑ c, if P.xi r = j ∧ P.zeta c = k then Φ (P.xi r) (P.zeta c) else 0 := by
  classical
  by_cases hr : ∃ r, P.xi r = j
  · by_cases hc : ∃ c, P.zeta c = k
    · obtain ⟨r0, rfl⟩ := hr
      obtain ⟨c0, rfl⟩ := hc
      rw [Fintype.sum_eq_single r0, Fintype.sum_eq_single c0]
      · simp
      · intro c hc; simp [P.zeta_strictAnti.injective.ne hc]
      · intro r hr
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [P.xi_strictAnti.injective.ne hr]
    · rw [hΦ j k (Or.inr fun c h => hc ⟨c, h⟩)]
      symm; refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]; rintro ⟨-, h⟩; exact hc ⟨c, h⟩
  · rw [hΦ j k (Or.inl fun r h => hr ⟨r, h⟩)]
    symm; refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]; rintro ⟨h, -⟩; exact hr ⟨r, h⟩

/-- **Diagonal reindexing.**  The sum over the flag pairs at distance `D ≥ 1` of a function
vanishing off the flags is its sum along the diagonal `j - k = D`, `0 ≤ k ≤ M - D`. -/
theorem sum_flags_diag {R : Type*} [AddCommMonoid R] {n : ℕ} (P : Profile n) (Φ : ℤ → ℤ → R)
    (hΦ : ∀ j k, (∀ r, P.xi r ≠ j) ∨ (∀ c, P.zeta c ≠ k) → Φ j k = 0) (D : ℤ) :
    ∑ r, ∑ c, (if P.xi r - P.zeta c = D then Φ (P.xi r) (P.zeta c) else 0) =
      ∑ k ∈ Icc 0 (P.xi 0 - D), Φ (k + D) k := by
  classical
  symm
  calc ∑ k ∈ Icc 0 (P.xi 0 - D), Φ (k + D) k
      = ∑ k ∈ Icc 0 (P.xi 0 - D), ∑ r, ∑ c,
          (if P.xi r = k + D ∧ P.zeta c = k then Φ (P.xi r) (P.zeta c) else 0) :=
        Finset.sum_congr rfl fun k _ => flag_expand P Φ hΦ (k + D) k
    _ = ∑ r, ∑ c, ∑ k ∈ Icc 0 (P.xi 0 - D),
          (if P.xi r = k + D ∧ P.zeta c = k then Φ (P.xi r) (P.zeta c) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        by_cases h : P.xi r - P.zeta c = D
        · rw [if_pos h, Finset.sum_eq_single (P.zeta c)]
          · rw [if_pos ⟨by omega, rfl⟩]
          · intro k _ hk; rw [if_neg]; rintro ⟨-, h2⟩; exact hk h2.symm
          · intro hk
            exfalso; apply hk
            have h1 := P.zeta_nonneg c
            have h2 : P.xi r ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le r)
            rw [mem_Icc]; omega
        · rw [if_neg h]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [if_neg]; rintro ⟨h1, h2⟩; exact h (by omega)

theorem absAdj_vanish {n : ℕ} (P : Profile n) :
    ∀ j k, (∀ r, P.xi r ≠ j) ∨ (∀ c, P.zeta c ≠ k) → absAdj P j k = 0 := by
  rintro j k (h | h)
  · exact absAdj_eq_zero_of_row P h k
  · exact absAdj_eq_zero_of_col P j h

/-! ### Derivatives of determinants and adjugates -/

section Derivative

variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι]

theorem cof_eq_adjugate [DecidableEq ι] (A : Matrix ι ι S) (i j : ι) :
    cof A i j = adjugate A j i := by
  unfold cof
  rw [← det_transpose, ← updateRow_transpose, ← adjugate_apply, ← transpose_apply (adjugate A),
    ← adjugate_transpose]

/-- A derivation applied entrywise to a product of matrices. -/
theorem derivation_mul [Algebra ℚ S] (d : Derivation ℚ S S) (A B : Matrix ι ι S) :
    (A * B).map d = A.map d * B + A * B.map d := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end Derivative

section Generic

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Jacobi's formula.** -/
theorem pderiv_det (k : ℕ) (A : Matrix ι ι CohRing) :
    MvPolynomial.pderiv k A.det = ∑ r, ∑ c, adjugate A c r * MvPolynomial.pderiv k (A r c) := by
  rw [derivation_det]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [cof_eq_adjugate, mul_comm]

/-- **The derivative of the adjugate.**  `adj A (∂A) adj A + s ∂(adj A) = (∂s) adj A`. -/
theorem pderiv_adjugate (k : ℕ) (A : Matrix ι ι CohRing) :
    adjugate A * A.map (MvPolynomial.pderiv k) * adjugate A +
        A.det • (adjugate A).map (MvPolynomial.pderiv k) =
      MvPolynomial.pderiv k A.det • adjugate A := by
  have h1 := congrArg (Matrix.map · (MvPolynomial.pderiv k)) (mul_adjugate A)
  rw [derivation_mul] at h1
  have h2 : (A.det • (1 : Matrix ι ι CohRing)).map (MvPolynomial.pderiv k) =
      MvPolynomial.pderiv k A.det • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, one_apply]
  rw [h2] at h1
  have h3 := congrArg (adjugate A * ·) h1
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h3
  rw [← h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

end Generic

theorem pderiv_letterOf {k : ℕ} (hk : 0 < k) (ℓ : ℤ) :
    MvPolynomial.pderiv k (letterOf (MvPolynomial.X : ℕ → CohRing) ℓ) = if ℓ = k then 1 else 0 := by
  unfold letterOf
  by_cases hneg : ℓ < 0
  · rw [if_pos hneg, map_zero, if_neg (by omega)]
  rw [if_neg hneg, MvPolynomial.pderiv_X]
  by_cases h : ℓ = k
  · subst h; simp
  · rw [if_neg h, Pi.single_apply, if_neg (by omega)]

/-- The derivative of the generic coherent matrix in `H_k`: the indicator of the diagonal `k`. -/
theorem pderiv_genMatrix {n : ℕ} (P : Profile n) {k : ℕ} (hk : 0 < k) (r c : Fin (n + 1)) :
    MvPolynomial.pderiv k (genMatrix P r c) = if P.xi r - P.zeta c = k then 1 else 0 := by
  simp [genMatrix, fullMatrixOf, betaDiagramOf, pderiv_letterOf hk]

/-! ### Coequal profiles -/

section Coequal

variable {n n' : ℕ}

theorem betaSchur_eq_of_schur_eq {V : Profile n} {V' : Profile n'} (h : V.schur = V'.schur) :
    (betaDiagramOf V).schur = (betaDiagramOf V').schur := by
  rw [← schurOf_lambda, ← schurOf_lambda, schurOf_betaDiagramOf, schurOf_betaDiagramOf, h]

theorem rows_eq_of_schur_eq {V : Profile n} {V' : Profile n'} (h : V.schur = V'.schur) : n = n' :=
  Nat.succ_injective (rowCount_eq_of_schur_eq (betaSchur_eq_of_schur_eq h))

theorem cohSchur_eq_of_profile {V : Profile n} {V' : Profile n'} (h : V.schur = V'.schur) :
    cohSchur (betaDiagramOf V) = cohSchur (betaDiagramOf V') :=
  cohSchur_eq_of_schur_eq' (betaSchur_eq_of_schur_eq h)

theorem adjugate_genMatrix_corner (P : Profile n) :
    adjugate (genMatrix P) (Fin.last n) 0 = cohCorner (betaDiagramOf P) := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp only [cohCorner, cornerOf, Fin.val_zero, Fin.val_last, zero_add]
  congr 1
  congr 1
  ext i j
  simp [genMatrix, fullMatrixOf, properMatrixOf, Fin.succAbove_zero, Fin.succAbove_last]

theorem cohCorner_eq_of_profile {V V' : Profile n} (h : V.schur = V'.schur) :
    cohCorner (betaDiagramOf V) = cohCorner (betaDiagramOf V') :=
  cohCorner_eq_of_corner_eq (cornerCoefficient_eq_of_schur_eq (betaDiagramOf_connected V)
    (betaDiagramOf_connected V') (betaSchur_eq_of_schur_eq h))

/-- The generic diagonal sum `∂_{H_k} s = ∑_{ξ_r - ζ_c = k} adj A (c, r)`. -/
theorem pderiv_cohSchur (P : Profile n) {k : ℕ} (hk : 0 < k) :
    MvPolynomial.pderiv k (cohSchur (betaDiagramOf P)) =
      ∑ r, ∑ c, if P.xi r - P.zeta c = k then adjugate (genMatrix P) c r else 0 := by
  change MvPolynomial.pderiv k (genMatrix P).det = _
  rw [pderiv_det]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [pderiv_genMatrix P hk]
  split_ifs <;> simp

/-- The generic coupled product `κ ∂s - s ∂κ = ∑_{ξ_r - ζ_c = k} adj A (last, r) adj A (c, 0)`. -/
theorem coupled_generic (P : Profile n) {k : ℕ} (hk : 0 < k) :
    cohCorner (betaDiagramOf P) * MvPolynomial.pderiv k (cohSchur (betaDiagramOf P)) -
        cohSchur (betaDiagramOf P) * MvPolynomial.pderiv k (cohCorner (betaDiagramOf P)) =
      ∑ r, ∑ c, if P.xi r - P.zeta c = k then
        adjugate (genMatrix P) (Fin.last n) r * adjugate (genMatrix P) c 0 else 0 := by
  have h := congrFun (congrFun (pderiv_adjugate k (genMatrix P)) (Fin.last n)) 0
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.mul_apply] at h
  change _ * MvPolynomial.pderiv k (genMatrix P).det - (genMatrix P).det * _ = _
  rw [← adjugate_genMatrix_corner, mul_comm _ (MvPolynomial.pderiv k (genMatrix P).det), ← h,
    add_sub_cancel_right]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [pderiv_genMatrix P hk]
  split_ifs <;> ring

/-- **The positive diagonal sums of the adjugate difference vanish.** -/
theorem diagonalEq_of_schur_eq {V : Profile n} {V' : Profile n'} (hM : V.xi 0 = V'.xi 0)
    (h : V.schur = V'.schur) : DiagonalEq V V' := by
  intro D hD1 _
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = D := ⟨D.toNat, by omega⟩
  have hk : 0 < k := by omega
  have key : ∀ {m : ℕ} (P : Profile m), ∑ j ∈ Icc 0 (P.xi 0 - k), absAdj P (j + k) j =
      cohToGraded (MvPolynomial.pderiv k (cohSchur (betaDiagramOf P))) := by
    intro m P
    rw [← sum_flags_diag P (absAdj P) (absAdj_vanish P), pderiv_cohSchur P hk, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [absAdj_flags, adjugate_coherentMatrix]
    · simp
  rw [Finset.sum_sub_distrib, key V, hM, key V', cohSchur_eq_of_profile h, sub_self]

/-- **The coupled product is a class invariant.** -/
theorem coupledEq_of_schur_eq {V : Profile n} {V' : Profile n'} (hM : V.xi 0 = V'.xi 0)
    (h : V.schur = V'.schur) : CoupledEq V V' := by
  obtain rfl := rows_eq_of_schur_eq h
  intro s hs
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = V.xi 0 - s := ⟨(V.xi 0 - s).toNat, by omega⟩
  have hk0 : 0 < k := by omega
  have key : ∀ P : Profile n, (P.xi 0 : ℤ) - k = s →
      ∑ i ∈ range (s + 1), rightBd P i * leftBd P (s - i) =
        cohToGraded (cohCorner (betaDiagramOf P) * MvPolynomial.pderiv k
            (cohSchur (betaDiagramOf P)) -
          cohSchur (betaDiagramOf P) * MvPolynomial.pderiv k (cohCorner (betaDiagramOf P))) := by
    intro P hP
    let Φ : ℤ → ℤ → GradedRing := fun j l => absAdj P j 0 * absAdj P (P.xi 0) l
    have hΦ : ∀ j l, (∀ r, P.xi r ≠ j) ∨ (∀ c, P.zeta c ≠ l) → Φ j l = 0 := by
      rintro j l (h | h)
      · simp [Φ, absAdj_eq_zero_of_row P h]
      · simp [Φ, absAdj_eq_zero_of_col P _ h]
    have hsum := sum_flags_diag P Φ hΦ k
    rw [coupled_generic P hk0, map_sum]
    have hrange : ∑ i ∈ range (s + 1), rightBd P i * leftBd P (s - i) =
        ∑ l ∈ Icc 0 (P.xi 0 - k), Φ (l + k) l := by
      rw [hP]
      refine Finset.sum_bij (fun (i : ℕ) _ => (i : ℤ)) (fun i hi => ?_)
        (fun _ _ _ _ h => by exact_mod_cast h) (fun l hl => ⟨l.toNat, ?_, ?_⟩) fun i hi => ?_
      · rw [mem_range] at hi; rw [mem_Icc]; omega
      · rw [mem_Icc] at hl; rw [mem_range]; omega
      · rw [mem_Icc] at hl; omega
      · rw [mem_range] at hi
        simp only [Φ, rightBd, leftBd]
        rw [mul_comm]
        congr 2
        push_cast [Nat.cast_sub (Nat.lt_succ_iff.mp hi)]
        omega
    rw [hrange, ← hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · simp only [Φ, map_mul]
      rw [← P.zeta_last, absAdj_flags, absAdj_flags, adjugate_coherentMatrix,
        adjugate_coherentMatrix, mul_comm]
    · simp
  rw [key V (by omega), key V' (by omega), cohSchur_eq_of_profile h, cohCorner_eq_of_profile h]

end Coequal

end SkewRibbonRecognition.Endpoints
