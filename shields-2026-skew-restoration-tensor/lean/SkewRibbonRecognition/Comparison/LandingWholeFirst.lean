-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWholeFirst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWholeFirst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWholeFirst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWholeResponse
import SkewRibbonRecognition.Comparison.LandingFiniteBlock
import SkewRibbonRecognition.Comparison.LandingWholeAssembly
import SkewRibbonRecognition.Children.GradientConsumers

/-!
# The whole response in the shape of the diagonal gradient equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`: from
the finite block `F_1 = A x + b`, `A_PP = C_PP / R_0`, `A_GG = R_0 C_GG`, `A_PG` constant, and the
exact substitution `R_0 ↦ R(u)`, the whole response at an order `n ≥ 2` is
`F_n = ∑_j N_{n,ij} x_j + b_{n,i}` with `N_n = WholeMatrix C U R n`, `U = 1/R(u)` and `b_n`
outside constant: the hypothesis `hF` of `gradient_of_cutoff`.

* `serDer_wholeTwistMap`: the outside variation of a substituted fine element.
* `CoherentForm`: the coherent-degree form of the first matrix.
* `wholeF_matrix`: the whole response at `2 ≤ n ≤ M` in the shape of `hF`.
* `wholeF_const`: its constant part is outside constant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

variable {L : LandingData}

theorem coordElt_inCoord (o : OutIn L) :
    (coordElt (inCoord L o) : CoordField (LandingCoords L))
      = outsideCoord (landingPC L) (landingGC L) o := by
  cases o <;> rfl

theorem inFine_ne_clock (s : ℕ) (o : OutIn L) : inFine L o ≠ clockCoord L s := by
  cases o <;> simp [inFine, clockCoord]

theorem wholeCoord_inFine (s : ℕ) (o : OutIn L) :
    wholeCoord L s (inFine L o) = PowerSeries.C (outsideCoord (landingPC L) (landingGC L) o) := by
  classical
  rw [wholeCoord, if_neg (inFine_ne_clock s o), add_zero, fineEmb_inFine, coordElt_inCoord]

theorem wholeTwistMap_inFine (s : ℕ) (o : OutIn L) :
    wholeTwistMap L s (coordElt (inFine L o))
      = PowerSeries.C (outsideCoord (landingPC L) (landingGC L) o) := by
  rw [wholeTwistMap_coordElt, wholeCoord_inFine]

/-- The outside variation of a substituted fine element is the substitution of the fine
variation, coefficientwise. -/
theorem der_coeff_wholeTwistMap (s : ℕ) (k : OutIn L) (x : CoordField (FineCoords L)) (q : ℕ) :
    partialField (inCoord L k) (PowerSeries.coeff q (wholeTwistMap L s x))
      = PowerSeries.coeff q (wholeTwistMap L s (partialField (inFine L k) x)) := by
  classical
  have hu0 := wholeCoord_unit L s
  have hglob : ∀ p : MvPolynomial (FineCoords L) ℚ, wholeTwistMap L s (algebraMap _ _ p)
      = MvPolynomial.aeval (wholeCoord L s) p := fun p => wholeSubst_algebraMap _ _ p
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hA : ∀ p : MvPolynomial (FineCoords L) ℚ, MvPolynomial.aeval (wholeCoord L s) p
      = wholeTwistMap L s (algebraMap _ _ p) := by
    intro p
    rw [hglob]
    simp only [MvPolynomial.aeval_def]
    exact congrArg (fun g => MvPolynomial.eval₂Hom g (wholeCoord L s) p) (RingHom.ext_rat _ _)
  have hu : ∀ p ∈ nonZeroDivisors (MvPolynomial (FineCoords L) ℚ),
      IsUnit (MvPolynomial.aeval (wholeCoord L s) p) := by
    intro p hp
    rw [hA, hglob]; exact hu0 p hp
  have e : wholeTwistMap L s = wholeSubst (MvPolynomial.aeval (wholeCoord L s)) hu :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (RingHom.ext fun p => by
        show wholeTwistMap L s (algebraMap _ _ p)
          = wholeSubst (MvPolynomial.aeval (wholeCoord L s)) hu (algebraMap _ _ p)
        rw [wholeSubst_algebraMap, hA])
  set D := partialField (inCoord L k) with hDdef
  have hCD : ∀ a, serDer D (PowerSeries.C a) = PowerSeries.C (D a) := by
    intro a; ext n; rw [coeff_serDer, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> simp
  have hT : serDer D (returnedTail L) = 0 := by
    ext n
    rw [coeff_serDer, returnedTail, map_sum, map_sum, map_zero]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs
    · rw [hDdef, show landingR L ℓ = landingX L (.inr (.inr (.inr ℓ))) from rfl,
        partialField_landingX, if_neg (by cases k <;> simp [inCoord, landingPC, landingGC])]
    · exact map_zero _
  have hf : ∀ c : FineCoords L, serDer D (wholeCoord L s c)
      = if c = inFine L k then 1 else 0 := by
    intro c
    rw [wholeCoord, map_add, hCD, hDdef, partialField_coordElt]
    have hiff : inCoord L k = fineEmb L c ↔ c = inFine L k := by
      rw [← fineEmb_inFine, eq_comm]
      exact ⟨fun h => fineEmb_injective L h, fun h => h ▸ rfl⟩
    by_cases hc : c = inFine L k
    · have hnc : c ≠ clockCoord L s := hc ▸ inFine_ne_clock s k
      rw [if_pos (hiff.mpr hc), if_pos hc, if_neg hnc, map_zero, add_zero, map_one]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, map_zero, zero_add]
      split_ifs
      · exact hT
      · exact map_zero _
  have := derivation_wholeSubst_single (wholeCoord L s) hu (serDer D) (inFine L k) hf x
  rw [← coeff_serDer, e, this]

section Matrix

/-- The substituted clock `R(u) = R_0 + ∑_{ℓ=1}^M R_ℓ u^ℓ`. -/
noncomputable def clockSeries (L : LandingData) (s : ℕ) : PowerSeries (CoordField (LandingCoords L)) :=
  wholeCoord L s (clockCoord L s)

theorem wholeTwistMap_clock (s : ℕ) :
    wholeTwistMap L s (coordElt (clockCoord L s)) = clockSeries L s :=
  wholeTwistMap_coordElt L s _

theorem constantCoeff_clockSeries (s : ℕ) :
    PowerSeries.constantCoeff (clockSeries L s) ≠ 0 := by
  unfold clockSeries
  rw [constantCoeff_wholeCoord]
  exact landingX_ne_zero (L := L) _

theorem wholeTwistMap_inv (s : ℕ) (x : CoordField (FineCoords L)) (hx : x ≠ 0)
    (hc : PowerSeries.constantCoeff (wholeTwistMap L s x) ≠ 0) :
    wholeTwistMap L s x⁻¹ = (wholeTwistMap L s x)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc, ← map_mul, inv_mul_cancel₀ hx, map_one]

/-- The coherent-degree form of the first matrix of the finite block: `A_PP = C_PP / R_0`,
`A_GG = R_0 C_GG`, and `A_PG`, `A_GP` constant, with `C` constant in the clock. -/
structure CoherentForm (L : LandingData) (s : ℕ)
    (A : OutIn L → OutIn L → CoordField (FineCoords L)) where
  C : OutIn L → OutIn L → CoordField (FineCoords L)
  hCc : ∀ i j, wholeTwistMap L s (C i j) = PowerSeries.C (fineMap L (C i j))
  hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
    A (.inl p) (.inl p') = C (.inl p) (.inl p') * (coordElt (clockCoord L s))⁻¹
  hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
    A (.inr g) (.inr g') = coordElt (clockCoord L s) * C (.inr g) (.inr g')
  hPG : ∀ p g, A (.inl p) (.inr g) = C (.inl p) (.inr g)
  hGP : ∀ g p, A (.inr g) (.inl p) = C (.inr g) (.inl p)

/-- **The whole matrix of the substituted first block.**  Under the coherent form, the coefficient
`[u^{n-1}]` of the substituted first matrix is `WholeMatrix` of the substituted clock, for
`n ≥ 2`. -/
theorem coeff_wholeTwistMap_matrix (s : ℕ) {A : OutIn L → OutIn L → CoordField (FineCoords L)}
    (hA : CoherentForm L s A) (n : ℕ) (hn : 2 ≤ n) (i j : OutIn L) :
    PowerSeries.coeff (n - 1) (wholeTwistMap L s (A i j))
      = WholeMatrix (fun i j => fineMap L (hA.C i j))
          (fun m => PowerSeries.coeff m (clockSeries L s)⁻¹)
          (fun m => PowerSeries.coeff m (clockSeries L s)) n i j := by
  have hcl : (coordElt (clockCoord L s) : CoordField (FineCoords L)) ≠ 0 := by
    have : (coordElt (clockCoord L s) : CoordField (FineCoords L)) ≠ 0 := by
      intro h
      have := partialField_coordElt (ι := FineCoords L) (clockCoord L s) (clockCoord L s)
      rw [h, map_zero, if_pos rfl] at this
      exact zero_ne_one this
    exact this
  have hc : PowerSeries.constantCoeff (wholeTwistMap L s (coordElt (clockCoord L s))) ≠ 0 := by
    rw [wholeTwistMap_clock]; exact constantCoeff_clockSeries s
  have hn1 : n - 1 ≠ 0 := by omega
  rcases i with p | g <;> rcases j with p' | g'
  · rw [hA.hPP, map_mul, wholeTwistMap_inv s _ hcl hc, wholeTwistMap_clock, hA.hCc,
      PowerSeries.coeff_C_mul]
    simp only [WholeMatrix, Sum.elim_inl]
    exact mul_comm _ _
  · rw [hA.hPG, hA.hCc, PowerSeries.coeff_C, if_neg hn1]
    simp only [WholeMatrix, Sum.elim_inl, Sum.elim_inr]
  · rw [hA.hGP, hA.hCc, PowerSeries.coeff_C, if_neg hn1]
    simp only [WholeMatrix, Sum.elim_inl, Sum.elim_inr]
  · rw [hA.hGG, map_mul, wholeTwistMap_clock, hA.hCc, PowerSeries.coeff_mul_C]
    simp only [WholeMatrix, Sum.elim_inl, Sum.elim_inr]

end Matrix

section Whole

variable {k : ℕ}

/-- The first matrix of the fine finite block, `A_{ij} = ∂_j F_{1,i}`. -/
noncomputable def fineA (t r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ) (o j : OutIn L) :
    CoordField (FineCoords L) :=
  partialField (inFine L j) (fineF L t r s δ B₀ C₀ 1 o)

/-- The constant of the first block, `b_1 = F_1 - A x`. -/
noncomputable def fineB (t r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ) (o : OutIn L) :
    CoordField (FineCoords L) :=
  fineF L t r s δ B₀ C₀ 1 o - ∑ j, fineA t r s δ B₀ C₀ o j * coordElt (inFine L j)

/-- The whole response `[u^n]` of the chart at the outside input `o`, read from the whole
alphabet at the returned phase `s`. -/
noncomputable def wholeResp (L : LandingData) (s t : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (n : ℕ)
    (o : OutIn L) : CoordField (LandingCoords L) :=
  coeffZ (n : ℤ) (kindF (inKind L o) (landingBaseAlphabet L s t) L.μ.period.toNat s δ B₀ C₀
    (inPos L o))

/-- The constant part of the whole response at the order `n`: the substituted orders other than
the first, and the substituted constant of the first. -/
noncomputable def wholeConst (L : LandingData) (s t : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (n : ℕ)
    (o : OutIn L) : CoordField (LandingCoords L) :=
  ∑ m ∈ (Finset.range (n + 1)).erase 1, PowerSeries.coeff (n - m) (wholeTwistMap L s
      (fineF L t L.μ.period.toNat s δ B₀ C₀ (m : ℤ) o))
    + PowerSeries.coeff (n - 1) (wholeTwistMap L s
      (fineB t L.μ.period.toNat s δ B₀ C₀ o))

/-- **The whole response in the shape of the diagonal gradient equation.**  For `2 ≤ n`, under the
coherent form of the first matrix, `F_{n,i} = ∑_j N_{n,ij} x_j + b_{n,i}` with
`N_n = WholeMatrix C U R n`, `U = 1/R(u)`, `R = R(u)` the substituted clock: the hypothesis `hF` of
`gradient_of_cutoff`. -/
theorem wholeResp_matrix (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hs : s ∈ lowPPositions L)
    (hr : L.μ.period.toNat ≠ 0) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hA : CoherentForm L s (fineA t L.μ.period.toNat s δ B₀ C₀)) (n : ℕ) (hn : 2 ≤ n)
    (o : OutIn L) :
    wholeResp L s t δ B₀ C₀ n o
      = ∑ j, WholeMatrix (fun i j => fineMap L (hA.C i j))
          (fun m => PowerSeries.coeff m (clockSeries L s)⁻¹)
          (fun m => PowerSeries.coeff m (clockSeries L s)) n o j
            * outsideCoord (landingPC L) (landingGC L) j
        + wholeConst L s t δ B₀ C₀ n o := by
  unfold wholeResp
  rw [wholeF_eq_twist s t hmix hs hr δ B₀ C₀ hl hD _ _ (hin o) n]
  have h1 : (1 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h1, wholeConst]
  have hfold : ∀ m : ℕ, coeffZ (m : ℤ) (kindF (inKind L o) (alphabet (fineH L t))
      L.μ.period.toNat (s : ℤ) δ B₀ C₀ ((inPos L o : ℕ) : ℤ))
      = fineF L t L.μ.period.toNat (s : ℤ) δ B₀ C₀ (m : ℤ) o := fun m => rfl
  simp only [hfold]
  have hF1 : fineF L t L.μ.period.toNat s δ B₀ C₀ ((1 : ℕ) : ℤ) o
      = ∑ j, fineA t L.μ.period.toNat s δ B₀ C₀ o j * coordElt (inFine L j)
        + fineB t L.μ.period.toNat s δ B₀ C₀ o := by
    rw [fineB]; push_cast; ring
  have e1 : PowerSeries.coeff (n - 1) (wholeTwistMap L s
      (fineF L t L.μ.period.toNat s δ B₀ C₀ ((1 : ℕ) : ℤ) o))
      = ∑ j, WholeMatrix (fun i j => fineMap L (hA.C i j))
          (fun m => PowerSeries.coeff m (clockSeries L s)⁻¹)
          (fun m => PowerSeries.coeff m (clockSeries L s)) n o j
            * outsideCoord (landingPC L) (landingGC L) j
        + PowerSeries.coeff (n - 1) (wholeTwistMap L s
          (fineB t L.μ.period.toNat s δ B₀ C₀ o)) := by
    rw [hF1, map_add, map_sum, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, wholeTwistMap_inFine, PowerSeries.coeff_mul_C,
      coeff_wholeTwistMap_matrix s hA n hn o j]
  rw [e1]
  ring

/-- **The constant part of the whole response is outside constant**, from the outside constancy of
the fine orders other than the first and of the first constant. -/
theorem wholeConst_const (s t : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (n M : ℕ) (hnM : n ≤ M)
    (h0 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0)
    (hmid : ∀ m : ℕ, 2 ≤ m → m ≤ M → ∀ o j,
      partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ (m : ℤ) o) = 0)
    (hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0)
    (o j : OutIn L) :
    partialField (inCoord L j) (wholeConst L s t δ B₀ C₀ n o) = 0 := by
  unfold wholeConst
  rw [map_add, map_sum, der_coeff_wholeTwistMap, hb, map_zero, map_zero, add_zero]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_erase, Finset.mem_range] at hm
  rw [der_coeff_wholeTwistMap]
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 0 := by omega
    subst this
    rw [show (((0 : ℕ)) : ℤ) = 0 from rfl, h0, map_zero, map_zero]
  · rw [hmid m h (by omega), map_zero, map_zero]

end Whole

theorem constantCoeff_wholeTwistMap (s : ℕ) (x : CoordField (FineCoords L)) :
    PowerSeries.constantCoeff (wholeTwistMap L s x) = fineMap L x := by
  have : (PowerSeries.constantCoeff).comp (wholeTwistMap L s) = fineMap L :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (RingHom.ext fun p => by
        show PowerSeries.constantCoeff (wholeTwistMap L s (algebraMap _ _ p))
          = fineMap L (algebraMap _ _ p)
        rw [show wholeTwistMap L s (algebraMap _ _ p) = MvPolynomial.aeval (wholeCoord L s) p from
          wholeSubst_algebraMap _ _ p, constantCoeff_aeval_wholeCoord]
        exact (coordMap_algebraMap (fineEmb L) (fineEmb_injective L) p).symm)
  exact congrArg (fun f => f x) this

section Const

variable (L)

theorem der_coeff_clockSeries (s : ℕ) (j : OutIn L) (m : ℕ) :
    partialField (inCoord L j) (PowerSeries.coeff m (clockSeries L s)) = 0 := by
  classical
  have hR : ∀ n, partialField (inCoord L j) (landingR L n) = 0 := fun n => by
    rw [show landingR L n = landingX L (.inr (.inr (.inr n))) from rfl, partialField_landingX,
      if_neg (by cases j <;> simp [inCoord, landingPC, landingGC])]
  have hX : partialField (inCoord L j) (coordElt (fineEmb L (clockCoord L s)) :
      CoordField (LandingCoords L)) = 0 := by
    rw [partialField_coordElt, if_neg]
    cases j <;> simp [inCoord, clockCoord, fineEmb, landingPC, landingGC]
  have hsum : partialField (inCoord L j) (PowerSeries.coeff m (returnedTail L)) = 0 := by
    rw [returnedTail, map_sum, map_sum]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs
    · exact hR ℓ
    · exact map_zero _
  have hC : partialField (inCoord L j) (PowerSeries.coeff m
      (PowerSeries.C (coordElt (fineEmb L (clockCoord L s))) :
        PowerSeries (CoordField (LandingCoords L)))) = 0 := by
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact hX
    · exact map_zero _
  unfold clockSeries wholeCoord
  rw [if_pos rfl, map_add, map_add, hC, hsum, add_zero]

theorem der_coeff_clockInv (s : ℕ) (j : OutIn L) (m : ℕ) :
    partialField (inCoord L j) (PowerSeries.coeff m (clockSeries L s)⁻¹) = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hG : serDer (partialField (inCoord L j)) (clockSeries L s) = 0 := by
    ext n; rw [coeff_serDer, der_coeff_clockSeries]; simp
  have hGi : (clockSeries L s)⁻¹ * clockSeries L s = 1 :=
    PowerSeries.inv_mul_cancel _ (constantCoeff_clockSeries s)
  have := serDer_inv_of_serDer_eq_zero (partialField (inCoord L j)) (clockSeries L s)
    (clockSeries L s)⁻¹ hGi hG
  rw [← coeff_serDer, this]; simp

end Const

section Assembly

variable {k : ℕ}

/-- The data on the fine finite block at a landing that the whole response consumes: the
hypotheses of the substitution, the coherent-degree form of the first matrix, and the outside
constancy of the fine orders and of the first constant (the conclusions `ph:killing` of
`landing_finite_block`, with the neutral order `F_0` outside independent). -/
structure WholeData (L : LandingData) (s t : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (M : ℕ) where
  hmix : ¬ L.μ.case.IsMixed
  hs : s ∈ lowPPositions L
  hr : L.μ.period.toNat ≠ 0
  lists : WholeLists L s B₀ C₀
  hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det
  hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ
  coh : CoherentForm L s (fineA t L.μ.period.toNat s δ B₀ C₀)
  h0 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0
  hmid : ∀ m : ℕ, 2 ≤ m → m ≤ M → ∀ o j,
    partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ (m : ℤ) o) = 0
  hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0

variable {L : LandingData} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {M : ℕ}

/-- **The first matrix of the whole response is the substituted first matrix at `R_0`.** -/
theorem partialField_wholeResp_one (d : WholeData L s t δ B₀ C₀ M) (o j : OutIn L) :
    partialField (inCoord L j) (wholeResp L s t δ B₀ C₀ 1 o)
      = fineMap L (fineA t L.μ.period.toNat s δ B₀ C₀ o j) := by
  unfold wholeResp
  rw [wholeF_eq_twist s t d.hmix d.hs d.hr δ B₀ C₀ d.lists d.hD _ _ (d.hin o) 1,
    Finset.sum_range_succ, Finset.sum_range_one, map_add, der_coeff_wholeTwistMap,
    der_coeff_wholeTwistMap]
  have h0 : partialField (inFine L j) (coeffZ 0 (kindF (inKind L o) (alphabet (fineH L t))
      L.μ.period.toNat (s : ℤ) δ B₀ C₀ ((inPos L o : ℕ) : ℤ))) = 0 := d.h0 o j
  simp only [Nat.cast_zero, Nat.cast_one, h0, map_zero, zero_add, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_wholeTwistMap]
  rfl

/-- The coordinate `R_0 = P'_s` of the chart field. -/
noncomputable def clockElt (L : LandingData) (s : ℕ) : CoordField (LandingCoords L) :=
  fineMap L (coordElt (clockCoord L s))

theorem clockElt_ne_zero (s : ℕ) : clockElt L s ≠ 0 := by
  unfold clockElt
  rw [fineMap_coordElt]
  exact landingX_ne_zero (L := L) _

theorem der_clockElt (s : ℕ) (j : OutIn L) : partialField (inCoord L j) (clockElt L s) = 0 := by
  unfold clockElt
  rw [fineMap_coordElt, partialField_coordElt, if_neg]
  cases j <;> simp [inCoord, clockCoord, fineEmb, landingPC, landingGC]

theorem der_clockElt_inv (s : ℕ) (j : OutIn L) :
    partialField (inCoord L j) (clockElt L s)⁻¹ = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have h := congrArg (partialField (inCoord L j)) (mul_inv_cancel₀ (clockElt_ne_zero (L := L) s))
  rw [Derivation.leibniz, der_clockElt, Derivation.map_one_eq_zero] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (clockElt_ne_zero s)

/-- **The diagonal gradient equation at an ordinary landing, from the cutoff equation.**  Given a
family of orders `n ∈ sset ⊆ [2, M]` with outside-constant weights `c_n`, and the cutoff equation
`∑_n c_n F_{n,i} + ∂_i S = 0` of the whole response, the first matrix `A = ∂_j F_1` of the whole
response satisfies `diag(H A_PP, J A_GG) x + Φ + ∇S = 0`, with `H = R_0 ∑ c_n U_{n-1}`,
`J = R_0^{-1} ∑ c_n R_{n-1}` and `Φ_i = ∑ c_n b_{n,i}`.  `H` and `J` are nonzero exactly when
`H_a = ∑ c_n U_{n-1}` and `J_a = ∑ c_n R_{n-1}` are. -/
theorem gradientEq_of_cutoff (d : WholeData L s t δ B₀ C₀ M) (sset : Finset ℕ)
    (hsset : ∀ n ∈ sset, 2 ≤ n ∧ n ≤ M) (c : ℕ → CoordField (LandingCoords L))
    (hc : ∀ j n, partialField (inCoord L j) (c n) = 0) (S : CoordField (LandingCoords L))
    (hcut : ∀ o, ∑ n ∈ sset, c n * wholeResp L s t δ B₀ C₀ n o
      + partialField (inCoord L o) S = 0)
    (hH : ∑ n ∈ sset, c n * PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0)
    (hJ : ∑ n ∈ sset, c n * PowerSeries.coeff (n - 1) (clockSeries L s) ≠ 0) :
    ∃ (H J : CoordField (LandingCoords L))
      (Φ : OutIn L → CoordField (LandingCoords L)),
      H ≠ 0 ∧ J ≠ 0 ∧ (∀ j, partialField (inCoord L j) H = 0) ∧
      (∀ j, partialField (inCoord L j) J = 0) ∧ (∀ j o, partialField (inCoord L j) (Φ o) = 0) ∧
      ∀ i, ∑ j, DiagMatrix (fun i j => partialField (inCoord L j) (wholeResp L s t δ B₀ C₀ 1 i)) H J
          i j * outsideCoord (landingPC L) (landingGC L) j + Φ i
          + partialField (inCoord L i) S = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  set U : ℕ → CoordField (LandingCoords L) := fun m => PowerSeries.coeff m (clockSeries L s)⁻¹
    with hU
  set R : ℕ → CoordField (LandingCoords L) := fun m => PowerSeries.coeff m (clockSeries L s)
    with hR
  set Cc : OutIn L → OutIn L → CoordField (LandingCoords L) := fun i j => fineMap L (d.coh.C i j)
    with hCc
  have hF : ∀ n ∈ sset, ∀ i, wholeResp L s t δ B₀ C₀ n i
      = ∑ j, WholeMatrix Cc U R n i j * outsideCoord (landingPC L) (landingGC L) j
        + wholeConst L s t δ B₀ C₀ n i := fun n hn i =>
    wholeResp_matrix s t d.hmix d.hs d.hr δ B₀ C₀ d.lists d.hD d.hin d.coh n (hsset n hn).1 i
  have hg := fun i => gradient_of_cutoff Cc U R sset c
    (outsideCoord (landingPC L) (landingGC L)) (fun n o => wholeConst L s t δ B₀ C₀ n o)
    (fun n o => wholeResp L s t δ B₀ C₀ n o) (fun o => partialField (inCoord L o) S) hF hcut i
  set Hs := ∑ n ∈ sset, c n * U (n - 1) with hHs
  set Js := ∑ n ∈ sset, c n * R (n - 1) with hJs
  have hDsum : ∀ (f : ℕ → CoordField (LandingCoords L)) (j : OutIn L),
      (∀ n, partialField (inCoord L j) (f n) = 0) →
      partialField (inCoord L j) (∑ n ∈ sset, c n * f n) = 0 := by
    intro f j hf
    rw [map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [Derivation.leibniz, hc, hf]; simp
  have hcl0 := clockElt_ne_zero (L := L) s
  have hfirst : ∀ i j, partialField (inCoord L j) (wholeResp L s t δ B₀ C₀ 1 i)
      = fineMap L (fineA t L.μ.period.toNat s δ B₀ C₀ i j) := fun i j =>
    partialField_wholeResp_one d i j
  have hmap0 : fineMap L (coordElt (clockCoord L s)) = clockElt L s := rfl
  refine ⟨Hs * clockElt L s, Js * (clockElt L s)⁻¹,
    fun o => ∑ n ∈ sset, c n * wholeConst L s t δ B₀ C₀ n o, mul_ne_zero hH hcl0,
    mul_ne_zero hJ (inv_ne_zero hcl0), ?_, ?_, ?_, ?_⟩
  · intro j
    rw [Derivation.leibniz, der_clockElt, hDsum _ j (fun n => der_coeff_clockInv L s j _)]
    simp
  · intro j
    rw [Derivation.leibniz, der_clockElt_inv, hDsum _ j (fun n => der_coeff_clockSeries L s j _)]
    simp
  · intro j o
    rw [map_sum]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Derivation.leibniz, hc, wholeConst_const s t δ B₀ C₀ n M (hsset n hn).2 d.h0 d.hmid d.hb]
    simp
  · intro i
    have hi := hg i
    rw [← hi]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rcases i with p | g <;> rcases j with p' | g'
    · simp only [DiagMatrix, Sum.elim_inl, hfirst, d.coh.hPP, map_mul, map_inv₀, hmap0, hCc]
      field_simp
    · simp only [DiagMatrix, Sum.elim_inl, Sum.elim_inr]
    · simp only [DiagMatrix, Sum.elim_inl, Sum.elim_inr]
    · simp only [DiagMatrix, Sum.elim_inr, hfirst, d.coh.hGG, map_mul, map_inv₀, hmap0, hCc]
      field_simp

end Assembly

section Bridge

variable {L : LandingData}

theorem outsideDer_eq (j : OutIn L) (f : CoordField (LandingCoords L)) :
    outsideDer (landingPC L) (landingGC L) j f = partialField (inCoord L j) f := by
  cases j <;> rfl

/-- **The first response of the actual chart is the first order of the whole response.** -/
theorem landingF₁_eq_wholeResp (hmix : ¬ L.μ.case.IsMixed) (hw : 0 ≤ L.μ.width) (s t : ℕ)
    (σ : Fin (landingRows L).card) (o : OutIn L) :
    landingF₁ L s t σ o = wholeResp L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 1 o := by
  unfold landingF₁ wholeResp
  rw [if_neg hmix]
  rcases o with p | g
  · have hp := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    have : ((inPos L (.inl p) : ℕ) : ℤ) = p.val := by
      simp only [inPos, Sum.elim_inl]; omega
    simp only [firstResponse, Sum.elim_inl, kindF, inKind, ite_true, outsidePosP, this, coeffZ,
      Nat.cast_one]
    simp
  · have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have : ((inPos L (.inr g) : ℕ) : ℤ) = g.val := by
      simp only [inPos, Sum.elim_inr]; omega
    simp only [firstResponse, Sum.elim_inr, kindF, inKind, Bool.false_eq_true, ite_false,
      outsidePosG, this, coeffZ, Nat.cast_one]
    simp

end Bridge

/-- **The landing gradient equation `ph:ordinary-gradient` from the cutoff equation.**  At an
ordinary landing with the fine block data `d` at the native lists of the landing, a cutoff family
`c`, `S` satisfying the whole cutoff equation `∑_n c_n F_{n,i} + ∂_i S = 0` with `H_a`, `J_a`
nonzero gives `LandingGradientEq`, the hypothesis `heq` of `first_response_of_gradient`. -/
theorem landingGradientEq_of_cutoff {s t : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card) {M : ℕ}
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (sset : Finset ℕ) (hsset : ∀ n ∈ sset, 2 ≤ n ∧ n ≤ M) (c : ℕ → CoordField (LandingCoords L))
    (hc : ∀ j n, partialField (inCoord L j) (c n) = 0) (S : CoordField (LandingCoords L))
    (hcut : ∀ o, ∑ n ∈ sset, c n * wholeResp L s t L.δ (listOf (landingRows L)
        (landingRows L).card) (listOf (landingColsOrd L t) (landingRows L).card) n o
      + partialField (inCoord L o) S = 0)
    (hH : ∑ n ∈ sset, c n * PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0)
    (hJ : ∑ n ∈ sset, c n * PowerSeries.coeff (n - 1) (clockSeries L s) ≠ 0) :
    LandingGradientEq L s t σ := by
  obtain ⟨H, J, Φ, hH0, hJ0, hHc, hJc, hΦc, hEq⟩ :=
    gradientEq_of_cutoff d sset hsset c hc S hcut hH hJ
  refine ⟨H, J, Φ, S, hH0, hJ0, fun j => ?_, fun j => ?_, fun j o => ?_, fun i => ?_⟩
  · rw [outsideDer_eq]; exact hHc j
  · rw [outsideDer_eq]; exact hJc j
  · rw [outsideDer_eq]; exact hΦc j o
  · have := hEq i
    simp only [outsideDer_eq, firstMatrix, landingF₁_eq_wholeResp d.hmix hw s t σ]
    exact this

end SkewRibbonRecognition.Comparison
