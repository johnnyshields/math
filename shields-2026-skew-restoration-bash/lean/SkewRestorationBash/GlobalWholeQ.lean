/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SelfRotation

/-!
# The complete global inverse sum

The retained coframe product on each of the two original wholes gives its
paired normalized inverse at all columns. The whole gradient supplies the
product equality before any specialization. Neither a packing hypothesis nor
an actual self-rotation is needed (`a26mirror:global-sum`, `a26mirror:global-Q`).
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod.Response
open SkewCoframeRigidity.Coframe (CohField)

noncomputable local instance (priority := 1100) globalWholeIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] :
    Module ℤ K := Algebra.toModule

variable {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField
local notation "Top" => ((n + 1 : ℕ) : ℤ)

private theorem toeplitz_eq_of_retained_coefficients (W V : Matˣ)
    (hW : ∃ a, (W : Mat) = Shields.toeplitzLower a (n + 1))
    (hV : ∃ b, (V : Mat) = Shields.toeplitzLower b (n + 1))
    (h : coframeCoefficients W = coframeCoefficients V) : (W : Mat) = (V : Mat) := by
  obtain ⟨a, ha⟩ := hW
  obtain ⟨b, hb⟩ := hV
  change (W : Mat) *ᵥ Pi.single 0 1 = (V : Mat) *ᵥ Pi.single 0 1 at h
  rw [ha, hb, toeplitz_lower_mulVec_first, toeplitz_lower_mulVec_first] at h
  ext i j
  have hcol : (W : Mat) *ᵥ Pi.single j 1 = (V : Mat) *ᵥ Pi.single j 1 := by
    rw [ha, hb, toeplitz_lower_mulVec_eq_truncated_mul, toeplitz_lower_mulVec_eq_truncated_mul, h]
  simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using congrFun hcol i

/-- The forward implication of `a25mixed:Q-equivalence` for two unrelated finite
families of actual caps. Only positive raws are differentiated. -/
theorem weighted_normalized_eq_of_two_coframe_products {ι ι' : Type*}
    (s : Finset ι) (s' : Finset ι') (a : ι → ℕ) (b : ι' → ℕ)
    (C : ι → PhysicalCoframeCap n) (D : ι' → PhysicalCoframeCap n)
    (hprod : coframeCoefficients (weightedCoframeProduct s a C) =
      coframeCoefficients (weightedCoframeProduct s' b D)) :
    (∑ i ∈ s, a i • (C i).normalized) = ∑ j ∈ s', b j • (D j).normalized := by
  let W := weightedCoframeProduct s a C
  let V := weightedCoframeProduct s' b D
  have hp : (W : Mat) = (V : Mat) := toeplitz_eq_of_retained_coefficients W V
    (weighted_product_toeplitz s a C) (weighted_product_toeplitz s' b D) hprod
  let X : Mat := (∑ i ∈ s, a i • (C i).normalized) - ∑ j ∈ s', b j • (D j).normalized
  let h := physicalRawMatrix (n + 1) *ᵥ Pi.single 0 1
  have hunit : h 0 = 1 := congrFun (toeplitz_lower_mulVec_first physicalLetters n) 0
  have hraw : X *ᵥ h = 0 := by
    simp only [X, h, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      PhysicalCoframeCap.normalized_raw_zero, smul_zero, Finset.sum_const_zero, sub_zero]
  have hcols (t : Fin (n + 1)) (ht : t ≠ 0) : X *ᵥ Pi.single t 1 = 0 := by
    have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun hz => ht (Fin.ext hz))
    have hd := (weighted_product_derivative_factor s a C t hpos).symm.trans
      ((congrArg (matrixDerivative (rawLetterDerivation t.val)) hp).trans
        (weighted_product_derivative_factor s' b D t hpos))
    change (W : Mat) * (∑ i ∈ s, a i • (C i).connection t) =
      (V : Mat) * (∑ j ∈ s', b j • (D j).connection t) at hd
    rw [← hp] at hd
    have hlog := (Units.mul_right_inj W).1 hd
    have hv := congrArg (fun A : Mat => A *ᵥ Pi.single 0 1) hlog
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec,
      PhysicalCoframeCap.connection_mulVec_first] at hv
    simp only [X, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, hv, sub_self]
  exact sub_eq_zero.mp (matrix_eq_zero_of_mulVec_and_basis_columns X h 0 hunit hraw hcols)

private def pairedCaps (A B : PhysicalCoframeCap n) : Bool → PhysicalCoframeCap n
  | false => A
  | true => B

private theorem bool_indices : (Finset.univ : Finset Bool) = insert false {true} := by
  ext b
  cases b <;> simp

private theorem weighted_unit_singleton (C : Bool → PhysicalCoframeCap n) (b : Bool) :
    weightedCoframeProduct ({b} : Finset Bool) (fun _ => 1) C = (C b).gauge := by
  calc
    _ = (C b).gauge ^ (1 : ℕ) := Finset.noncommProd_singleton b _
    _ = _ := pow_one _

private theorem paired_product_coefficients (A B : PhysicalCoframeCap n) :
    coframeCoefficients (weightedCoframeProduct Finset.univ (fun _ => 1) (pairedCaps A B)) =
      truncatedMul (coframeCoefficients A.gauge) (coframeCoefficients B.gauge) := by
  rw [bool_indices, weighted_coframe_coefficients_insert {true} false (by simp),
    weighted_unit_singleton, pow_one]
  rfl

/-- The two actual directional coframes give the sum of their complete operators. -/
theorem normalized_pair_eq_of_truncated_product (A B C D : PhysicalCoframeCap n)
    (h : truncatedMul (coframeCoefficients A.gauge) (coframeCoefficients B.gauge) =
      truncatedMul (coframeCoefficients C.gauge) (coframeCoefficients D.gauge)) :
    A.normalized + B.normalized = C.normalized + D.normalized := by
  have hp := (paired_product_coefficients A B).trans
    (h.trans (paired_product_coefficients C D).symm)
  have hq := weighted_normalized_eq_of_two_coframe_products
    Finset.univ Finset.univ (fun _ => 1) (fun _ => 1) (pairedCaps A B) (pairedCaps C D) hp
  simpa only [bool_indices, Finset.sum_insert (by simp : false ∉ ({true} : Finset Bool)),
    Finset.sum_singleton, pairedCaps, one_nsmul] using hq

variable {r s : ℕ}

private theorem whole_cap_coframe_coeff (P : Profile r) (h : P.xi 0 = Top) :
    coframeCoefficients (wholePhysicalCoframeCap P h).gauge =
      fun k : Fin (n + 1) => ((profileForwardCoframe P).map positiveRawEmbedding).coeff k.val := by
  funext k
  have hc := congrFun (retained_coefficients_eq_creation P h) k.val
  rw [truncated_coefficient_fin] at hc
  exact hc.trans (whole_creation_coefficients_eq P h k)

/-- The original whole gradient gives equality of the two complete cap products,
at their actual common precision, without a self-rotation assumption. -/
theorem whole_coframe_pair_product_eq (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = Top) (hH : H.xi 0 = Top) (hSchur : F.schur = H.schur) :
    truncatedMul (coframeCoefficients (wholePhysicalCoframeCap F hF).gauge)
        (coframeCoefficients
          (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).gauge) =
      truncatedMul (coframeCoefficients (wholePhysicalCoframeCap H hH).gauge)
        (coframeCoefficients
          (wholePhysicalCoframeCap H.rotate ((profile_rotate_top H).trans hH)).gauge) := by
  rw [whole_cap_coframe_coeff F hF, whole_cap_coframe_coeff H hH,
    whole_cap_coframe_coeff F.rotate ((profile_rotate_top F).trans hF),
    whole_cap_coframe_coeff H.rotate ((profile_rotate_top H).trans hH)]
  funext k
  simp only [truncated_mul_polynomial_coeff]
  let N : ℕ+ := ⟨n + 1, Nat.zero_lt_succ n⟩
  have hprod := profile_paired_product_coeff_eq F H N hF.symm hH.symm hSchur k
  change (profileForwardCoframe F * profileForwardCoframe F.rotate).coeff k.val =
    (profileForwardCoframe H * profileForwardCoframe H.rotate).coeff k.val at hprod
  simpa only [← Polynomial.map_mul, Polynomial.coeff_map] using
    congrArg positiveRawEmbedding hprod

/-- The complete original global inverse sum at the common physical span
(`a26mirror:global-sum`, `a26mirror:global-Q`). -/
theorem whole_global_normalized_sum (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = Top) (hH : H.xi 0 = Top) (hSchur : F.schur = H.schur) :
    (wholePhysicalCoframeCap F hF).normalized +
        (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized =
      (wholePhysicalCoframeCap H hH).normalized +
        (wholePhysicalCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized :=
  normalized_pair_eq_of_truncated_product _ _ _ _ (whole_coframe_pair_product_eq F H hF hH hSchur)

private theorem connected_profile_top {X : Diagram} (hX : IsConnectedSkew X) :
    (cellProfile X).2.xi 0 = (span X : ℤ) := by
  obtain ⟨v, hv⟩ := hX.exists_translate_cells
  have hs : span X = span (cellProfile X).2.cells :=
    (congrArg span hv).trans (span_translate v)
  exact (Profile.span_cells (cellProfile X).2).symm.trans (congrArg (fun k : ℕ => (k : ℤ)) hs.symm)

/-- The whole inverse comparison for arbitrary actual connected coequal diagrams.
Both full span receipts are derived from the original geometry and Schur equality. -/
theorem connected_whole_global_normalized_sum {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hSchur : cellSchur F = cellSchur H) :
    ∃ hFT : (cellProfile F).2.xi 0 = ((span F - 1 + 1 : ℕ) : ℤ),
      ∃ hHT : (cellProfile H).2.xi 0 = ((span F - 1 + 1 : ℕ) : ℤ),
        (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized +
            (wholePhysicalCoframeCap (cellProfile F).2.rotate
              ((profile_rotate_top (cellProfile F).2).trans hFT)).normalized =
          (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized +
            (wholePhysicalCoframeCap (cellProfile H).2.rotate
              ((profile_rotate_top (cellProfile H).2).trans hHT)).normalized := by
  have hpos : 0 < span F := by
    have hp := (cellProfile F).2.xi_pos 0
    rw [connected_profile_top hF] at hp
    exact_mod_cast hp
  have hspan : span F = span F - 1 + 1 := by omega
  have hFT : (cellProfile F).2.xi 0 = ((span F - 1 + 1 : ℕ) : ℤ) :=
    (connected_profile_top hF).trans (congrArg (fun k : ℕ => (k : ℤ)) hspan)
  have hHT : (cellProfile H).2.xi 0 = ((span F - 1 + 1 : ℕ) : ℤ) :=
    (connected_profile_top hH).trans (congrArg (fun k : ℕ => (k : ℤ))
      ((span_eq_of_cellSchur_eq hF hH hSchur).symm.trans hspan))
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hF, cellSchur_of_isConnectedSkew hH] using hSchur
  exact ⟨hFT, hHT, whole_global_normalized_sum (cellProfile F).2 (cellProfile H).2 hFT hHT hs⟩

end SkewRestorationBash
