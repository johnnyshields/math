/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CapMultiplicityPlaced
import SkewRestorationBash.Exit.ProperWeights
import SkewRestorationBash.Exit.BalancedOffsetCountsCap

/-!
# The numerator-over-determinant form of a cap log-gradient

The fixed-unit determinant of an actual cap, read in the original raws, is the principal minor of
the profile Jacobi--Trudi matrix on the indices below the cut.  That minor is a product of the
determinants of the interior blocks, each a connected skew Schur function and so a prime, and it
is weighted homogeneous for the weight \(h_j \mapsto j\).  So the cap log-gradient at an index
\(q \geq 1\) is the image of
\[
  \frac{\partial_q A \cdot B - A \cdot \partial_q B}{A B},
\]
with \(AB\) a product of primes that are selected and the numerator weighted homogeneous of the
weight of \(AB\) less \(q\).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open MvPolynomial
open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

section Weights

/-- A partial derivative of a weighted homogeneous polynomial is weighted homogeneous of the weight
less that of the variable, or is zero. -/
theorem pderiv_weighted_or_zero {σ : Type*} (wt : σ → ℕ) (φ : MvPolynomial σ ℚ)
    (i : σ) {m : ℕ} (hφ : IsWeightedHomogeneous wt φ m) :
    pderiv i φ = 0 ∨ (wt i ≤ m ∧ IsWeightedHomogeneous wt (pderiv i φ) (m - wt i)) := by
  by_cases h0 : pderiv i φ = 0
  · exact Or.inl h0
  right
  have hterm : ∀ s ∈ φ.support, 1 ≤ s i → wt i ≤ m ∧
      IsWeightedHomogeneous wt (monomial (s - Finsupp.single i 1) (φ.coeff s * (s i : ℚ)))
        (m - wt i) := by
    intro s hs hsi
    have hw : Finsupp.weight wt s = m := hφ (mem_support_iff.mp hs)
    have hle : Finsupp.single i 1 ≤ s := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hsi
      · simp [Ne.symm hj]
    have hsplit : Finsupp.weight wt s =
        Finsupp.weight wt (s - Finsupp.single i 1) + wt i := by
      conv_lhs => rw [← tsub_add_cancel_of_le hle]
      rw [map_add]
      simp [Finsupp.weight_apply]
    have hwi : wt i ≤ m := by omega
    refine ⟨hwi, ?_⟩
    by_cases hc : φ.coeff s * (s i : ℚ) = 0
    · rw [hc, monomial_zero]; exact isWeightedHomogeneous_zero _ _ _
    · exact isWeightedHomogeneous_monomial _ _ _ (by omega)
  have hsum : pderiv i φ = ∑ s ∈ φ.support, pderiv i (monomial s (φ.coeff s)) := by
    conv_lhs => rw [φ.as_sum]
    rw [map_sum]
  have hex : ∃ s ∈ φ.support, 1 ≤ s i := by
    by_contra hn
    push Not at hn
    apply h0
    rw [hsum]
    refine Finset.sum_eq_zero fun s hs => ?_
    have : s i = 0 := by have := hn s hs; omega
    simp [pderiv_monomial, this]
  obtain ⟨s, hs, hsi⟩ := hex
  refine ⟨(hterm s hs hsi).1, ?_⟩
  rw [hsum]
  refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  by_cases hsi : 1 ≤ s i
  · rw [pderiv_monomial]
    exact (hterm s hs hsi).2
  · have : s i = 0 := by omega
    rw [pderiv_monomial, this]
    simp only [Nat.cast_zero, mul_zero, monomial_zero]
    exact isWeightedHomogeneous_zero _ _ _

/-- The numerator of a logarithmic derivative of a quotient is weighted homogeneous of the weight
of the product less that of the variable. -/
theorem pderiv_cross_weighted {σ : Type*} (wt : σ → ℕ) (A B : MvPolynomial σ ℚ)
    (i : σ) {a b : ℕ} (hA : IsWeightedHomogeneous wt A a) (hB : IsWeightedHomogeneous wt B b) :
    IsWeightedHomogeneous wt (pderiv i A * B - A * pderiv i B) (a + b - wt i) := by
  have key : ∀ {C D : MvPolynomial σ ℚ} {c d : ℕ}, IsWeightedHomogeneous wt C c →
      IsWeightedHomogeneous wt D d →
      IsWeightedHomogeneous wt (pderiv i C * D) (c + d - wt i) := by
    intro C D c d hC hD
    rcases pderiv_weighted_or_zero wt C i hC with h | ⟨hle, h⟩
    · rw [h, zero_mul]; exact isWeightedHomogeneous_zero _ _ _
    · have := h.mul hD
      have e : c - wt i + d = c + d - wt i := by omega
      rwa [e] at this
  have h1 := key hA hB
  have h2 := key hB hA
  have h3 : IsWeightedHomogeneous wt (A * pderiv i B) (a + b - wt i) := by
    rw [mul_comm]
    have e : b + a - wt i = a + b - wt i := by omega
    rw [← e]; exact h2
  exact h1.sub h3

end Weights

section Minor

/-- **The principal minor below a cut is weighted homogeneous.** -/
theorem minor_weighted {n : ℕ} (P : CornerGluing.Profile n) (L : ℤ) :
    ∃ m : ℕ, IsWeightedHomogeneous rawWeight
      (((CornerGluing.jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc)).submatrix
        (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n) Subtype.val).det) m := by
  classical
  let e : Fin (Fintype.card {k : Fin n // P.xi k.succ < L}) ≃ {k : Fin n // P.xi k.succ < L} :=
    (Fintype.equivFin _).symm
  set a : Fin (Fintype.card {k : Fin n // P.xi k.succ < L}) → ℤ := fun i => P.xi (e i).val.succ
    with ha
  set b : Fin (Fintype.card {k : Fin n // P.xi k.succ < L}) → ℤ :=
    fun i => P.zeta (e i).val.castSucc with hb
  have hnn : 0 ≤ ∑ i, a i - ∑ i, b i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (P.zeta_le_xi_succ _)
  have hdet := Matrix.det_submatrix_equiv_self e
    ((CornerGluing.jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc)).submatrix
      (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n) Subtype.val)
  refine ⟨(∑ i, a i - ∑ i, b i).toNat, ?_⟩
  rw [← hdet]
  exact det_hh_weighted a b _ (Int.toNat_of_nonneg hnn)

/-- **The principal minor below a cut is a product of connected primes.** -/
theorem minor_prime_product {n : ℕ} (P : CornerGluing.Profile n) {L : ℤ}
    (hcut : ∀ k : Fin n, P.xi k.succ < L ↔ P.zeta k.castSucc < L) :
    ∃ (comps : Finset ℕ) (p : ℕ → SkewGluing.Lambda),
      (∀ C ∈ comps, Prime (p C) ∧ ∃ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D),
        CornerGluing.cellSchur D hD.1 = p C) ∧
      (((CornerGluing.jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc)).submatrix
        (Subtype.val : {k : Fin n // P.xi k.succ < L} → Fin n) Subtype.val).det) =
        ∏ C ∈ comps, p C := by
  classical
  rw [principal_det_final_segment P hcut]
  set S := (Finset.univ.filter fun k : Fin n => P.xi k.succ < L).image (interiorBlock P) with hS
  set f : ℕ → SkewGluing.Lambda := fun a =>
    ((CornerGluing.jtMatrix (fun i : Fin n => P.xi i.succ) (fun j => P.zeta j.castSucc)).toSquareBlock
      (interiorBlock P) a).det with hf
  refine ⟨S.filter fun a => f a ≠ 1, f, ?_, (Finset.prod_filter_ne_one (f := f) S).symm⟩
  intro C hC
  obtain ⟨hCS, hne⟩ := Finset.mem_filter.mp hC
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hCS
  rcases lt_or_eq_of_le (P.zeta_le_xi_succ i) with hlt | heq
  · have hD := interiorBlockCells_connected P i hlt
    have he : f (interiorBlock P i) =
        CornerGluing.cellSchur (interiorBlockCells P i) hD.1 := originalBlock_det_eq_cellSchur P i hlt
    refine ⟨?_, interiorBlockCells P i, hD, he.symm⟩
    rw [he]
    exact (CornerGluing.irreducible_cellSchur hD).prime
  · exact absurd (interior_empty_block_det P i heq.symm) hne

/-- **The determinant of an actual cap is the principal minor below the cut.** -/
theorem ofCut_capRational_eq_minor {X : SkewGluing.Diagram} {w : ℕ}
    (hc : HasPhysicalSquareCutBefore X (w + 1)) :
    capRational ((((OneTailActualCap.ofCut X w hc).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      (((CornerGluing.jtMatrix
        (fun i : Fin (cellProfile X).1 =>
          (SkewRibbonPeriod.toCornerProfile (cellProfile X).2).xi i.succ)
        (fun j => (SkewRibbonPeriod.toCornerProfile (cellProfile X).2).zeta j.castSucc)).submatrix
        (Subtype.val : {k : Fin (cellProfile X).1 //
          (SkewRibbonPeriod.toCornerProfile (cellProfile X).2).xi k.succ < ((w + 1 : ℕ) : ℤ)} →
            Fin (cellProfile X).1) Subtype.val).det) := by
  classical
  rw [ofCut_capRational_eq_lowerWeakCap_detA hc, lowerWeakCap_detA]
  let e : {k : Fin (cellProfile X).1 //
      (SkewRibbonPeriod.toCornerProfile (cellProfile X).2).xi k.succ < ((w + 1 : ℕ) : ℤ)} ≃
      (lowerCapSlots (profileProperCap (cellProfile X).2) (w + 1)) :=
    Equiv.subtypeEquivRight (fun k => by
      simp only [lowerCapSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1

end Minor

section Form

/-- The specialized log-gradient of two coherent polynomials is the image of the cross quotient of
their original-raw avatars. -/
theorem bias_log_gradient_cap_form {w : ℕ} (K L : MvPolynomial (Fin (w + 1)) ℤ)
    (hK0 : capRational K ≠ 0) (hL0 : capRational L ≠ 0) (q : Fin (w + 1)) (q' : ℕ+)
    (hq : q'.val = q.val) :
    biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w)) K L q =
      positiveRawEmbedding (originalMap
        (pderiv q' (capRational K) * capRational L - capRational K * pderiv q' (capRational L)) /
        originalMap (capRational K * capRational L)) := by
  have hev : ∀ P : MvPolynomial (Fin (w + 1)) ℤ,
      ordinaryPhysicalBiasEval (biasFixUnit w (pderiv q P)) =
        positiveRawEmbedding (originalMap (pderiv q' (capRational P))) := by
    intro P
    rw [fixUnit_pderiv P q q' hq, capRational, MvPolynomial.pderiv_map,
      physical_eval_eq_original]
  have hK1 : ordinaryPhysicalBiasEval (biasFixUnit w K) =
      positiveRawEmbedding (originalMap (capRational K)) := by
    rw [capRational, physical_eval_eq_original]
  have hL1 : ordinaryPhysicalBiasEval (biasFixUnit w L) =
      positiveRawEmbedding (originalMap (capRational L)) := by
    rw [capRational, physical_eval_eq_original]
  have hK2 : positiveRawEmbedding (originalMap (capRational K)) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).2 ((map_ne_zero_iff _ originalMap_injective).2 hK0)
  have hL2 : positiveRawEmbedding (originalMap (capRational L)) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).2 ((map_ne_zero_iff _ originalMap_injective).2 hL0)
  unfold biasLogGradient
  simp only [RingHom.comp_apply, hev, hK1, hL1]
  simp only [map_div₀, map_sub, map_mul]
  field_simp

/-- **The cap log-gradient is a numerator over a product of connected primes.**  For the actual
caps of two diagrams below a true cut, and an index \(q \geq 1\), the cap
log-gradient at \(q\) is the image of \(\mathrm{Num} / \det\), where \(\det\) is the product of the
two cap determinants, written as a product over the blocks of the two caps, each block a connected
skew Schur function that has a selected coordinate, \(\det\) is weighted homogeneous of weight
\(m\), and \(\mathrm{Num}\) is weighted homogeneous of weight \(m - q\), and is zero unless
\(q \leq m\). -/
theorem cap_log_gradient_form {w : ℕ} {H H' : SkewGluing.Diagram}
    (hd₀ : HasPhysicalSquareCutBefore H (w + 1))
    (hd₁ : HasPhysicalSquareCutBefore H' (w + 1)) (q : Fin (w + 1)) (hq : 0 < q.val) :
    ∃ (comps : Finset (ℕ ⊕ ℕ)) (p : ℕ ⊕ ℕ → SkewGluing.Lambda) (Num det : SkewGluing.Lambda)
      (m : ℕ),
      (∀ C ∈ comps, Prime (p C)) ∧ det = ∏ C ∈ comps, p C ∧
      (∀ C ∈ comps, ∃ (D : CornerGluing.Diagram) (hD : CornerGluing.IsConnectedSkew D)
        (_ : SelectedCoordinate D hD), CornerGluing.cellSchur D hD.1 = p C) ∧
      IsWeightedHomogeneous rawWeight det m ∧ IsWeightedHomogeneous rawWeight Num (m - q.val) ∧
      (Num ≠ 0 → q.val ≤ m) ∧
      capLogGradient (OneTailActualCap.ofCut H w hd₀).physicalBoard
        (OneTailActualCap.ofCut H' w hd₁).physicalBoard q =
        positiveRawEmbedding (originalMap Num / originalMap det) := by
  classical
  set K := (((OneTailActualCap.ofCut H w hd₀).physicalBoard).mapBy
    (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)).toBias.coherentDet with hK
  set L := (((OneTailActualCap.ofCut H' w hd₁).physicalBoard).mapBy
    (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)).toBias.coherentDet with hL
  have hK0 : capRational K ≠ 0 :=
    capRational_ne_zero (cap_fixUnit_ne_zero (OneTailActualCap.ofCut H w hd₀).physicalBoard)
  have hL0 : capRational L ≠ 0 :=
    capRational_ne_zero (cap_fixUnit_ne_zero (OneTailActualCap.ofCut H' w hd₁).physicalBoard)
  obtain ⟨cA, pA, hpA, hdA⟩ := minor_prime_product
    (SkewRibbonPeriod.toCornerProfile (cellProfile H).2) (physical_cut_xi_zeta hd₀)
  obtain ⟨cB, pB, hpB, hdB⟩ := minor_prime_product
    (SkewRibbonPeriod.toCornerProfile (cellProfile H').2) (physical_cut_xi_zeta hd₁)
  obtain ⟨mA, hmA⟩ := minor_weighted (SkewRibbonPeriod.toCornerProfile (cellProfile H).2)
    ((w + 1 : ℕ) : ℤ)
  obtain ⟨mB, hmB⟩ := minor_weighted (SkewRibbonPeriod.toCornerProfile (cellProfile H').2)
    ((w + 1 : ℕ) : ℤ)
  have eA : capRational K = ∏ C ∈ cA, pA C := by
    rw [hK, ofCut_capRational_eq_minor hd₀]; exact hdA
  have eB : capRational L = ∏ C ∈ cB, pB C := by
    rw [hL, ofCut_capRational_eq_minor hd₁]; exact hdB
  have wA : IsWeightedHomogeneous rawWeight (capRational K) mA := by
    rw [hK, ofCut_capRational_eq_minor hd₀]; exact hmA
  have wB : IsWeightedHomogeneous rawWeight (capRational L) mB := by
    rw [hL, ofCut_capRational_eq_minor hd₁]; exact hmB
  set q' : ℕ+ := ⟨q.val, hq⟩ with hq'
  have hwq : rawWeight q' = q.val := rfl
  have hcross := pderiv_cross_weighted rawWeight (capRational K) (capRational L) q' wA wB
  rw [hwq] at hcross
  refine ⟨cA.disjSum cB, Sum.elim pA pB,
    pderiv q' (capRational K) * capRational L - capRational K * pderiv q' (capRational L),
    capRational K * capRational L, mA + mB, ?_, ?_, ?_, wA.mul wB, hcross, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_disjSum.mp hC with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (hpA a ha).1
    · exact (hpB b hb).1
  · rw [Finset.prod_disjSum, eA, eB]; rfl
  · intro C hC
    rcases Finset.mem_disjSum.mp hC with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨_, D, hD, he⟩ := hpA a ha
      exact ⟨D, hD, (exists_selectedCoordinate hD).some, he⟩
    · obtain ⟨_, D, hD, he⟩ := hpB b hb
      exact ⟨D, hD, (exists_selectedCoordinate hD).some, he⟩
  · intro hne
    rcases pderiv_weighted_or_zero rawWeight (capRational K) q' wA with h | ⟨h, _⟩
    · rcases pderiv_weighted_or_zero rawWeight (capRational L) q' wB with h' | ⟨h', _⟩
      · exact absurd (by rw [h, h']; ring) hne
      · have : q.val ≤ mB := h'
        omega
    · have : q.val ≤ mA := h
      omega
  · exact bias_log_gradient_cap_form K L hK0 hL0 q q' rfl

end Form

end SkewRestorationBash
