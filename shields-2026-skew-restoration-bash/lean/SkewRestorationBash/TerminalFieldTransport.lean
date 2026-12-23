/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalMeasurement
import SkewCornerDescent.ResidueTranspose
import SkewCornerDescent.Matrix.SelectedCorePolynomialGradient
import SkewAreaInduction.AnchorEndpointFields

/-!
# Faithful affine terminal coordinates at the selected prime

The selected raws are independent over the fraction field of the omitted
raws. The residue also retains all surviving selected raws independently over
that same coefficient field. Only the map from the actual regular local ring
is used to pass to residue (`a20local:terminal-spectrum`).
-/

namespace SkewRestorationBash

open MvPolynomial CornerGluing SkewCornerDescent.Matrix
open scoped BigOperators

section Partition

variable {ι J σ : Type*}

private noncomputable def partitionChart (e : ι ⊕ J ≃ σ) :
    MvPolynomial σ ℚ ≃ₐ[ℚ] MvPolynomial ι (MvPolynomial J ℚ) :=
  (renameEquiv ℚ e.symm).trans (sumAlgEquiv ℚ ι J)

private theorem partitionChart_left (e : ι ⊕ J ≃ σ) (i : ι) :
    partitionChart e (X (e (.inl i))) = X i := by
  simp [partitionChart]

private theorem partitionChart_right (e : ι ⊕ J ≃ σ) (p : MvPolynomial J ℚ) :
    partitionChart e (rename (fun j => e (.inr j)) p) = C p := by
  have he : (partitionChart e).toRingHom.comp (rename (fun j => e (.inr j))).toRingHom =
      (C : MvPolynomial J ℚ →+* MvPolynomial ι (MvPolynomial J ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [partitionChart]
    · intro j
      simp [partitionChart]
  exact RingHom.congr_fun he p

private noncomputable def partitionOriginal (e : ι ⊕ J ≃ σ) :
    MvPolynomial J ℚ →+* FractionRing (MvPolynomial σ ℚ) :=
  (algebraMap _ _).comp (rename (fun j => e (.inr j))).toRingHom

private theorem partitionOriginal_injective (e : ι ⊕ J ≃ σ) :
    Function.Injective (partitionOriginal e) :=
  (IsFractionRing.injective _ _).comp
    (rename_injective _ (fun _ _ h => Sum.inr.inj (e.injective h)))

private noncomputable def partitionCoefficient (e : ι ⊕ J ≃ σ) :
    FractionRing (MvPolynomial J ℚ) →+* FractionRing (MvPolynomial σ ℚ) :=
  IsFractionRing.lift (partitionOriginal_injective e)

private noncomputable def partitionGenerator (e : ι ⊕ J ≃ σ) (i : ι) :
    FractionRing (MvPolynomial σ ℚ) :=
  algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) (X (e (.inl i)))

private noncomputable def partitionEval (e : ι ⊕ J ≃ σ) :
    MvPolynomial ι (FractionRing (MvPolynomial J ℚ)) →+*
      FractionRing (MvPolynomial σ ℚ) :=
  eval₂Hom (partitionCoefficient e) (partitionGenerator e)

@[simp]
private theorem partitionEval_C (e : ι ⊕ J ≃ σ) (a : FractionRing (MvPolynomial J ℚ)) :
    partitionEval e (C a) = partitionCoefficient e a :=
  eval₂Hom_C _ _ _

@[simp]
private theorem partitionEval_X (e : ι ⊕ J ≃ σ) (i : ι) :
    partitionEval e (X i) = partitionGenerator e i :=
  eval₂Hom_X' _ _ _

private noncomputable def partitionToPolynomials (e : ι ⊕ J ≃ σ) :
    MvPolynomial σ ℚ →+* MvPolynomial ι (FractionRing (MvPolynomial J ℚ)) :=
  (MvPolynomial.map (algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)))).comp
    (partitionChart e).toRingHom

private theorem partitionToPolynomials_injective (e : ι ⊕ J ≃ σ) :
    Function.Injective (partitionToPolynomials e) :=
  (MvPolynomial.map_injective _ (IsFractionRing.injective _ _)).comp (partitionChart e).injective

private abbrev PartitionPolynomials (ι J : Type*) :=
  MvPolynomial ι (FractionRing (MvPolynomial J ℚ))

private noncomputable def partitionToFraction (e : ι ⊕ J ≃ σ) :
    MvPolynomial σ ℚ →+* FractionRing (PartitionPolynomials ι J) :=
  (algebraMap (PartitionPolynomials ι J) (FractionRing (PartitionPolynomials ι J))).comp
    (partitionToPolynomials e)

private theorem partitionToFraction_injective (e : ι ⊕ J ≃ σ) :
    Function.Injective (partitionToFraction e) :=
  (IsFractionRing.injective (PartitionPolynomials ι J)
    (FractionRing (PartitionPolynomials ι J))).comp (partitionToPolynomials_injective e)

private noncomputable def partitionField (e : ι ⊕ J ≃ σ) :
    FractionRing (MvPolynomial σ ℚ) →+* FractionRing (PartitionPolynomials ι J) :=
  IsFractionRing.lift (partitionToFraction_injective e)

private theorem partitionField_original (e : ι ⊕ J ≃ σ) (p : MvPolynomial σ ℚ) :
    partitionField e (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) p) =
      algebraMap (PartitionPolynomials ι J) (FractionRing (PartitionPolynomials ι J))
        (partitionToPolynomials e p) :=
  IsFractionRing.lift_algebraMap (partitionToFraction_injective e) p

private theorem partitionField_coefficient (e : ι ⊕ J ≃ σ) :
    (partitionField e).comp (partitionCoefficient e) =
      (algebraMap (MvPolynomial ι (FractionRing (MvPolynomial J ℚ)))
        (FractionRing (MvPolynomial ι (FractionRing (MvPolynomial J ℚ))))).comp C := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial J ℚ)
  intro p
  change partitionField e (partitionCoefficient e (algebraMap _ _ p)) =
    algebraMap (PartitionPolynomials ι J) (FractionRing (PartitionPolynomials ι J))
      (C (algebraMap (MvPolynomial J ℚ) (FractionRing (MvPolynomial J ℚ)) p))
  rw [show partitionCoefficient e (algebraMap _ _ p) = partitionOriginal e p from
    IsFractionRing.lift_algebraMap (partitionOriginal_injective e) p]
  change partitionField e (algebraMap _ _ (rename (fun j => e (.inr j)) p)) = _
  rw [partitionField_original]
  simp [partitionToPolynomials, partitionChart_right]

private theorem partitionEval_injective (e : ι ⊕ J ≃ σ) :
    Function.Injective (partitionEval e) := by
  have he : (partitionField e).comp (partitionEval e) =
      algebraMap (MvPolynomial ι (FractionRing (MvPolynomial J ℚ)))
        (FractionRing (MvPolynomial ι (FractionRing (MvPolynomial J ℚ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, partitionEval_C]
      exact RingHom.congr_fun (partitionField_coefficient e) a
    · intro i
      simp only [RingHom.comp_apply, partitionEval_X, partitionGenerator, partitionField_original]
      simp [partitionToPolynomials, partitionChart_left]
  intro p q h
  apply IsFractionRing.injective _ (FractionRing (MvPolynomial ι (FractionRing (MvPolynomial J ℚ))))
  rw [← he]
  exact congrArg (partitionField e) h

end Partition

section ActualCoordinates

variable {ι : Type*} (s : ι ↪ ℕ+)

/-- Exactly the original raw generators outside the selected physical block. -/
abbrev TerminalRawComplement := {j : ℕ+ // j ∉ Set.range s}

/-- The selected raws are genuinely variables over this field. -/
abbrev TerminalCoefficientField := FractionRing (MvPolynomial (TerminalRawComplement s) ℚ)

private noncomputable def terminalPartition : ι ⊕ TerminalRawComplement s ≃ ℕ+ := by
  classical
  refine Equiv.ofBijective (Sum.elim s Subtype.val) ⟨?_, ?_⟩
  · intro a b h
    rcases a with i | j <;> rcases b with k | l
    · exact congrArg Sum.inl (s.injective h)
    · exact (l.property ⟨i, h⟩).elim
    · exact (j.property ⟨k, h.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro j
    by_cases hj : j ∈ Set.range s
    · obtain ⟨i, rfl⟩ := hj
      exact ⟨.inl i, rfl⟩
    · exact ⟨.inr ⟨j, hj⟩, rfl⟩

/-- Evaluation in the full actual field, with each selected raw used once. -/
noncomputable def terminalOriginalEval :
    MvPolynomial ι (TerminalCoefficientField s) →+* actualField :=
  partitionEval (terminalPartition s)

/-- The actual selected positive letters remain algebraically independent over
all genuinely omitted letters, including omitted letters above the window. -/
theorem terminal_original_eval_injective : Function.Injective (terminalOriginalEval s) :=
  partitionEval_injective (terminalPartition s)

@[simp]
theorem terminal_original_eval_X (i : ι) :
    terminalOriginalEval s (X i) = originalMap (X (s i)) :=
  partitionEval_X (terminalPartition s) i

/-- An omitted physical letter is a coefficient-field element, not a selected
symbol. Evaluation gives its original raw without a change of index. -/
theorem terminal_original_eval_complement (j : TerminalRawComplement s) :
    terminalOriginalEval s (C (algebraMap (MvPolynomial (TerminalRawComplement s) ℚ)
      (TerminalCoefficientField s) (X j))) = originalMap (X j.val) := by
  unfold terminalOriginalEval
  rw [partitionEval_C]
  rw [show partitionCoefficient (terminalPartition s) (algebraMap _ _ (X j)) =
    partitionOriginal (terminalPartition s) (X j) from
    IsFractionRing.lift_algebraMap (partitionOriginal_injective (terminalPartition s)) _]
  simp [partitionOriginal, terminalPartition]
  rfl

/-- Any original polynomial supported outside the window is an actual
constant in the selected polynomial ring. -/
theorem terminal_original_eval_supported_constant (p : Lambda)
    (hp : ∀ j ∈ p.vars, j ∉ Set.range s) :
    ∃ a : TerminalCoefficientField s, terminalOriginalEval s (C a) = originalMap p := by
  have hs : p ∈ supported ℚ {j : ℕ+ | j ∉ Set.range s} := mem_supported.mpr hp
  rw [supported_eq_range_rename, AlgHom.mem_range] at hs
  obtain ⟨v, hv⟩ := hs
  let q : MvPolynomial (TerminalRawComplement s) ℚ := v
  change rename (Subtype.val : TerminalRawComplement s → ℕ+) q = p at hv
  refine ⟨algebraMap (MvPolynomial (TerminalRawComplement s) ℚ) (TerminalCoefficientField s) q, ?_⟩
  rw [← hv]
  unfold terminalOriginalEval
  rw [partitionEval_C]
  exact IsFractionRing.lift_algebraMap (partitionOriginal_injective (terminalPartition s)) q

/-- A quotient with a genuine supported denominator also has a constant
representative, with that denominator nonzero in the coefficient field. -/
theorem terminal_original_eval_supported_fraction (p q : Lambda)
    (hp : ∀ j ∈ p.vars, j ∉ Set.range s) (hq : ∀ j ∈ q.vars, j ∉ Set.range s) (hq₀ : q ≠ 0) :
    ∃ a b : TerminalCoefficientField s, b ≠ 0 ∧
      terminalOriginalEval s (C a) = originalMap p ∧
      terminalOriginalEval s (C b) = originalMap q ∧
      terminalOriginalEval s (C (a / b)) = originalMap p / originalMap q := by
  obtain ⟨a, ha⟩ := terminal_original_eval_supported_constant s p hp
  obtain ⟨b, hb⟩ := terminal_original_eval_supported_constant s q hq
  have hb₀ : b ≠ 0 := by
    intro hz
    rw [hz, map_zero, map_zero] at hb
    exact hq₀ (originalMap_injective (hb.symm.trans (map_zero _).symm))
  refine ⟨a, b, hb₀, ha, hb, ?_⟩
  have h := map_div₀ ((terminalOriginalEval s).comp C) a b
  simpa only [RingHom.comp_apply, ha, hb] using h

private def terminalSurvivingPartitionFun (last : ι) (N : ℕ+) (ht : N = s last) :
    {i : ι // i ≠ last} ⊕ TerminalRawComplement s → {j : ℕ+ // j ≠ N}
  | .inl i => ⟨s i.val, fun h => i.property (s.injective (h.trans ht))⟩
  | .inr j => ⟨j.val, fun h => j.property ⟨last, ht.symm.trans h.symm⟩⟩

private noncomputable def terminalSurvivingPartition (last : ι) (N : ℕ+) (ht : N = s last) :
    {i : ι // i ≠ last} ⊕ TerminalRawComplement s ≃ {j : ℕ+ // j ≠ N} := by
  classical
  refine Equiv.ofBijective (terminalSurvivingPartitionFun s last N ht) ⟨?_, ?_⟩
  · intro a b h
    have e := congrArg Subtype.val h
    rcases a with i | j <;> rcases b with k | l
    · exact congrArg Sum.inl (Subtype.ext (s.injective e))
    · exact (l.property ⟨i.val, e⟩).elim
    · exact (j.property ⟨k.val, e.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  · intro j
    by_cases hj : j.val ∈ Set.range s
    · obtain ⟨i, hi⟩ := hj
      have hne : i ≠ last := fun he => j.property (hi.symm.trans ((congrArg s he).trans ht.symm))
      exact ⟨.inl ⟨i, hne⟩, Subtype.ext hi⟩
    · exact ⟨.inr ⟨j.val, hj⟩, Subtype.ext rfl⟩

/-- Absolute offsets `q, …, q+w` of the genuine terminal window. -/
def terminalRawWindow (q w : ℕ) (hq : 0 < q) : Fin (w + 1) ↪ ℕ+ where
  toFun i := ⟨q + i.val, by omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg PNat.val h
    change q + i.val = q + j.val at he
    omega

@[simp]
theorem terminalRawWindow_last (q w : ℕ) (hq : 0 < q) :
    ((terminalRawWindow q w hq (Fin.last w) : ℕ+) : ℕ) = q + w :=
  rfl

private theorem terminalRawWindow_complement {q w : ℕ} (hq : 0 < q) (k : ℕ+)
    (hk : ¬ (q ≤ (k : ℕ) ∧ (k : ℕ) ≤ q + w)) :
    k ∉ Set.range (terminalRawWindow q w hq) := by
  rintro ⟨i, hi⟩
  have hh : q + i.val = (k : ℕ) := congrArg PNat.val hi
  have := i.isLt
  exact hk ⟨by omega, by omega⟩

/-- The actual nonselected raw sequence for the terminal measurement. The
zeroth raw is the fixed unit, and selected positive slots are replaced. -/
noncomputable def terminalRawBase (q w : ℕ) (hq : 0 < q) (k : ℕ) :
    TerminalCoefficientField (terminalRawWindow q w hq) :=
  if hk : 0 < k then
    if hw : q ≤ k ∧ k ≤ q + w then 0 else
      algebraMap (MvPolynomial (TerminalRawComplement (terminalRawWindow q w hq)) ℚ)
        (TerminalCoefficientField (terminalRawWindow q w hq))
        (X ⟨⟨k, hk⟩, terminalRawWindow_complement hq ⟨k, hk⟩ hw⟩)
  else 1

/-- Evaluating the measured physical raw sequence in the original field gives
the actual original raw sequence at every index, including zero. -/
theorem terminal_selected_raw_eval_actual (q w : ℕ) (hq : 0 < q) (k : ℕ) :
    terminalOriginalEval (terminalRawWindow q w hq)
      (selectedTerminalRaws q w (terminalRawBase q w hq) k) =
        originalMap (hPos k) := by
  by_cases hw : q ≤ k ∧ k ≤ q + w
  · let i : Fin (w + 1) := ⟨k - q, by omega⟩
    have hi : q + i.val = k := by dsimp only [i]; omega
    rw [← hi, selected_terminal_raw_at, terminal_original_eval_X]
    exact congrArg originalMap (hPos_pnat (terminalRawWindow q w hq i)).symm
  · have hn (i : Fin (w + 1)) : k ≠ q + i.val := by
      intro h
      have := i.isLt
      exact hw ⟨by omega, by omega⟩
    unfold selectedTerminalRaws fixedTerminalRaws
    rw [ite_eq_right hw]
    simp only [hn, ite_false, Finset.sum_const_zero, add_zero]
    by_cases hk : 0 < k
    · unfold terminalRawBase
      rw [dite_eq_left hk, dite_eq_right hw, terminal_original_eval_complement]
      exact congrArg originalMap (hPos_pnat (⟨k, hk⟩ : ℕ+)).symm
    · have hzero : k = 0 := by omega
      subst k
      simp [terminalRawBase, hPos_zero]

end ActualCoordinates

section RegularEvaluation

variable {ι : Type*} (s : ι ↪ ℕ+) {D : Diagram} {hD : IsConnectedSkew D}
variable (c : SelectedCoordinate D hD) (last : ι) (ht : c.top = s last)

private abbrev ComplementPolynomial := MvPolynomial (TerminalRawComplement s) ℚ

private noncomputable def regularComplementPolynomial :
    ComplementPolynomial s →+* c.RegularRing :=
  (algebraMap Lambda c.RegularRing).comp
    (rename (Subtype.val : TerminalRawComplement s → ℕ+)).toRingHom

private theorem regularComplementPolynomial_residue (p : ComplementPolynomial s) :
    c.regularResidue (regularComplementPolynomial s c p) =
      partitionOriginal (terminalSurvivingPartition s last c.top ht) p := by
  rw [show regularComplementPolynomial s c p = algebraMap Lambda c.RegularRing
    (rename (Subtype.val : TerminalRawComplement s → ℕ+) p) from rfl,
    c.regularResidue_polynomial]
  let j : TerminalRawComplement s → {j : ℕ+ // j ≠ c.top} :=
    fun k => terminalSurvivingPartition s last c.top ht (.inr k)
  have he : rename (Subtype.val : TerminalRawComplement s → ℕ+) p =
      rename (Subtype.val : {j : ℕ+ // j ≠ c.top} → ℕ+) (rename j p) :=
    (rename_rename j (Subtype.val : {j : ℕ+ // j ≠ c.top} → ℕ+) p).symm
  rw [he]
  exact c.residueMap_otherPolynomial (rename j p)

include ht in
private theorem regularComplementPolynomial_units
    (p : nonZeroDivisors (ComplementPolynomial s)) :
    IsUnit (regularComplementPolynomial s c p) := by
  let _ : c.selectedIdeal.IsPrime := c.selectedIdeal_isPrime
  have hp : (p : ComplementPolynomial s) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p.property
  let u : Lambda := rename (Subtype.val : TerminalRawComplement s → ℕ+) (p : ComplementPolynomial s)
  have hu : u ∈ c.selectedIdeal.primeCompl := by
    change u ∉ c.selectedIdeal
    intro hz
    have he : c.residueMap u = 0 := RingHom.mem_ker.mp hz
    have hr := regularComplementPolynomial_residue s c last ht (p : ComplementPolynomial s)
    change c.regularResidue (algebraMap Lambda c.RegularRing u) = _ at hr
    rw [c.regularResidue_polynomial, he] at hr
    exact hp ((partitionOriginal_injective (terminalSurvivingPartition s last c.top ht))
      (hr.symm.trans (map_zero _).symm))
  exact IsLocalization.map_units c.RegularRing (⟨u, hu⟩ : c.selectedIdeal.primeCompl)

private noncomputable def terminalRegularCoefficient :
    TerminalCoefficientField s →+* c.RegularRing :=
  IsLocalization.lift (regularComplementPolynomial_units s c last ht)

private theorem terminal_regular_coefficient_algebraMap (p : ComplementPolynomial s) :
    terminalRegularCoefficient s c last ht (algebraMap _ _ p) = regularComplementPolynomial s c p :=
  IsLocalization.lift_eq _ p

/-- All selected original letters are regular at the anchor prime. A rational
constant in omitted letters is also regular, because its original nonzero
denominator has nonzero residue in the surviving partition. -/
noncomputable def terminalRegularEval :
    MvPolynomial ι (TerminalCoefficientField s) →+* c.RegularRing :=
  eval₂Hom (terminalRegularCoefficient s c last ht)
    (fun i => algebraMap Lambda c.RegularRing (X (s i)))

private theorem terminalRegularEval_C (a : TerminalCoefficientField s) :
    terminalRegularEval s c last ht (C a) = terminalRegularCoefficient s c last ht a :=
  eval₂Hom_C (terminalRegularCoefficient s c last ht)
    (fun i : ι => algebraMap Lambda c.RegularRing (X (s i))) a

private theorem terminalRegularEval_X (i : ι) :
    terminalRegularEval s c last ht (X i) = algebraMap Lambda c.RegularRing (X (s i)) :=
  eval₂Hom_X' (terminalRegularCoefficient s c last ht)
    (fun i : ι => algebraMap Lambda c.RegularRing (X (s i))) i

private theorem terminal_regular_coefficient_original :
    c.regularEmbedding.comp (terminalRegularCoefficient s c last ht) =
      partitionCoefficient (terminalPartition s) := by
  apply IsFractionRing.ringHom_ext (A := ComplementPolynomial s)
  intro p
  change c.regularEmbedding (terminalRegularCoefficient s c last ht (algebraMap _ _ p)) =
    partitionCoefficient (terminalPartition s) (algebraMap _ _ p)
  rw [terminal_regular_coefficient_algebraMap]
  change c.regularEmbedding (algebraMap Lambda c.RegularRing
    (rename (Subtype.val : TerminalRawComplement s → ℕ+) p)) = _
  rw [c.regularEmbedding_polynomial]
  exact (IsFractionRing.lift_algebraMap (partitionOriginal_injective (terminalPartition s)) p).symm

/-- The constructed local polynomial map agrees with the original full-field
evaluation on its entire domain. This does not specialize the full field. -/
theorem terminal_regular_eval_original :
    c.regularEmbedding.comp (terminalRegularEval s c last ht) = terminalOriginalEval s := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, terminalRegularEval_C, terminalOriginalEval, partitionEval_C]
    exact RingHom.congr_fun (terminal_regular_coefficient_original s c last ht) a
  · intro i
    simp only [RingHom.comp_apply, terminalRegularEval_X, c.regularEmbedding_polynomial,
      terminal_original_eval_X]

private theorem terminal_regular_coefficient_residue :
    c.regularResidue.comp (terminalRegularCoefficient s c last ht) =
      partitionCoefficient (terminalSurvivingPartition s last c.top ht) := by
  apply IsFractionRing.ringHom_ext (A := ComplementPolynomial s)
  intro p
  change c.regularResidue (terminalRegularCoefficient s c last ht (algebraMap _ _ p)) =
    partitionCoefficient (terminalSurvivingPartition s last c.top ht) (algebraMap _ _ p)
  rw [terminal_regular_coefficient_algebraMap, regularComplementPolynomial_residue s c last ht]
  exact (IsFractionRing.lift_algebraMap
    (partitionOriginal_injective (terminalSurvivingPartition s last c.top ht)) p).symm

private theorem terminal_regular_eval_surviving :
    (c.regularResidue.comp (terminalRegularEval s c last ht)).comp
        (rename (Subtype.val : {i : ι // i ≠ last} → ι)).toRingHom =
      partitionEval (terminalSurvivingPartition s last c.top ht) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C,
      terminalRegularEval_C, partitionEval_C]
    exact RingHom.congr_fun (terminal_regular_coefficient_residue s c last ht) a
  · intro i
    have he : s i.val ≠ c.top := fun h => i.property (s.injective (h.trans ht))
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X,
      terminalRegularEval_X, c.regularResidue_polynomial, c.residueMap_other _ he,
      partitionEval_X, partitionGenerator]
    rfl

/-- After setting the actual anchor prime to zero, the other selected
variables still admit faithful polynomial evaluation over the omitted field. -/
theorem terminal_regular_residue_surviving_injective :
    Function.Injective ((c.regularResidue.comp (terminalRegularEval s c last ht)).comp
      (rename (Subtype.val : {i : ι // i ≠ last} → ι)).toRingHom) := by
  rw [terminal_regular_eval_surviving]
  exact partitionEval_injective (terminalSurvivingPartition s last c.top ht)

end RegularEvaluation

section AffineQuotient

variable {ι K : Type*} [Fintype ι] [Field K]

private theorem terminalLinearForm_split [DecidableEq ι] (r : ι → K) (last : ι) :
    terminalLinearForm r =
      rename (Subtype.val : {i : ι // i ≠ last} → ι)
        (terminalLinearForm (fun i : {i : ι // i ≠ last} => r i.val)) +
      C (r last) * X last := by
  classical
  simp only [terminalLinearForm, map_sum, map_mul, rename_C, rename_X]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
  congr 1
  exact Finset.sum_subtype _ (fun i => by simp) _

variable (s : ι ↪ ℕ+) {D : Diagram} {hD : IsConnectedSkew D}
variable (c : SelectedCoordinate D hD) (last : ι) (ht : c.top = s last)

include ht in
/-- An affine polynomial whose actual regular residue is zero is a multiple of
the monic affine equation for the actual prime. Subtracting its last coefficient
times that equation leaves a polynomial in the surviving selected variables,
where the proved evaluation is injective. -/
theorem terminal_affine_dvd_of_regular_residue
    (a b : TerminalCoefficientField s) (ρ r : ι → TerminalCoefficientField s)
    (hmonic : ρ last = 1)
    (ha : c.regularResidue (terminalRegularEval s c last ht (C a + terminalLinearForm ρ)) = 0)
    (hb : c.regularResidue (terminalRegularEval s c last ht (C b + terminalLinearForm r)) = 0) :
    C a + terminalLinearForm ρ ∣ C b + terminalLinearForm r := by
  classical
  let p := C a + terminalLinearForm ρ
  let q := C b + terminalLinearForm r
  let e := c.regularResidue.comp (terminalRegularEval s c last ht)
  let t := (rename (Subtype.val : {i : ι // i ≠ last} → ι) :
    MvPolynomial {i : ι // i ≠ last} (TerminalCoefficientField s) →ₐ[TerminalCoefficientField s]
      MvPolynomial ι (TerminalCoefficientField s)).toRingHom
  let p₀ := C a + terminalLinearForm (fun i : {i : ι // i ≠ last} => ρ i.val)
  let q₀ := C b + terminalLinearForm (fun i : {i : ι // i ≠ last} => r i.val)
  have hp : p = t p₀ + X last := by
    dsimp only [p, t, p₀]
    simp only [terminalLinearForm_split ρ last, hmonic, map_one, one_mul, map_add,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, add_assoc]
  have hq : q = t q₀ + C (r last) * X last := by
    dsimp only [q, t, q₀]
    simp only [terminalLinearForm_split r last, map_add, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, rename_C, add_assoc]
  have hbnd : q - C (r last) * p = t (q₀ - C (r last) * p₀) := by
    rw [hp, hq, map_sub, map_mul]
    have he : t (C (r last)) = C (r last) := rename_C _ _
    rw [he]
    ring
  have hz : (e.comp t) (q₀ - C (r last) * p₀) = 0 := by
    change e (t (q₀ - C (r last) * p₀)) = 0
    rw [← hbnd, map_sub, map_mul,
      show e p = 0 from ha, show e q = 0 from hb, mul_zero, sub_zero]
  have e₀ : q₀ - C (r last) * p₀ = 0 :=
    terminal_regular_residue_surviving_injective s c last ht (hz.trans (map_zero _).symm)
  refine ⟨C (r last), ?_⟩
  rw [e₀, map_zero] at hbnd
  exact (sub_eq_zero.mp hbnd).trans (mul_comm _ _)

include ht in
/-- Transfer an original cap-product congruence in the true anchor local ring
to the measured affine polynomial ring. `x` and `y` are the actual lifts in
either cap match. The anchor comparison uses its actual top cofactor, which
has nonzero residue by the selected-coordinate theorem. -/
theorem terminal_affine_dvd_of_original_congruence
    (a b : TerminalCoefficientField s) (ρ r : ι → TerminalCoefficientField s)
    (hmonic : ρ last = 1)
    (hnormal : originalMap (cellSchur D hD.1) =
      originalMap c.coefficient * terminalOriginalEval s (C a + terminalLinearForm ρ))
    (x y : c.RegularRing)
    (hsymbol : c.regularEmbedding (x - y) = terminalOriginalEval s (C b + terminalLinearForm r))
    (hcong : algebraMap Lambda c.RegularRing (cellSchur D hD.1) ∣ x - y) :
    C a + terminalLinearForm ρ ∣ C b + terminalLinearForm r := by
  let R := terminalRegularEval s c last ht
  let f := C a + terminalLinearForm ρ
  let g := C b + terminalLinearForm r
  have hR (v : MvPolynomial ι (TerminalCoefficientField s)) :
      c.regularEmbedding (R v) = terminalOriginalEval s v :=
    RingHom.congr_fun (terminal_regular_eval_original s c last ht) v
  have hf : algebraMap Lambda c.RegularRing (cellSchur D hD.1) =
      algebraMap Lambda c.RegularRing c.coefficient * R f := by
    apply c.regularEmbedding_injective
    rw [map_mul, c.regularEmbedding_polynomial, c.regularEmbedding_polynomial, hR]
    exact hnormal
  have hprime : c.residueMap (cellSchur D hD.1) = 0 :=
    (c.residueMap_eq_zero_iff _).mpr dvd_rfl
  have ha : c.regularResidue (R f) = 0 := by
    have hh := congrArg c.regularResidue hf
    rw [c.regularResidue_polynomial, map_mul, c.regularResidue_polynomial, hprime] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left
      ((c.residueMap_ne_zero_iff c.coefficient).mpr c.not_dvd_coefficient)
  have hxy : x - y = R g :=
    c.regularEmbedding_injective (hsymbol.trans (hR g).symm)
  obtain ⟨v, hv⟩ := hcong
  have hb : c.regularResidue (R g) = 0 := by
    rw [← hxy, hv, map_mul, c.regularResidue_polynomial, hprime, zero_mul]
  exact terminal_affine_dvd_of_regular_residue s c last ht a b ρ r hmonic ha hb

include ht in
/-- The one-coefficient transport preserves the actual cap match. In either
order the input consists of literal local-ring congruences and the corresponding
affine coefficient identities in the original field. No comparison of
different matchings is made. -/
theorem terminal_cap_order_affine_dvd
    (a : TerminalCoefficientField s) (ρ : ι → TerminalCoefficientField s)
    (hmonic : ρ last = 1)
    (hnormal : originalMap (cellSchur D hD.1) =
      originalMap c.coefficient * terminalOriginalEval s (C a + terminalLinearForm ρ))
    {J : Type*} (x y z : J → c.RegularRing)
    (b d : J → TerminalCoefficientField s) (r u : J → ι → TerminalCoefficientField s)
    (h : (∀ i, (algebraMap Lambda c.RegularRing (cellSchur D hD.1) ∣ x i - y i) ∧
          c.regularEmbedding (x i - y i) =
            terminalOriginalEval s (C (b i) + terminalLinearForm (r i))) ∨
      (∀ i, (algebraMap Lambda c.RegularRing (cellSchur D hD.1) ∣ x i - z i) ∧
          c.regularEmbedding (x i - z i) =
            terminalOriginalEval s (C (d i) + terminalLinearForm (u i)))) :
    (∀ i, C a + terminalLinearForm ρ ∣ C (b i) + terminalLinearForm (r i)) ∨
      (∀ i, C a + terminalLinearForm ρ ∣ C (d i) + terminalLinearForm (u i)) := by
  rcases h with ho | hc
  · exact Or.inl (fun i => terminal_affine_dvd_of_original_congruence s c last ht
      a (b i) ρ (r i) hmonic hnormal (x i) (y i) (ho i).2 (ho i).1)
  · exact Or.inr (fun i => terminal_affine_dvd_of_original_congruence s c last ht
      a (d i) ρ (u i) hmonic hnormal (x i) (z i) (hc i).2 (hc i).1)

end AffineQuotient

section PhysicalReceipts

open SkewAreaInduction SkewCoframeRigidity.Coframe

variable {ι : Type*} (s : ι ↪ ℕ+)

/-- Evaluation transports every contribution to the measured coefficient, with
its actual absolute index. -/
theorem terminal_original_eval_convolution
    (a b : ℕ → MvPolynomial ι (TerminalCoefficientField s)) (k : ℕ) :
    terminalOriginalEval s (Shields.convCoeff a b k) =
      Shields.convCoeff (terminalOriginalEval s ∘ a) (terminalOriginalEval s ∘ b) k := by
  simp only [Shields.convCoeff, map_sum, map_mul, Function.comp_apply]

/-- Two complete selected coframe readings give the coefficient of the
physical product through the earned bound. -/
theorem terminal_original_eval_product_coeff
    (a b : ℕ → MvPolynomial ι (TerminalCoefficientField s))
    (A B : Polynomial actualField) (k : ℕ)
    (ha : ∀ j ≤ k, terminalOriginalEval s (a j) = A.coeff j)
    (hb : ∀ j ≤ k, terminalOriginalEval s (b j) = B.coeff j) :
    terminalOriginalEval s (Shields.convCoeff a b k) = (A * B).coeff k := by
  rw [terminal_original_eval_convolution, mul_comm A B, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Shields.convCoeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Finset.mem_range_succ_iff.mp hj
  simp only [Function.comp_apply, ha _ (Nat.sub_le _ _), hb _ hj', mul_comm]

/-- Read a physical difference of the actual local-ring lifts in its
selected affine coordinates. The two products may come from either
matching, but each uses its own two complete physical coframes. -/
theorem terminal_cap_product_lift_symbol {D : Diagram} {hD : IsConnectedSkew D}
    (c : SelectedCoordinate D hD)
    (X₀ X₁ : Polynomial c.RegularRing) (A₀ B₀ A₁ B₁ : Polynomial actualField)
    (a₀ b₀ a₁ b₁ : ℕ → MvPolynomial ι (TerminalCoefficientField s)) (k : ℕ)
    (hX₀ : (X₀.map c.regularEmbedding).coeff k = (A₀ * B₀).coeff k)
    (hX₁ : (X₁.map c.regularEmbedding).coeff k = (A₁ * B₁).coeff k)
    (ha₀ : ∀ j ≤ k, terminalOriginalEval s (a₀ j) = A₀.coeff j)
    (hb₀ : ∀ j ≤ k, terminalOriginalEval s (b₀ j) = B₀.coeff j)
    (ha₁ : ∀ j ≤ k, terminalOriginalEval s (a₁ j) = A₁.coeff j)
    (hb₁ : ∀ j ≤ k, terminalOriginalEval s (b₁ j) = B₁.coeff j) :
    c.regularEmbedding (X₀.coeff k - X₁.coeff k) =
      terminalOriginalEval s (Shields.convCoeff a₀ b₀ k - Shields.convCoeff a₁ b₁ k) := by
  rw [map_sub, map_sub, terminal_original_eval_product_coeff s a₀ b₀ A₀ B₀ k ha₀ hb₀,
    terminal_original_eval_product_coeff s a₁ b₁ A₁ B₁ k ha₁ hb₁,
    ← hX₀, ← hX₁, Polynomial.coeff_map, Polynomial.coeff_map]

/-- The physical anchor's monic top quotient supplies the normalized
affine equation at the actual selected prime. The signed corner comes from
its own profile and is identified with the actual selected cofactor by the
top derivative. The symbolic coframe can have any earlier low forest. -/
theorem terminal_anchor_normal_form_of_coframe
    {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)
    {n : ℕ} (P : Profile n) (v : ℤ × ℤ) (hP : D = translate v P.cells)
    (q w : ℕ) (hq : 0 < q) (ht : (c.top : ℕ) = q + w)
    (a : TerminalCoefficientField (terminalRawWindow q w hq))
    (ρ : Fin (w + 1) → TerminalCoefficientField (terminalRawWindow q w hq))
    (A : ℕ → MvPolynomial (Fin (w + 1)) (TerminalCoefficientField (terminalRawWindow q w hq)))
    (hA : ∀ j ≤ q + w, terminalOriginalEval (terminalRawWindow q w hq) (A j) =
      (cellPhysicalCoframe P.cells).coeff j)
    (hform : Shields.convCoeff (selectedTerminalRaws q w (terminalRawBase q w hq)) A (q + w) =
      C a + terminalLinearForm ρ) :
    originalMap (cellSchur D hD.1) =
      originalMap c.coefficient * terminalOriginalEval (terminalRawWindow q w hq)
        (C a + terminalLinearForm ρ) := by
  let V : SkewGluing.Profile n := ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩
  let B := profileBetaDiagram V
  let M : Matrix (Fin n) (Fin n) Lambda :=
    Matrix.of fun i j => hh (P.xi i.succ - P.zeta j.castSucc)
  have hSchur := cellSchur_eq_profile hD P v hP
  have hTopP : c.top = P.topVar := by
    apply PNat.coe_injective
    rw [c.span_eq, hP, span_translate, P.span_cells_eq_topVar]
  have hSpanB : SkewCoframeRigidity.Coframe.span B = q + w := by
    change (P.xi 0 - P.zeta (Fin.last n)).toNat = q + w
    rw [P.zeta_last, sub_zero, ← P.topVar_coe, Int.toNat_natCast, ← hTopP, ht]
  have hCoef : c.coefficient =
      (-1 : Lambda) ^ n * cellSchur (diagramInterior P.cells) P.isSkew_cells.interior := by
    rw [← c.selected_prime_top_partial, hTopP, hSchur]
    exact P.pderiv_schur_eq_interiorSchur
  have hPhys : properMatrixOf physicalCoframeLetters B = originalMap.mapMatrix M := by
    ext i j : 1
    change letterOf physicalCoframeLetters (P.xi i.succ - P.zeta j.castSucc) =
      originalMap (hh (P.xi i.succ - P.zeta j.castSucc))
    exact letterOf_physical _
  have hDet : (properMatrixOf physicalCoframeLetters B).det ≠ 0 := by
    rw [hPhys, ← RingHom.map_det]
    exact (map_ne_zero_iff _ originalMap_injective).mpr P.minor_ne_zero
  have hCorner : cornerOf physicalCoframeLetters B = originalMap c.coefficient := by
    rw [cornerOf, hPhys, ← RingHom.map_det, hCoef]
    change (-1 : actualField) ^ n * originalMap
      (betaDet (fun i : Fin n => P.xi i.succ) (fun j : Fin n => P.zeta j.castSucc)) = _
    simp only [P.minorDet_eq_interiorSchur, map_mul, map_pow, map_neg, map_one]
  have hCoframe : cellPhysicalCoframe P.cells = physicalCoframe B := by
    change cellPhysicalCoframe V.cells = _
    rw [cellPhysicalCoframe, SkewGluing.cellProfile_cells]
  have hTop : topQuotientOf physicalCoframeLetters B =
      Shields.convCoeff (fun k => originalMap (hPos k))
        (fun k => (cellPhysicalCoframe P.cells).coeff k) (q + w) := by
    rw [hCoframe, topQuotientOf, hSpanB, mul_comm, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Shields.convCoeff]
    simp only [seriesOf, PowerSeries.coeff_mk, Polynomial.coeff_coe, mul_comm,
      physicalCoframe, physicalCoframeLetters]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  have hRead : terminalOriginalEval (terminalRawWindow q w hq) (C a + terminalLinearForm ρ) =
      topQuotientOf physicalCoframeLetters B := by
    rw [← hform, terminal_original_eval_convolution, hTop, Shields.convCoeff, Shields.convCoeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ q + w := Finset.mem_range_succ_iff.mp hj
    simp only [Function.comp_apply, hA j hj', terminal_selected_raw_eval_actual]
  rw [hRead, ← hCorner, ← schurOf_eq_cornerOf_mul_topQuotientOf _ _ hDet, hSchur]
  exact (physical_schur_eq V).symm

end PhysicalReceipts

end SkewRestorationBash
