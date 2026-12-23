/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairFirstRow.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairDiagram
import SkewRestorationClock.Compensation.Comp2PairConverse
import SkewRestorationClock.Compensation.Comp2PairNonspan
import SkewRestorationClock.Compensation.Comp2PairReflect
import SkewRestorationClock.Compensation.Comp2PairSource
import SkewRestorationClock.Compensation.Comp2InclDiff
import SkewRestorationClock.Compensation.Comp2NativePairTensor
import SkewRestorationClock.Compensation.Comp2SpanningDistinct

/-!
# `lem:native-pair`: the native residue of a head from its two inclusions

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The two native choices have different corners and differ only in this
matrix unit in the two-sided normalization, so every native residue off that unit vanishes."

For a head window `Lwin` whose difference from the first window block `LA` of its board is the
gauge column times a row (the inclusion of `lem:include`), the matrix `K = M_{1/U} Lwin M_{1/U'}`
differs from `M_{1/U} LA M_{1/U'}` by a matrix with only a first row.  The same statement for the
turned window and the first window block of the other board makes the difference of `K` from a
second regular matrix a matrix with only a last column.  A nonspanning first window has no pole,
so the cleared residue of `-K` is supported at the unit `E_{0w}`, and the corner of a spanning head
fixes it as the native residue.

* `hasClearedLiveMatrix_neg`, `hasClearedLiveMatrix_antiT`, `cleared_residue_vanishes`: cleared
  residues under negation and the antidiagonal transpose, and the vanishing of the residue where the
  matrix agrees with a regular one.
* `kMatrix_firstRow`, `kMatrix_lastCol`: the shape of the difference of `K`.
* `headResidueNative_of_inclusions`: `HeadResidueNative` of `-K` from the two inclusions.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

section Cleared

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

theorem hasClearedLiveMatrix_zero (e : L[X] →+* K) (α : L) :
    HasClearedLiveMatrix e α (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) 0 :=
  ⟨0, 1, by simp, by simp, by simp⟩

theorem hasClearedLiveMatrix_neg (e : L[X] →+* K) (α : L)
    {Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (h : HasClearedLiveMatrix e α Q V) : HasClearedLiveMatrix e α (-Q) (-V) := by
  obtain ⟨N, d, hd, he, hρ⟩ := h
  refine ⟨-N, d, hd, ?_, ?_⟩
  · ext i j
    have := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) K => M i j) he
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at this ⊢
    rw [map_neg, this]; ring
  · ext i j
    have := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) L => M i j) hρ
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
      Polynomial.coe_evalRingHom] at this ⊢
    rw [Polynomial.eval_neg, this]; ring

theorem hasClearedLiveMatrix_antiT (e : L[X] →+* K) (α : L)
    {Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (h : HasClearedLiveMatrix e α Q V) : HasClearedLiveMatrix e α (antiT Q) (antiT V) := by
  obtain ⟨N, d, hd, he, hρ⟩ := h
  refine ⟨antiT N, d, hd, ?_, ?_⟩
  · ext i j
    have := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) K => M j.rev i.rev) he
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, antiT_apply] using this
  · ext i j
    have := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) L => M j.rev i.rev) hρ
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, antiT_apply,
      Polynomial.coe_evalRingHom] using this

/-- **Cleared residues agree entrywise where the matrices agree.** -/
theorem cleared_residue_entry_eq (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    {Q Q' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V V' : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (hQ : HasClearedLiveMatrix e α Q V) (hQ' : HasClearedLiveMatrix e α Q' V')
    {i j : Fin (w + 1)} (h : Q i j = Q' i j) : V i j = V' i j := by
  obtain ⟨N, d, hd, he1, hρ⟩ := hQ
  obtain ⟨N', d', hd', he2, hρ'⟩ := hQ'
  have h1 : e (N i j) = e d * (e (Polynomial.X - Polynomial.C α) * Q i j) :=
    congrArg (fun M => M i j) he1
  have h2 : e (N' i j) = e d' * (e (Polynomial.X - Polynomial.C α) * Q' i j) :=
    congrArg (fun M => M i j) he2
  have h3 : (N i j).eval α = d.eval α * V i j := congrArg (fun M => M i j) hρ
  have h4 : (N' i j).eval α = d'.eval α * V' i j := congrArg (fun M => M i j) hρ'
  have hs : d' * N i j = d * N' i j := he (by
    simp only [map_mul, h1, h2, h]; ring)
  have ht := congrArg (fun p : L[X] => p.eval α) hs
  simp only [Polynomial.eval_mul, h3, h4] at ht
  apply mul_left_cancel₀ (mul_ne_zero hd hd')
  calc d.eval α * d'.eval α * V i j = d'.eval α * (d.eval α * V i j) := by ring
    _ = d.eval α * (d'.eval α * V' i j) := ht
    _ = _ := by ring

/-- **The cleared residue vanishes where the matrix agrees with a matrix without a pole.** -/
theorem cleared_residue_vanishes (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    {Q QA : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (hQ : HasClearedLiveMatrix e α Q V) (hA : HasClearedLiveMatrix e α QA 0)
    (S : Fin (w + 1) → Fin (w + 1) → Prop) (hS : ∀ i j, S i j → Q i j = QA i j) :
    ∀ i j, S i j → V i j = 0 := fun i j hij => by
  have := cleared_residue_entry_eq e he α hQ hA (hS i j hij)
  simpa using this

/-- **A residue vanishes where the matrix vanishes.** -/
theorem cleared_residue_zero_entry (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    {Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (hQ : HasClearedLiveMatrix e α Q V) {i j : Fin (w + 1)} (h : Q i j = 0) : V i j = 0 := by
  have := cleared_residue_entry_eq e he α hQ (hasClearedLiveMatrix_zero e α)
    (j := j) (i := i) (by simpa using h)
  simpa using this

end Cleared

section KShape

variable {w : ℕ}

theorem twoSided_K_eq {U U' : PhysicalCoframeField⟦X⟧} (hU : PowerSeries.constantCoeff U ≠ 0)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) :
    twoSided w U L * (mulMat w U⁻¹ * mulMat w U'⁻¹) = mulMat w U⁻¹ * L * mulMat w U'⁻¹ := by
  have h : mulMat w U * (mulMat w U⁻¹ * mulMat w U'⁻¹) = mulMat w U'⁻¹ := by
    rw [← Matrix.mul_assoc, mulMat_mul_inv hU, Matrix.one_mul]
  unfold twoSided
  rw [Matrix.mul_assoc (mulMat w U⁻¹ * L) (mulMat w U), h]

/-- **The corner entry of `M_V L M_{V'}`.** -/
theorem mulMat_corner (V V' : PhysicalCoframeField⟦X⟧)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) :
    (mulMat w V * L * mulMat w V') 0 (Fin.last w) =
      PowerSeries.constantCoeff V * L 0 (Fin.last w) * PowerSeries.constantCoeff V' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [mulMat_apply]
    · intro a _ ha
      have : ¬ ((a : ℕ) ≤ ((0 : Fin (w + 1)) : ℕ)) := by
        intro h
        exact ha (Fin.ext (by simpa using h))
      rw [mulMat_apply, ite_eq_right this, zero_mul]
    · simp
  · intro b _ hb
    have : ¬ ((Fin.last w : Fin (w + 1)) : ℕ) ≤ (b : ℕ) := by
      intro h
      exact hb (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp b.isLt) h))
    rw [mulMat_apply (m := w) V' b (Fin.last w), ite_eq_right this, mul_zero]
  · simp

/-- **The first row only.**  If `L = LA + U ⊗ g`, then `M_{1/U} L M_{1/U'}` and
`M_{1/U} LA M_{1/U'}` agree below the first row. -/
theorem kMatrix_firstRow {U U' : PhysicalCoframeField⟦X⟧} (hU : PowerSeries.constantCoeff U ≠ 0)
    {L LA : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (g : Fin (w + 1) → PhysicalCoframeField)
    (h : L = LA + Matrix.vecMulVec (coeffVec w U) g) {i : Fin (w + 1)} (hi : i ≠ 0)
    (j : Fin (w + 1)) :
    (mulMat w U⁻¹ * L * mulMat w U'⁻¹) i j = (mulMat w U⁻¹ * LA * mulMat w U'⁻¹) i j := by
  have hk : mulMat w U⁻¹ * L * mulMat w U'⁻¹ = mulMat w U⁻¹ * LA * mulMat w U'⁻¹ +
      Matrix.vecMulVec (coeffVec w (1 : PhysicalCoframeField⟦X⟧))
        (Matrix.vecMul g (mulMat w U'⁻¹)) := by
    rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      mulMat_mulVec, PowerSeries.inv_mul_cancel _ hU]
  rw [hk, Matrix.add_apply, Matrix.vecMulVec_apply]
  have : coeffVec w (1 : PhysicalCoframeField⟦X⟧) i = 0 := by
    simp only [coeffVec, PowerSeries.coeff_one]
    rw [ite_eq_right (fun h => hi (Fin.ext (by simpa using h)))]
  rw [this, zero_mul, add_zero]

/-- **The antidiagonal transpose of `M_V L M_{V'}`.** -/
theorem antiT_kMatrix (V V' : PhysicalCoframeField⟦X⟧)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) :
    antiT (mulMat w V * L * mulMat w V') = mulMat w V' * antiT L * mulMat w V := by
  rw [antiT_mul, antiT_mul, antiT_mulMat, antiT_mulMat, Matrix.mul_assoc]

end KShape

section Main

variable {w : ℕ}

/-- **A head with the two inclusions has the native residue.**  `LA`, `LA'` are the first window
blocks of the two boards, with column `0` unselected; `Lwin` minus `LA` is the gauge column of the
plain board times a row, and the turn of `Lwin` minus `LA'` is the gauge column of the other board
times a row.  Then `-K = -(M_{1/U} Lwin M_{1/U'})` has at every pole where its cleared residue is
nonzero the native residue `-coframeTensor w 1 1`. -/
theorem headResidueNative_of_inclusions (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1))
    {LA LA' : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {CA IA CA' IA' : Finset (Fin (w + 1))}
    (hA : IsPaddedInverse (mulMat w jtSeries) LA CA IA) (hzA : (0 : Fin (w + 1)) ∉ CA)
    (hA' : IsPaddedInverse (mulMat w jtSeries) LA' CA' IA') (hzA' : (0 : Fin (w + 1)) ∉ CA')
    (g g' : Fin (w + 1) → PhysicalCoframeField)
    (hfirst : Lwin = LA + Matrix.vecMulVec (coeffVec w (unitU m Lb jtSeries)) g)
    (hlast : antiT Lwin = LA' + Matrix.vecMulVec (coeffVec w (unitU m' Lb' jtSeries)) g') :
    HeadResidueNative w
      (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹))) := by
  classical
  intro α V hV hVne
  have he : Function.Injective (markedCapRawEval w) := marked_cap_raw_eval_injective hw
  have hU1 : PowerSeries.constantCoeff (unitU m Lb jtSeries) = 1 := unitU_const hLb h0
  have hU1' : PowerSeries.constantCoeff (unitU m' Lb' jtSeries) = 1 := unitU_const hLb' h0'
  have hU : PowerSeries.constantCoeff (unitU m Lb jtSeries) ≠ 0 := by rw [hU1]; exact one_ne_zero
  have hU' : PowerSeries.constantCoeff (unitU m' Lb' jtSeries) ≠ 0 := by
    rw [hU1']; exact one_ne_zero
  have hinv1 : PowerSeries.constantCoeff (unitU m Lb jtSeries)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, hU1, inv_one]
  have hinv1' : PowerSeries.constantCoeff (unitU m' Lb' jtSeries)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, hU1', inv_one]
  -- the two regular comparison matrices
  have hKA := nonspanning_K_residue_zero hw hA (Or.inl hzA) hLb h0 hwm hcut hLb' h0' hwm' hcut' α
  have hKA' := nonspanning_K_residue_zero hw hA' (Or.inl hzA') hLb' h0' hwm' hcut' hLb h0 hwm
    hcut α
  have hKA'a := hasClearedLiveMatrix_antiT (markedCapRawEval w) α hKA'
  have hz : antiT (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w)) = 0 := by
    ext i j; simp [antiT_apply]
  rw [hz] at hKA'a
  rw [twoSided_K_eq hU] at hKA hV
  rw [twoSided_K_eq hU'] at hKA'a
  have hrow : ∀ i j, i ≠ 0 → V i j = 0 := by
    intro i j hi
    refine cleared_residue_vanishes (markedCapRawEval w) he α hV hKA (fun a _ => a ≠ 0)
      (fun a b ha => ?_) i j hi
    simp only [Matrix.neg_apply]
    rw [kMatrix_firstRow hU g hfirst ha b]
  have hcol : ∀ i j, j ≠ Fin.last w → V i j = 0 := by
    intro i j hj
    refine cleared_residue_vanishes (markedCapRawEval w) he α hV hKA'a (fun _ b => b ≠ Fin.last w)
      (fun a b hb => ?_) i j hj
    have hb' : b.rev ≠ 0 := by
      intro h
      apply hb
      simpa using congrArg Fin.rev h
    have h1 : (mulMat w (unitU m Lb jtSeries)⁻¹ * Lwin * mulMat w (unitU m' Lb' jtSeries)⁻¹) a b =
        antiT (mulMat w (unitU m Lb jtSeries)⁻¹ * Lwin * mulMat w (unitU m' Lb' jtSeries)⁻¹)
          b.rev a.rev := by
      simp [antiT_apply]
    simp only [Matrix.neg_apply, antiT_apply]
    rw [h1, antiT_kMatrix, kMatrix_firstRow hU' g' hlast hb' a.rev]
  have hoff : ∀ i j, ¬ (i = 0 ∧ j = Fin.last w) → V i j = 0 := by
    intro i j h
    by_cases hi : i = 0
    · exact hcol i j (fun hj => h ⟨hi, hj⟩)
    · exact hrow i j hi
  have hcorK : (-(mulMat w (unitU m Lb jtSeries)⁻¹ * Lwin * mulMat w (unitU m' Lb' jtSeries)⁻¹))
      0 (Fin.last w) = -(Lwin 0 (Fin.last w)) := by
    rw [Matrix.neg_apply, mulMat_corner, hinv1, hinv1', one_mul, mul_one]
  have hcorT : (-(twoSided w (unitU m Lb jtSeries) Lwin)) 0 (Fin.last w) =
      -(Lwin 0 (Fin.last w)) := by
    unfold twoSided
    rw [Matrix.neg_apply, mulMat_corner, hinv1, hU1, one_mul, mul_one]
  have hV0 : V 0 (Fin.last w) = 0 → V = 0 := by
    intro h
    refine Matrix.ext fun i j => ?_
    rw [Matrix.zero_apply]
    by_cases hij : i = 0 ∧ j = Fin.last w
    · obtain ⟨rfl, rfl⟩ := hij
      exact h
    · exact hoff i j hij
  by_cases hc : Lwin 0 (Fin.last w) = 0
  · exact absurd (hV0 (cleared_residue_zero_entry (markedCapRawEval w) he α hV
      (by rw [hcorK, hc, neg_zero]))) hVne
  · obtain ⟨α₀, u, v, hu, hv, hres, hreg⟩ :=
      spanning_head_residue_regular_of_corner hw hL hc hLb h0 hwm hcut
    by_cases hα : α = α₀
    · subst hα
      have h1 := cleared_residue_entry_eq (markedCapRawEval w) he α hV hres
        (i := 0) (j := Fin.last w) (by rw [hcorK, hcorT])
      rw [Matrix.neg_apply, coframeTensor_corner, hu, hv, mul_one] at h1
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = 0 ∧ j = Fin.last w
      · obtain ⟨rfl, rfl⟩ := hij
        rw [h1, Matrix.neg_apply, coframeTensor_one, ite_eq_left ⟨rfl, rfl⟩]
      · rw [hoff i j hij, Matrix.neg_apply, coframeTensor_one, ite_eq_right hij, neg_zero]
    · have h1 := cleared_residue_entry_eq (markedCapRawEval w) he α hV (hreg α hα)
        (i := 0) (j := Fin.last w) (by rw [hcorK, hcorT])
      simp only [Matrix.zero_apply] at h1
      exact absurd (hV0 h1) hVne

end Main

end SkewRestorationClock.Compensation
