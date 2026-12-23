/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndWeight.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.Projection
import SkewRestorationClock.Operators.Diagram

/-!
# The weight of an entry of a padded inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "Thus there are no poles left; weight `-d` forces zero for
`d > 0`."

The grading of `Λ` by `deg h_n = n` is the ring map `weightScale : Λ → Λ[T]`, `h_n ↦ T^n h_n`,
injective since `T = 1` recovers `Λ`.  It extends to the fraction fields (`liftWF1`, against the
constant embedding `liftWF0`), and the scaled padded inverse of `M_H` is the diagonal conjugate of
the padded inverse of the scaled matrix: `liftWF1 (L c i) = T^{c - i} liftWF0 (L c i)`
(`liftWF1_L`, by uniqueness of the padded inverse).  `weight_neg_zero`: an element of `Λ` equal to a
difference of two entries of padded inverses of `M_H` at the same positive reach `d` is zero (it has
weight `-d`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing MvPolynomial Polynomial

noncomputable def weightScale : Lambda →+* Polynomial Lambda :=
  (MvPolynomial.aeval (R := ℚ) (fun n : ℕ+ => Polynomial.C (MvPolynomial.X n) * Polynomial.X ^ (n : ℕ))).toRingHom

theorem weightScale_hh (j : ℤ) : weightScale (hh j) = Polynomial.X ^ j.toNat * Polynomial.C (hh j) := by
  by_cases h : j < 0
  · simp [hh_of_neg h]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hh_zero]
    · have := hh_pnat ⟨k, hk⟩
      simp only [PNat.mk_coe] at this
      rw [this]
      have h2 : weightScale (MvPolynomial.X ⟨k, hk⟩) = Polynomial.C (MvPolynomial.X ⟨k, hk⟩) * Polynomial.X ^ k := by
        exact MvPolynomial.aeval_X (fun n : ℕ+ => Polynomial.C (MvPolynomial.X n) * Polynomial.X ^ (n : ℕ)) ⟨k, hk⟩
      rw [h2, mul_comm, Int.toNat_natCast]

theorem weightScale_eval_one : (Polynomial.evalRingHom (1 : Lambda)).comp weightScale = RingHom.id Lambda := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [weightScale]
  · intro n
    simp [weightScale]

theorem weightScale_injective : Function.Injective weightScale := by
  intro a b h
  have := congrArg (Polynomial.evalRingHom (1 : Lambda)) h
  have e : ∀ p, (Polynomial.evalRingHom (1 : Lambda)) (weightScale p) = p := fun p => by
    have := congrArg (fun f => f p) weightScale_eval_one
    simpa using this
  rwa [e, e] at this

abbrev WeightField : Type := FractionRing (Polynomial Lambda)

noncomputable def toWF0 : Lambda →+* WeightField := (algebraMap (Polynomial Lambda) WeightField).comp Polynomial.C
noncomputable def toWF1 : Lambda →+* WeightField := (algebraMap (Polynomial Lambda) WeightField).comp weightScale

theorem toWF0_injective : Function.Injective toWF0 :=
  (IsFractionRing.injective (Polynomial Lambda) WeightField).comp Polynomial.C_injective

theorem toWF1_injective : Function.Injective toWF1 :=
  (IsFractionRing.injective (Polynomial Lambda) WeightField).comp weightScale_injective

noncomputable def liftWF0 : LambdaField →+* WeightField :=
  IsFractionRing.lift (A := Lambda) (K := LambdaField) (L := WeightField) (g := toWF0) toWF0_injective

noncomputable def liftWF1 : LambdaField →+* WeightField :=
  IsFractionRing.lift (A := Lambda) (K := LambdaField) (L := WeightField) (g := toWF1) toWF1_injective

theorem liftWF0_algebraMap (p : Lambda) : liftWF0 (algebraMap Lambda LambdaField p) = toWF0 p :=
  IsFractionRing.lift_algebraMap _ p

theorem liftWF1_algebraMap (p : Lambda) : liftWF1 (algebraMap Lambda LambdaField p) = toWF1 p :=
  IsFractionRing.lift_algebraMap _ p

noncomputable def scaleT : WeightField := algebraMap (Polynomial Lambda) WeightField Polynomial.X

theorem scaleT_ne_zero : scaleT ≠ 0 := by
  unfold scaleT
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Lambda) WeightField)).mpr Polynomial.X_ne_zero

theorem toWF1_hh (j : ℤ) : toWF1 (hh j) = scaleT ^ j.toNat * toWF0 (hh j) := by
  simp only [toWF1, toWF0, RingHom.comp_apply, weightScale_hh, map_mul, map_pow]
  rfl

theorem liftWF1_M {w : ℕ} (i j : Fin (w + 1)) :
    liftWF1 (mulMat w jtSeries i j) =
      scaleT ^ (((i : ℕ) : ℤ) - (j : ℕ)) * liftWF0 (mulMat w jtSeries i j) := by
  simp only [mulMat_apply]
  split_ifs with h
  · simp only [jtSeries, PowerSeries.coeff_mk]
    rw [liftWF1_algebraMap, liftWF0_algebraMap, toWF1_hh]
    have : (((i : ℕ) - (j : ℕ) : ℕ) : ℤ) = ((i : ℕ) : ℤ) - (j : ℕ) := by push_cast [h]; ring
    rw [Int.toNat_natCast, ← zpow_natCast, this]
  · simp

theorem isPaddedInverse_map {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R →+* S) {M L : Matrix n n R} {C I : Finset n}
    (h : IsPaddedInverse M L C I) : IsPaddedInverse (M.map f) (L.map f) C I where
  row_eq_zero c hc i := by simp [h.row_eq_zero c hc i]
  col_eq_zero c i hi := by simp [h.col_eq_zero c i hi]
  left c hc c' hc' := by
    have := congrArg f (h.left c hc c' hc')
    simp only [map_sum, map_mul] at this
    simp only [Matrix.map_apply]
    rw [this]; split_ifs <;> simp
  right i hi i' hi' := by
    have := congrArg f (h.right i hi i' hi')
    simp only [map_sum, map_mul] at this
    simp only [Matrix.map_apply]
    rw [this]; split_ifs <;> simp

theorem liftWF1_L {w : ℕ} {C I : Finset (Fin (w + 1))}
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (c i : Fin (w + 1)) :
    liftWF1 (L c i) = scaleT ^ (((c : ℕ) : ℤ) - (i : ℕ)) * liftWF0 (L c i) := by
  have h0 := isPaddedInverse_map liftWF0 hL
  have h2 := isPaddedInverse_map liftWF1 hL
  have hT := scaleT_ne_zero
  have h1 : IsPaddedInverse ((mulMat w jtSeries).map liftWF1)
      (Matrix.of fun c i => scaleT ^ (((c : ℕ) : ℤ) - (i : ℕ)) * liftWF0 (L c i)) C I := by
    refine ⟨fun c hc i => ?_, fun c i hi => ?_, fun c hc c' hc' => ?_, fun i hi i' hi' => ?_⟩
    · have := h0.row_eq_zero c hc i
      simp only [Matrix.map_apply] at this
      simp [this]
    · have := h0.col_eq_zero c i hi
      simp only [Matrix.map_apply] at this
      simp [this]
    · have := h0.left c hc c' hc'
      simp only [Matrix.map_apply] at this
      simp only [Matrix.map_apply, Matrix.of_apply, liftWF1_M]
      have e : ∀ i ∈ I, scaleT ^ (((c : ℕ) : ℤ) - (i : ℕ)) * liftWF0 (L c i) *
          (scaleT ^ (((i : ℕ) : ℤ) - (c' : ℕ)) * liftWF0 (mulMat w jtSeries i c')) =
          scaleT ^ (((c : ℕ) : ℤ) - (c' : ℕ)) * (liftWF0 (L c i) * liftWF0 (mulMat w jtSeries i c')) := by
        intro i _
        have : scaleT ^ (((c : ℕ) : ℤ) - (c' : ℕ)) = scaleT ^ (((c : ℕ) : ℤ) - (i : ℕ)) * scaleT ^ (((i : ℕ) : ℤ) - (c' : ℕ)) := by
          rw [← zpow_add₀ hT]; ring_nf
        rw [this]; ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, this]
      by_cases hcc : c = c'
      · subst hcc; simp
      · simp [hcc]
    · have := h0.right i hi i' hi'
      simp only [Matrix.map_apply] at this
      simp only [Matrix.map_apply, Matrix.of_apply, liftWF1_M]
      have e : ∀ c ∈ C, scaleT ^ (((i : ℕ) : ℤ) - (c : ℕ)) * liftWF0 (mulMat w jtSeries i c) *
          (scaleT ^ (((c : ℕ) : ℤ) - (i' : ℕ)) * liftWF0 (L c i')) =
          scaleT ^ (((i : ℕ) : ℤ) - (i' : ℕ)) * (liftWF0 (mulMat w jtSeries i c) * liftWF0 (L c i')) := by
        intro c _
        have : scaleT ^ (((i : ℕ) : ℤ) - (i' : ℕ)) = scaleT ^ (((i : ℕ) : ℤ) - (c : ℕ)) * scaleT ^ (((c : ℕ) : ℤ) - (i' : ℕ)) := by
          rw [← zpow_add₀ hT]; ring_nf
        rw [this]; ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, this]
      by_cases hii : i = i'
      · subst hii; simp
      · simp [hii]
  have := congrFun (congrFun (h2.unique h1) c) i
  simpa using this

/-- **Weight.**  An element of `Λ` equal to a difference of two entries of padded inverses of
`M_H` at the same positive reach is zero. -/
theorem weight_neg_zero {w : ℕ} {C I C' I' : Finset (Fin (w + 1))}
    {L L' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat w jtSeries) L' C' I') (x y x' y' : Fin (w + 1)) (d : ℕ)
    (hd : 0 < d) (hy : (y : ℕ) = x + d) (hy' : (y' : ℕ) = x' + d) (p : Lambda)
    (hp : algebraMap Lambda LambdaField p = L x y - L' x' y') : p = 0 := by
  have hT := scaleT_ne_zero
  have h1 := congrArg liftWF1 hp
  have h0 := congrArg liftWF0 hp
  rw [liftWF1_algebraMap] at h1
  rw [liftWF0_algebraMap] at h0
  rw [map_sub, liftWF1_L hL, liftWF1_L hL'] at h1
  rw [map_sub] at h0
  have ex : (((x : ℕ) : ℤ) - (y : ℕ)) = -(d : ℤ) := by omega
  have ex' : (((x' : ℕ) : ℤ) - (y' : ℕ)) = -(d : ℤ) := by omega
  rw [ex, ex', ← mul_sub, ← h0] at h1
  have h2 : scaleT ^ d * toWF1 p = toWF0 p := by
    rw [h1, zpow_neg, zpow_natCast]
    field_simp
  have h3 : algebraMap (Polynomial Lambda) WeightField (Polynomial.X ^ d * weightScale p) =
      algebraMap (Polynomial Lambda) WeightField (Polynomial.C p) := by
    simpa [scaleT, toWF1, toWF0, map_mul, map_pow] using h2
  have h4 := IsFractionRing.injective (Polynomial Lambda) WeightField h3
  have h5 := congrArg (fun q : Polynomial Lambda => q.coeff 0) h4
  have hd0 : (0 : ℕ) ≠ d := by omega
  simpa [Polynomial.coeff_X_pow_mul', hd0] using h5.symm

end SkewRestorationClock.Operators
