/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsCoarseGeneral

/-!
# Coarse letters `h_{q i}` of a signal with phase zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

The case `s = 0` of `WordsCoarseGeneral`: the coarse letters are `c_i = h_{q i}` (since `h_0 = 1`),
the image of the Jacobi--Trudi letters under the injective homomorphism `h_k ↦ h_{q k}`, so every
profile has a padded inverse of its coarse square (`exists_paddedInverse_ratio_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

/-- The index `q k` as a positive natural. -/
def mulIdx (q : ℕ) (hq : 0 < q) (k : ℕ+) : ℕ+ := ⟨q * k, Nat.mul_pos hq k.pos⟩

/-- The left-inverse substitution `h_{q k} ↦ h_k`, other letters `↦ 0`. -/
noncomputable def backMul (q : ℕ) (hq : 0 < q) : ℕ+ → Lambda :=
  fun j => if h : q ∣ (j : ℕ) then
    MvPolynomial.X ⟨(j : ℕ) / q, Nat.div_pos (Nat.le_of_dvd j.pos h) hq⟩ else 0

theorem backMul_idx (q : ℕ) (hq : 0 < q) (k : ℕ+) :
    backMul q hq (mulIdx q hq k) = MvPolynomial.X k := by
  unfold backMul mulIdx
  split_ifs with h
  · congr 1
    apply PNat.eq
    simp [Nat.mul_div_cancel_left _ hq]
  · exact absurd (dvd_mul_right _ _) h

/-- The substitution `h_k ↦ h_{q k}`. -/
noncomputable def phiMul (q : ℕ) (hq : 0 < q) : Lambda →+* Lambda :=
  MvPolynomial.eval₂Hom (algebraMap ℚ Lambda) (fun k => MvPolynomial.X (mulIdx q hq k))

/-- The substitution `h_{q k} ↦ h_k`. -/
noncomputable def backMulHom (q : ℕ) (hq : 0 < q) : Lambda →+* Lambda :=
  MvPolynomial.eval₂Hom (algebraMap ℚ Lambda) (backMul q hq)

theorem backMulHom_comp_phiMul (q : ℕ) (hq : 0 < q) :
    (backMulHom q hq).comp (phiMul q hq) = RingHom.id Lambda := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · simp only [RingHom.comp_apply, phiMul, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    unfold backMulHom
    rw [show algebraMap ℚ Lambda r = MvPolynomial.C r from rfl, MvPolynomial.eval₂Hom_C]
    rfl
  · simp only [RingHom.comp_apply, phiMul, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
    unfold backMulHom
    exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (backMul_idx q hq k)

theorem phiMul_injective (q : ℕ) (hq : 0 < q) : Function.Injective (phiMul q hq) :=
  Function.LeftInverse.injective (g := backMulHom q hq) fun x => by
    have := congrArg (fun f => f x) (backMulHom_comp_phiMul q hq)
    simpa using this

/-- The homomorphism `h_k ↦ h_{q k}` into the fraction field. -/
noncomputable def coarsePhiZero (q : ℕ) (hq : 0 < q) : Lambda →+* LambdaField :=
  (algebraMap Lambda LambdaField).comp (phiMul q hq)

theorem coarsePhiZero_injective (q : ℕ) (hq : 0 < q) :
    Function.Injective (coarsePhiZero q hq) :=
  (IsFractionRing.injective Lambda LambdaField).comp (phiMul_injective q hq)

/-- The series with coefficients `h_{q i} / h_0` is the coarse series of `h_k ↦ h_{q k}`. -/
theorem ratio_series_eq_zero (q : ℕ) (hq : 0 < q) (Hc : LambdaField⟦X⟧)
    (hHc : ∀ i, coeff i Hc = coeff (i * q) jtSeries / coeff 0 jtSeries) :
    Hc = coarseSeries (coarsePhiZero q hq) := by
  ext i
  rw [hHc i, coeff_coarseSeries]
  unfold jtSeries
  rw [coeff_mk, coeff_mk, hh_natCast, hh_natCast]
  have h0 : hPos 0 = 1 := by unfold hPos; simp
  rw [h0, map_one, div_one]
  by_cases hi : 0 < i
  · lift i to ℕ+ using hi with k
    have h1 : hPos (k : ℕ) = MvPolynomial.X k := by
      unfold hPos; rw [dif_pos k.pos]; rfl
    have h2 : hPos ((k : ℕ) * q) = MvPolynomial.X (mulIdx q hq k) := by
      unfold hPos
      rw [dif_pos (Nat.mul_pos k.pos hq)]
      congr 1
      apply PNat.eq
      simp [mulIdx, Nat.mul_comm]
    have e : phiMul q hq (MvPolynomial.X k) = MvPolynomial.X (mulIdx q hq k) :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [h1, h2, coarsePhiZero, RingHom.comp_apply, e]
  · have h : i = 0 := by omega
    subst h
    rw [zero_mul, h0, map_one, map_one]

/-- **Padded inverses of the coarse squares of every profile at the letters `h_{q i}`.** -/
theorem exists_paddedInverse_ratio_zero (q : ℕ) (hq : 0 < q) {n : ℕ} (P : Profile n)
    (Hc : LambdaField⟦X⟧)
    (hHc : ∀ i, coeff i Hc = coeff (i * q) jtSeries / coeff 0 jtSeries) :
    ∃ L : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span P) Hc) L
        (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P)) := by
  rw [ratio_series_eq_zero q hq Hc hHc]
  exact exists_coarse_paddedInverse P (coarsePhiZero_injective q hq)

end SkewRestorationClock.Strip
