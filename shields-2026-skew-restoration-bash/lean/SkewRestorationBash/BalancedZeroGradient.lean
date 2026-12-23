/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteGradient
import SkewRestorationBash.BiasEuler

/-!
# The unit coordinate of the cap log-gradient

The coherent determinants of two caps of the same rank are homogeneous of the same degree, so by
Euler's identity the sum `∑_q ev(X_q) · d_q` of the cap log-gradient `d` vanishes.  With the unit
specialized to one, the unit coordinate `d_0` is the negative of the sum of the positive
coordinates.  Hence a cap log-gradient with `d_q = 0` for every `q > 0` has `d_0 = 0` as well: the
case of a greatest nonzero index `0` does not occur.

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Euler's identity for equal degrees.**  If the positive coordinates of the log-gradient vanish,
so does the unit coordinate. -/
theorem biasLogGradient_zero_of_pos_zero {w : ℕ} {K : Type*} [Field K]
    (ev : MvPolynomial (Fin (w + 1)) ℤ →+* K) {P Q : MvPolynomial (Fin (w + 1)) ℤ} {m : ℕ}
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) (p0 : ev P ≠ 0) (q0 : ev Q ≠ 0)
    (hunit : ev (X 0) = 1) (h : ∀ i : Fin (w + 1), i ≠ 0 → biasLogGradient ev P Q i = 0) :
    biasLogGradient ev P Q 0 = 0 := by
  have he := bias_logGradient_euler ev 1 hP hQ p0 q0
  simp only [Pi.one_apply, Nat.cast_one, one_mul, sub_self] at he
  rw [Finset.sum_eq_single 0] at he
  · rw [hunit, one_mul] at he; exact he
  · intro i _ hi; rw [h i hi, mul_zero]
  · simp

/-- **A cap log-gradient with vanishing positive coordinates vanishes.**  The two cap boards have
the same rank. -/
theorem capLogGradient_zero_of_pos_zero {w : ℕ} (Ca Cb : OrdinaryGapBoard (rawBeforePole w))
    (hrank : (Ca.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).rank =
      (Cb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).rank)
    (h : ∀ q : Fin (w + 1), 0 < q.val → capLogGradient Ca Cb q = 0) :
    capLogGradient Ca Cb 0 = 0 := by
  let A := Ca.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)
  let B := Cb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)
  let ev := ordinaryPhysicalBiasEval.comp (biasFixUnit w)
  have live {k : ℕ} (C : BiasBoard w k) : ev C.coherentDet ≠ 0 := by
    intro hz
    have : biasFixUnit w C.coherentDet = 0 :=
      ordinary_physical_bias_eval_injective (hz.trans ordinaryPhysicalBiasEval.map_zero.symm)
    exact C.map_fixUnit_ne_zero ℤ (by rw [this, map_zero])
  have hP := A.toBias.coherentDet_homogeneous
  have hQ := B.toBias.coherentDet_homogeneous
  have hQ' : B.toBias.coherentDet.IsHomogeneous A.rank := by rw [hrank]; exact hQ
  exact biasLogGradient_zero_of_pos_zero ev hP hQ' (live _) (live _) (by simp [ev, biasFixUnit])
    (fun i hi => h i (by
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · exact absurd (Fin.ext h0) hi
      · exact h0))

end SkewRestorationBash
