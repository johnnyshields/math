-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/CapBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/CapBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/CapBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.GradientProduct
import SkewRibbonPeriod.CellCut.BoardMatrix
import SkewCoframeRigidity.CapRecognition

/-!
# Endpoint coframes are weak-cap coframes

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the step
"The weak-cap and absolute-flag theorem therefore identifies their complete absolute flags."

The lower endpoint coframe `R(z) = 1 - ∑_j u_j z^{C_j}`, `u = A⁻¹ b`, of `eq:gradient-product`
(`Response.srcR`) is, for a weak cap `(X, Y)`, the whole rational coframe `g_A = N_A / C` of
`SkewCoframeRigidity.CapRecognition.WeakCap.ratio`: clearing the denominator `det A` gives
`det A · R = N_A` (`detA_mul_srcR`).  Hence equal endpoint coframes of two weak caps have equal
flags, including units and equal labels (`srcR_injective`).

`trunc_cancel` is the cancellation of the window identification: over a field, a factor with
constant term one is a unit modulo `z^q`, so `a b ≡ a' b (mod z^q)` with `deg a, deg a' < q` gives
`a = a'`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial Matrix Response SkewCofactorIndependence
open SkewCoframeRigidity.CapRecognition

/-- The cap generator `h_k` is the Jacobi–Trudi entry. -/
theorem cofactor_complete_eq_hh (k : ℤ) : SkewCofactorIndependence.complete k = hh k := by
  unfold SkewCofactorIndependence.complete integerLift Base.complete hh hPos
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp
  · have h' : 0 < k.toNat := by omega
    simp only [h.ne', if_false, h, dite_true, not_lt.2 h.le, if_false, h']
    exact map_X _ _

/-- The cap board is the Jacobi–Trudi matrix of its lists. -/
theorem betaBoard_eq_jtMatrix {r : ℕ} (X Y : Fin r → ℤ) : betaBoard X Y = jtMatrix X Y := by
  ext i j; simp [betaBoard, jtMatrix, cofactor_complete_eq_hh]

/-- The cleared lower coframe `det A - ∑_j adj(A) b_j z^{Y_j}` of a weak cap, over `Λ`. -/
noncomputable def capPoly {r : ℕ} (c : WeakCap r) : Polynomial Lambda :=
  Polynomial.C c.detA - ∑ j, Polynomial.C (c.adjVec j) * Polynomial.X ^ (c.Y j).toNat

/-- Clearing the denominator of the lower endpoint coframe: `det A · R = N_A`. -/
theorem detA_mul_srcR {r : ℕ} (c : WeakCap r) :
    Polynomial.C (iota c.detA) * srcR c.X c.Y = Polynomial.map iota (capPoly c) := by
  have hd : (srcMat c.X c.Y).det = iota c.detA := by
    unfold srcMat WeakCap.detA
    rw [← betaBoard_eq_jtMatrix, RingHom.map_det]
    rfl
  have hd0 : iota c.detA ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).2 c.detA_ne_zero
  have hU : ∀ j, iota c.detA * srcU c.X c.Y j = iota (c.adjVec j) := by
    intro j
    unfold srcU
    rw [Matrix.inv_def, hd, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
    unfold srcMat WeakCap.adjVec
    rw [← betaBoard_eq_jtMatrix, RingHom.map_mulVec]
    have hA : (betaBoard c.X c.Y).adjugate.map iota =
        ((betaBoard c.X c.Y).map iota).adjugate := RingHom.map_adjugate iota _
    rw [hA]
    congr 2
    funext i
    simp [srcB, cofactor_complete_eq_hh]
  unfold srcR capPoly
  rw [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_C, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ← mul_assoc,
    ← Polynomial.C_mul, hU]

/-- The cleared coframe in the joint ring is the cap numerator. -/
theorem eval_capPoly {r : ℕ} (c : WeakCap r) :
    Polynomial.eval₂ ι zJ (capPoly c) = c.numerator := by
  unfold capPoly WeakCap.numerator
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Endpoint coframes determine weak caps.**  Two weak caps with the same lower endpoint
coframe `R` have the same number of rows and the same flags. -/
theorem srcR_injective {r r' : ℕ} (c : WeakCap r) (c' : WeakCap r')
    (h : srcR c.X c.Y = srcR c'.X c'.Y) :
    ∃ e : r = r', ∀ i : Fin r, c'.X (Fin.cast e i) = c.X i ∧ c'.Y (Fin.cast e i) = c.Y i := by
  have hinj : Function.Injective (Polynomial.map (iota : Lambda →+* LamK)) :=
    Polynomial.map_injective _ (IsFractionRing.injective Lambda LamK)
  have hcross : Polynomial.C c'.detA * capPoly c = Polynomial.C c.detA * capPoly c' := by
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      ← detA_mul_srcR, ← detA_mul_srcR, h]
    ring
  have hJ := congrArg (Polynomial.eval₂ ι zJ) hcross
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, eval_capPoly] at hJ
  apply WeakCap.ratio_injective
  unfold WeakCap.ratio
  have h1 : algebraMap J (FractionRing J) (ι c.detA) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective J (FractionRing J))).2
      ((map_ne_zero_iff _ ι_injective).2 c.detA_ne_zero)
  have h2 : algebraMap J (FractionRing J) (ι c'.detA) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective J (FractionRing J))).2
      ((map_ne_zero_iff _ ι_injective).2 c'.detA_ne_zero)
  rw [div_eq_div_iff h1 h2, ← map_mul, ← map_mul]
  congr 1
  linear_combination hJ

/-- **Truncated cancellation.**  Over a field, if `b(0) = 1`, `a b` and `a' b` agree in every
coefficient below `q`, and `a`, `a'` have degree below `q`, then `a = a'`. -/
theorem trunc_cancel {K : Type*} [Field K] {q : ℕ} (hq : 0 < q) {a a' b : Polynomial K}
    (hb : b.coeff 0 = 1) (ha : a.natDegree < q) (ha' : a'.natDegree < q)
    (h : ∀ t < q, (a * b).coeff t = (a' * b).coeff t) : a = a' := by
  have hX : IsCoprime (Polynomial.X : Polynomial K) b := by
    obtain ⟨c, hc⟩ : Polynomial.X ∣ b - 1 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, hb, Polynomial.coeff_one_zero, sub_self]
    exact ⟨-c, 1, by linear_combination hc⟩
  have hdvd : (Polynomial.X : Polynomial K) ^ q ∣ (a - a') * b := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [sub_mul, Polynomial.coeff_sub, h d hd, sub_self]
  have h2 := (hX.pow_left (m := q)).dvd_of_dvd_mul_right hdvd
  have h3 : (a - a').natDegree < ((Polynomial.X : Polynomial K) ^ q).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ha ha')
  exact sub_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt h2 h3)

end SkewRibbonPeriod
