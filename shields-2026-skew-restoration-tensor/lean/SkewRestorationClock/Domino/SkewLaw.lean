/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SkewLaw.lean (neutral strip)
import SkewRestorationClock.Domino.TransformBridge
import SkewRestorationClock.Domino.SkewOrder
import SkewRestorationClock.Domino.TurnRelation

/-!
# The skew law of the transformed differences

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals», `eq:skew`): "Apart from the factor `s^{-w}/p`, the pairing
is diagonal with unit weights `λ_i = ζ^{-iw} W(s ζ^i)`.  The two choices of `W` change the weights
by `O(s^{2p})`; the common-sum error after one inverse transform has order at least `p + 1`."

`lam` is the weight `λ_i`.  `pair_relation`: if `A'` is the adjoint of `A` for the pairing
`[z^w] W x y`, then `λ_i A'_{ij} = A_{ji} λ_j` for the transformed matrices.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p w : ℕ}

/-- The weight `λ_i = ζ^{-iw} W(s ζ^i)`. -/
noncomputable def lam {K : Type*} [Field K] (K' : Type*) [Field K'] [Algebra K K'] (ζ : K')
    (w : ℕ) (W : K⟦X⟧) (i : ℕ) :
    LaurentSeries K' :=
  HahnSeries.C ((ζ ^ (i * w))⁻¹) * evalAt K' ζ i W

theorem natCast_laurent (p : ℕ) : ((p : LaurentSeries K')) = HahnSeries.C (p : K') := by simp

theorem natCast_laurent_ne_zero (hpK : (p : K') ≠ 0) : ((p : LaurentSeries K')) ≠ 0 := by
  rw [natCast_laurent]
  exact (map_ne_zero (HahnSeries.C (Γ := ℤ) (R := K'))).mpr hpK

/-- **The adjoint for the pairing `[z^w] W x y` in the evaluation basis.**  If `A'` is the adjoint
of `A` for the pairing weighted by `W`, then `λ_i A'_{ij} = A_{ji} λ_j`. -/
theorem pair_relation (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (hw : w < p) {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) {A A' : Matrix (Fin p) (Fin p) K⟦X⟧}
    (hP : (phaseMat p W⁻¹).map (subP K' p hp.ne') *
        dag (reflect p w hw)
          (fun a => Units.mk0 (subP K' p hp.ne' (X : K⟦X⟧) ^ carry w a)
            (pow_ne_zero _ (subP_ne_zero_X hp.ne')))
          (A.map (subP K' p hp.ne')) * (phaseMat p W).map (subP K' p hp.ne') =
        A'.map (subP K' p hp.ne'))
    (i j : Fin p) :
    lam K' ζ w W i * transformE (HahnSeries.C ζ) (sL K') (A'.map (subP K' p hp.ne')) i j =
      transformE (HahnSeries.C ζ) (sL K') (A.map (subP K' p hp.ne')) j i * lam K' ζ w W j := by
  have hζL := isPrimitiveRoot_C (K' := K') hζ
  have hpL := natCast_laurent_ne_zero hpK
  have hs := sL_ne_zero (K' := K')
  have hτ := congrArg (transformE (HahnSeries.C ζ) (sL K')) hP
  rw [transformE_mul hζL hp hpL hs, transformE_mul hζL hp hpL hs, transformE_phaseMat hp hζ hpK,
    transformE_phaseMat hp hζ hpK] at hτ
  have e1 := congrFun (congrFun hτ i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e1
  have hinv : evalAt K' ζ i W⁻¹ * evalAt K' ζ i W = 1 := by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hW, map_one]
  have e1' : evalAt K' ζ i W *
      transformE (HahnSeries.C ζ) (sL K') (A'.map (subP K' p hp.ne')) i j =
      transformE (HahnSeries.C ζ) (sL K') (dag (reflect p w hw)
        (fun a => Units.mk0 (subP K' p hp.ne' (X : K⟦X⟧) ^ carry w a)
          (pow_ne_zero _ (subP_ne_zero_X hp.ne'))) (A.map (subP K' p hp.ne'))) i j *
        evalAt K' ζ j W := by
    rw [← e1]
    generalize transformE (HahnSeries.C ζ) (sL K') (dag (reflect p w hw)
        (fun a => Units.mk0 (subP K' p hp.ne' (X : K⟦X⟧) ^ carry w a)
          (pow_ne_zero _ (subP_ne_zero_X hp.ne'))) (A.map (subP K' p hp.ne'))) i j = G
    linear_combination (G * evalAt K' ζ j W) * hinv
  have hu : (fun a : Fin p => Units.mk0 (subP K' p hp.ne' (X : K⟦X⟧) ^ carry w a)
      (pow_ne_zero _ (subP_ne_zero_X hp.ne'))) =
      fun a : Fin p => Units.mk0 ((sL K') ^ (p * carry w a)) (pow_ne_zero _ hs) := by
    funext a; apply Units.ext; simp [subP_X, pow_mul]
  have hadj := weighted_adjointE hζL hp hpL hs (reflect p w hw)
    (fun a : Fin p => Units.mk0 (subP K' p hp.ne' (X : K⟦X⟧) ^ carry w a)
      (pow_ne_zero _ (subP_ne_zero_X hp.ne'))) (A.map (subP K' p hp.ne'))
  have hΛ : ∀ a b : Fin p, weightsE (HahnSeries.C ζ) (sL K') (reflect p w hw)
      (fun a : Fin p => Units.mk0 (subP K' p hp.ne' (X : K⟦X⟧) ^ carry w a)
        (pow_ne_zero _ (subP_ne_zero_X hp.ne'))) a b =
      if a = b then ((sL K') ^ w)⁻¹ * ((HahnSeries.C ζ ^ ((a : ℕ) * w))⁻¹) *
        (p : LaurentSeries K')⁻¹
      else 0 := by
    intro a b
    rw [hu]
    exact weightsE_apply hζL hp hpL hs hw a b
  have e2 := congrFun (congrFun hadj i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hΛ, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e2
  have hc : ∀ n : ℕ, ((HahnSeries.C ζ : LaurentSeries K') ^ n)⁻¹ = HahnSeries.C ((ζ ^ n)⁻¹) := by
    intro n; rw [← map_pow, map_inv₀]
  rw [hc, hc] at e2
  have hcw : (((sL K') ^ w)⁻¹ * (p : LaurentSeries K')⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ hs)) (inv_ne_zero hpL)
  refine mul_left_cancel₀ hcw ?_
  unfold lam
  generalize transformE (HahnSeries.C ζ) (sL K') (dag (reflect p w hw)
        (fun a => Units.mk0 (subP K' p hp.ne' (X : K⟦X⟧) ^ carry w a)
          (pow_ne_zero _ (subP_ne_zero_X hp.ne'))) (A.map (subP K' p hp.ne'))) i j = G at e1' e2
  linear_combination (((sL K') ^ w)⁻¹ * (p : LaurentSeries K')⁻¹ *
    HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹)) * e1' + evalAt K' ζ j W * e2

/-- **The evaluation of a series of `𝒜` has no negative powers of `s`.** -/
theorem ordGe_evalAt (ζ : K') (i : ℕ) (f : K⟦X⟧) : OrdGe 0 (evalAt K' ζ i f) := fun e he => by
  rw [coeff_evalAt]; simp [he]

theorem evalAt_C (ζ : K') (i : ℕ) (c : K) :
    evalAt K' ζ i (C c : K⟦X⟧) = HahnSeries.C (algebraMap K K' c) := by
  have h : PowerSeries.rescale (ζ ^ i) (PowerSeries.C (algebraMap K K' c) : K'⟦X⟧) =
      PowerSeries.C (algebraMap K K' c) := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    cases n <;> simp
  simp only [evalAt, RingHom.comp_apply, PowerSeries.map_C, h, HahnSeries.ofPowerSeries_C]

theorem ordGe_C (c : K') : OrdGe 0 (HahnSeries.C c : LaurentSeries K') := fun e he => by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt he)]

theorem ordGe_lam (ζ : K') (w : ℕ) (W : K⟦X⟧) (i : ℕ) : OrdGe 0 (lam K' ζ w W i) := by
  have := (ordGe_C ((ζ ^ (i * w))⁻¹)).mul (ordGe_evalAt ζ i W)
  rwa [add_zero] at this

/-- **The weights of two strip pairs agree to order `2p`** (up to a nonzero scalar `κ`) when their
paired products `W` agree to order `2p` in `z`. -/
theorem ordGe_lam_sub (ζ : K') (w : ℕ) {W₁ W₃ : K⟦X⟧} (κ : K)
    (h : ∀ n, n < 2 * p → coeff n W₁ = κ * coeff n W₃) (i : ℕ) :
    OrdGe (2 * (p : ℤ)) (lam K' ζ w W₁ i - HahnSeries.C (algebraMap K K' κ) * lam K' ζ w W₃ i) := by
  have hrw : lam K' ζ w W₁ i - HahnSeries.C (algebraMap K K' κ) * lam K' ζ w W₃ i =
      HahnSeries.C ((ζ ^ (i * w))⁻¹) * evalAt K' ζ i (W₁ - C κ * W₃) := by
    unfold lam
    rw [map_sub, map_mul, evalAt_C]
    ring
  rw [hrw]
  intro e he
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, coeff_evalAt]
  by_cases he0 : e < 0
  · simp [he0]
  · have hn : e.natAbs < 2 * p := by omega
    simp only [he0, ite_false, map_sub, coeff_C_mul, h _ hn, sub_self]
    simp

section assembly

variable {R : Type*} [CommRing R]

/-- **The skew identity for `D = P₁ - P₃`.** -/
theorem skew_identity_D (l m : Fin p → R) (A1 A2 A3 A4 : Matrix (Fin p) (Fin p) R) (i j : Fin p)
    (h12 : ∀ a b, l a * A2 a b = A1 b a * l b) (h34 : ∀ a b, m a * A4 a b = A3 b a * m b) :
    l i * (A1 i j - A3 i j) + l j * (A1 j i - A3 j i) =
      l i * ((A1 i j + A2 i j) - (A3 i j + A4 i j)) + (l i - m i) * A4 i j -
        (l j - m j) * A3 j i := by
  linear_combination -(h12 i j) + (h34 i j)

/-- **The skew identity for `B = P₁ - P₄`.** -/
theorem skew_identity_B (l m : Fin p → R) (A1 A2 A3 A4 : Matrix (Fin p) (Fin p) R) (i j : Fin p)
    (h12 : ∀ a b, l a * A2 a b = A1 b a * l b) (h34 : ∀ a b, m a * A4 a b = A3 b a * m b) :
    l i * (A1 i j - A4 i j) + l j * (A1 j i - A4 j i) =
      l i * ((A1 i j + A2 i j) - (A3 i j + A4 i j)) + (l i - m i) * A3 i j -
        (l j - m j) * A4 j i := by
  linear_combination -(h12 i j) - (h34 j i)

/-- **Order of the skew combinations.** -/
theorem skew_order {F : Type*} [Field F] (l m : Fin p → LaurentSeries F)
    (A1 A2 A3 A4 : Matrix (Fin p) (Fin p) (LaurentSeries F))
    (hl : ∀ i, OrdGe 0 (l i)) (hlm : ∀ i, OrdGe (2 * (p : ℤ)) (l i - m i))
    (hA3 : ∀ i j, OrdGe (1 - (p : ℤ)) (A3 i j)) (hA4 : ∀ i j, OrdGe (1 - (p : ℤ)) (A4 i j))
    (hΔ : ∀ i j, OrdGe ((p : ℤ) + 1) ((A1 i j + A2 i j) - (A3 i j + A4 i j)))
    (h12 : ∀ a b, l a * A2 a b = A1 b a * l b) (h34 : ∀ a b, m a * A4 a b = A3 b a * m b)
    (i j : Fin p) :
    OrdGe ((p : ℤ) + 1) (l i * (A1 i j - A3 i j) + l j * (A1 j i - A3 j i)) ∧
      OrdGe ((p : ℤ) + 1) (l i * (A1 i j - A4 i j) + l j * (A1 j i - A4 j i)) := by
  have t1 : OrdGe ((p : ℤ) + 1) (l i * ((A1 i j + A2 i j) - (A3 i j + A4 i j))) :=
    ((hl i).mul (hΔ i j)).mono (by omega)
  have t2 : ∀ a b : Fin p, OrdGe ((p : ℤ) + 1) ((l a - m a) * A4 a b) :=
    fun a b => ((hlm a).mul (hA4 a b)).mono (by omega)
  have t3 : ∀ a b : Fin p, OrdGe ((p : ℤ) + 1) ((l a - m a) * A3 a b) :=
    fun a b => ((hlm a).mul (hA3 a b)).mono (by omega)
  constructor
  · rw [skew_identity_D l m A1 A2 A3 A4 i j h12 h34]
    exact (t1.add (t2 i j)).sub (t3 j i)
  · rw [skew_identity_B l m A1 A2 A3 A4 i j h12 h34]
    exact (t1.add (t3 i j)).sub (t2 j i)

end assembly

theorem OrdGe.of_mul_C {F : Type*} [Field F] {n : ℤ} {c : F} (hc : c ≠ 0) {y : LaurentSeries F}
    (h : OrdGe n (HahnSeries.C c * y)) : OrdGe n y := by
  have e : y = HahnSeries.C c⁻¹ * (HahnSeries.C c * y) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [e]
  have := (ordGe_C c⁻¹).mul h
  rwa [zero_add] at this

/-- The weight `λ_i` is a unit of order `0`: dividing by it keeps the order. -/
theorem ordGe_of_mul_lam {ζ : K'} (hζ0 : ζ ≠ 0) (w : ℕ) {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (i : ℕ) {n : ℤ} {x : LaurentSeries K'} (h : OrdGe n (lam K' ζ w W i * x)) : OrdGe n x := by
  have hinv : evalAt K' ζ i W⁻¹ * evalAt K' ζ i W = 1 := by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hW, map_one]
  have e : x = (HahnSeries.C (ζ ^ (i * w)) * evalAt K' ζ i W⁻¹) * (lam K' ζ w W i * x) := by
    unfold lam
    have hc : (HahnSeries.C (ζ ^ (i * w)) : LaurentSeries K') *
        HahnSeries.C ((ζ ^ (i * w))⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hζ0), map_one]
    linear_combination (-(x * evalAt K' ζ i W⁻¹ * evalAt K' ζ i W)) * hc -
      x * hinv
  rw [e]
  have h1 : OrdGe 0 (HahnSeries.C (ζ ^ (i * w)) * evalAt K' ζ i W⁻¹) :=
    by simpa using (ordGe_C (ζ ^ (i * w))).mul (ordGe_evalAt ζ i W⁻¹)
  have := h1.mul h
  rwa [zero_add] at this

/-- **Diagonal entries have order at least `n`** when twice the weighted entry does. -/
theorem diag_of_skew {ζ : K'} (hζ0 : ζ ≠ 0) (w : ℕ) {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (h2 : (2 : K') ≠ 0) (i : ℕ) {n : ℤ} {d : LaurentSeries K'}
    (h : OrdGe n (lam K' ζ w W i * d + lam K' ζ w W i * d)) : OrdGe n d := by
  refine ordGe_of_mul_lam hζ0 w hW i (OrdGe.of_mul_C h2 ?_)
  have e : (HahnSeries.C (2 : K') : LaurentSeries K') * (lam K' ζ w W i * d) =
      lam K' ζ w W i * d + lam K' ζ w W i * d := by
    rw [show (HahnSeries.C (2 : K') : LaurentSeries K') = 2 from
      map_ofNat (HahnSeries.C (Γ := ℤ) (R := K')) 2]
    ring
  rwa [e]

/-- **The paired products of two Schur-equal strip pairs agree to order `2p`, up to a scalar.**
The finite signals `U = a û` (restored-seat coefficient `a`, `U(0) = 1`) have the common paired
product `𝓗 U₁ U₂ ≡ 𝓗 U₃ U₄` modulo `t²`; the normalized signals `û` differ from `U` by the scalars
`a`, so the normalized products differ by `κ = a₃ a₄ / (a₁ a₂)`.  The weights `λ_i` of the
paper (built from `u = a û`) are exactly common; the relations of `pair_relation` are homogeneous in
the weights, so the normalization `κ` is absorbed. -/
theorem W_scalar_of_schur {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) {p : ℕ} (hp : 0 < p) (hspan : 2 * p ≤ Prof.span PF + 1)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) :
    ∃ κ : LambdaField, κ ≠ 0 ∧ ∀ n, n < 2 * p →
      coeff n (jtSeries * (S₁.û * S₂.û)) = κ * coeff n (jtSeries * (S₃.û * S₄.û)) := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := hU
  obtain ⟨hm', hW⟩ := hW_of_schur_eq PF PH hS
  have hWf : ∀ n, n < 2 * p → coeff n (jtSeries * (S₁.U * S₂.U)) =
      coeff n (jtSeries * (S₃.U * S₄.U)) := by
    intro n hn
    rw [h1, h2, h3, h4]
    exact hW n (by omega)
  have hc : ∀ S : AnyStrip LambdaField p jtSeries, ∀ n, n < 2 * p →
      coeff n S.U = coeff n (C S.a * S.û) :=
    fun S n hn => by rw [S.U_eq hp n hn, coeff_C_mul]
  have hW' := hW_cyc_of_finite (hc S₁) (hc S₂) (hc S₃) (hc S₄) hWf
  have ha₁ := S₁.a_ne hp
  have ha₂ := S₂.a_ne hp
  have ha₃ := S₃.a_ne hp
  have ha₄ := S₄.a_ne hp
  refine ⟨(S₁.a * S₂.a)⁻¹ * (S₃.a * S₄.a), by simp [ha₁, ha₂, ha₃, ha₄], fun n hn => ?_⟩
  have e := hW' n hn
  have r1 : jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û)) =
      C (S₁.a * S₂.a) * (jtSeries * (S₁.û * S₂.û)) := by rw [map_mul]; ring
  have r3 : jtSeries * ((C S₃.a * S₃.û) * (C S₄.a * S₄.û)) =
      C (S₃.a * S₄.a) * (jtSeries * (S₃.û * S₄.û)) := by rw [map_mul]; ring
  rw [r1, r3, coeff_C_mul, coeff_C_mul] at e
  have hne : S₁.a * S₂.a ≠ 0 := mul_ne_zero ha₁ ha₂
  field_simp
  linear_combination e

theorem tSeries_add (hp : 0 < p) {ζ : K'} (M N : Matrix (Fin p) (Fin p) K⟦X⟧) (i j : Fin p) :
    tSeries p ζ (fun a b => (M + N) a b) i j =
      tSeries p ζ (fun a b => M a b) i j + tSeries p ζ (fun a b => N a b) i j := by
  rw [← transformE_map_apply hp (ζ := ζ) (M + N), ← transformE_map_apply hp (ζ := ζ) M,
    ← transformE_map_apply hp (ζ := ζ) N, Matrix.map_add _ (map_add _), transformE_add]
  rfl

theorem tSeries_sub (hp : 0 < p) {ζ : K'} (M N : Matrix (Fin p) (Fin p) K⟦X⟧) (i j : Fin p) :
    tSeries p ζ (fun a b => (M - N) a b) i j =
      tSeries p ζ (fun a b => M a b) i j - tSeries p ζ (fun a b => N a b) i j := by
  rw [← transformE_map_apply hp (ζ := ζ) (M - N), ← transformE_map_apply hp (ζ := ζ) M,
    ← transformE_map_apply hp (ζ := ζ) N, Matrix.map_sub _ (map_sub _), transformE_sub]
  rfl

/-- **`eq:skew`.**  For four strips of two Schur-equal profiles, with `P_k` the cyclic projection of
strip `k`, `W = 𝓗 û₁ û₂` and `λ_i = ζ^{-iw} W(s ζ^i)`, the transformed differences `D = P₁ - P₃`
and `B = P₁ - P₄` satisfy `λ_i d_{ij} + λ_j d_{ji} = O(s^{p+1})` and likewise for `B`.
The hypotheses `h12`, `h34` say that `S₂.L`, `S₄.L` are the adjoints of `S₁.L`, `S₃.L` for the
pairing `[z^w] x y`.  The weights of the pair `(P₃, P₄)` enter through the scalar `κ` of
`W_scalar_of_schur`. -/
theorem eq_skew {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) {p : ℕ} (hp : 0 < p) (hspan : 2 * p ≤ Prof.span PF + 1)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    {K' : Type*} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) {w : ℕ} (hw : w < p)
    (h12 : dag (reflect p w hw)
        (fun a => Units.mk0 (subP K' p hp.ne' (X : LambdaField⟦X⟧) ^ carry w a)
          (pow_ne_zero _ (subP_ne_zero_X hp.ne')))
        (S₁.L.map (subP K' p hp.ne')) = S₂.L.map (subP K' p hp.ne'))
    (h34 : dag (reflect p w hw)
        (fun a => Units.mk0 (subP K' p hp.ne' (X : LambdaField⟦X⟧) ^ carry w a)
          (pow_ne_zero _ (subP_ne_zero_X hp.ne')))
        (S₃.L.map (subP K' p hp.ne')) = S₄.L.map (subP K' p hp.ne'))
    (i j : Fin p) :
    OrdGe ((p : ℤ) + 1)
        (lam K' ζ w (jtSeries * (S₁.û * S₂.û)) i *
            tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
              cycProj S₃.L jtSeries S₃.û) a b) i j +
          lam K' ζ w (jtSeries * (S₁.û * S₂.û)) j *
            tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
              cycProj S₃.L jtSeries S₃.û) a b) j i) ∧
      OrdGe ((p : ℤ) + 1)
        (lam K' ζ w (jtSeries * (S₁.û * S₂.û)) i *
            tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
              cycProj S₄.L jtSeries S₄.û) a b) i j +
          lam K' ζ w (jtSeries * (S₁.û * S₂.û)) j *
            tSeries p ζ (fun a b => (cycProj S₁.L jtSeries S₁.û -
              cycProj S₄.L jtSeries S₄.û) a b) j i) := by
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  obtain ⟨κ, hκ0, hκ⟩ := W_scalar_of_schur PF PH hS hp hspan S₁ S₂ S₃ S₄ hU
  have hW1 : constantCoeff (jtSeries * (S₁.û * S₂.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  have hW3 : constantCoeff (jtSeries * (S₃.û * S₄.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₃.û_const_ne hp) (S₄.û_const_ne hp))
  have a12 := adjoint_cycProj (subP K' p hp.ne') (subP_ne_zero_X hp.ne') hw hH
    (S₁.û_const_ne hp) (S₂.û_const_ne hp) h12
  have a34 := adjoint_cycProj (subP K' p hp.ne') (subP_ne_zero_X hp.ne') hw hH
    (S₃.û_const_ne hp) (S₄.û_const_ne hp) h34
  have r12 := pair_relation hp hζ hpK hw hW1 a12
  have r34 := pair_relation hp hζ hpK hw hW3 a34
  set A1 : Matrix (Fin p) (Fin p) (LaurentSeries K') :=
    Matrix.of fun a b => tSeries p ζ (fun a b => cycProj S₁.L jtSeries S₁.û a b) a b with hA1
  set A2 : Matrix (Fin p) (Fin p) (LaurentSeries K') :=
    Matrix.of fun a b => tSeries p ζ (fun a b => cycProj S₂.L jtSeries S₂.û a b) a b with hA2
  set A3 : Matrix (Fin p) (Fin p) (LaurentSeries K') :=
    Matrix.of fun a b => tSeries p ζ (fun a b => cycProj S₃.L jtSeries S₃.û a b) a b with hA3
  set A4 : Matrix (Fin p) (Fin p) (LaurentSeries K') :=
    Matrix.of fun a b => tSeries p ζ (fun a b => cycProj S₄.L jtSeries S₄.û a b) a b with hA4
  have r12' : ∀ a b : Fin p, lam K' ζ w (jtSeries * (S₁.û * S₂.û)) a * A2 a b =
      A1 b a * lam K' ζ w (jtSeries * (S₁.û * S₂.û)) b := by
    intro a b
    have := r12 a b
    rwa [transformE_map_apply hp, transformE_map_apply hp] at this
  have r34' : ∀ a b : Fin p, (HahnSeries.C (algebraMap LambdaField K' κ) *
        lam K' ζ w (jtSeries * (S₃.û * S₄.û)) a) * A4 a b =
      A3 b a * (HahnSeries.C (algebraMap LambdaField K' κ) *
        lam K' ζ w (jtSeries * (S₃.û * S₄.û)) b) := by
    intro a b
    have := r34 a b
    rw [transformE_map_apply hp, transformE_map_apply hp] at this
    simp only [hA3, hA4, Matrix.of_apply]
    linear_combination (HahnSeries.C (algebraMap LambdaField K' κ)) * this
  have hord3 : ∀ a b : Fin p, OrdGe (1 - (p : ℤ)) (A3 a b) := fun a b e he => by
    simp only [hA3, Matrix.of_apply]
    rw [coeff_tSeries]
    exact tCoeff_eq_zero_of_lt _ _ _ he
  have hord4 : ∀ a b : Fin p, OrdGe (1 - (p : ℤ)) (A4 a b) := fun a b e he => by
    simp only [hA4, Matrix.of_apply]
    rw [coeff_tSeries]
    exact tCoeff_eq_zero_of_lt _ _ _ he
  have hΔ : ∀ a b : Fin p, OrdGe ((p : ℤ) + 1) ((A1 a b + A2 a b) - (A3 a b + A4 a b)) := by
    intro a b e he
    have hΔe : (A1 a b + A2 a b) - (A3 a b + A4 a b) = tSeries p ζ (fun c d =>
        ((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
          (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) c d) a b := by
      rw [tSeries_sub hp, tSeries_add hp, tSeries_add hp]
      simp only [hA1, hA2, hA3, hA4, Matrix.of_apply]
    rw [hΔe, coeff_tSeries]
    exact defect_transform_order PF PH hS hp hspan S₁ S₂ S₃ S₄ hU (a : ℕ) (b : ℕ) he
  have key := skew_order (fun a => lam K' ζ w (jtSeries * (S₁.û * S₂.û)) a)
    (fun a => HahnSeries.C (algebraMap LambdaField K' κ) *
      lam K' ζ w (jtSeries * (S₃.û * S₄.û)) a) A1 A2 A3 A4
    (fun a => ordGe_lam ζ w _ a) (fun a => ordGe_lam_sub ζ w κ hκ a) hord3 hord4 hΔ r12' r34' i j
  simp only [hA1, hA3, hA4, Matrix.of_apply] at key
  rw [tSeries_sub hp, tSeries_sub hp, tSeries_sub hp, tSeries_sub hp]
  exact key

end SkewRestorationClock.Domino
