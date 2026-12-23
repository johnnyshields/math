-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastAlg.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastAlg.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastAlg.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastRead

/-!
# Algebraic steps of the observable reading

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the last steps of the proof.

* `lambda_ext`: an element of `Λ` is determined by its specializations `h_m ↦ T_m` at all series
  `T` with constant term one; this replaces the algebraic independence of the `T_n`.
* `capBlock_det_ne_zero`: `det D_cap ≠ 0` whenever `det D_0 ≠ 0`.
* `sum_ite_topCof`: the residual coefficients read the cofactor of `V` at one column.
* `beta_data`: the readable replacement row of `Q_b`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset SkewGluing Comparison

theorem lambda_ext (p q : Lambda)
    (h : ∀ T : (FractionRing Lambda)⟦X⟧, coeff 0 T = 1 → evalT T p = evalT T q) : p = q := by
  classical
  have hinf : Infinite (FractionRing Lambda) :=
    Infinite.of_injective (Nat.cast : ℕ → FractionRing Lambda) Nat.cast_injective
  have hinj : Function.Injective (MvPolynomial.map (algebraMap ℚ (FractionRing Lambda)) :
      MvPolynomial ℕ+ ℚ → MvPolynomial ℕ+ (FractionRing Lambda)) :=
    MvPolynomial.map_injective _ (algebraMap ℚ (FractionRing Lambda)).injective
  apply hinj
  apply MvPolynomial.funext
  intro x
  set T : (FractionRing Lambda)⟦X⟧ :=
    PowerSeries.mk fun n : ℕ => if hn : 0 < n then x ⟨n, hn⟩ else 1 with hT
  have hT0 : coeff 0 T = 1 := by simp [hT]
  have := h T hT0
  have hx : (fun j : ℕ+ => coeff (j : ℕ) T) = x := by
    funext j
    simp only [hT, coeff_mk, dif_pos j.pos]
    rfl
  unfold evalT at this
  rw [hx] at this
  simp only [MvPolynomial.coe_eval₂Hom] at this
  rw [MvPolynomial.eval₂_eq_eval_map, MvPolynomial.eval₂_eq_eval_map] at this
  exact this

theorem capBlock_det_ne_zero {K : Type*} [Field K] {q : ℕ} (h : ℤ → K)
    (hneg : ∀ m, m < 0 → h m = 0) (v : ℤ) (bph cph : Fin q → ℤ)
    (αkD : {i // bph i ≤ v} ≃ {j // cph j ≤ v}) (αrD : {i // ¬ bph i ≤ v} ≃ {j // ¬ cph j ≤ v})
    (hD : (constBlock h bph cph).det ≠ 0) : (capBlock h v bph cph αkD).det ≠ 0 := by
  obtain ⟨ε, hε⟩ := det_split_const (K := K) v bph cph αkD αrD
  have := hε h hneg
  intro h0
  rw [h0, mul_zero, zero_mul] at this
  exact hD this

theorem sum_ite_topCof {K : Type*} [Field K] [CharZero K] {n : ℕ} (P : Profile n) {M : ℕ}
    (hM : P.xi 0 = M) (T : K⟦X⟧) {e : ℕ} (he : e ≤ M) :
    ∑ j : Fin (n + 1), (if M - (P.zeta j).toNat = e then evalT T (topCof P (P.zeta j)) else 0) =
      evalT T (topCof P ((M : ℤ) - e)) := by
  classical
  rw [show topCof P ((M : ℤ) - e) =
    ∑ j : Fin (n + 1), if P.zeta j = (M : ℤ) - e then adjugate (jtA P) j 0 else 0 from rfl, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : 0 ≤ P.zeta j := by
    have := P.zeta_strictAnti.antitone (Fin.le_last j)
    rw [P.zeta_last] at this; exact this
  have h1 : P.zeta j < M := by
    have h3 := P.xi_sub_zeta j
    have h4 := P.r_pos j
    have h5 : P.xi j ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le j)
    omega
  have hc : M - (P.zeta j).toNat = e ↔ P.zeta j = (M : ℤ) - e := by omega
  rw [topCof_zeta]
  by_cases hz : P.zeta j = (M : ℤ) - e
  · rw [if_pos (hc.mpr hz), apply_ite (evalT T), map_zero, if_pos hz]
  · rw [if_neg (fun h => hz (hc.mp h)), apply_ite (evalT T), map_zero, if_neg hz]

/-- The delay of the replacement row of `Q_b`. -/
def dOf (b v r : ℤ) : ℕ := if b + v < r then 1 else 0

theorem beta_data (b v r : ℤ) (M : ℕ) (hb : 1 ≤ b) (hbr : b < r) (hv : 1 ≤ v) (hvr : v < r) :
    dOf b v r ≤ 1 ∧ r * ((M : ℤ) - dOf b v r) + (b + v) % r = M * r + v + b - r ∧
      0 ≤ (b + v) % r ∧ (b + v) % r < r ∧ (dOf b v r = 0 → (b + v) % r ≤ v) := by
  rcases mod_cases b v r hb hbr hv hvr with ⟨h1, e⟩ | ⟨h1, e⟩
  · have hd : dOf b v r = 1 := by unfold dOf; rw [if_pos h1]
    rw [hd, e]
    refine ⟨le_rfl, by push_cast; ring, by omega, by omega, fun h => by omega⟩
  · have hd : dOf b v r = 0 := by unfold dOf; rw [if_neg (by omega)]
    rw [hd, e]
    refine ⟨Nat.zero_le _, by push_cast; ring, by omega, by omega, fun _ => by omega⟩

end SkewRibbonRecognition
