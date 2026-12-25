/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.LagMarker

/-!
# The data of `lem:lag-marker` are consistent

On the literal pair `(F, F)` the matrix `X` vanishes, and `Coequal.PolynomialCase` is inhabited
by the one-variable domain `ℚ[x]`, `x = h_{D+J₀}`, with `r = x` and `P = 0`.  Every instance of
the hypotheses of `lem:lag-marker` has `P = 0`, since the lemma forces `c_{D+δ} = 0`; this
instance is nevertheless degenerate, the pair being literal.
-/

namespace SkewExistenceAyb

open Finset SkewGluing
open PowerSeries (coeff)

namespace Coequal

variable {F : Diagram} {N : ℕ}

private theorem xM_self (h : Coequal F F N) : h.xM = 0 := by
  unfold Coequal.xM
  exact sub_self _

private theorem logCoeff_self (h : Coequal F F N) (p : ℕ) : h.logCoeff p = 0 := by
  unfold logCoeff
  rw [sub_self, zero_div]

/-- Evaluation of `ℚ[x]` at the letter `h_n`. -/
private noncomputable def atLetter (n : ℕ) : Polynomial ℚ →+* HField :=
  Polynomial.eval₂RingHom (Rat.castHom HField) (hK n)

private theorem dh_rat (ℓ : ℕ+) (q : ℚ) : dh ℓ (Rat.castHom HField q) = 0 := by
  have e : Rat.castHom HField q = algebraMap Lambda HField (MvPolynomial.C q) := by
    have : (Rat.castHom HField) = (algebraMap Lambda HField).comp MvPolynomial.C :=
      Subsingleton.elim _ _
    rw [this]
    rfl
  rw [e, dh_algebraMap, MvPolynomial.pderiv_C, map_zero]

/-- The marker direction differentiates `ℚ[x]` at `x = h_{D+J₀}` as `d/dx`. -/
private theorem markerDirection_atLetter (h : Coequal F F N) {D J₀ δ : ℕ} (hD : 0 < D)
    (p : Polynomial ℚ) :
    h.markerDirection D J₀ δ (atLetter (D + J₀) p) = atLetter (D + J₀) p.derivative := by
  have key : ∀ i ∈ range (δ - J₀ + 1), ∀ q : Polynomial ℚ,
      dh (D + J₀ + i).toPNat' (atLetter (D + J₀) q)
        = if i = 0 then atLetter (D + J₀) q.derivative else 0 := by
    intro i _ q
    have hℓ : (((D + J₀ + i).toPNat' : ℕ+) : ℕ) = D + J₀ + i := by
      rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
    have hX : dh (D + J₀ + i).toPNat' (hK (D + J₀)) = if i = 0 then 1 else 0 := by
      rw [dh_hK, hℓ]
      exact if_congr (by omega) rfl rfl
    induction q using Polynomial.induction_on with
    | C a =>
      simp only [atLetter, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.derivative_C, Polynomial.eval₂_zero, ite_self]
      exact dh_rat _ a
    | add p q hp hq =>
      rw [map_add, dh_add, hp, hq, Polynomial.derivative_add, map_add]
      split_ifs <;> simp
    | monomial n a ih =>
      have e : (Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℚ)
          = (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by rw [pow_succ, mul_assoc]
      have hx : atLetter (D + J₀) Polynomial.X = hK (D + J₀) := by
        simp [atLetter]
      rw [e, map_mul, dh_mul, ih, hx, hX]
      simp only [Polynomial.derivative_mul (f := Polynomial.C a * Polynomial.X ^ n)
        (g := Polynomial.X), Polynomial.derivative_X, mul_one, map_add, map_mul, hx]
      split_ifs <;> ring
  unfold markerDirection
  rw [sum_eq_single 0]
  · rw [key 0 (mem_range.2 (Nat.succ_pos _)), ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_inv]
    have hW : PowerSeries.constantCoeff (wS h.left) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_wS, pairedW]
      simp [uA_zero]
    rw [hW, inv_one, one_mul]
  · intro i hi hi0
    rw [key i hi, ite_eq_right hi0, mul_zero]
  · intro hn
    exact absurd (mem_range.2 (Nat.succ_pos _)) hn

/-- **The data of `lem:lag-marker` on a literal pair.** -/
noncomputable def polynomialCaseSelf (h : Coequal F F N) {D : ℕ} (hD : 0 < D) (J₀ δ : ℕ) :
    PolynomialCase h D J₀ δ (Polynomial ℚ) where
  φ := atLetter (D + J₀)
  injective := by
    have htr : Transcendental ℚ (hK (D + J₀)) := by
      have hn : 0 < D + J₀ := by omega
      have e : hK (D + J₀)
          = algebraMap Lambda HField (MvPolynomial.X (D + J₀).toPNat') := by
        unfold hK hPos
        rw [dite_eq_left hn]
        congr 2
        exact PNat.eq (by rw [Nat.toPNat'_coe, ite_eq_left hn]; rfl)
      rw [e]
      have h1 : Transcendental ℚ (MvPolynomial.X (D + J₀).toPNat' : Lambda) :=
        MvPolynomial.transcendental_X ℚ _
      exact (transcendental_algebraMap_iff (IsFractionRing.injective Lambda HField)).2 h1
    have h2 := transcendental_iff_injective.1 htr
    intro p q hpq
    refine h2 ?_
    have : ∀ r, Polynomial.aeval (hK (D + J₀)) r = atLetter (D + J₀) r := fun r => by
      unfold atLetter
      rw [Polynomial.aeval_def, Polynomial.coe_eval₂RingHom]
      congr 1
    rw [this, this, hpq]
  d := Polynomial.derivative
  d_add := fun _ _ => Polynomial.derivative_add
  d_mul := fun _ _ => Polynomial.derivative_mul
  φ_d := fun x => (markerDirection_atLetter h hD x).symm
  r := Polynomial.X
  P := 0
  prime := Polynomial.prime_X
  pivot := fun n hn hd => by
    rw [Polynomial.derivative_X, mul_one] at hd
    have := Polynomial.X_dvd_iff.1 hd
    rw [← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ), Polynomial.coeff_C_zero] at this
    exact (Nat.cast_ne_zero.2 hn.ne') this
  factor := by
    rw [mul_zero, map_zero, logCoeff_self]

/-- **The hypotheses of `lem:lag-marker` are jointly satisfiable**, on any connected diagram and
any admissible offsets. -/
theorem lag_marker_hypotheses_satisfiable (h : Coequal F F N) {D J₀ δ : ℕ} (hD : 0 < D) :
    (∀ a ≤ N - (D + δ), ent h.xM (D + δ) a = 0) ∧
      ent h.xM (D + δ) (N - (D + J₀)) = 0 ∧
      Nonempty (PolynomialCase h D J₀ δ (Polynomial ℚ)) := by
  have z : ∀ i j, ent h.xM i j = 0 := fun i j => by
    rw [xM_self]
    unfold ent
    split_ifs <;> rfl
  exact ⟨fun a _ => z _ _, z _ _, ⟨polynomialCaseSelf h hD J₀ δ⟩⟩

end Coequal

end SkewExistenceAyb
