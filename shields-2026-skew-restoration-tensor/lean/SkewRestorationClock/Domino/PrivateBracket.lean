/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateBracket.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateCommutator
import SkewRestorationClock.Domino.CycBridge

/-!
# `lem:two-input`: the bracket identity on a private row

Formalizes `shields-2026-skew-restoration-clock.tex`, proof of `lem:two-input`: "Differentiate the common
private row of `eq:positioned` on input `e_l` with pulse `e_j`.  In the difference of the two motion
identities all terms with exterior `Λ` vanish.  The product `(Λ e_j)(Λ e_l)` also has zero coefficient at a
private row `0 ≤ i ≤ b_*`, since two nonnegative indices adding to `i` cannot both be multiples of `g`.
Expanding the remaining product difference gives on this row
`[M_{Λ e_j}, P] e_l + [M_{Λ e_l}, P] e_j = 0`."

Let `P`, `Q` be cyclic matrices with the motion formula `∂_j P = motMat P e_j + E_P` (error `E_P`
invisible at the rows `≤ b`), `Λ = P - Q`.

* `cycApply_motMat` (`MixedMod`): `motMat P f` applied to `x` is
  `(P f) (P x) - P((P f) x) + P(f (x - P x))`.
* `lambda_row_zero`: if the rows `i ≤ b`, `g ∤ i`, of `P z^k` and `Q z^k` agree for all `k`
  (`eq:positioned`), then `Λ x` has zero coefficient at those rows for every series `x`.
* `bracket_core`, `bracket_identity`: `[z^i]( (Λ e_j)(P e_l) - P((Λ e_j) e_l) + (Λ e_l)(P e_j) - P((Λ e_l) e_j) ) = 0`.
* `bracket_identity_zero`: the same for pulse zero from `motMat P 1 = 0`, `motMat Q 1 = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem lambda_row_zero (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {b g : ℕ}
    (hpos : ∀ k i : ℕ, ¬ g ∣ i → i ≤ b → coeff i (cycApply P (X ^ k)) = coeff i (cycApply Q (X ^ k)))
    {i : ℕ} (hib : i ≤ b) (hig : ¬ g ∣ i) (x : LambdaField⟦X⟧) :
    coeff i (cycApply P x - cycApply Q x) = 0 := by
  rw [show cycApply P x = cycApply P (x * 1) by rw [mul_one],
    show cycApply Q x = cycApply Q (x * 1) by rw [mul_one], map_sub, coeff_cycApply_sum hp,
    coeff_cycApply_sum hp, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← mul_sub, mul_one, hpos k i hig hib, sub_self, mul_zero]

theorem serD_X_pow_zero (D : SkewRestorationClock.Ribbon.DerOn LambdaField) (k : ℕ) :
    serD D ((X : LambdaField⟦X⟧) ^ k) = 0 := by
  ext n
  rw [coeff_serD, coeff_X_pow]
  split_ifs <;> simp

theorem coeff_mul_row_zero {Lj Ll : LambdaField⟦X⟧} {b g i : ℕ} (hib : i ≤ b) (hig : ¬ g ∣ i)
    (hj : ∀ a, a ≤ b → ¬ g ∣ a → coeff a Lj = 0) (hl : ∀ a, a ≤ b → ¬ g ∣ a → coeff a Ll = 0) :
    coeff i (Lj * Ll) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = i := by simpa using hx
  by_cases hga : g ∣ x.1
  · have hgc : ¬ g ∣ x.2 := fun h => hig (by rw [← hx']; exact dvd_add hga h)
    rw [hl x.2 (by omega) hgc, mul_zero]
  · rw [hj x.1 (by omega) hga, zero_mul]

/-- **`eq:private-bracket`, symmetric form, from the motion equation of the common row**: if
`(motMat P e_j) e_l` and `(motMat Q e_j) e_l` agree at the private row `i`, and the private rows `≤ b`
of `P z^k`, `Q z^k` agree for all `k` (`eq:positioned`), then `Λ = P - Q` satisfies
`[M_{Λ e_j}, P] e_l + [M_{Λ e_l}, P] e_j = 0` at `i`. -/
theorem bracket_core (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {b g : ℕ} (j l : ℕ)
    (hpos : ∀ k i : ℕ, ¬ g ∣ i → i ≤ b → coeff i (cycApply P (X ^ k)) = coeff i (cycApply Q (X ^ k)))
    {i : ℕ} (hib : i ≤ b) (hig : ¬ g ∣ i)
    (hE1 : coeff i (cycApply (motMat P (X ^ j)) (X ^ l)) =
      coeff i (cycApply (motMat Q (X ^ j)) (X ^ l))) :
    coeff i ((cycApply P (X ^ j) - cycApply Q (X ^ j)) * cycApply P (X ^ l) -
        cycApply P ((cycApply P (X ^ j) - cycApply Q (X ^ j)) * X ^ l) +
      ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * cycApply P (X ^ j) -
        cycApply P ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * X ^ j))) = 0 := by
  set Pj := cycApply P (X ^ j) with hPj
  set Pl := cycApply P (X ^ l) with hPl
  set Qj := cycApply Q (X ^ j) with hQj
  set Ql := cycApply Q (X ^ l) with hQl
  have hΛ := lambda_row_zero hp hpos hib hig
  have hΛ' : ∀ k a : ℕ, a ≤ b → ¬ g ∣ a →
      coeff a (cycApply P (X ^ k) - cycApply Q (X ^ k)) = 0 := fun k a ha hga => by
    rw [map_sub, hpos k a hga ha, sub_self]
  rw [cycApply_motMat hp, cycApply_motMat hp] at hE1
  have hprod : coeff i ((Pj - Qj) * (Pl - Ql)) = 0 :=
    coeff_mul_row_zero hib hig (fun a ha hga => hΛ' j a ha hga) (fun a ha hga => hΛ' l a ha hga)
  have h1 := hΛ (Qj * X ^ l)
  have h2 := hΛ (X ^ j * Ql)
  have h3 := hΛ (X ^ j * X ^ l)
  -- expand
  have key : (Pj * Pl - cycApply P (Pj * X ^ l) + cycApply P (X ^ j * (X ^ l - Pl))) -
      (Qj * Ql - cycApply Q (Qj * X ^ l) + cycApply Q (X ^ j * (X ^ l - Ql))) =
      ((Pj - Qj) * Pl - cycApply P ((Pj - Qj) * X ^ l) +
        ((Pl - Ql) * Pj - cycApply P ((Pl - Ql) * X ^ j))) - (Pj - Qj) * (Pl - Ql) -
        (cycApply P (Qj * X ^ l) - cycApply Q (Qj * X ^ l)) +
        (cycApply P (X ^ j * X ^ l) - cycApply Q (X ^ j * X ^ l)) -
        (cycApply P (X ^ j * Ql) - cycApply Q (X ^ j * Ql)) := by
    have e1 : cycApply P ((Pj - Qj) * X ^ l) = cycApply P (Pj * X ^ l) - cycApply P (Qj * X ^ l) := by
      rw [sub_mul]; exact map_sub (cycHom P) _ _
    have e2 : cycApply P ((Pl - Ql) * X ^ j) = cycApply P (Pl * X ^ j) - cycApply P (Ql * X ^ j) := by
      rw [sub_mul]; exact map_sub (cycHom P) _ _
    have e3 : cycApply P (X ^ j * (X ^ l - Pl)) = cycApply P (X ^ j * X ^ l) - cycApply P (X ^ j * Pl) := by
      rw [mul_sub]; exact map_sub (cycHom P) _ _
    have e4 : cycApply Q (X ^ j * (X ^ l - Ql)) = cycApply Q (X ^ j * X ^ l) - cycApply Q (X ^ j * Ql) := by
      rw [mul_sub]; exact map_sub (cycHom Q) _ _
    have c1 : Pl * X ^ j = X ^ j * Pl := mul_comm _ _
    have c2 : Ql * X ^ j = X ^ j * Ql := mul_comm _ _
    rw [e1, e2, e3, e4, c1, c2]
    ring

  have hdiff : coeff i ((Pj * Pl - cycApply P (Pj * X ^ l) + cycApply P (X ^ j * (X ^ l - Pl))) -
      (Qj * Ql - cycApply Q (Qj * X ^ l) + cycApply Q (X ^ j * (X ^ l - Ql)))) = 0 := by
    rw [map_sub, hE1, sub_self]
  rw [key] at hdiff
  simp only [map_sub, map_add] at hdiff h1 h2 h3 ⊢
  linear_combination hdiff + hprod + h1 - h3 + h2


/-- **`eq:private-bracket`, symmetric form** for a positive pulse `j`: the motion formula for `∂_j`
(errors invisible at the rows `≤ b`) gives the equation of the common row. -/
theorem bracket_identity (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {b g : ℕ}
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField) (j l : ℕ)
    {EP EQ : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hP : matD (serDer D) P = motMat P (X ^ j) + EP)
    (hQ : matD (serDer D) Q = motMat Q (X ^ j) + EQ)
    (hEP : ∀ i, i ≤ b → ∀ x, coeff i (cycApply EP x) = 0)
    (hEQ : ∀ i, i ≤ b → ∀ x, coeff i (cycApply EQ x) = 0)
    (hpos : ∀ k i : ℕ, ¬ g ∣ i → i ≤ b → coeff i (cycApply P (X ^ k)) = coeff i (cycApply Q (X ^ k)))
    {i : ℕ} (hib : i ≤ b) (hig : ¬ g ∣ i) :
    coeff i ((cycApply P (X ^ j) - cycApply Q (X ^ j)) * cycApply P (X ^ l) -
        cycApply P ((cycApply P (X ^ j) - cycApply Q (X ^ j)) * X ^ l) +
      ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * cycApply P (X ^ j) -
        cycApply P ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * X ^ j))) = 0 := by
  refine bracket_core hp j l hpos hib hig ?_
  have hE1 : coeff i (cycApply (matD (serDer D) P) (X ^ l)) =
      coeff i (cycApply (matD (serDer D) Q) (X ^ l)) := by
    rw [cycApply_matD_of_zero D hp P (serD_X_pow_zero D l),
      cycApply_matD_of_zero D hp Q (serD_X_pow_zero D l), coeff_serD, coeff_serD,
      hpos l i hig hib]
  rw [hP, hQ, cycApply_add, cycApply_add, map_add, map_add, hEP i hib, hEQ i hib, add_zero,
    add_zero] at hE1
  exact hE1

/-- **The pulse zero** (`At pulse zero use the algebraic zero of eq:period-motion`): when
`motMat P 1 = 0` and `motMat Q 1 = 0` (`P` and `Q` idempotent with `P 1`, `Q 1` constants `0` or `1`,
`motMat_one`), the bracket identity holds for `j = 0` with no derivation. -/
theorem bracket_identity_zero (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {b g : ℕ}
    (l : ℕ) (hP : motMat P 1 = 0) (hQ : motMat Q 1 = 0)
    (hpos : ∀ k i : ℕ, ¬ g ∣ i → i ≤ b → coeff i (cycApply P (X ^ k)) = coeff i (cycApply Q (X ^ k)))
    {i : ℕ} (hib : i ≤ b) (hig : ¬ g ∣ i) :
    coeff i ((cycApply P (X ^ 0) - cycApply Q (X ^ 0)) * cycApply P (X ^ l) -
        cycApply P ((cycApply P (X ^ 0) - cycApply Q (X ^ 0)) * X ^ l) +
      ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * cycApply P (X ^ 0) -
        cycApply P ((cycApply P (X ^ l) - cycApply Q (X ^ l)) * X ^ 0))) = 0 := by
  refine bracket_core hp 0 l hpos hib hig ?_
  rw [pow_zero, hP, hQ]

end SkewRestorationClock.Domino
