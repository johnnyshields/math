/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.CayleyHook
import EdreiRecon.SuperHook

/-!
# The Cayley germ at an integral point is a rational Schoenberg--Edrei symbol

`CayleyHook` reduces step (i) of `prop:app-no-finite` to `RectanglesPosUpTo`, positivity of the
rectangles of at most `M` rows in the reconstructed sequence `cayleyHatOf s` at `s = 1/(4M²)`, and
discharges it at `M = 1` from the defining recursion alone.  Past one row the recursion says
nothing about the sign of a determinant, and what is needed is the *parameters*: the bound `M` is
sharp, because `R_{r,k}` vanishes once `r` and `k` both exceed `M`, so no purely determinantal
induction can see it.

This module supplies the parameters.  At `a = M` the germ `D̂_a(z) = ((1+z/(2a))/(1-z/(2a)))^a` is
the rational symbol with `M` numerator parameters and `M` denominator parameters, all equal to
`c = 1/(2M)`, and `cayleyHatOf_eq_edreiSeq` proves it — whereupon `SuperHook`'s hook law
`𝒮_λ > 0 ⟺ λ_{b+1} ≤ a` decides every rectangle of at most `M` rows, since such a shape has
`λ_{M+1} = 0 ≤ M`.  So `rectanglesPosUpTo_cayleyHatOfZ` holds at every `M ≥ 1` and `hhook_all`
discharges the hook hypothesis outright.

The identification is a formal differential equation, not a coefficient computation.  Writing
`G = Σ c^n z^n` for the geometric factor and `W = (1+cz)G` for one Cayley factor, the recursion
defining `cayleyHatOf` is exactly `(1 - sz²)Y' = Y` at `s = c²` (`coeff_cayleyODE`,
`cayleyODE_mk_cayleyHatOf`), and `W^M` satisfies the same equation (`cayleyODE_cayleyFactor_pow`)
because `(1-cz)G = 1` forces `1 + (1+cz)G = 2G` and `2Mc = 1`.  Two solutions with the same
constant coefficient agree, by the recursion the equation *is* (`eq_of_cayleyODE`).

Sorry-free.
-/

namespace EdreiRecon

open PowerSeries

/-! ## One Cayley factor as a power series -/

section Factor

variable (c : ℝ)

/-- The single factor `(1+cz)/(1-cz)` of the Cayley germ, as a power series: the numerator
polynomial against the geometric series of the denominator parameter. -/
noncomputable def cayleyFactor : PowerSeries ℝ :=
  (1 + C c * X) * mk (geomSeq c)

theorem cayleyFactor_def : cayleyFactor c = (1 + C c * X) * mk (geomSeq c) := rfl

theorem derivative_mk_geomSeq :
    d⁄dX (mk (geomSeq c)) = C c * (mk (geomSeq c)) ^ 2 := by
  have hG : (1 - C c * X) * mk (geomSeq c) = 1 := mk_geomSeq_mul c
  have hd : d⁄dX ((1 - C c * X) * mk (geomSeq c)) = 0 := by rw [hG, derivative_one]
  rw [Derivation.leibniz] at hd
  simp only [smul_eq_mul, map_sub, derivative_one, Derivation.leibniz, derivative_C,
    derivative_X, smul_eq_mul, mul_one, mul_zero, add_zero, zero_sub] at hd
  have key : (1 - C c * X) * d⁄dX (mk (geomSeq c)) = C c * mk (geomSeq c) := by
    linear_combination hd
  calc d⁄dX (mk (geomSeq c))
      = ((1 - C c * X) * mk (geomSeq c)) * d⁄dX (mk (geomSeq c)) := by rw [hG, one_mul]
    _ = mk (geomSeq c) * ((1 - C c * X) * d⁄dX (mk (geomSeq c))) := by ring
    _ = C c * (mk (geomSeq c)) ^ 2 := by rw [key]; ring

/-- `(1-cz)G = 1` forces `1 + (1+cz)G = 2G`: the identity the differential equation turns on. -/
theorem one_add_cayleyFactor : 1 + cayleyFactor c = 2 * mk (geomSeq c) := by
  have hG : (1 - C c * X) * mk (geomSeq c) = 1 := mk_geomSeq_mul c
  rw [cayleyFactor_def]
  linear_combination -hG

theorem one_sub_sq_mul_sq_mk_geomSeq :
    (1 - C c * C c * X ^ 2) * (mk (geomSeq c)) ^ 2 = cayleyFactor c := by
  have hG : (1 - C c * X) * mk (geomSeq c) = 1 := mk_geomSeq_mul c
  rw [cayleyFactor_def]
  linear_combination ((1 + C c * X) * mk (geomSeq c)) * hG

theorem derivative_cayleyFactor :
    d⁄dX (cayleyFactor c) = C c * mk (geomSeq c) * (1 + cayleyFactor c) := by
  rw [cayleyFactor_def, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, derivative_one, Derivation.leibniz, derivative_C,
    derivative_X, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [derivative_mk_geomSeq]
  ring

/-- **`W^{m+1}` satisfies the Cayley equation.**  With `2(m+1)c = 1` the right-hand side is
`W^{m+1}` itself, which is the equation `cayleyHatOf` is defined by. -/
theorem cayleyODE_cayleyFactor_pow (m : ℕ) :
    (1 - C c * C c * X ^ 2) * d⁄dX (cayleyFactor c ^ (m + 1))
      = C (((m : ℝ) + 1) * (2 * c)) * cayleyFactor c ^ (m + 1) := by
  have hsq := one_sub_sq_mul_sq_mk_geomSeq c
  have hcast : ((m + 1 : ℕ) : PowerSeries ℝ) = C ((m : ℝ) + 1) := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) from by push_cast; ring]
    exact (map_natCast (C : ℝ →+* PowerSeries ℝ) (m + 1)).symm
  have hC2 : (C (2 : ℝ) : PowerSeries ℝ) = 2 := map_ofNat (C : ℝ →+* PowerSeries ℝ) 2
  have hRHS : (C (((m : ℝ) + 1) * (2 * c)) : PowerSeries ℝ)
      = 2 * C ((m : ℝ) + 1) * C c := by
    rw [map_mul, map_mul, hC2]; ring
  rw [derivative_pow, Nat.add_sub_cancel, derivative_cayleyFactor, one_add_cayleyFactor,
    hcast, hRHS, pow_succ]
  linear_combination (2 * C ((m : ℝ) + 1) * C c * cayleyFactor c ^ m) * hsq

end Factor

/-! ## The Cayley equation determines its solution -/

section ODE

variable {s : ℝ} {Y : PowerSeries ℝ}

/-- The coefficients of the Cayley operator `Y ↦ (1 - sz²)Y'`. -/
theorem coeff_cayleyOp (s : ℝ) (Y : PowerSeries ℝ) (n : ℕ) :
    coeff n ((1 - C s * X ^ 2) * d⁄dX Y)
      = ((n : ℝ) + 1) * coeff (n + 1) Y
        - s * (if 2 ≤ n then ((n : ℝ) - 1) * coeff (n - 1) Y else 0) := by
  rw [sub_mul, one_mul, map_sub, coeff_derivative, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : 2 ≤ n
  · rw [ite_eq_left h, ite_eq_left h, coeff_derivative, show n - 2 + 1 = n - 1 from by omega]
    have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub h]; norm_num
    rw [hc]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    ring

theorem coeff_cayleyODE_zero (h : (1 - C s * X ^ 2) * d⁄dX Y = Y) :
    coeff 1 Y = coeff 0 Y := by
  have hc : coeff 0 ((1 - C s * X ^ 2) * d⁄dX Y) = coeff 0 Y := by rw [h]
  rw [coeff_cayleyOp, ite_eq_right (by omega : ¬ (2 ≤ 0))] at hc
  simpa using hc

/-- **The recursion the Cayley equation is.**  Every solution satisfies
`(m+2)y_{m+2} = y_{m+1} + s·m·y_m`, which is the recursion defining `cayleyHatOf`. -/
theorem coeff_cayleyODE (h : (1 - C s * X ^ 2) * d⁄dX Y = Y) (m : ℕ) :
    ((m : ℝ) + 2) * coeff (m + 2) Y = coeff (m + 1) Y + s * (m : ℝ) * coeff m Y := by
  have hc : coeff (m + 1) ((1 - C s * X ^ 2) * d⁄dX Y) = coeff (m + 1) Y := by rw [h]
  rw [coeff_cayleyOp] at hc
  match m with
  | 0 =>
      rw [ite_eq_right (by omega : ¬ (2 ≤ 0 + 1))] at hc
      push_cast at hc ⊢
      linear_combination hc
  | (j + 1) =>
      rw [ite_eq_left (by omega : 2 ≤ j + 1 + 1), show j + 1 + 1 - 1 = j + 1 from by omega] at hc
      push_cast at hc ⊢
      linear_combination hc

/-- The converse: the recursion forces the equation. -/
theorem cayleyODE_of_coeff {s : ℝ} {Y : PowerSeries ℝ} (h1 : coeff 1 Y = coeff 0 Y)
    (hrec : ∀ m : ℕ, ((m : ℝ) + 2) * coeff (m + 2) Y
      = coeff (m + 1) Y + s * (m : ℝ) * coeff m Y) :
    (1 - C s * X ^ 2) * d⁄dX Y = Y := by
  ext n
  rw [coeff_cayleyOp]
  match n with
  | 0 =>
      rw [ite_eq_right (by omega : ¬ (2 ≤ 0))]
      push_cast
      linear_combination h1
  | 1 =>
      rw [ite_eq_right (by omega : ¬ (2 ≤ 1))]
      have h := hrec 0
      push_cast at h ⊢
      linear_combination h
  | (k + 2) =>
      rw [ite_eq_left (by omega : 2 ≤ k + 2), show k + 2 - 1 = k + 1 from by omega]
      have h := hrec (k + 1)
      push_cast at h ⊢
      linear_combination h

/-- Two solutions with the same constant coefficient are equal: the recursion determines every
coefficient from `y_0`. -/
theorem eq_of_cayleyODE {Z : PowerSeries ℝ} (hY : (1 - C s * X ^ 2) * d⁄dX Y = Y)
    (hZ : (1 - C s * X ^ 2) * d⁄dX Z = Z) (h0 : coeff 0 Y = coeff 0 Z) : Y = Z := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h0
    | 1 => rw [coeff_cayleyODE_zero hY, coeff_cayleyODE_zero hZ, h0]
    | (m + 2) =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      have hy := coeff_cayleyODE hY m
      have hz := coeff_cayleyODE hZ m
      have hne : ((m : ℝ) + 2) ≠ 0 := by positivity
      refine mul_left_cancel₀ hne ?_
      rw [hy, hz, h1, h2]

end ODE

/-! ## The identification, and the rectangles it decides -/

section Identify

/-- The Cayley germ solves its own equation: `cayleyHatOf_rec` restated as a differential
equation. -/
theorem cayleyODE_mk_cayleyHatOf (s : ℝ) :
    (1 - C s * X ^ 2) * d⁄dX (mk (cayleyHatOf s)) = mk (cayleyHatOf s) := by
  refine cayleyODE_of_coeff ?_ ?_
  · simp
  · intro m
    simp only [coeff_mk]
    have h := cayleyHatOf_rec s m
    linear_combination h

theorem mk_edreiSeq_replicate (c : ℝ) (M : ℕ) :
    mk (edreiSeq (List.replicate M c) (List.replicate M c)) = cayleyFactor c ^ M := by
  rw [edreiSeq, mk_convSeqList]
  simp [mk_rootSeq, cayleyFactor_def, mul_pow]

theorem cayleyODE_mk_edreiSeq {c : ℝ} {m : ℕ} (hc : 2 * ((m : ℝ) + 1) * c = 1) :
    (1 - C (c ^ 2) * X ^ 2)
        * d⁄dX (mk (edreiSeq (List.replicate (m + 1) c) (List.replicate (m + 1) c)))
      = mk (edreiSeq (List.replicate (m + 1) c) (List.replicate (m + 1) c)) := by
  rw [mk_edreiSeq_replicate,
    show (C (c ^ 2) : PowerSeries ℝ) = C c * C c from by rw [pow_two, map_mul],
    cayleyODE_cayleyFactor_pow,
    show ((m : ℝ) + 1) * (2 * c) = 1 from by linarith, map_one, one_mul]

/-- **The Cayley germ at an integral point is a rational Schoenberg--Edrei symbol.**  At
`a = M = m+1`, `D̂_a` is the symbol with `M` numerator and `M` denominator parameters, all equal
to `c = 1/(2M)`.  Both sides solve `(1 - c²z²)Y' = Y` with `Y(0) = 1`. -/
theorem cayleyHatOf_eq_edreiSeq {c : ℝ} {m : ℕ} (hc : 2 * ((m : ℝ) + 1) * c = 1) :
    cayleyHatOf (c ^ 2) = edreiSeq (List.replicate (m + 1) c) (List.replicate (m + 1) c) :=
  seq_eq_of_mk_eq (eq_of_cayleyODE (cayleyODE_mk_cayleyHatOf (c ^ 2))
    (cayleyODE_mk_edreiSeq hc) (by simp))

theorem cayleyHatOfZ_eq_extendZ (s : ℝ) : cayleyHatOfZ s = extendZ (cayleyHatOf s) := by
  funext j
  rw [cayleyHatOfZ, extendZ]
  by_cases h : 0 ≤ j
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]

/-- **The rectangle hypothesis of `prop:app-no-finite`, at every `M ≥ 1`.**  The hook law
`𝒮_λ > 0 ⟺ λ_{M+1} ≤ M` decides it: a rectangle of at most `M` rows has `λ_{M+1} = 0`. -/
theorem rectanglesPosUpTo_cayleyHatOfZ {M : ℕ} (hM : 1 ≤ M) :
    RectanglesPosUpTo (cayleyHatOfZ (1 / (4 * (M : ℝ) ^ 2))) M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  intro k i hk1 hkM hi
  set c : ℝ := 1 / (2 * ((m : ℝ) + 1)) with hcdef
  have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hcpos : 0 < c := by rw [hcdef]; positivity
  have hc : 2 * ((m : ℝ) + 1) * c = 1 := by rw [hcdef]; field_simp
  have hs : (1 : ℝ) / (4 * (((m + 1 : ℕ)) : ℝ) ^ 2) = c ^ 2 := by
    rw [hcdef]; push_cast; field_simp; ring
  have hrep : ∀ N : ℕ, (List.range N).map (fun _ : ℕ => c) = List.replicate N c := by
    intro N; simp
  rw [hs, cayleyHatOfZ_eq_extendZ, ← jacobiTrudi_const]
  refine jacobiTrudi_pos_of_hook (b := m + 1) (a := m + 1) (β := fun _ => c) (α := fun _ => c)
    (fun _ _ => hcpos) (fun _ _ => hcpos) ?_ (fun _ : Fin k => i) (fun _ _ _ => le_rfl) ?_
  · intro n
    rw [cayleyHatOf_eq_edreiSeq hc, ← hrep (m + 1)]
    exact edreiSeq_eq_superHom (fun _ => c) (fun _ => c) (m + 1) (m + 1) n
  · intro j hj
    have := j.isLt
    omega

/-- **`hhook` at every `M ≥ 1`, unconditionally.**  This is step (i) of `prop:app-no-finite`
with nothing left over: `CayleyHook.hhook_one` was the case `M = 1`. -/
theorem hhook_all {ι : Type*} {r : ι → ℕ} (lam : ∀ i, Fin (r i) → ℤ) {M : ℕ} (hM : 1 ≤ M)
    (hrows : ∀ i, r i ≤ M) (hanti : ∀ i, Antitone (lam i)) (hnonneg : ∀ i j, 0 ≤ lam i j) :
    ∀ i, 0 < jacobiTrudi (cayleyHatOfZ (1 / (4 * (M : ℝ) ^ 2))) (lam i) :=
  hhook_of_rectangles lam (rectanglesPosUpTo_cayleyHatOfZ hM) hrows hanti hnonneg

/-- **`prop:app-no-finite` in full.**  For every finite family of partitions there is a
noninteger `a > 1` at which every straight test is positive while the germ stops being rational.
`CayleyHook.exists_noninteger_of_one_row` was this at one row only. -/
theorem exists_noninteger_all {ι : Type*} [Finite ι] {r : ι → ℕ}
    (lam : ∀ i, Fin (r i) → ℤ) {M : ℕ} (hM : 1 ≤ M) (hrows : ∀ i, r i ≤ M)
    (hanti : ∀ i, Antitone (lam i)) (hnonneg : ∀ i j, 0 ≤ lam i j) :
    ∃ a : ℝ, 1 < a ∧ (∀ n : ℤ, (n : ℝ) ≠ a) ∧
      (∀ i, 0 < jacobiTrudi (cayleyHatOfZ (1 / (4 * a ^ 2))) (lam i)) ∧
      ¬ IsRationalSeries (cayleySeries a) :=
  exists_noninteger_of_jacobiTrudi_pos lam (M := M) hM
    (hhook_all lam hM hrows hanti hnonneg)

end Identify

end EdreiRecon
