/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PeriodMotion.lean (cited clock)
import SkewRestorationClock.Operators.Motion

/-!
# The motion of the strip projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`, `eq:period-motion`).

**The reading of the strip signals.**  The paper defines the strip signals `u`, `v = 𝓗 u` "by
compatible finite prefixes using the actual head and private cuts" and says the actual head
"restores just one seat of one signal", with a coefficient `a` that is nonzero, lies in the low
field, and is a scalar "at physical degree zero".  We read this as follows.  Let `C` be the allowed
input phases and `I` the prohibited output phases of the neutral period, on the degrees
`0, …, m`, `m ∉ I`.  A *strip signal pair* is a series `u` and `v = 𝓗 u` with

* `u` supported on `C ∪ {0}` (degrees `≤ m`): the support constraint on the input;
* `v` vanishing on `I`: the constraint on the prohibited outputs;
* the constant coefficient `a = u(0) ≠ 0`, the restored seat, which may depend on the letters.

For the ordinary signal `U = 1 - L 𝓗` one has `a = 1`.  Then `P = M_{1/u} L M_v`.

* `partial_projOpOf`: for any series `g` with `u⁻¹ ∂u ≡ -g` through degree `m`, the variation
  `∂_f P = [M_g, P] + P M_f (1 - P)`.  This is the proof of `eq:motion` (Operators) with the
  logarithmic variation of the signal as a parameter.
* `strip_log_derivative`: for a strip signal pair, `u⁻¹ ∂_f u = -P f + (∂ a / a) 1` through degree
  `m`: the first formula of `eq:period-motion`.
* `strip_partial_proj`: the second formula of `eq:period-motion`; the scalar `∂ a / a` cancels
  between the two exterior multipliers.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

section Motion

variable {K : Type*} [Field K] (D : Derivation ℤ K K) {m : ℕ}
  {H f : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
  (hL : IsPaddedInverse (mulMat m H) L C I) (hlast : Fin.last m ∉ I)

include hL hlast in
/-- **`eq:motion` with the log-variation of the signal as a parameter.**  Let `u` have nonzero
constant term and `g` a series with `u⁻¹ ∂u ≡ -g` through degree `m`.  Then for
`P = M_{1/u} L M_{H u}`, `∂_f P = [M_g, P] + P M_f (1 - P)`. -/
theorem partial_projOpOf (hD : IsVariation D m H f) {u g : K⟦X⟧} (hu : constantCoeff u ≠ 0)
    (hq' : ∀ n, n ≤ m → coeff n (u⁻¹ * serD D u) = -coeff n g) :
    matD D (projOpOf L H u) =
      (mulMat m g * projOpOf L H u - projOpOf L H u * mulMat m g)
        + projOpOf L H u * mulMat m f * (1 - projOpOf L H u) := by
  set U := u with hUdef
  have hU : constantCoeff U ≠ 0 := hu
  set Pf := g with hPf
  set q := U⁻¹ * serD D U with hq
  set A := mulMat m U⁻¹ with hA
  set B := mulMat m (H * U) with hB
  have hP : projOpOf L H u = A * L * B := rfl
  have hDA : matD D A = A * mulMat m Pf := by
    rw [hA, matD_mulMat, ← mulMat_mul]
    apply mulMat_congr
    intro n hn
    rw [serD_inv D hU, map_neg, show U⁻¹ * U⁻¹ * serD D U = U⁻¹ * q by rw [hq]; ring,
      coeff_mul_congr_right (b' := -Pf) (N := m) (fun k hk => by rw [hq' k hk, map_neg]) hn,
      mul_neg, map_neg, neg_neg]
  have hsU : serD D U = U * q := by
    rw [hq, ← mul_assoc, PowerSeries.mul_inv_cancel _ hU, one_mul]
  have hcoef : ∀ n, n < m → coeff n (serD D (H * U)) = coeff n (H * U * (f - Pf)) := by
    intro n hn
    rw [serD_mul, map_add,
      coeff_mul_congr (f' := H * f) (g := U) (g' := U) (B := m) hD (fun _ _ => rfl) hn, hsU,
      show H * (U * q) = (H * U) * q by ring,
      coeff_mul_congr_right (a := H * U) (b := q) (b' := -Pf) (N := m)
        (fun k hk => by rw [hq' k hk, map_neg]) hn.le, ← map_add]
    congr 1
    ring
  have hDB : L * matD D B = L * (B * (mulMat m f - mulMat m Pf)) := by
    refine mul_eq_of_rows hL.col_eq_zero fun i hi j => ?_
    rw [hB, matD_mulMat, ← mulMat_sub, ← mulMat_mul, mulMat_apply, mulMat_apply]
    have hi' := lt_of_mem hlast hi
    split_ifs with h
    · exact hcoef _ (by omega)
    · rfl
  have hDL := projection_variation D hL hlast hD
  have hAMp : A * mulMat m Pf = mulMat m Pf * A := mulMat_comm _ _
  have hAMf : A * mulMat m f = mulMat m f * A := mulMat_comm _ _
  have hBA : B * A = mulMat m H := mulMat_mul_inv_mul H U hU
  have hHf : mulMat m (H * f) = B * A * mulMat m f := by rw [hBA, mulMat_mul]
  have hBMfA : B * A * mulMat m f = B * mulMat m f * A := by
    rw [Matrix.mul_assoc, hAMf, ← Matrix.mul_assoc]
  have e1 : A * mulMat m Pf * L * B = mulMat m Pf * (A * L * B) := by
    rw [hAMp]; simp only [Matrix.mul_assoc]
  have e2 : A * (L * mulMat m (H * f) * L) * B = (A * L * B) * mulMat m f * (A * L * B) := by
    rw [hHf, hBMfA]; simp only [Matrix.mul_assoc]
  have e3 : A * (L * (B * (mulMat m f - mulMat m Pf))) =
      (A * L * B) * mulMat m f - (A * L * B) * mulMat m Pf := by
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  rw [hP, matD_mul D (A * L) B, matD_mul D A L, hDA, hDL, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc A L (matD D B), hDB, e1, e2, e3, Matrix.mul_sub,
    Matrix.mul_one]
  abel

end Motion

section Strip

variable {K : Type*} [Field K] (D : Derivation ℤ K K) {m : ℕ}
  {H f : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- **A strip signal pair** (the reading described in the module header): `u` is supported on
`C ∪ {0}` in degrees `≤ m`, has nonzero constant term (the restored seat), and `v = H u` vanishes
on the prohibited outputs `I`. -/
structure IsStripSignal (m : ℕ) (C I : Finset (Fin (m + 1))) (H u : K⟦X⟧) : Prop where
  zero_notMem : (0 : Fin (m + 1)) ∉ C
  supp : ∀ i : Fin (m + 1), i ≠ 0 → i ∉ C → coeff (i : ℕ) u = 0
  const_ne : constantCoeff u ≠ 0
  vanish : ∀ i ∈ I, coeff (i : ℕ) (H * u) = 0

/-- The series with coefficient vector `P f` in degrees `0, …, m`, for `P = M_{1/u} L M_{H u}`. -/
noncomputable def stripPf (m : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H u f : K⟦X⟧) :
    K⟦X⟧ := ofVec m (projOpOf L H u *ᵥ coeffVec m f)

omit [Field K] in
theorem mulVec_eq_of_supp {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    {M L : Matrix n n R} {C I : Finset n} (h : IsPaddedInverse M L C I) {w : n → R}
    (hw : ∀ c ∉ C, w c = 0) : L *ᵥ (M *ᵥ w) = w := by
  have hind : indicator (R := R) C *ᵥ w = w := by
    ext c
    rw [indicator, Matrix.mulVec_diagonal]
    by_cases hc : c ∈ C <;> simp [hc, hw c]
  calc L *ᵥ (M *ᵥ w) = (L * M) *ᵥ w := by rw [Matrix.mulVec_mulVec]
    _ = (L * M) *ᵥ (indicator (R := R) C *ᵥ w) := by rw [hind]
    _ = (L * M * indicator (R := R) C) *ᵥ w := by rw [Matrix.mulVec_mulVec]
    _ = indicator (R := R) C *ᵥ w := by rw [h.mul_mul_indicator]
    _ = w := hind

/-- **`eq:period-motion`, first formula.**  For a strip signal pair, with `c = ∂a / a`,
`a = u(0)`, `u⁻¹ ∂_f u = -P f + c` through degree `m`. -/
theorem strip_log_derivative (hL : IsPaddedInverse (mulMat m H) L C I) (hlast : Fin.last m ∉ I)
    (hD : IsVariation D m H f) {u : K⟦X⟧} (hS : IsStripSignal m C I H u) :
    ∀ n, n ≤ m → coeff n (u⁻¹ * serD D u) =
      -coeff n (stripPf m L H u f - PowerSeries.C (D (constantCoeff u) / constantCoeff u)) := by
  set u0 := constantCoeff u with hu0
  set c := D u0 / u0 with hc
  set v := H * u with hv
  set r : K⟦X⟧ := serD D u - PowerSeries.C c * u with hr
  -- `r` is supported on `C`
  have hrC : ∀ i : Fin (m + 1), i ∉ C → coeffVec m r i = 0 := by
    intro i hi
    simp only [coeffVec, hr, map_sub, coeff_serD, coeff_C_mul]
    by_cases h0 : i = 0
    · subst h0
      simp only [Fin.val_zero, coeff_zero_eq_constantCoeff_apply, ← hu0]
      rw [hc, div_mul_cancel₀ _ hS.const_ne, sub_self]
    · rw [hS.supp i h0 hi]
      simp
  -- the equations on the prohibited outputs
  have hrI : ∀ i ∈ I, coeff (i : ℕ) (H * r) = -coeff (i : ℕ) (f * v) := by
    intro i hi
    have hi' : (i : ℕ) < m := lt_of_mem hlast hi
    have h1 : coeff (i : ℕ) (serD D v) = 0 := by
      rw [coeff_serD, hS.vanish i hi, map_zero]
    have h2 : serD D v = serD D H * u + (H * r + PowerSeries.C c * v) := by
      rw [hv, serD_mul]
      have : serD D u = r + PowerSeries.C c * u := by rw [hr]; ring
      rw [this]; ring
    rw [h2, map_add, map_add, coeff_C_mul, hS.vanish i hi,
      coeff_mul_congr (f' := H * f) (g := u) (g' := u) (B := m) hD (fun _ _ => rfl) hi'] at h1
    have e : H * f * u = f * v := by rw [hv]; ring
    rw [e] at h1
    linear_combination h1
  have hrv : coeffVec m r = -(L *ᵥ coeffVec m (f * v)) := by
    have h := mulVec_eq_of_supp hL hrC
    rw [mulMat_mulVec] at h
    rw [← h, ← Matrix.mulVec_neg]
    refine mulVec_congr_of_rows hL.col_eq_zero fun i hi => ?_
    simp only [coeffVec, Pi.neg_apply]
    exact hrI i hi
  -- the logarithmic derivative
  intro n hn
  have hu_inv : u⁻¹ * serD D u = u⁻¹ * r + PowerSeries.C c := by
    have : serD D u = r + PowerSeries.C c * u := by rw [hr]; ring
    rw [this, mul_add, show u⁻¹ * (PowerSeries.C c * u) = PowerSeries.C c * (u⁻¹ * u) by ring,
      PowerSeries.inv_mul_cancel u hS.const_ne, mul_one]
  have hPf : projOpOf L H u *ᵥ coeffVec m f = mulMat m u⁻¹ *ᵥ (L *ᵥ coeffVec m (f * v)) := by
    unfold projOpOf
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec,
      show H * u * f = f * v by rw [hv]; ring]
  have hvec : coeffVec m (u⁻¹ * r) = -(projOpOf L H u *ᵥ coeffVec m f) := by
    rw [← mulMat_mulVec, hrv, Matrix.mulVec_neg, hPf]
  have h1 : coeff n (u⁻¹ * r) = -coeff n (stripPf m L H u f) := by
    have := congrFun hvec ⟨n, by omega⟩
    simp only [coeffVec, Pi.neg_apply] at this
    rw [this, stripPf, coeff_ofVec_of_lt _ (by omega)]
  rw [hu_inv, map_add, h1, map_sub]
  ring

omit [Field K] in
theorem mulMat_C' {R : Type*} [CommRing R] (c : R) :
    mulMat m (PowerSeries.C c) = c • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
  ext i j
  rw [mulMat_apply]
  by_cases h : (j : ℕ) ≤ i
  · by_cases hij : i = j
    · subst hij; simp
    · have : (i : ℕ) - j ≠ 0 := by
        intro h0; apply hij; ext; omega
      simp [h, coeff_C, this, Matrix.one_apply, hij]
  · have hne : i ≠ j := fun h' => h (h' ▸ le_refl _)
    simp [h, Matrix.one_apply, hne]

/-- **`eq:period-motion`, second formula.**  For a strip signal pair and `P = M_{1/u} L M_{H u}`,
`∂_f P = [M_{P f}, P] + P M_f (1 - P)`: the scalar `∂a / a` cancels between the two exterior
multipliers. -/
theorem strip_partial_proj (hL : IsPaddedInverse (mulMat m H) L C I) (hlast : Fin.last m ∉ I)
    (hD : IsVariation D m H f) {u : K⟦X⟧} (hS : IsStripSignal m C I H u) :
    matD D (projOpOf L H u) =
      (mulMat m (stripPf m L H u f) * projOpOf L H u -
          projOpOf L H u * mulMat m (stripPf m L H u f))
        + projOpOf L H u * mulMat m f * (1 - projOpOf L H u) := by
  have h := partial_projOpOf D hL hlast hD hS.const_ne
    (g := stripPf m L H u f - PowerSeries.C (D (constantCoeff u) / constantCoeff u))
    (fun n hn => strip_log_derivative D hL hlast hD hS n hn)
  rw [h, mulMat_sub, mulMat_C']
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  abel

end Strip
