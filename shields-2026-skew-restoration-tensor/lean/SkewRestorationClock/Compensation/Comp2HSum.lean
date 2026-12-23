/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HSum.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.Comp2LogDeriv
import SkewRestorationClock.Compensation.Comp2NormalLift
import SkewRestorationClock.Compensation.FreeAction

/-!
# The action of a free head on `R_0` from the normal border identity

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action`): "Differentiate it logarithmically by `f°_{a,v}`.  The two
source ends give `-(A' + B') v` on this shifted head. ... the opposite selected child on the left
gives `-B v` ... The free square has both cuts; its two gauges and all entries use only letters
through `w < S`.  Testing the low basis of `R_0` lifts the equality off the normal."

`hsum_of_normal_border` assembles the argument.  The congruence `U_H U_Y ≡ U_L U_R` modulo
`(f, z^{m+1})` (`eq:normal-border`, `m = a p + w`) of unit series with regular coefficients and a
local direction `D` with `D f = 0` give `ℓ_H + ℓ_Y ≡ ℓ_L + ℓ_R` (`logDeriv_sum_congr`).  On the head
degrees `a p + j`, `0 ≤ j ≤ w`, the four logarithmic derivatives are the named inputs: the free
square `-P v`, the opposite selected child `-B v`, and the two source ends `-A' v`, `-B' v`.  The
resulting vector `A' v + B' v - P v - B v` has entries free of the pole letter, so it vanishes
(`eq_zero_of_letterFree_of_fSmall`): `P v + B v = (A' + B') v`, the input `hsum` of
`free_head_action_of_sum`.  `free_action_of_normal_border` composes with `eq:two-frames` to give
`AgreesOnR0 W A P`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid PowerSeries Matrix

/-- **`hsum` from the normal border identity.** -/
theorem hsum_of_normal_border {S : ℕ+} {γ f : Lambda} (hf : Prime f)
    (hfγ : f = MvPolynomial.X S + γ) (hγ : S ∉ γ.vars) (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : D (algebraMap Lambda LambdaField f) = 0) {m a0 w : ℕ} (hm : a0 + w ≤ m)
    {UH UY UL UR : LambdaField⟦X⟧} (h0H : constantCoeff UH = 1) (h0Y : constantCoeff UY = 1)
    (h0L : constantCoeff UL = 1) (h0R : constantCoeff UR = 1)
    (lH : LocSeries f m UH) (lY : LocSeries f m UY) (lL : LocSeries f m UL)
    (lR : LocSeries f m UR) (hnb : SmallSeries f m (UH * UY - UL * UR))
    (P B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (v : Fin (w + 1) → LambdaField)
    (dH : ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UH⁻¹ * serD D UH) = -(P *ᵥ v) j)
    (dY : ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY) = -(B *ᵥ v) j)
    (dL : ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) = -(A' *ᵥ v) j)
    (dR : ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) = -(B' *ᵥ v) j)
    (hfree : ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ v) j + (B' *ᵥ v) j - (P *ᵥ v) j - (B *ᵥ v) j)) :
    P *ᵥ v + B *ᵥ v = (A' + B') *ᵥ v := by
  have hcong := logDeriv_sum_congr hf D hloc hD h0H h0Y h0L h0R lH lY lL lR hnb
  ext j
  have hj : a0 + (j : ℕ) ≤ m := by have := j.2; omega
  have h1 := hcong (a0 + (j : ℕ)) hj
  rw [map_sub, map_add, map_add, dH, dY, dL, dR] at h1
  have h2 : (A' *ᵥ v) j + (B' *ᵥ v) j - (P *ᵥ v) j - (B *ᵥ v) j = 0 := by
    refine eq_zero_of_letterFree_of_fSmall hf hfγ hγ (hfree j) ?_
    have := h1
    convert this using 1
    ring
  have h3 := sub_eq_zero.mp (show (A' *ᵥ v) j + (B' *ᵥ v) j - ((P *ᵥ v) j + (B *ᵥ v) j) = 0 by
    linear_combination h2)
  rw [Pi.add_apply, Matrix.add_mulVec, Pi.add_apply]
  exact h3.symm

/-- **`hsum` for a tangent direction and `f = c h_S + r`** (the irreducible polynomial of a whole of
span `S`: `c = ∂_{h_S} f ≠ 0`, `c`, `r` free of `h_S`).  `D f` is small at `f` (for instance from
`fsmall_deriv_of_chi_fixed`). -/
theorem hsum_of_normal_border_gen {S : ℕ+} {c r f : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : FSmall f (D (algebraMap Lambda LambdaField f)))
    {m a0 w : ℕ} (hm : a0 + w ≤ m)
    {UH UY UL UR : LambdaField⟦X⟧} (h0H : constantCoeff UH = 1) (h0Y : constantCoeff UY = 1)
    (h0L : constantCoeff UL = 1) (h0R : constantCoeff UR = 1)
    (lH : LocSeries f m UH) (lY : LocSeries f m UY) (lL : LocSeries f m UL)
    (lR : LocSeries f m UR) (hnb : SmallSeries f m (UH * UY - UL * UR))
    (P B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (v : Fin (w + 1) → LambdaField)
    (dH : ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UH⁻¹ * serD D UH) = -(P *ᵥ v) j)
    (dY : ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY) = -(B *ᵥ v) j)
    (dL : ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) = -(A' *ᵥ v) j)
    (dR : ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) = -(B' *ᵥ v) j)
    (hfree : ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ v) j + (B' *ᵥ v) j - (P *ᵥ v) j - (B *ᵥ v) j)) :
    P *ᵥ v + B *ᵥ v = (A' + B') *ᵥ v := by
  have hcong := logDeriv_sum_congr_tan hf D hloc hD h0H h0Y h0L h0R lH lY lL lR hnb
  ext j
  have hj : a0 + (j : ℕ) ≤ m := by have := j.2; omega
  have h1 := hcong (a0 + (j : ℕ)) hj
  rw [map_sub, map_add, map_add, dH, dY, dL, dR] at h1
  have h2 : (A' *ᵥ v) j + (B' *ᵥ v) j - (P *ᵥ v) j - (B *ᵥ v) j = 0 := by
    refine eq_zero_of_letterFree_of_fSmall_gen hf hfe hc hcS hr (hfree j) ?_
    have := h1
    convert this using 1
    ring
  have h3 := sub_eq_zero.mp (show (A' *ᵥ v) j + (B' *ᵥ v) j - ((P *ᵥ v) j + (B *ᵥ v) j) = 0 by
    linear_combination h2)
  rw [Pi.add_apply, Matrix.add_mulVec, Pi.add_apply]
  exact h3.symm

/-- **`hsum` with the child and the source ends known modulo `f`.**  As `hsum_of_normal_border_gen`
with the free square exact (`dH`) and the other three logarithmic derivatives equal to
`-(B v)_j`, `-(A' v)_j`, `-(B' v)_j` only up to an element small at `f` (`dY`, `dL`, `dR`: for the
terminal head, where the strip formula carries a correction proportional to a small monic). -/
theorem hsum_of_normal_border_small {S : ℕ+} {c r f : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : FSmall f (D (algebraMap Lambda LambdaField f)))
    {m a0 w : ℕ} (hm : a0 + w ≤ m)
    {UH UY UL UR : LambdaField⟦X⟧} (h0H : constantCoeff UH = 1) (h0Y : constantCoeff UY = 1)
    (h0L : constantCoeff UL = 1) (h0R : constantCoeff UR = 1)
    (lH : LocSeries f m UH) (lY : LocSeries f m UY) (lL : LocSeries f m UL)
    (lR : LocSeries f m UR) (hnb : SmallSeries f m (UH * UY - UL * UR))
    (P B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (v : Fin (w + 1) → LambdaField)
    (dH : ∀ j : Fin (w + 1), coeff (a0 + (j : ℕ)) (UH⁻¹ * serD D UH) = -(P *ᵥ v) j)
    (dY : ∀ j : Fin (w + 1),
      FSmall f (coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY) + (B *ᵥ v) j))
    (dL : ∀ j : Fin (w + 1),
      FSmall f (coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) + (A' *ᵥ v) j))
    (dR : ∀ j : Fin (w + 1),
      FSmall f (coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) + (B' *ᵥ v) j))
    (hfree : ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ v) j + (B' *ᵥ v) j - (P *ᵥ v) j - (B *ᵥ v) j)) :
    P *ᵥ v + B *ᵥ v = (A' + B') *ᵥ v := by
  have hcong := logDeriv_sum_congr_tan hf D hloc hD h0H h0Y h0L h0R lH lY lL lR hnb
  ext j
  have hj : a0 + (j : ℕ) ≤ m := by have := j.2; omega
  have h1 := hcong (a0 + (j : ℕ)) hj
  rw [map_sub, map_add, map_add, dH] at h1
  have e1 := dY j
  have e2 := dL j
  have e3 := dR j
  have h2 : (A' *ᵥ v) j + (B' *ᵥ v) j - (P *ᵥ v) j - (B *ᵥ v) j = 0 := by
    refine eq_zero_of_letterFree_of_fSmall_gen hf hfe hc hcS hr (hfree j) ?_
    have key : (A' *ᵥ v) j + (B' *ᵥ v) j - (P *ᵥ v) j - (B *ᵥ v) j =
        ((-(P *ᵥ v) j + coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY)) -
          (coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) +
            coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR))) -
          (coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY) + (B *ᵥ v) j) +
          (coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) + (A' *ᵥ v) j) +
          (coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) + (B' *ᵥ v) j) := by ring
    rw [key]
    exact FSmall.add' hf (FSmall.add' hf (FSmall.sub hf h1 e1) e2) e3
  have h3 := sub_eq_zero.mp (show (A' *ᵥ v) j + (B' *ᵥ v) j - ((P *ᵥ v) j + (B *ᵥ v) j) = 0 by
    linear_combination h2)
  rw [Pi.add_apply, Matrix.add_mulVec, Pi.add_apply]
  exact h3.symm

/-- **`lem:free-action` from the normal border identity and `eq:two-frames`.** -/
theorem free_action_of_normal_border {S : ℕ+} {γ f : Lambda} (hf : Prime f)
    (hfγ : f = MvPolynomial.X S + γ) (hγ : S ∉ γ.vars) (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : D (algebraMap Lambda LambdaField f) = 0) {m a0 w : ℕ} (hm : a0 + w ≤ m)
    {UH UY UL UR : LambdaField⟦X⟧} (h0H : constantCoeff UH = 1) (h0Y : constantCoeff UY = 1)
    (h0L : constantCoeff UL = 1) (h0R : constantCoeff UR = 1)
    (lH : LocSeries f m UH) (lY : LocSeries f m UY) (lL : LocSeries f m UL)
    (lR : LocSeries f m UR) (hnb : SmallSeries f m (UH * UY - UL * UR))
    {W : LambdaField⟦X⟧} (P A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (α : LambdaField) (htwo : A + B - A' - B' = α • E0 w W)
    (dH : ∀ x : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ x = 0 → ∀ j : Fin (w + 1),
      coeff (a0 + (j : ℕ)) (UH⁻¹ * serD D UH) = -(P *ᵥ x) j)
    (dY : ∀ x : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ x = 0 → ∀ j : Fin (w + 1),
      coeff (a0 + (j : ℕ)) (UY⁻¹ * serD D UY) = -(B *ᵥ x) j)
    (dL : ∀ x : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ x = 0 → ∀ j : Fin (w + 1),
      coeff (a0 + (j : ℕ)) (UL⁻¹ * serD D UL) = -(A' *ᵥ x) j)
    (dR : ∀ x : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ x = 0 → ∀ j : Fin (w + 1),
      coeff (a0 + (j : ℕ)) (UR⁻¹ * serD D UR) = -(B' *ᵥ x) j)
    (hfree : ∀ x : Fin (w + 1) → LambdaField, rhoRow w W ⬝ᵥ x = 0 → ∀ j : Fin (w + 1),
      LetterFree S ((A' *ᵥ x) j + (B' *ᵥ x) j - (P *ᵥ x) j - (B *ᵥ x) j)) :
    AgreesOnR0 W A P := by
  refine free_head_action_of_sum W P A B A' B' α htwo (fun x hx => ?_)
  have := hsum_of_normal_border hf hfγ hγ D hloc hD hm h0H h0Y h0L h0R lH lY lL lR hnb P B A' B' x
    (dH x hx) (dY x hx) (dL x hx) (dR x hx) (hfree x hx)
  rw [this]

end SkewRestorationClock.Compensation
