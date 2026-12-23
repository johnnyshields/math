/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FieldCondition.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Grid.NormalGen
import SkewRestorationClock.Windows.BordersFree

/-!
# The field condition of `lem:calibration`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "All ratio coefficients through `m` belong to
`ℚ(h_1, …, h_{S-1})`" and "Only regular truncated coefficients were divided".

`LowCoeffs S m U` says that the coefficients of `U` through degree `m` are quotients of polynomials
free of `h_S`.  It is closed under products and under the inverse of a series of constant term one
(`LowCoeffs.mul`, `LowCoeffs.inv`), hence under the ratio `U_H / U_T`.  For a prime `f = c X_S + r`
a quotient free of `h_S` has a denominator outside `(f)` (`LetterFree.floc`), so `LowCoeffs S m U`
gives `LocSeries f m U`.

`lowCoeffs_of_cut` is the source of `LowCoeffs`: a board with a balanced cut at `p ≤ S` has the
coefficients of its forward input below `p` in the letters below `p`
(`Windows.borderU_free`, with the nonzero prefix minor of `bd_below_ne_zero` and
`bd_ne_zero_of_padded`).  What the paper adds is that for the boards of `lem:calibration` such a cut
with `m < p ≤ S` exists ("every relevant proper block through `m` ends below `S`"); this stays an
input, in the form `LowCoeffs`.

`BorderInputLow` replaces the two field fields of `BorderInput` by `LowCoeffs` of `U_H`, `U_T`,
`U_{Y*}`, and `borderInput_of_low` gives `BorderInput` from it.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Compensation PowerSeries MvPolynomial

/-- The coefficients through degree `m` are quotients of polynomials free of `h_S`. -/
def LowCoeffs (S : ℕ+) (m : ℕ) (U : PowerSeries LambdaField) : Prop :=
  ∀ j ≤ m, LetterFree S (coeff j U)

namespace LetterFree

variable {S : ℕ+}

theorem zero : LetterFree S 0 := ⟨0, 1, by simp, by simp, one_ne_zero, by simp⟩

theorem one : LetterFree S 1 := ⟨1, 1, by simp, by simp, one_ne_zero, by simp⟩

theorem add {x y : LambdaField} (hx : LetterFree S x) (hy : LetterFree S y) :
    LetterFree S (x + y) := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', e'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', free_add (free_mul ha hb') (free_mul ha' hb),
    free_mul hb hb', mul_ne_zero hb0 hb0', ?_⟩
  simp only [map_add, map_mul]
  linear_combination (algebraMap Lambda LambdaField b') * e + (algebraMap Lambda LambdaField b) * e'

theorem neg {x : LambdaField} (hx : LetterFree S x) : LetterFree S (-x) := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  refine ⟨-a, b, ?_, hb, hb0, ?_⟩
  · simpa [MvPolynomial.vars_neg] using ha
  · simp only [map_neg]; linear_combination -e

theorem mul {x y : LambdaField} (hx : LetterFree S x) (hy : LetterFree S y) :
    LetterFree S (x * y) := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', e'⟩ := hy
  refine ⟨a * a', b * b', free_mul ha ha', free_mul hb hb', mul_ne_zero hb0 hb0', ?_⟩
  simp only [map_mul]
  linear_combination (y * algebraMap Lambda LambdaField b') * e +
    (algebraMap Lambda LambdaField a) * e'

/-- A quotient free of `h_S` has a denominator prime to `f = c X_S + r`. -/
theorem floc {c r f : Lambda} (hf : Prime f) (hfe : f = c * X S + r) (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hrS : S ∉ r.vars) {x : LambdaField} (hx : LetterFree S x) :
    FLoc f x := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  refine ⟨a, b, fun hmem => hb0 ?_, e⟩
  rw [hfe] at hmem
  exact eq_zero_of_mem_span_of_free_gen hc hcS hrS hb hmem

end LetterFree

namespace LowCoeffs

variable {S : ℕ+} {m : ℕ}

theorem mul {U V : PowerSeries LambdaField} (hU : LowCoeffs S m U) (hV : LowCoeffs S m V) :
    LowCoeffs S m (U * V) := fun d hd => by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_induction _ (LetterFree S) (fun a b ha hb => ha.add hb) LetterFree.zero
    (fun x hx => ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact (hU _ (by omega)).mul (hV _ (by omega))

theorem inv {U : PowerSeries LambdaField} (hU : LowCoeffs S m U) (h0 : constantCoeff U = 1) :
    LowCoeffs S m U⁻¹ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    rw [PowerSeries.coeff_inv]
    split_ifs with h
    · rw [h0, inv_one]; exact LetterFree.one
    · refine LetterFree.mul (LetterFree.neg (by rw [h0, inv_one]; exact LetterFree.one)) ?_
      refine Finset.sum_induction _ (LetterFree S) (fun a b ha hb => ha.add hb) LetterFree.zero
        (fun x hx => ?_)
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      split_ifs with hlt
      · exact (hU _ (by omega)).mul (ih _ hlt (by omega))
      · exact LetterFree.zero

/-- Low coefficients give regular coefficients at `f = c X_S + r`. -/
theorem locSeries {c r f : Lambda} (hf : Prime f) (hfe : f = c * X S + r) (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hrS : S ∉ r.vars) {U : PowerSeries LambdaField} (hU : LowCoeffs S m U) :
    LocSeries f m U := fun d hd => (hU d hd).floc hf hfe hc hcS hrS

end LowCoeffs

/-- **A balanced cut at `p ≤ S` puts the low coefficients in the low letters.**  For a padded inverse
`L` of `M_H` omitting column zero with a balanced cut at `p ≤ m + 1` (the numbers of selected rows
and columns below `p` agree), the coefficients of `U = 1 - L H` below `p` are quotients in the
letters below `p`; if `p ≤ S` they are free of `h_S`. -/
theorem lowCoeffs_of_cut {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) {p : ℕ} (hp0 : 0 < p) (hp : p ≤ m + 1)
    (hbal : Bal (valSet I) (valSet C) p) {S : ℕ+} (hpS : p ≤ (S : ℕ)) :
    LowCoeffs S (p - 1) (unitU m L jtSeries) := by
  intro j hj
  have hjp : j < p := by omega
  have hcard : (below (valSet I) p).card = (below (valSet C) p).card := hbal
  have hne : bd toep (below (valSet I) p) (below (valSet C) p) ≠ 0 :=
    bd_below_ne_zero (by rw [card_valSet, card_valSet]; exact (padded_card_eq hL).symm) hbal
      (bd_ne_zero_of_padded hL)
  obtain ⟨a, b, hb0, ha, hb, e⟩ := borderU_free hL h0 hp (below (valSet I) p)
    (below (valSet C) p)
    (fun ρ => by
      simp only [below, Finset.mem_filter, mem_valSet]
      exact and_comm)
    (fun c => by
      simp only [below, Finset.mem_filter, mem_valSet]
      exact and_comm)
    hcard hne hjp
  refine ⟨a, b, ?_, ?_, hb0, ?_⟩
  · intro hS; have := ha S hS; omega
  · intro hS; have := hb S hS; omega
  · have := borderU_eq_unitU (H := jtSeries) L
    rw [show coeff j (unitU m L jtSeries) = (borderU (mulMat m jtSeries) L 0) ⟨j, by omega⟩ by
      rw [this]; simp [coeffVec]]
    exact e

/-- **`BorderInput` with the field condition stated as `LowCoeffs`** of `U_H`, `U_T` and `U_{Y*}`. -/
def BorderInputLow {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) (S : ℕ+) (p m : ℕ)
    (Rp : LambdaField⟦X⟧) : Prop :=
  ∃ (UT ΓE ΓK g₂ : LambdaField⟦X⟧),
    Rp = unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * UT⁻¹ ∧
    constantCoeff UT = 1 ∧
    LowCoeffs S m (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ∧
    LowCoeffs S m UT ∧
    (∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O₂.mate 0 LY CY IY →
      LowCoeffs S m (unitU s (antiT LY) jtSeries) ∧
        AgreeBelow (m + 1) (UT * unitU s (antiT LY) jtSeries) (ΓK * g₂)) ∧
    (∀ UL UR : LambdaField⟦X⟧, EndForward O₁ UL → EndTurned O₁ UR →
      ∃ g₁, AgreeBelow (m + 1) (UL * UR) (ΓE * g₁) ∧ GriddedBelow p (m + 1) g₁) ∧
    constantCoeff ΓK ≠ 0 ∧ constantCoeff g₂ ≠ 0 ∧
    GriddedBelow p (m + 1) g₂ ∧ GriddedBelow p (m + 1) (ΓE * ΓK⁻¹)

/-- **`BorderInput` from `BorderInputLow`**, for a prime `f = c X_S + r`. -/
theorem borderInput_of_low {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f c r : Lambda}
    {s : ℕ} (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s) {S : ℕ+} {p m : ℕ}
    {Rp : LambdaField⟦X⟧} (hf : Prime f) (hfe : f = c * X S + r) (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hrS : S ∉ r.vars) (h : BorderInputLow O₁ O₂ S p m Rp) :
    BorderInput O₁ O₂ S p m Rp := by
  obtain ⟨UT, ΓE, ΓK, g₂, hR, hUT, hUH, hUTl, hend, hsrc, hΓK, hg₂, hg2, hratio⟩ := h
  refine ⟨UT, ΓE, ΓK, g₂, hR, hUT, fun LY CY IY hY => ?_, hsrc, hΓK, hg₂, hg2, hratio, ?_⟩
  · obtain ⟨hlY, hag⟩ := hend LY CY IY hY
    exact ⟨(hUTl.mul hlY).locSeries hf hfe hc hcS hrS, hag⟩
  · have := hUH.mul (hUTl.inv hUT)
    rw [hR]
    exact this m le_rfl

end SkewRestorationClock.Grid
