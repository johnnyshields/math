-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpSpec.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpSpec.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpSpec.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpChart
import SkewRibbonRecognition.Cofaces.ChartCoeffOrd

/-!
# The amplified chart at an assignment of its coordinates, and its coefficients below `2r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("The dense full
chart ..."), as `ChartSpecialization` and `ChartCoeffOrd` are for the chart of a landing, with the
landing replaced by a marked inner `μ` and the horizon `M ≥ 2` a parameter.

* `ampPc`, `ampGc`: the numerator and denominator at an assignment `c` of the coordinates over a
  commutative ring, ordinary finer.
* `ampSpec`: the assignment by exponent.
* `coeff_ampPc_spec`, `coeff_ampGc_spec`: the coefficients below `2r`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Amp

variable (μ : MarkedInner) (M : ℕ)

/-- The amplified numerator at an assignment `c`. -/
noncomputable def ampPc {A : Type*} [CommRing A] (c : AmpCoords μ M → A) (s : ℕ) : A[X] :=
  ∑ k ∈ ampLowP μ, C (c (.inr (.inr (.inl (.inl k))))) * X ^ k +
    ∑ p : OutsideP μ.E μ.width, C (c (.inl (.inl p))) * X ^ p.val.toNat +
    returnedShift M μ.period.toNat s (fun m => c (.inr (.inr (.inr m)))) +
    ∑ a : Fin M, ∑ o : OutsideP μ.E μ.width, if 1 ≤ a.val then
      C (c (.inr (.inl (a, Sum.inl o)))) * X ^ ((M - a.val) * μ.period.toNat + o.val.toNat)
    else 0

/-- The amplified denominator at an assignment `c`; it does not depend on `s`. -/
noncomputable def ampGc {A : Type*} [CommRing A] (c : AmpCoords μ M → A) (s t : ℕ) : A[X] :=
  X ^ t + ∑ k ∈ ampLowG μ t, C (c (.inr (.inr (.inl (.inr k))))) * X ^ k +
    ∑ g : OutsideG μ.E μ.width, C (c (.inl (.inr g))) * X ^ g.val.toNat +
    ∑ a : Fin M, ∑ o : OutsideG μ.E μ.width, if 1 ≤ a.val then
      C (c (.inr (.inl (a, Sum.inr o)))) * X ^ ((M - a.val) * μ.period.toNat + o.val.toNat)
    else 0

/-- The assignment putting `Pt e`, `Gt e` at the numerator and denominator coordinates of
exponent `e` and `Rt m` at the returned coordinate `R_m`. -/
def ampSpec {A : Type*} (Pt Gt Rt : ℕ → A) : AmpCoords μ M → A
  | .inl (.inl p) => Pt p.val.toNat
  | .inl (.inr g) => Gt g.val.toNat
  | .inr (.inl (a, .inl p)) => Pt ((M - a.val) * μ.period.toNat + p.val.toNat)
  | .inr (.inl (a, .inr g)) => Gt ((M - a.val) * μ.period.toNat + g.val.toNat)
  | .inr (.inr (.inl (.inl k))) => Pt k
  | .inr (.inr (.inl (.inr k))) => Gt k
  | .inr (.inr (.inr m)) => Rt m

theorem availableRows_pos' (μ : MarkedInner) : ∀ x ∈ availableRows μ.E μ.width, 0 < x :=
  fun x hx => by
    unfold availableRows at hx
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hx).1).1
    have : (0 : ℤ) ≤ μ.width := by positivity
    omega

theorem availableCols_pos' (μ : MarkedInner) : ∀ x ∈ availableCols μ.E μ.width, 0 < x :=
  fun x hx => by
    unfold availableCols at hx
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hx).1).1
    have : (0 : ℤ) ≤ μ.width := by positivity
    omega

variable {A : Type*} [CommRing A] {μ M}

theorem coeff_ampPc_spec (hM : 2 ≤ M) (Pt Gt Rt : ℕ → A) (s : ℕ) {e : ℕ}
    (he : e < 2 * μ.period.toNat) :
    (ampPc μ M (ampSpec μ M Pt Gt Rt) s).coeff e =
      (if e ∈ ampLowP μ then Pt e else 0) +
        (if (e : ℤ) ∈ availableRows μ.E μ.width then Pt e else 0) +
        (if e = s + μ.period.toNat then Rt 1 else 0) +
        (if μ.period.toNat ≤ e ∧ ((e - μ.period.toNat : ℕ) : ℤ) ∈
          availableRows μ.E μ.width then Pt e else 0) := by
  unfold ampPc
  rw [coeff_add, coeff_add, coeff_add]
  congr 1
  · congr 1
    · congr 1
      · exact coeff_lowSum _ _ e
      · exact coeff_outsideSum (availableRows_pos' μ) Pt e
    · exact coeff_returnedShift_low _ _ _ _ (by omega) he
  · exact coeff_wavesSum (availableRows_pos' μ) Pt hM he

theorem coeff_ampGc_spec (hM : 2 ≤ M) (Pt Gt Rt : ℕ → A) (s t : ℕ) {e : ℕ}
    (he : e < 2 * μ.period.toNat) :
    (ampGc μ M (ampSpec μ M Pt Gt Rt) s t).coeff e =
      (if e = t then 1 else 0) + (if e ∈ ampLowG μ t then Gt e else 0) +
        (if (e : ℤ) ∈ availableCols μ.E μ.width then Gt e else 0) +
        (if μ.period.toNat ≤ e ∧ ((e - μ.period.toNat : ℕ) : ℤ) ∈
          availableCols μ.E μ.width then Gt e else 0) := by
  unfold ampGc
  rw [coeff_add, coeff_add, coeff_add, coeff_X_pow]
  congr 1
  · congr 1
    · congr 1
      exact coeff_lowSum _ _ e
    · exact coeff_outsideSum (availableCols_pos' μ) Gt e
  · exact coeff_wavesSum (availableCols_pos' μ) Gt hM he

end Amp

end SkewRibbonRecognition
