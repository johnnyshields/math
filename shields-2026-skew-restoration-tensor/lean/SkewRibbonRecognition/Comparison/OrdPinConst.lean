-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdPinConst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdPinConst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdPinConst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdPinSchur
import SkewRibbonRecognition.Comparison.SplPurePG

/-!
# The constants of the whole response at order `n ≥ 2`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: when `F_m = 0` for `2 ≤ m`,
`F_0` substitutes to a constant series (it involves no clock) and the intercept `fineB` is a
rational multiple `d_1` of the clock, the constant of the whole response at the order `n ≥ 2`
is `d_1 R_{n-1}`.

* `wholeConst_eq_of_pins`: the formal reduction.
* `coeff_wholeTwistMap_of_ne_clock`: a coordinate other than the clock substitutes to a constant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOPC2 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ}

/-- **The constant of the whole response at the order `n ≥ 2`.**  If every `F_m`, `2 ≤ m ≤ n`,
vanishes, the series `wholeTwistMap F_0` has no coefficient in positive degree, and the intercept
is `d₁ · R_0`, then `wholeConst n = d₁ R_{n-1}`. -/
theorem wholeConst_eq_of_pins (s t : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ) (n : ℕ) (hn : 2 ≤ n)
    (o : OutIn L)
    (hFm : ∀ m : ℕ, 2 ≤ m → m ≤ n →
      fineF L t L.μ.period.toNat s δ B₀ C₀ (m : ℤ) o = 0)
    (hF0 : ∀ j : ℕ, 1 ≤ j →
      PowerSeries.coeff j (wholeTwistMap L s (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o)) = 0)
    (c : ℚ) (hB : fineB t L.μ.period.toNat s δ B₀ C₀ o = (c : CoordField (FineCoords L)) *
      coordElt (clockCoord L s)) :
    wholeConst L s t δ B₀ C₀ n o = (c : CoordField (LandingCoords L)) *
      PowerSeries.coeff (n - 1) (clockSeries L s) := by
  unfold wholeConst
  have hsum : ∑ m ∈ (Finset.range (n + 1)).erase 1, PowerSeries.coeff (n - m) (wholeTwistMap L s
      (fineF L t L.μ.period.toNat s δ B₀ C₀ (m : ℤ) o)) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hm
    obtain ⟨hm1, hmn⟩ := hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact hF0 n (by omega)
    · rw [hFm m (by omega) (by omega), map_zero, map_zero]
  rw [hsum, zero_add, hB, map_mul, wholeTwistMap_clock]
  have : wholeTwistMap L s (c : CoordField (FineCoords L)) =
      PowerSeries.C (c : CoordField (LandingCoords L)) := by
    have e : (wholeTwistMap L s).comp (algebraMap ℚ (CoordField (FineCoords L))) =
        PowerSeries.C.comp (algebraMap ℚ (CoordField (LandingCoords L))) :=
      RingHom.ext_rat _ _
    have h1 : (c : CoordField (FineCoords L)) = algebraMap ℚ _ c := by simp
    have h2 : (c : CoordField (LandingCoords L)) = algebraMap ℚ _ c := by simp
    rw [h1, h2]
    exact congrArg (fun f => f c) e
  rw [this, PowerSeries.coeff_C_mul]

/-- **The weight hypothesis of `fineF_mid_eq_zero` from the position bounds.**  An outside input
has position below `r + v`, and `δ = v - w` with `w < r`, so for `m ≥ 2` the weight
`s - (i - δ) + r m` is positive, hence differs from `0` and from `s - t`. -/
theorem mid_weight_hyps {s t : ℕ} {δ : ℤ} (o : OutIn L) (m : ℕ) (hm : 2 ≤ m) {w : ℕ}
    (hδ : δ = (L.μ.width : ℤ) - w) (hwr : (w : ℤ) < L.μ.period.toNat)
    (hpos : (inPos L o : ℤ) < (L.μ.period.toNat : ℤ) + L.μ.width) :
    (inKind L o = true → (s : ℤ) - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * m ≠ 0) ∧
      (inKind L o = false →
        (s : ℤ) - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * m ≠ (s : ℤ) - t) := by
  have hrm : (L.μ.period.toNat : ℤ) * m ≥ 2 * L.μ.period.toNat := by
    have : (2 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith [Int.natCast_nonneg L.μ.period.toNat]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · intro h; omega
  · intro h; omega

end SkewRibbonRecognition.Comparison
