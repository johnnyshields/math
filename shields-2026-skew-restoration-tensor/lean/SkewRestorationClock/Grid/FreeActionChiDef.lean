/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionChiDef.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.CopyLogG
import SkewRestorationClock.Windows.BordersWinVariation

/-!
# The terminal value of a board is not the monic of a prime of lower top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "the derivative of the terminal correction vanishes on `f = 0`".

The terminal value `χ_L = [z^m](𝓗 U_L)` of a board of span `m` depends on the letter `h_m`:
differentiating by `∂_{h_m}` gives `[z^m](G_L z^m) = 1` (`derivation_chi_toeplitz`).  A quotient
`f / c` of polynomials in the letters `h_1, …, h_{S'}`, `S' < m`, is killed by `∂_{h_m}`.  Hence
`χ_L ≠ f / c` (`chi_ne_of_vars_lt`): the hypothesis `hχdef` of the strip directions
(`direction_of_strip_gridded`, `hD_of_gridded`, …) cannot hold for a board of span `m` larger than
the top letter of the prime.  It holds for the board of the prime's own component (span equal to
the top letter).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows PowerSeries

/-- **`χ_L ≠ f / c` when `f`, `c` involve only letters below the span `m`.** -/
theorem chi_ne_of_vars_lt {m S' : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hl : Fin.last m ∉ I) (hm : S' < m) {f c : Lambda}
    (hc0 : c ≠ 0) (hf : ∀ u ∈ f.vars, (u : ℕ) ≤ S') (hcv : ∀ u ∈ c.vars, (u : ℕ) ≤ S') :
    coeff m (valueV m L jtSeries) ≠
      algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c := by
  intro hχ
  have hm0 : 0 < m := by omega
  set D : DerOn LambdaField := extendDer (letterDer m) with hD
  have h1 : D (coeff m (valueV m L jtSeries)) = 1 := by
    rw [derivation_chi_toeplitz D hL, hD, serD_letterDer m hm0]
    have e : coeff m (unitU m (antiT L) jtSeries * unitU m L jtSeries *
        (X : PowerSeries LambdaField) ^ m) = constantCoeff (gOf m jtSeries L) := by
      have := PowerSeries.coeff_mul_X_pow (gOf m jtSeries L) m 0
      rw [zero_add] at this
      rw [show unitU m (antiT L) jtSeries * unitU m L jtSeries = gOf m jtSeries L from rfl, this,
        coeff_zero_eq_constantCoeff_apply]
    rw [e]
    exact constantCoeff_gOf hL h0 hl
  have hfz : letterDer m f = 0 := letterDer_eq_zero_of_notMem hm0 (fun h => by
    have := hf _ h
    change m ≤ S' at this
    omega)
  have hcz : letterDer m c = 0 := letterDer_eq_zero_of_notMem hm0 (fun h => by
    have := hcv _ h
    change m ≤ S' at this
    omega)
  have hcne : algebraMap Lambda LambdaField c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).2 hc0
  have e1 : coeff m (valueV m L jtSeries) * algebraMap Lambda LambdaField c =
      algebraMap Lambda LambdaField f := by
    rw [hχ, div_mul_cancel₀ _ hcne]
  have e2 := congrArg D e1
  have hDc : D (algebraMap Lambda LambdaField c) = 0 := by
    rw [hD, extendDer_algebraMap, hcz]; simp
  have hDf : D (algebraMap Lambda LambdaField f) = 0 := by
    rw [hD, extendDer_algebraMap, hfz]; simp
  rw [derOn_mul, hDc, hDf, h1] at e2
  simp only [mul_zero, mul_one, zero_add] at e2
  exact hcne e2

/-- **The coefficient of the top letter of a prime of the form `c h_S + r` involves only letters of
the prime.** -/
theorem vars_coeff_le {f c r : Lambda} {S : ℕ+} {s : ℕ} (hfe : f = c * MvPolynomial.X S + r)
    (hcS : S ∉ c.vars) (hr : S ∉ r.vars) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) :
    ∀ u ∈ c.vars, (u : ℕ) ≤ s := by
  classical
  have hc : MvPolynomial.pderiv S f = c := by
    rw [hfe, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_eq_zero_of_notMem_vars hcS,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hr, MvPolynomial.pderiv_X_self]
    simp
  intro u hu
  rw [MvPolynomial.mem_vars_iff_mem_support] at hu
  obtain ⟨d, hd, hud⟩ := hu
  apply hfs
  rw [MvPolynomial.mem_vars_iff_mem_support]
  have hcoef : c.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  rw [← hc, MvPolynomial.coeff_pderiv] at hcoef
  refine ⟨d + Finsupp.single S 1, MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hcoef), ?_⟩
  rw [Finsupp.mem_support_iff] at hud ⊢
  simp only [Finsupp.add_apply]
  omega

/-- **`hχdef` fails for the proper board of a profile whose span exceeds the top letter of the
prime.**  `f = c h_S + r` has letters at most `s < span P`. -/
theorem chi_ne_properPadded {ν : ℕ} (P : Profile (ν + 1)) {s : ℕ} (hs : s < Prof.span P)
    {f c r : Lambda} {S : ℕ+} (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hr : S ∉ r.vars) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) :
    coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ≠
      algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c :=
  chi_ne_of_vars_lt (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_zero_notMem P)
    (Prof.properPadded_last_notMem P) hs hc hfs (vars_coeff_le hfe hcS hr hfs)

end SkewRestorationClock.Grid
