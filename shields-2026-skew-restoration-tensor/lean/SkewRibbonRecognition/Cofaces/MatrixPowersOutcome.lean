-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MatrixPowersOutcome.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MatrixPowersOutcome.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MatrixPowersOutcome.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MatrixPowersChain
import SkewRibbonRecognition.Cofaces.CofaceSupport
import SkewRibbonRecognition.Completion.MixedHalfTurn

/-!
# The outcomes of `ph:matrix-powers` from the chart input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, end of the proof.  The
chart-side input is that the coefficients of the series `T` of the independent own reflected
atlas map to the coefficients of the coframe polynomials of `V'`: a nonzero coefficient of `T`
at `n` gives a nonzero `P'_n` (resp. `G'_n`).  Given it, the coefficient lemmas
`coeff_ne_zero_of_matrixPowersCover` and `coeff_ne_zero_of_swapped_cover` with the proved covers
give the outcomes 2 and 3 of `MatrixPowersOutcome`; the crossed assignment at `p = 0` with
`cofaceP_ne_zero_iff`, `gfullK_ne_zero_iff` gives the flags and the outcome 4.

* `outcome_row`, `outcome_column`, `outcome_halfTurn`, `mixedMatrixPowers_of_outcome`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison PowerSeries

/-- **Outcome 2** (`p ≥ 1`): `P' = [Q^{p+1} C^{-p}]_{<M}` has all positive coefficients below the
span nonzero, so `V'` has no row there. -/
theorem outcome_row {D V' : Diagram} (hD : IsConnectedSkew D) (hspan : span D = span V')
    (hV' : IsConnectedSkew V') (p : ℕ) (hp : 1 ≤ p)
    (T : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧)
    (hT : atlasC (posCols D) ^ p * T = atlasQ (nonRows D) ^ (p + 1))
    (hP' : ∀ n : ℕ, 0 < n → n < span V' → coeff n T ≠ 0 →
      cofaceP (cellProfile V').2 (n : ℤ) ≠ 0) :
    ∀ m : ℤ, 0 < m → m < (cellProfile V').2.xi 0 → ∀ i, (cellProfile V').2.xi i ≠ m := by
  intro m hm0 hm1 i hi
  have hN := Comparison.span_eq_xi_zero hV'
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  have hn0 : 0 < n := by exact_mod_cast hm0
  have hnS : n < span V' := by omega
  have hcov := matrixPowersCover_diagram hD
  rw [hspan] at hcov
  have h0PC : 0 ∉ posCols D := by simp [posCols]
  have h0NR : 0 ∉ nonRows D := by simp [nonRows]
  have hne := coeff_ne_zero_of_matrixPowersCover (span V') (nonRows D) (posCols D) hcov h0PC h0NR
    p hp T hT n hn0 hnS
  have := (cofaceP_ne_zero_iff (cellProfile V').2 n hm0 hm1).mp (hP' n hn0 hnS hne) i
  exact this hi

/-- **Outcome 3** (`p ≤ -1`, `p = -m`): `G' = [Q^p C^{1-p}]_{<M}` has all positive coefficients
below the span nonzero, so every integer in `(0, S)` is a column of `V'`. -/
theorem outcome_column {D V' : Diagram} (hD : IsConnectedSkew D) (hspan : span D = span V')
    (m : ℕ) (hm : 1 ≤ m) (T : (MvPolynomial (ℕ ⊕ ℕ) ℚ)⟦X⟧)
    (hT : atlasQ (nonRows D) ^ m * T = atlasC (posCols D) ^ (m + 1))
    (hG' : ∀ n : ℕ, 0 < n → n < span V' → coeff n T ≠ 0 →
      gfullK hΛ (cellProfile V').2 (n : ℤ) ≠ 0) :
    ∀ n : ℕ, 0 < n → n < span V' → (n : ℤ) ∈ betaY V' := by
  intro n hn0 hnS
  have hcov := matrixPowersCover_swapped hD
  rw [hspan] at hcov
  have h0PC : 0 ∉ posCols D := by simp [posCols]
  have h0NR : 0 ∉ nonRows D := by simp [nonRows]
  obtain ⟨a, b, ha, hb, rfl⟩ := hcov n hn0 hnS
  have hne := coeff_ne_zero_of_swapped_cover (nonRows D) (posCols D) a b ha hb h0PC h0NR m hm T hT
  obtain ⟨j, hj⟩ := (gfullK_ne_zero_iff (cellProfile V').2 ((a + b : ℕ) : ℤ)
    (by exact_mod_cast hn0)).mp (hG' _ hn0 hnS hne)
  exact Endpoints.mem_betaY_iff.mpr ⟨j.castSucc, hj⟩

/-- Flags from the supports of the coframe polynomials. -/
theorem betaX_eq_of_cofaceP {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hspan : span D = span D')
    (h : ∀ n : ℕ, 0 < n → n < span D →
      (cofaceP (cellProfile D).2 (n : ℤ) ≠ 0 ↔ cofaceP (cellProfile D').2 (n : ℤ) ≠ 0)) :
    betaX D = betaX D' := by
  classical
  have hN := Comparison.span_eq_xi_zero hD
  have hN' := Comparison.span_eq_xi_zero hD'
  have key : ∀ {E E' : Diagram}, IsConnectedSkew E → IsConnectedSkew E' → span E = span E' →
      (∀ n : ℕ, 0 < n → n < span E →
        (cofaceP (cellProfile E).2 (n : ℤ) ≠ 0 ↔ cofaceP (cellProfile E').2 (n : ℤ) ≠ 0)) →
      ∀ x, x ∈ betaX E → x ∈ betaX E' := by
    intro E E' hE hE' hsp hh x hx
    have hNE := Comparison.span_eq_xi_zero hE
    have hNE' := Comparison.span_eq_xi_zero hE'
    have hx' := (mem_betaX_iff_Xw hE x).mp hx
    obtain ⟨hx1, hx2, -⟩ := hx'
    by_cases hxS : x = span E
    · rw [hxS, hsp, hNE']; exact Endpoints.mem_betaX_iff.mpr ⟨0, rfl⟩
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ x)
      have hn0 : 0 < n := by exact_mod_cast hx1
      have hnS : n < span E := by omega
      by_contra hno
      have hnr : ∀ i, (cellProfile E').2.xi i ≠ n := fun i hi =>
        hno (Endpoints.mem_betaX_iff.mpr ⟨i, hi⟩)
      have hnz : cofaceP (cellProfile E').2 (n : ℤ) ≠ 0 :=
        (cofaceP_ne_zero_iff _ _ (by exact_mod_cast hn0) (by omega)).mpr hnr
      have := (hh n hn0 hnS).mpr hnz
      obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hx
      exact ((cofaceP_ne_zero_iff _ _ (by exact_mod_cast hn0) (by omega)).mp this) i hi
  ext x
  exact ⟨key hD hD' hspan h x, key hD' hD hspan.symm (fun n a b => (h n a (by omega)).symm) x⟩

theorem betaY_eq_of_gfull {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hspan : span D = span D')
    (h : ∀ n : ℕ, 0 < n → n < span D →
      (gfullK hΛ (cellProfile D).2 (n : ℤ) ≠ 0 ↔ gfullK hΛ (cellProfile D').2 (n : ℤ) ≠ 0)) :
    betaY D = betaY D' := by
  classical
  have key : ∀ {E E' : Diagram}, IsConnectedSkew E → IsConnectedSkew E' → span E = span E' →
      (∀ n : ℕ, 0 < n → n < span E →
        (gfullK hΛ (cellProfile E).2 (n : ℤ) ≠ 0 ↔ gfullK hΛ (cellProfile E').2 (n : ℤ) ≠ 0)) →
      ∀ y, y ∈ betaY E → y ∈ betaY E' := by
    intro E E' hE hE' hsp hh y hy
    obtain ⟨hy0, hyS, -⟩ := (mem_betaY_iff_Yw hE y).mp hy
    by_cases hy00 : y = 0
    · subst hy00; exact Endpoints.mem_betaY_iff.mpr ⟨Fin.last _, Profile.zeta_last _⟩
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy0
      have hn0 : 0 < n := by omega
      have hnS : n < span E := by omega
      obtain ⟨j, hj⟩ := Endpoints.mem_betaY_iff.mp hy
      have hj' : ∃ j : Fin (cellProfile E).1, (cellProfile E).2.zeta j.castSucc = n := by
        by_cases hl : j = Fin.last _
        · subst hl; rw [Profile.zeta_last] at hj; omega
        · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hl
          exact ⟨j', hj⟩
      have h1 := (gfullK_ne_zero_iff (cellProfile E).2 n (by exact_mod_cast hn0)).mpr hj'
      obtain ⟨j2, hj2⟩ := (gfullK_ne_zero_iff (cellProfile E').2 n (by exact_mod_cast hn0)).mp
        ((hh n hn0 hnS).mp h1)
      exact Endpoints.mem_betaY_iff.mpr ⟨j2.castSucc, hj2⟩
  ext y
  exact ⟨key hD hD' hspan h y, key hD' hD hspan.symm (fun n a b => (h n a (by omega)).symm) y⟩

/-- **Outcome 4** (`p = 0`): the crossed assignment `G' = C`, `C' = G` — equality of the
coefficients of the coframe polynomials of `V'` and of the half-turn of `V` — gives
`V' = V^*`. -/
theorem outcome_halfTurn (L : LandingData)
    (hP : ∀ n : ℕ, 0 < n → n < span L.V' →
      cofaceP (cellProfile L.V').2 (n : ℤ) = cofaceP (cellProfile (SkewGluing.rotate L.V)).2 (n : ℤ))
    (hG : ∀ n : ℕ, 0 < n → n < span L.V' →
      gfullK hΛ (cellProfile L.V').2 (n : ℤ) =
        gfullK hΛ (cellProfile (SkewGluing.rotate L.V)).2 (n : ℤ)) :
    ∃ t, L.V' = translate t (SkewGluing.rotate L.V) := by
  have hR := isConnectedSkew_rotate L.connV
  have hsp : span (SkewGluing.rotate L.V) = span L.V' := by
    rw [span_rotate, L.span_eq]
  refine eq_translate_of_flags hR L.connV' ?_ ?_
  · exact (betaX_eq_of_cofaceP L.connV' hR hsp.symm (fun n a b => by rw [hP n a (by omega)])).symm
  · exact (betaY_eq_of_gfull L.connV' hR hsp.symm (fun n a b => by rw [hG n a (by omega)])).symm

/-- **`MixedMatrixPowers` from the outcome of the crossed-assignment dichotomy.** -/
def MixedMatrixPowersOutcome : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → ActiveGGAt L s t j k → MatrixPowersOutcome L

theorem mixedMatrixPowers_of_outcome (h : MixedMatrixPowersOutcome) : MixedMatrixPowers :=
  fun n F H χ ψ L s t j k hb hc hw hact hph hjk hAct =>
    matrixPowers_conclusion L (h n F H χ ψ L s t j k hb hc hw hact hph hjk hAct)

end SkewRibbonRecognition
