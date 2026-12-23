-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeRelativeCongruence.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeRelativeCongruence.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeRelativeCongruence.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ProbeEndpointWords
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Relative congruence of actual probe responses

In the two-minimal-end case of `thm:ordinary-probes`, subtract the two matched responses with
one common leading ratio. The parent residue can be tested over the field of original generators
below the common pivot. The fine generators with pivots below it must then be specialized, not
regarded as new independent variables. Recover the fine divisibility in the original chart.
-/

noncomputable section

namespace SkewPeriodComparison

open MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod

private abbrev ProbeLow (L : ℕ+) := {i : ℕ+ // i < L}
private abbrev ProbeField (L : ℕ+) := FractionRing (MvPolynomial (ProbeLow L) ℚ)
private abbrev ProbePoly (L : ℕ+) := MvPolynomial ℕ+ (ProbeField L)

private def probeCoordinates (L : ℕ+) : Lambda →ₐ[ℚ] ProbePoly L :=
  aeval fun i => if hi : i < L then
    C (algebraMap (MvPolynomial (ProbeLow L) ℚ) (ProbeField L) (X ⟨i, hi⟩)) else X i

private lemma probeCoordinates_X_of_le {L i : ℕ+} (hi : L ≤ i) :
    probeCoordinates L (X i) = X i := by
  simp [probeCoordinates, not_lt.mpr hi]

private lemma probeCoordinates_low {L : ℕ+} {P : Lambda}
    (hP : P ∈ supported ℚ {i : ℕ+ | i < L}) :
    ∃ z : ProbeField L, probeCoordinates L P = C z ∧ (z = 0 ↔ P = 0) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hP
  obtain ⟨Q, rfl⟩ := hP
  let ev : MvPolynomial (ProbeLow L) ℚ →ₐ[ℚ] ProbePoly L :=
    (IsScalarTower.toAlgHom ℚ (ProbeField L) _).comp (IsScalarTower.toAlgHom ℚ _ _)
  have he : (probeCoordinates L).comp (rename (fun i : ProbeLow L => i.val)) = ev := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X]
    change probeCoordinates L (X i.val) =
      algebraMap (ProbeField L) (ProbePoly L)
        (algebraMap (MvPolynomial (ProbeLow L) ℚ) (ProbeField L) (X i))
    rw [probeCoordinates, aeval_X, dite_eq_left i.property, MvPolynomial.algebraMap_eq]
  refine ⟨algebraMap (MvPolynomial (ProbeLow L) ℚ) (ProbeField L) Q,
    DFunLike.congr_fun he Q, ?_⟩
  constructor
  · intro hz
    have hQ : Q = 0 := IsFractionRing.injective (MvPolynomial (ProbeLow L) ℚ) (ProbeField L)
      (hz.trans (map_zero (algebraMap (MvPolynomial (ProbeLow L) ℚ) (ProbeField L))).symm)
    simp [hQ]
  · intro hz
    have hQ : Q = 0 := rename_injective _ Subtype.val_injective (hz.trans (map_zero _).symm)
    simp [hQ]

private lemma probeCoordinates_supported {L k : ℕ+} {P : Lambda}
    (hP : P ∈ supported ℚ {i : ℕ+ | i < k}) :
    probeCoordinates L P ∈ supported (ProbeField L) {i : ℕ+ | i < k} := by
  let B := supported (ProbeField L) {i : ℕ+ | i < k}
  have hle : supported ℚ {i : ℕ+ | i < k} ≤ (B.restrictScalars ℚ).comap (probeCoordinates L) := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, (hi : i < k), rfl⟩
    change probeCoordinates L (X i) ∈ B
    by_cases h : i < L
    · rw [probeCoordinates, aeval_X, dite_eq_left h, ← MvPolynomial.algebraMap_eq (ProbeField L) ℕ+]
      exact B.algebraMap_mem _
    · rw [probeCoordinates_X_of_le (not_lt.mp h)]
      exact X_mem_supported.mpr hi
  exact hle hP

private lemma source_probe_remainder {b : ℕ} {N : ℕ+} (hN : (N : ℕ) = b + 1)
    {P : Lambda} (hP : IsWeightedHomogeneous degWeight P (b + 1))
    (htop : P.coeff (Finsupp.single N 1) = 0) :
    ∃ S : Lambda, X 1 ∣ P - S ∧ S.coeff 0 = 0 ∧
      ∀ j ∈ S.vars, 2 ≤ (j : ℕ) ∧ (j : ℕ) < b := by
  let S := P.modMonomial (Finsupp.single 1 1)
  have hs : ∀ d, S.coeff d ≠ 0 → P.coeff d ≠ 0 := by
    intro d hd
    by_cases h : Finsupp.single (1 : ℕ+) 1 ≤ d
    · exact False.elim (hd (coeff_modMonomial_of_le P h))
    · simpa only [S, coeff_modMonomial_of_not_le P h] using hd
  have hS : IsWeightedHomogeneous degWeight S (b + 1) := fun d hd => hP (hs d hd)
  have hSc : S.coeff (Finsupp.single N 1) = 0 := by
    by_contra h
    exact hs _ h htop
  have hS1 : degreeOf 1 S = 0 := by
    by_contra h
    obtain ⟨d, hd, h1⟩ := (mem_vars_iff_mem_support 1).mp
      (mem_vars_iff_degreeOf_ne_zero.mpr h)
    have hle : Finsupp.single (1 : ℕ+) 1 ≤ d := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h1)
    exact (mem_support_iff.mp hd) (coeff_modMonomial_of_le P hle)
  refine ⟨S, ⟨P.divMonomial (Finsupp.single 1 1), ?_⟩,
    probe_source_remainder_range hN hS hSc hS1⟩
  exact sub_eq_iff_eq_add.mpr (divMonomial_add_modMonomial_single P 1).symm

private lemma probe_affine_remainder {K : Type*} [Field K] {m : ℕ+} {z : K}
    (P : MvPolynomial ℕ+ K) :
    ∃ T : MvPolynomial ℕ+ K, degreeOf m T = 0 ∧ (X m + C z) ∣ P - T := by
  let y (j : ℕ+) : MvPolynomial ℕ+ K := if j = m then C (-z) else X j
  let J := Ideal.span ({X m + C z} : Set (MvPolynomial ℕ+ K))
  let Q := Ideal.Quotient.mkₐ K J
  refine ⟨aeval y P, SkewClassInflation.degreeOf_aeval_zero y m (fun j => ?_) P, ?_⟩
  · by_cases h : j = m
    · simp [y, h]
    · simpa only [y, ite_eq_right h] using
        (degreeOf_X_of_ne (Ne.symm h) : degreeOf m (X j : MvPolynomial ℕ+ K) = 0)
  · have hz : Q (X m + C z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
    have hm : Q (X m) = Q (C (-z)) := by
      rw [map_add, add_eq_zero_iff_eq_neg] at hz
      simpa only [C_neg, map_neg] using hz
    have he : Q.comp (aeval y) = Q := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, aeval_X]
      by_cases h : j = m
      · subst j
        simpa [y] using hm.symm
      · simp [y, h]
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q (P - aeval y P) = 0
    rw [map_sub, ← AlgHom.comp_apply Q (aeval y) P, he, sub_self]

private lemma probe_constant_supported {K : Type*} [Field K] (z : K) (s : Set ℕ+) :
    C z ∈ supported K s := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Subalgebra.algebraMap_mem _ _

private lemma probe_chart_coordinates {η : MarkedInner} (hη : η.IsLegal) {m L : ℕ+}
    (hL : pv (periodPNat η hη) η.width m = L) :
    ∃ (c : ℕ+ → ProbeField L) (r : ℕ+ → ProbePoly L) (ψ : Lambda →ₐ[ℚ] ProbePoly L),
      (∀ j, c j ≠ 0) ∧
      (∀ j, r j ∈ supported (ProbeField L) {i | i < pv (periodPNat η hη) η.width j}) ∧
      (∀ j, m ≤ j → ψ (X j) = X j) ∧
      (∀ P ∈ supported ℚ {j | j < m}, ∃ z, ψ P = C z) ∧
      ∀ P, aeval (fun j => C (c j) * X (pv (periodPNat η hη) η.width j) + r j) (ψ P) =
        probeCoordinates L (compositionMap η P) := by
  classical
  let p := periodPNat η hη
  let v := pv p η.width
  have hv (j : ℕ+) : p ≤ v j := by
    change (p : ℕ) ≤ (pv p η.width j : ℕ)
    have := le_pv p η.width j
    omega
  obtain ⟨c₀, r₀, hc₀, hc, hr, -, -, hΦ⟩ := compositionMap_primitive_form hη
  have hcL (j : ℕ+) : c₀ j ∈ supported ℚ {i : ℕ+ | i < L} := by
    apply supported_mono _ (hc j)
    intro i (hi : (i : ℕ) < (p : ℕ))
    have hm := hv m
    change i < p at hi
    exact lt_of_lt_of_le hi (hL ▸ hm)
  have hcs (j : ℕ+) : ∃ z : ProbeField L,
      probeCoordinates L (c₀ j) = C z ∧ z ≠ 0 := by
    obtain ⟨z, hz, hz0⟩ := probeCoordinates_low (hcL j)
    exact ⟨z, hz, fun he => hc₀ j (hz0.mp he)⟩
  choose cz hcz hcz0 using hcs
  have hX (j : ℕ+) : compositionMap η (X j) = c₀ j * X (v j) + r₀ j := by
    rw [hΦ, aeval_X]
  have hlow (j : ℕ+) (hj : j < m) : ∃ z : ProbeField L,
      probeCoordinates L (compositionMap η (X j)) = C z := by
    have hjL : v j < L := hL ▸ (pv_lt_pv hj : v j < v m)
    have hs : compositionMap η (X j) ∈ supported ℚ {i | i < L} := by
      rw [hX]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hcL j) (X_mem_supported.mpr hjL))
        (supported_mono (fun _ hi => lt_trans hi hjL) (hr j))
    obtain ⟨z, hz, -⟩ := probeCoordinates_low hs
    exact ⟨z, hz⟩
  -- Fill the unused low positions to keep an affine triangular family indexed by all generators.
  let c (j : ℕ+) := if j < m then (1 : ProbeField L) else cz j
  let r (j : ℕ+) := if j < m then (0 : ProbePoly L) else probeCoordinates L (r₀ j)
  let ψ : Lambda →ₐ[ℚ] ProbePoly L :=
    aeval (fun j => if j < m then probeCoordinates L (compositionMap η (X j)) else X j)
  let Φ : ProbePoly L →ₐ[ProbeField L] ProbePoly L :=
    aeval (fun j => C (c j) * X (v j) + r j)
  refine ⟨c, r, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j < m <;> simp [c, hj, hcz0 j]
  · intro j
    by_cases hj : j < m
    · simp [r, hj]
    · simpa only [r, ite_eq_right hj] using (probeCoordinates_supported (L := L) (hr j))
  · intro j hj
    simp [ψ, not_lt.mpr hj]
  · intro P hP
    let B := supported (ProbeField L) (∅ : Set ℕ+)
    have hle : supported ℚ {j : ℕ+ | j < m} ≤ (B.restrictScalars ℚ).comap ψ := by
      rw [supported_eq_adjoin_X]
      apply Algebra.adjoin_le
      rintro _ ⟨j, (hj : j < m), rfl⟩
      change ψ (X j) ∈ B
      obtain ⟨z, hz⟩ := hlow j hj
      simpa only [ψ, aeval_X, ite_eq_left hj, hz] using probe_constant_supported z ∅
    have hs : ψ P ∈ supported (ProbeField L) (∅ : Set ℕ+) := hle hP
    have hvars : (ψ P).vars = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
        Set.notMem_empty j (mem_supported.mp hs (Finset.mem_coe.mpr hj))
    exact ⟨_, vars_eq_empty_iff_eq_C.mp hvars⟩
  · have he : (Φ.restrictScalars ℚ).comp ψ = (probeCoordinates L).comp (compositionMap η) := by
      apply MvPolynomial.algHom_ext
      intro j
      change Φ (ψ (X j)) = probeCoordinates L (compositionMap η (X j))
      by_cases hj : j < m
      · obtain ⟨z, hz⟩ := hlow j hj
        have hψ : ψ (X j) = C z := by simpa only [ψ, aeval_X, ite_eq_left hj] using hz
        rw [hψ, hz]
        exact MvPolynomial.algHom_C Φ z
      · have hvj : L ≤ v j := hL ▸ (show v m ≤ v j from by
          rcases (not_lt.mp hj).eq_or_lt with h | h
          · rw [h]
          · exact (pv_lt_pv h).le)
        rw [hX, map_add, map_mul, hcz, probeCoordinates_X_of_le hvj]
        simp [ψ, Φ, c, r, hj]
    exact fun P => DFunLike.congr_fun he P

/-- For the two matched minimal responses of `thm:ordinary-probes`, a common cleared leading
ratio `B / A` gives relative congruence in the actual source and fine charts. -/
theorem two_minimal_probe_relative_dvd {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {a b : ℕ} {d : ℤ} {m N : ℕ+} (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d)
    (hp : (periodPNat ω hω : ℤ) = a * d) (hq : (periodPNat η hη : ℤ) = b * d)
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    (hN : (N : ℕ) = b + 1)
    {SL SR YL YR G g ν A B : Lambda} (hSL : IsWeightedHomogeneous degWeight SL (b + 1))
    (hSR : IsWeightedHomogeneous degWeight SR (b + 1))
    (hSmonic : SL.coeff (Finsupp.single N 1) = SR.coeff (Finsupp.single N 1))
    (hG : G = X m + g) (hg : g ∈ supported ℚ {j | j < m})
    (hν0 : ν ≠ 0) (hν : ν ∈ supported ℚ {j : ℕ+ | (j : ℕ) < η.period.toNat})
    (hinner : compositionMap η G = ν * cellSchur ω.E)
    (hA : A ∈ supported ℚ {j | j < pv (periodPNat ω hω) ω.width 1})
    (hB : B ∈ supported ℚ {j | j < pv (periodPNat ω hω) ω.width 1})
    (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hl : cellSchur ω.E ∣ A * compositionMap η YL - B * compositionMap ω SL)
    (hr : cellSchur ω.E ∣ A * compositionMap η YR - B * compositionMap ω SR) :
    X 1 ∣ SL - SR ∧ G ∣ YL - YR := by
  let p := periodPNat ω hω
  let q := periodPNat η hη
  let L := pv p ω.width 1
  let F := cellSchur ω.E
  let Y := YL - YR
  let P := SL - SR
  let e := probeCoordinates L
  have hdiff : F ∣ A * compositionMap η Y - B * compositionMap ω P := by
    have he : A * compositionMap η Y - B * compositionMap ω P =
        (A * compositionMap η YL - B * compositionMap ω SL) -
          (A * compositionMap η YR - B * compositionMap ω SR) := by
      simp only [Y, P, map_sub]
      ring
    rw [he]
    exact dvd_sub hl hr
  obtain ⟨S, hSdiv, hS0, hSvars⟩ := source_probe_remainder hN (hSL.sub hSR)
    (by rw [coeff_sub, hSmonic, sub_self] : P.coeff (Finsupp.single N 1) = 0)
  have hSimage : F ∣ compositionMap ω P - compositionMap ω S := by
    have h := map_dvd (compositionMap ω) hSdiv
    rwa [compositionMap_X_one, map_sub] at h
  have hred : F ∣ A * compositionMap η Y - B * compositionMap ω S := by
    have he : A * compositionMap η Y - B * compositionMap ω S =
        (A * compositionMap η Y - B * compositionMap ω P) +
          B * (compositionMap ω P - compositionMap ω S) := by ring
    rw [he]
    exact dvd_add hdiff (dvd_mul_of_dvd_right hSimage B)
  obtain ⟨cω, rω, ψω, hcω0, hrω, hXω, -, hΦω⟩ :=
    probe_chart_coordinates hω (m := 1) (L := L) rfl
  obtain ⟨cη, rη, ψη, hcη0, hrη, hXη, hgη, hΦη⟩ :=
    probe_chart_coordinates hη (m := m) (L := L) hL.symm
  have hψω : ψω = MvPolynomial.mapAlgHom (Algebra.ofId ℚ (ProbeField L)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [hXω j (show 1 ≤ j from one_le), mapAlgHom_apply, map_X]
  have hSF0 : (ψω S).coeff 0 = 0 := by rw [hψω, mapAlgHom_apply, coeff_map, hS0, map_zero]
  have hSFvars (j : ℕ+) (hj : j ∈ (ψω S).vars) : 2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ b := by
    rw [hψω, mapAlgHom_apply] at hj
    obtain ⟨h₁, h₂⟩ := hSvars j (vars_map _ _ hj)
    exact ⟨h₁, h₂.le⟩
  have hF : e F = C (cω 1) * X L + rω 1 := by
    simpa only [hXω 1 le_rfl, aeval_X, compositionMap_X_one] using (hΦω (X 1)).symm
  obtain ⟨z, hz⟩ := hgη g hg
  have hG' : ψη G = X m + C z := by rw [hG, map_add, hXη m le_rfl, hz]
  obtain ⟨T, hT, hYT⟩ := probe_affine_remainder (m := m) (z := z) (ψη Y)
  rw [← hG'] at hYT
  have hFG : e F ∣ aeval (fun j => C (cη j) * X (pv q η.width j) + rη j) (ψη G) := by
    rw [hΦη, hinner, map_mul]
    exact dvd_mul_left _ _
  have hcl : e F ∣ e A * aeval (fun j => C (cη j) * X (pv q η.width j) + rη j) (ψη Y) -
      e B * aeval (fun j => C (cω j) * X (pv p ω.width j) + rω j) (ψω S) := by
    rw [hΦη, hΦω, ← map_mul, ← map_mul, ← map_sub]
    exact map_dvd e hred
  obtain ⟨zA, hzA, hzA0⟩ := probeCoordinates_low hA
  obtain ⟨zB, hzB, hzB0⟩ := probeCoordinates_low hB
  have heA : e A ≠ 0 := by rw [hzA]; exact C_ne_zero.mpr (fun h => hA0 (hzA0.mp h))
  have heB : e B ≠ 0 := by rw [hzB]; exact C_ne_zero.mpr (fun h => hB0 (hzB0.mp h))
  obtain ⟨hzero, -, -⟩ := probe_relative_dvd_of_affine_pivot hcop hd hp hq hL
    (fun j => C_ne_zero.mpr (hcω0 j)) (fun j => probe_constant_supported (cω j) _) hrω
    (fun j => C_ne_zero.mpr (hcη0 j)) (fun j => probe_constant_supported (cη j) _) hrη
    (hcω0 1) (hrω 1) hF (probeCoordinates_supported hA) (probeCoordinates_supported hB)
    heA heB hSF0 hSFvars hT hYT hFG hcl
  have hSz : S = 0 := by
    rw [hψω, mapAlgHom_apply] at hzero
    exact (MvPolynomial.map_injective _ (algebraMap ℚ (ProbeField L)).injective)
      (hzero.trans (map_zero _).symm)
  have hsource : X 1 ∣ P := by simpa [hSz] using hSdiv
  refine ⟨hsource, ?_⟩
  have hpF : Prime F := (irreducible_cellSchur_connected hω.1.1).prime
  have hFdeg : degreeOf L F = 1 := by
    change degreeOf L (cellSchur ω.E) = 1
    rw [← compositionMap_X_one ω]
    exact (freshPivotCoefficient hω).1 1
  have hnA : ¬ F ∣ A := by
    rintro ⟨W, hW⟩
    have hW0 : W ≠ 0 := fun h => hA0 (by simp [hW, h])
    have hnot : L ∉ {j | j < pv (periodPNat ω hω) ω.width 1} := by
      change ¬ L < L
      exact lt_irrefl L
    have hdeg := degreeOf_zero_of_supported hA hnot
    rw [hW, degreeOf_mul_eq hpF.ne_zero hW0, hFdeg] at hdeg
    omega
  have hprod : F ∣ A * compositionMap η Y := by simpa [hSz] using hred
  -- Descend through the original fine map, not through an injectivity claim over the larger field.
  have hfine := (hpF.dvd_or_dvd hprod).resolve_left hnA
  by_cases hY : Y = 0
  · rw [show YL - YR = 0 from hY]
    exact dvd_zero _
  · apply dvd_of_image_dvd hη hY hν0 (degreeOf_pv_eq_zero_of_low hη hν)
    rw [hinner]
    exact mul_dvd_mul_left ν hfine

open SkewRibbonCoarsenings (IsCutSet hgenWeight ribbon ribbon_eq_signed signedCoarsening
  isWeightedHomogeneous_prod_hgen gaps sum_gaps)

lemma probe_monic_ribbon_weighted {n : ℕ} {S : Finset ℕ}
    (hS : IsCutSet n S) :
    IsWeightedHomogeneous degWeight (probeMonicRibbon n S) n := by
  have hw : IsWeightedHomogeneous hgenWeight (ribbon n S) n := by
    rw [ribbon_eq_signed hS, signedCoarsening]
    refine IsWeightedHomogeneous.sum _ _ _ fun T hT => ?_
    have hT' : IsCutSet n T := fun _ hx => hS ((Finset.mem_powerset.mp hT) hx)
    have hp := isWeightedHomogeneous_prod_hgen (gaps n T)
    rw [sum_gaps hT'] at hp
    simpa using hp.C_mul ((-1 : ℤ) ^ (S.card + T.card))
  have hmap : IsWeightedHomogeneous degWeight
      (MvPolynomial.map (Int.castRingHom ℚ) (SkewRibbonCoarsenings.ribbon n S)) n := by
    intro D hD
    apply hw
    contrapose! hD
    rw [coeff_map, hD, map_zero]
  simpa [probeMonicRibbon] using hmap.C_mul ((-1 : ℚ) ^ S.card)

lemma probe_monic_ribbon_top (n : ℕ+) {S : Finset ℕ}
    (hS : SkewRibbonCoarsenings.IsCutSet (n : ℕ) S) :
    (probeMonicRibbon n S).coeff (Finsupp.single n 1) = 1 := by
  have h := SkewRibbonCoarsenings.coeff_ribbon_single n.pos hS n.pos
  have hn : (n : ℕ).toPNat n.pos = n := PNat.eq rfl
  rw [hn, ite_eq_left rfl] at h
  rw [probeMonicRibbon, show (-1 : Lambda) ^ S.card = C ((-1 : ℚ) ^ S.card) by simp,
    coeff_C_mul, coeff_map, h]
  rw [map_pow, map_neg, map_one]
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma probe_monic_ribbon_low (m : ℕ+) {R : Finset ℕ}
    (hR : SkewRibbonCoarsenings.IsCutSet (m : ℕ) R) :
    probeMonicRibbon m R - X m ∈ supported ℚ {j | j < m} := by
  have hw := (probe_monic_ribbon_weighted hR).sub (isWeightedHomogeneous_X ℚ degWeight m)
  have hc : (probeMonicRibbon m R - X m).coeff (Finsupp.single m 1) = 0 := by
    rw [coeff_sub, probe_monic_ribbon_top m hR, coeff_X_same, sub_self]
  have hzm := degreeOf_top_eq_zero hw hc
  have hs := (homogeneous_top hw).1
  rw [mem_supported] at hs ⊢
  intro j hj
  have hjm : j ≤ m := hs hj
  refine lt_of_le_of_ne hjm ?_
  rintro rfl
  exact (mem_vars_iff_degreeOf_ne_zero.mp (Finset.mem_coe.mp hj)) hzm

/-- `thm:ordinary-probes`, two minimal ends, in the actual ordinary chart maps.
The matching inputs are the two endpoint responses with their common *signed* ratio
`ν · χ_η^a / χ_ω^b`, cleared before passing to the parent residue.
The conclusion is the relative congruence consumed by `two_minimal_endpoint_words_of_ribbon`. -/
theorem two_minimal_probe_relative_dvd_of_ribbons {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {a b : ℕ} {d : ℤ} {m : ℕ+} (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d)
    (hp : (periodPNat ω hω : ℤ) = a * d) (hq : (periodPNat η hη : ℤ) = b * d)
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    {SL SR YL YR R : Finset ℕ}
    (hSL : SkewRibbonCoarsenings.IsCutSet (b + 1) SL)
    (hSR : SkewRibbonCoarsenings.IsCutSet (b + 1) SR)
    (hR : SkewRibbonCoarsenings.IsCutSet (m : ℕ) R)
    {ν : Lambda} (hν0 : ν ≠ 0) (hν : ν ∈ supported ℚ {j : ℕ+ | (j : ℕ) < η.period.toNat})
    (hinner : compositionMap η (probeMonicRibbon m R) = ν * cellSchur ω.E)
    (hl : cellSchur ω.E ∣
      ooChi ω ^ b * compositionMap η (probeMonicRibbon (a + m) YL) -
        (ν * ooChi η ^ a) * compositionMap ω (probeMonicRibbon (b + 1) SL))
    (hr : cellSchur ω.E ∣
      ooChi ω ^ b * compositionMap η (probeMonicRibbon (a + m) YR) -
        (ν * ooChi η ^ a) * compositionMap ω (probeMonicRibbon (b + 1) SR)) :
    probeMonicRibbon m R ∣ probeMonicRibbon (a + m) YL - probeMonicRibbon (a + m) YR := by
  let N : ℕ+ := ⟨b + 1, Nat.succ_pos b⟩
  let L := pv (periodPNat ω hω) ω.width 1
  have hwω := weightedCov_ordinary hω hoω
  have hwη := weightedCov_ordinary hη hoη
  have hlow {η' : MarkedInner} (hη' : η'.IsLegal) {j : ℕ+}
      (hpv : pv (periodPNat η' hη') η'.width j = L) {P : Lambda}
      (hP : P ∈ supported ℚ {i : ℕ+ | (i : ℕ) < η'.period.toNat}) :
      P ∈ supported ℚ {i | i < L} := by
    apply supported_mono _ hP
    intro i (hi : (i : ℕ) < η'.period.toNat)
    rw [← hpv]
    change (i : ℕ) < (pv (periodPNat η' hη') η'.width j : ℕ)
    have := le_pv (periodPNat η' hη') η'.width j
    rw [periodPNat_coe] at this
    omega
  have hA : ooChi ω ^ b ∈ supported ℚ {i | i < L} :=
    hlow hω rfl (Subalgebra.pow_mem _ (hwω.mem_supported hω) b)
  have hB : ν * ooChi η ^ a ∈ supported ℚ {i | i < L} :=
    hlow hη hL.symm (Subalgebra.mul_mem _ hν (Subalgebra.pow_mem _ (hwη.mem_supported hη) a))
  have hmonic : (probeMonicRibbon (b + 1) SL).coeff (Finsupp.single N 1) =
      (probeMonicRibbon (b + 1) SR).coeff (Finsupp.single N 1) :=
    (probe_monic_ribbon_top N hSL).trans (probe_monic_ribbon_top N hSR).symm
  have hG : probeMonicRibbon m R = X m + (probeMonicRibbon m R - X m) := by ring
  exact (two_minimal_probe_relative_dvd hω hη hcop hd hp hq hL rfl
    (probe_monic_ribbon_weighted hSL) (probe_monic_ribbon_weighted hSR) hmonic
    hG (probe_monic_ribbon_low m hR) hν0 hν hinner hA hB
    (pow_ne_zero b (hwω.ne_zero hω)) (mul_ne_zero hν0 (pow_ne_zero a (hwη.ne_zero hη)))
    hl hr).2

end SkewPeriodComparison
