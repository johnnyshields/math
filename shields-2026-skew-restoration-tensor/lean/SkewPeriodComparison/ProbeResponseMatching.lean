-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeResponseMatching.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeResponseMatching.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeResponseMatching.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OutsideDeterminant
import SkewPeriodComparison.OoCovariance
import SkewPeriodComparison.ProbeRelativeCongruence
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Matching the actual diagonal probe responses

For `thm:ordinary-probes`, take the residue of both outside determinants at the source inner
function. The lower bands vanish, leaving the diagonal responses. Their common signed leading
ratio comes from the ordinary covariance law, not from a choice of associates.
-/

noncomputable section

namespace SkewPeriodComparison

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod

private lemma response_map_supported {S : Type*} [CommRing S] [Algebra ℚ S]
    {s : Set ℕ+} (φ : Lambda →ₐ[ℚ] S)
    (B : Subalgebra ℚ S) (h : ∀ j ∈ s, φ (X j) ∈ B) {P : Lambda}
    (hP : P ∈ supported ℚ s) : φ P ∈ B := by
  have hle : supported ℚ s ≤ B.comap φ := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj
  exact hle hP

private lemma probe_gamma_low (η : MarkedInner) (hη : η.IsLegal) (j : ℕ+) :
    ooGamma η hη j ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} :=
  (ooGamma_spec hη j).choose_spec.2.2.2

private lemma response_image_below {η : MarkedInner} (hη : η.IsLegal) {j : ℕ+} {P : Lambda}
    (hP : P ∈ supported ℚ {i | i < j}) :
    compositionMap η P ∈ supported ℚ {i | i < pv (periodPNat η hη) η.width j} := by
  apply response_map_supported _ _ _ hP
  intro k (hk : k < j)
  have hkj : pv (periodPNat η hη) η.width k < pv (periodPNat η hη) η.width j := pv_lt_pv hk
  obtain ⟨d, hd, he, -, hc⟩ := ooGamma_spec hη k
  rw [he]
  have hc' : ooGamma η hη k ∈ supported ℚ {i | i < pv (periodPNat η hη) η.width j} := by
    apply supported_mono _ hc
    intro i (hi : (i : ℕ) < η.period.toNat)
    change (i : ℕ) < (pv (periodPNat η hη) η.width j : ℕ)
    have hle := le_pv (periodPNat η hη) η.width j
    rw [periodPNat_coe] at hle
    omega
  exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hc' (X_mem_supported.mpr hkj))
    (supported_mono (fun _ hi => lt_trans hi hkj) hd)

private lemma response_image_affine {η : MarkedInner} (hη : η.IsLegal) {j : ℕ+} {g : Lambda}
    (hg : g ∈ supported ℚ {i | i < j}) :
    ∃ r ∈ supported ℚ {i | i < pv (periodPNat η hη) η.width j},
      compositionMap η (X j + g) = ooGamma η hη j * X (pv (periodPNat η hη) η.width j) + r := by
  obtain ⟨d, hd, he, -, -⟩ := ooGamma_spec hη j
  refine ⟨d + compositionMap η g, Subalgebra.add_mem _ hd (response_image_below hη hg), ?_⟩
  rw [map_add, he, add_assoc]

/-- The exact signed leading ratio for a matched response at sizes `1+b k` and `m+a k`.
The inherited fine polynomial is monic at `h_m`; differentiating its inner relation gives
`γ_η(m) = ν γ_ω(1)` before passing to any residue. -/
theorem probe_response_leading_ratio {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {m i j : ℕ+} {a b k : ℕ}
    (hi : (i : ℕ) = 1 + b * k) (hj : (j : ℕ) = (m : ℕ) + a * k)
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    {g ν : Lambda} (hg : g ∈ supported ℚ {i | i < m})
    (hν : ν ∈ supported ℚ {i : ℕ+ | (i : ℕ) < η.period.toNat})
    (hinner : compositionMap η (X m + g) = ν * cellSchur ω.E) :
    ooChi ω ^ (b * k) * ooGamma η hη j =
      (ν * ooChi η ^ (a * k)) * ooGamma ω hω i := by
  let L := pv (periodPNat η hη) η.width m
  obtain ⟨r, hr, hform⟩ := response_image_affine hη hg
  have hr0 : pderiv L r = 0 := pderiv_eq_zero_of_notMem_vars
    (notMem_vars_of_mem_supported' hr (by change ¬ L < L; exact lt_irrefl _))
  have hν0 : pderiv L ν = 0 := by
    apply pderiv_eq_zero_of_supported_lt hν
    have h := le_pv (periodPNat η hη) η.width m
    rw [periodPNat_coe] at h
    change η.period.toNat ≤ (pv (periodPNat η hη) η.width m : ℕ)
    omega
  have hc0 : pderiv L (ooGamma η hη m) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    apply notMem_vars_of_mem_supported' (probe_gamma_low η hη m)
    have h := le_pv (periodPNat η hη) η.width m
    rw [periodPNat_coe] at h
    change ¬ (pv (periodPNat η hη) η.width m : ℕ) < η.period.toNat
    omega
  have hd := congrArg (pderiv L) (hform.symm.trans hinner)
  change pderiv L (ooGamma η hη m * X L + r) = pderiv L (ν * cellSchur ω.E) at hd
  rw [map_add, Derivation.leibniz, Derivation.leibniz, hr0, hc0, hν0, pderiv_X_self] at hd
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hd
  have hγω : pderiv L (cellSchur ω.E) = ooGamma ω hω 1 := by
    rw [ooGamma, hL, compositionMap_X_one]
  rw [hγω] at hd
  rw [ooGamma_recurrence hω hoω i, ooGamma_recurrence hη hoη j,
    hi, hj, show 1 + b * k - 1 = b * k by omega,
    show (m : ℕ) + a * k - 1 = (m : ℕ) - 1 + a * k by have := m.pos; omega, pow_add]
  rw [← mul_assoc (ooGamma η hη 1), ← ooGamma_recurrence hη hoη m, hd]
  ring

section Residue

private abbrev ResponseLow (L : ℕ+) := MvPolynomial {i : ℕ+ // i < L} ℚ
private abbrev ResponseField (L : ℕ+) := FractionRing (ResponseLow L)
private abbrev ResponsePoly (L : ℕ+) := MvPolynomial ℕ+ (ResponseField L)

attribute [local instance] MvPolynomial.algebraMvPolynomial

private def responseSplit (L : ℕ+) : Lambda →ₐ[ℚ] MvPolynomial ℕ+ (ResponseLow L) :=
  aeval fun i => if hi : i < L then C (X (⟨i, hi⟩ : {i : ℕ+ // i < L})) else X i

private def responseJoin (L : ℕ+) : MvPolynomial ℕ+ (ResponseLow L) →ₐ[ℚ] Lambda :=
  aevalTower (rename (fun i : {i : ℕ+ // i < L} => i.val)) X

private lemma responseJoin_split (L : ℕ+) (P : Lambda) :
    responseJoin L (responseSplit L P) = P := by
  have h : (responseJoin L).comp (responseSplit L) = AlgHom.id ℚ Lambda := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j < L
    · simp [responseSplit, responseJoin, hj]
    · simp [responseSplit, responseJoin, hj]
  exact DFunLike.congr_fun h P

private def responseFieldMap (L : ℕ+) : Lambda →ₐ[ℚ] ResponsePoly L :=
  (mapAlgHom (IsScalarTower.toAlgHom ℚ (ResponseLow L) (ResponseField L))).comp (responseSplit L)

private lemma responseFieldMap_low {L : ℕ+} {P : Lambda}
    (hP : P ∈ supported ℚ {j | j < L}) :
    ∃ z : ResponseField L, responseFieldMap L P = C z ∧ (z = 0 ↔ P = 0) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hP
  obtain ⟨Q, rfl⟩ := hP
  let j : MvPolynomial {i : ℕ+ // i < L} ℚ →ₐ[ℚ] ResponsePoly L :=
    (IsScalarTower.toAlgHom ℚ (ResponseField L) (ResponsePoly L)).comp
      (IsScalarTower.toAlgHom ℚ (ResponseLow L) (ResponseField L))
  have hj : (responseFieldMap L).comp (rename (fun i : {i : ℕ+ // i < L} => i.val)) = j := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [responseFieldMap, AlgHom.comp_apply, rename_X, responseSplit, aeval_X,
      dite_eq_left i.property, mapAlgHom_apply, map_C]; rfl
  let e := algebraMap (ResponseLow L) (ResponseField L)
  refine ⟨e Q, DFunLike.congr_fun hj Q, ?_⟩
  constructor
  · intro h
    have : Q = 0 := IsFractionRing.injective (ResponseLow L) (ResponseField L)
      (h.trans (map_zero e).symm)
    simp [this]
  · intro h
    have : Q = 0 := rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm)
    simp [this]

private def responseElim {K : Type*} [Field K] (L : ℕ+) (z : MvPolynomial ℕ+ K) :
    MvPolynomial ℕ+ K →ₐ[K] MvPolynomial ℕ+ K :=
  aeval (fun j => if j = L then z else X j)

private lemma responseElim_dvd_sub {K : Type*} [Field K] (L : ℕ+) (z P : MvPolynomial ℕ+ K) :
    X L - z ∣ P - responseElim L z P := by
  let I := Ideal.span ({X L - z} : Set (MvPolynomial ℕ+ K))
  let Q := Ideal.Quotient.mkₐ K I
  have hz : Q (X L - z) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hX : Q (X L) = Q z := by simpa only [map_sub, sub_eq_zero] using hz
  have he : Q.comp (responseElim L z) = Q := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = L
    · subst i
      change Q (responseElim L z (X L)) = Q (X L)
      rw [responseElim, aeval_X, ite_eq_left (rfl : L = L)]
      exact hX.symm
    · simp only [AlgHom.comp_apply, responseElim, aeval_X, ite_eq_right h]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Q (P - responseElim L z P) = 0
  rw [map_sub, ← AlgHom.comp_apply Q (responseElim L z) P, he, sub_self]

private lemma responseFieldMap_reflect {L : ℕ+} {F P : Lambda}
    (hF : Prime F) (hdegree : F.degreeOf L = 1)
    (h : responseFieldMap L F ∣ responseFieldMap L P) : F ∣ P := by
  obtain ⟨Q, hQ⟩ := h
  let M := (nonZeroDivisors (ResponseLow L)).map (C (σ := ℕ+))
  let e := algebraMap (MvPolynomial ℕ+ (ResponseLow L)) (ResponsePoly L)
  obtain ⟨⟨N, s⟩, hs⟩ := IsLocalization.surj M Q
  have hmap : e (responseSplit L P) = e (responseSplit L F) * Q := hQ
  have heq : responseSplit L P * (s : MvPolynomial ℕ+ (ResponseLow L)) = responseSplit L F * N := by
    apply MvPolynomial.map_injective _ (IsFractionRing.injective (ResponseLow L) (ResponseField L))
    change e (responseSplit L P * (s : MvPolynomial ℕ+ (ResponseLow L))) =
      e (responseSplit L F * N)
    rw [map_mul, map_mul, hmap, mul_assoc, hs]
  obtain ⟨z, hz, hsz⟩ := s.property
  have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have hn : rename (fun i : {i : ℕ+ // i < L} => i.val) z ≠ (0 : Lambda) := by
    intro hz'
    exact hz0 (rename_injective _ Subtype.val_injective (hz'.trans (map_zero _).symm))
  have hl : rename (fun i : {i : ℕ+ // i < L} => i.val) z ∈ supported ℚ {i | i < L} := by
    rw [supported_eq_range_rename, AlgHom.mem_range]
    exact ⟨z, rfl⟩
  have hnot : ¬ F ∣ rename (fun i : {i : ℕ+ // i < L} => i.val) z := by
    rintro ⟨W, hW⟩
    have hW0 : W ≠ 0 := fun he => hn (by simp [hW, he])
    have hd0 := degreeOf_zero_of_supported hl (k := L) (lt_irrefl L)
    rw [hW, degreeOf_mul_eq hF.ne_zero hW0, hdegree] at hd0
    omega
  have H := congrArg (responseJoin L) heq
  rw [map_mul, map_mul, responseJoin_split, responseJoin_split, ← hsz,
    responseJoin, aevalTower_C] at H
  exact (hF.dvd_or_dvd ⟨_, H⟩).resolve_right hnot

private def responseResidue (L : ℕ+) (z : ResponseField L) : Lambda →ₐ[ℚ] ResponsePoly L :=
  ((responseElim L (C z)).restrictScalars ℚ).comp (responseFieldMap L)

private lemma responseResidue_X {L k : ℕ+} (z : ResponseField L) (h : L < k) :
    responseResidue L z (X k) = X k := by
  simp [responseResidue, responseFieldMap, responseSplit, responseElim,
    not_lt.mpr h.le, h.ne']

private lemma responseResidue_low {L : ℕ+} (z : ResponseField L) {P : Lambda}
    (hP : P ∈ supported ℚ {j | j < L}) :
    ∃ c : ResponseField L, responseResidue L z P = C c ∧ (c = 0 ↔ P = 0) := by
  obtain ⟨c, hc, hc0⟩ := responseFieldMap_low hP
  refine ⟨c, ?_, hc0⟩
  change responseElim L (C z) (responseFieldMap L P) = C c
  rw [hc]
  exact MvPolynomial.algHom_C _ _

private lemma responseResidue_supported {L k : ℕ+} (z : ResponseField L) {P : Lambda}
    (hP : P ∈ supported ℚ {j | j < k}) :
    responseResidue L z P ∈ supported (ResponseField L) {j | j < k} := by
  let B := supported (ResponseField L) {j | j < k}
  apply response_map_supported _ (B.restrictScalars ℚ) _ hP
  intro j (hj : j < k)
  change responseResidue L z (X j) ∈ B
  rcases lt_trichotomy j L with h | he | h
  · obtain ⟨c, hc, -⟩ := responseResidue_low z (X_mem_supported.mpr h)
    rw [hc, ← MvPolynomial.algebraMap_eq (ResponseField L) ℕ+]
    exact B.algebraMap_mem _
  · subst j
    have hX : responseResidue L z (X L) = C z := by
      simp [responseResidue, responseFieldMap, responseSplit, responseElim]
    rw [hX, ← MvPolynomial.algebraMap_eq (ResponseField L) ℕ+]
    exact B.algebraMap_mem _
  · rw [responseResidue_X z h]
    exact X_mem_supported.mpr hj

private lemma responseResidue_exists {ω : MarkedInner} (hω : ω.IsLegal) :
    let L := pv (periodPNat ω hω) ω.width 1
    ∃ z : ResponseField L, ∀ P : Lambda,
      responseResidue L z P = 0 ↔ cellSchur ω.E ∣ P := by
  intro L
  obtain ⟨r, hr, hF, hlead, hl⟩ := ooGamma_spec hω 1
  rw [compositionMap_X_one] at hF
  have hγ : ooGamma ω hω 1 ∈ supported ℚ {i | i < L} := by
    apply supported_mono _ hl
    intro i (hi : (i : ℕ) < ω.period.toNat)
    have h := le_pv (periodPNat ω hω) ω.width 1
    rw [periodPNat_coe] at h
    change (i : ℕ) < (pv (periodPNat ω hω) ω.width 1 : ℕ)
    omega
  obtain ⟨c, hc, hc0⟩ := responseFieldMap_low hγ
  obtain ⟨d, hd, -⟩ := responseFieldMap_low (L := L) hr
  have hc' : c ≠ 0 := fun h => hlead (hc0.mp h)
  let z := -(c⁻¹ * d)
  refine ⟨z, fun P => ?_⟩
  have heX : responseFieldMap L (X L) = X L := by
    simp [responseFieldMap, responseSplit]
  have heF : responseFieldMap L (cellSchur ω.E) = C c * (X L - C z) := by
    rw [hF, map_add, map_mul, hc, hd, heX, mul_sub, ← C_mul]
    have hz : c * z = -d := by simp [z, hc']
    rw [hz, C_neg, sub_neg_eq_add]
  constructor
  · intro hP
    apply responseFieldMap_reflect (irreducible_cellSchur_connected hω.1.1).prime
      (by rw [← compositionMap_X_one ω]; exact (freshPivotCoefficient hω).1 1)
    have hdvd := responseElim_dvd_sub L (C z) (responseFieldMap L P)
    change responseElim L (C z) (responseFieldMap L P) = 0 at hP
    rw [hP, sub_zero] at hdvd
    rw [heF]
    obtain ⟨U, hU⟩ := hdvd
    refine ⟨C c⁻¹ * U, ?_⟩
    rw [hU, ← mul_assoc, mul_comm (C c) (X L - C z), mul_assoc (X L - C z), ← C_mul]
    simp [hc']
  · rintro ⟨Q, rfl⟩
    change (responseElim L (C z)) (responseFieldMap L (cellSchur ω.E * Q)) = 0
    rw [map_mul, map_mul, heF, map_mul, map_sub]
    simp [responseElim]

end Residue

private lemma probe_ribbon_affine (n : ℕ+) {S : Finset ℕ}
    (hS : SkewRibbonCoarsenings.IsCutSet (n : ℕ) S) :
    ∃ g ∈ supported ℚ {j | j < n}, probeMonicRibbon n S = X n + g := by
  let g := probeMonicRibbon n S - X n
  have hpoly : IsWeightedHomogeneous degWeight (probeMonicRibbon n S) (n : ℕ) := by
    have hw : IsWeightedHomogeneous SkewRibbonCoarsenings.hgenWeight
        (SkewRibbonCoarsenings.ribbon n S) (n : ℕ) := by
      rw [SkewRibbonCoarsenings.ribbon_eq_signed hS, SkewRibbonCoarsenings.signedCoarsening]
      refine IsWeightedHomogeneous.sum _ _ _ fun T hT => ?_
      have hT' : SkewRibbonCoarsenings.IsCutSet (n : ℕ) T :=
        fun _ hx => hS ((Finset.mem_powerset.mp hT) hx)
      have hp := SkewRibbonCoarsenings.isWeightedHomogeneous_prod_hgen
        (SkewRibbonCoarsenings.gaps n T)
      rw [SkewRibbonCoarsenings.sum_gaps hT'] at hp
      simpa using hp.C_mul ((-1 : ℤ) ^ (S.card + T.card))
    have hmap : IsWeightedHomogeneous degWeight
        (MvPolynomial.map (Int.castRingHom ℚ) (SkewRibbonCoarsenings.ribbon n S)) (n : ℕ) := by
      intro d hd
      apply hw
      contrapose! hd
      rw [coeff_map, hd, map_zero]
    simpa [probeMonicRibbon] using hmap.C_mul ((-1 : ℚ) ^ S.card)
  have htop : (probeMonicRibbon n S).coeff (Finsupp.single n 1) = 1 := by
    have h := SkewRibbonCoarsenings.coeff_ribbon_single n.pos hS n.pos
    have hn : (n : ℕ).toPNat n.pos = n := PNat.eq rfl
    rw [hn, ite_eq_left rfl] at h
    rw [probeMonicRibbon, show (-1 : Lambda) ^ S.card = C ((-1 : ℚ) ^ S.card) by simp,
      coeff_C_mul, coeff_map, h, map_pow, map_neg, map_one, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hwg : IsWeightedHomogeneous degWeight g (n : ℕ) :=
    hpoly.sub (isWeightedHomogeneous_X ℚ degWeight n)
  have hz : g.degreeOf n = 0 := degreeOf_top_eq_zero hwg (by
    change (probeMonicRibbon n S - X n).coeff (Finsupp.single n 1) = 0
    rw [coeff_sub, htop, coeff_X_same, sub_self])
  have hle := (homogeneous_top hwg).1
  refine ⟨g, ?_, by dsimp only [g]; ring⟩
  rw [mem_supported] at hle ⊢
  intro j hj
  have hjn : j ≤ n := hle hj
  refine lt_of_le_of_ne hjn ?_
  rintro rfl
  exact (mem_vars_iff_degreeOf_ne_zero.mp (Finset.mem_coe.mp hj)) hz

open SkewRibbonCoarsenings (IsParts partsCuts ribbonParts ribbon ribbon_partsCuts)

private def probeStripParts (c r : ℤ) : List ℤ → List ℕ
  | [] => [(r - c).toNat]
  | k :: ks => (k - c).toNat :: probeStripParts k r ks

private lemma probeStripParts_ne_nil (c r : ℤ) (ks : List ℤ) :
    probeStripParts c r ks ≠ [] := by
  cases ks <;> simp [probeStripParts]

private lemma probeStripParts_data (c r : ℤ) (ks : List ℤ) (hcr : c < r)
    (hs : ks.SortedLT) (hb : ∀ x ∈ ks, c < x ∧ x < r) :
    IsParts (probeStripParts c r ks) ∧ (probeStripParts c r ks).sum = (r - c).toNat ∧
      partsCuts (probeStripParts c r ks) = ks.toFinset.image (fun x => (x - c).toNat) := by
  induction ks generalizing c with
  | nil =>
      have hr : 0 < (r - c).toNat := by omega
      simp [probeStripParts, IsParts, hr]
  | cons k ks ih =>
      have hck := hb k List.mem_cons_self
      obtain ⟨hklt, hks⟩ := List.sortedLT_cons.mp hs
      have hkb (x : ℤ) (hx : x ∈ ks) : k < x ∧ x < r :=
        ⟨hklt x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
      obtain ⟨hparts, hsum, hcuts⟩ := ih k hck.2 hks hkb
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        change x ∈ (k - c).toNat :: probeStripParts k r ks at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hparts _ hx
      · rw [probeStripParts, List.sum_cons, hsum]
        omega
      · rw [probeStripParts, SkewRibbonCoarsenings.partsCuts_cons _ (probeStripParts_ne_nil k r ks),
          hcuts, List.toFinset_cons, Finset.image_insert, Finset.image_image]
        congr 1
        apply Finset.image_congr
        intro x hx
        have hx' := hkb x (List.mem_toFinset.mp hx)
        change (k - c).toNat + (x - k).toNat = (x - c).toNat
        omega

private lemma probe_hgen_hh {x : ℤ} (hx : 0 < x) :
    MvPolynomial.map (Int.castRingHom ℚ) (SkewRibbonCoarsenings.hgen x.toNat) =
      CornerGluing.hh x := by
  have h : 0 < x.toNat := by omega
  have hg : SkewRibbonCoarsenings.hgen x.toNat = X (Nat.toPNat x.toNat h) := by
    rw [SkewRibbonCoarsenings.hgen, dite_eq_left h]
    exact congrArg (X : ℕ+ → SkewRibbonCoarsenings.Lam) (PNat.eq rfl)
  rw [hg, map_X]
  calc
    X (Nat.toPNat x.toNat h) = CornerGluing.hPos x.toNat :=
      (CornerGluing.hPos_pnat _).symm
    _ = CornerGluing.hh (x.toNat : ℤ) := (CornerGluing.hh_natCast _).symm
    _ = CornerGluing.hh x := congrArg CornerGluing.hh (Int.toNat_of_nonneg hx.le)

private lemma probe_ribList_eq_parts (c r : ℤ) (ks : List ℤ) (hcr : c < r)
    (hs : ks.SortedLT) (hb : ∀ x ∈ ks, c < x ∧ x < r) :
    OutsideDeterminant.ribList CornerGluing.hh c r ks.reverse =
      MvPolynomial.map (Int.castRingHom ℚ) (ribbonParts (probeStripParts c r ks)) := by
  induction ks generalizing c with
  | nil =>
      rw [List.reverse_nil, OutsideDeterminant.ribList, probeStripParts,
        SkewRibbonCoarsenings.ribbonParts_singleton (a := (r - c).toNat) (by omega),
        probe_hgen_hh (x := r - c) (by omega)]
  | cons k ks ih =>
      have hck := hb k List.mem_cons_self
      obtain ⟨hklt, hks⟩ := List.sortedLT_cons.mp hs
      have hcb (x : ℤ) (hx : x ∈ ks) : c < x ∧ x < r :=
        hb x (List.mem_cons_of_mem _ hx)
      have hkb (x : ℤ) (hx : x ∈ ks) : k < x ∧ x < r := ⟨hklt x hx, (hcb x hx).2⟩
      have hsplit := OutsideDeterminant.ribList_split CornerGluing.hh c k [] ks.reverse r
      simp only [List.append_nil, OutsideDeterminant.ribList] at hsplit
      rw [List.reverse_cons, hsplit, ih k hck.2 hks hkb, ih c hcr hks hcb]
      obtain ⟨b, bs, hbs⟩ : ∃ b bs, probeStripParts k r ks = b :: bs := by
        cases ks with
        | nil => exact ⟨_, _, rfl⟩
        | cons => exact ⟨_, _, rfl⟩
      have hmerge : probeStripParts c r ks = ((k - c).toNat + b) :: bs := by
        cases ks with
        | nil =>
          obtain ⟨h₁, h₂⟩ := List.cons.inj hbs
          rw [← h₁, ← h₂]
          simp only [probeStripParts, List.cons.injEq, and_true]
          omega
        | cons j js =>
          have hj := hklt j List.mem_cons_self
          obtain ⟨h₁, h₂⟩ := List.cons.inj hbs
          rw [← h₁, ← h₂]
          simp only [probeStripParts, List.cons.injEq, and_true]
          omega
      have hparts := (probeStripParts_data c r (k :: ks) hcr hs hb).1
      rw [probeStripParts, hbs] at hparts
      rw [probeStripParts, hbs, hmerge, SkewRibbonCoarsenings.ribbonParts_cons_cons hparts,
        map_sub, map_mul, probe_hgen_hh (x := k - c) (by omega)]

/-- A positive-length strip has the monic ribbon polynomial of its normalized cuts. -/
theorem probe_strip_eq_monic (T : Finset ℤ) {c r : ℤ} (hcr : c < r) :
    let S := (OutsideDeterminant.innerCuts T c r).image (fun x => (x - c).toNat)
    OutsideDeterminant.stripSchur CornerGluing.hh T c r =
      (-1 : Lambda) ^ S.card * probeMonicRibbon (r - c).toNat S := by
  intro S
  let U := OutsideDeterminant.innerCuts T c r
  let ks := U.sort
  have hks : ks.SortedLT := U.sortedLT_sort
  have hb (x : ℤ) (hx : x ∈ ks) : c < x ∧ x < r := by
    have hxU : x ∈ U := (U.mem_sort (· ≤ ·)).mp hx
    change x ∈ OutsideDeterminant.innerCuts T c r at hxU
    rw [OutsideDeterminant.innerCuts, Finset.mem_filter] at hxU
    exact hxU.2
  have hrev : ks.reverse = U.sort (· ≥ ·) := by
    apply List.SortedGT.eq_of_mem_iff hks.reverse (Finset.sortedGT_sort _)
    intro x
    simp [ks]
  have hfin : ks.toFinset = U := by
    ext x
    simp [ks]
  obtain ⟨hparts, hsum, hcuts⟩ := probeStripParts_data c r ks hcr hks hb
  rw [hfin] at hcuts
  have hword := ribbon_partsCuts hparts
  rw [hsum, hcuts] at hword
  change OutsideDeterminant.ribList CornerGluing.hh c r (U.sort (· ≥ ·)) =
    (-1 : Lambda) ^ S.card * probeMonicRibbon (r - c).toNat S
  rw [← hrev, probe_ribList_eq_parts c r ks hcr hks hb, ← hword, probeMonicRibbon,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp [S, U]

/-- The supplied outside section data of a connected outer. The diagonal cut words are read
from the actual strip entries, and entries farther below the diagonal have reversed bounds.
The first lower band (the component functions) is supplied separately. -/
structure ProbeOutsideBoard (D : Diagram) (n : ℕ) where
  connected : IsConnectedSkew D
  rows : ℕ
  profile : CornerGluing.Profile rows
  translation : ℤ × ℤ
  diagram_eq : D = translate translation profile.cells
  sink_count :
    (OutsideDeterminant.xiSet profile \ OutsideDeterminant.zetaSet profile).card = n
  source_count :
    (OutsideDeterminant.zetaSet profile \ OutsideDeterminant.xiSet profile).card = n
  length : Fin n → ℕ+
  cuts : Fin n → Finset ℕ
  cuts_valid : ∀ i, SkewRibbonCoarsenings.IsCutSet (length i : ℕ) (cuts i)
  length_eq : ∀ i, (length i : ℤ) =
    (OutsideDeterminant.xiSet profile \ OutsideDeterminant.zetaSet profile).orderEmbOfFin
      sink_count i -
    (OutsideDeterminant.zetaSet profile \ OutsideDeterminant.xiSet profile).orderEmbOfFin
      source_count i
  lower_bound : ∀ (i j : Fin n), (j : ℕ) + 1 < i →
    (OutsideDeterminant.xiSet profile \ OutsideDeterminant.zetaSet profile).orderEmbOfFin
      sink_count j <
    (OutsideDeterminant.zetaSet profile \ OutsideDeterminant.xiSet profile).orderEmbOfFin
      source_count i
  cuts_eq : ∀ i,
    let c := (OutsideDeterminant.zetaSet profile \ OutsideDeterminant.xiSet profile).orderEmbOfFin
      source_count i
    let r := (OutsideDeterminant.xiSet profile \ OutsideDeterminant.zetaSet profile).orderEmbOfFin
      sink_count i
    cuts i = (OutsideDeterminant.innerCuts
      (OutsideDeterminant.xiSet profile ∩ OutsideDeterminant.zetaSet profile) c r).image
        (fun x => (x - c).toNat)

namespace ProbeOutsideBoard

/-- An actual section entry, with sources as rows and sinks as columns, each in increasing order. -/
def entry {D : Diagram} {n : ℕ} (B : ProbeOutsideBoard D n) (i j : Fin n) : Lambda :=
  OutsideDeterminant.stripSchur CornerGluing.hh
    (OutsideDeterminant.xiSet B.profile ∩ OutsideDeterminant.zetaSet B.profile)
    ((OutsideDeterminant.zetaSet B.profile \ OutsideDeterminant.xiSet B.profile).orderEmbOfFin
      B.source_count i)
    ((OutsideDeterminant.xiSet B.profile \ OutsideDeterminant.zetaSet B.profile).orderEmbOfFin
      B.sink_count j)

/-- The cut-normalized outer function of a diagonal response. -/
def diagonal {D : Diagram} {n : ℕ} (B : ProbeOutsideBoard D n) (i : Fin n) : Lambda :=
  probeMonicRibbon (B.length i) (B.cuts i)

private lemma diagonal_eq {D : Diagram} {n : ℕ} (B : ProbeOutsideBoard D n) (i : Fin n) :
    B.entry i i = (-1 : Lambda) ^ (B.cuts i).card * B.diagonal i := by
  let c := (OutsideDeterminant.zetaSet B.profile \ OutsideDeterminant.xiSet B.profile).orderEmbOfFin
    B.source_count i
  let r := (OutsideDeterminant.xiSet B.profile \ OutsideDeterminant.zetaSet B.profile).orderEmbOfFin
    B.sink_count i
  have hN : (B.length i : ℤ) = r - c := B.length_eq i
  have hpos : 0 < (B.length i : ℕ) := (B.length i).pos
  have hcr : c < r := by omega
  have hN' : (r - c).toNat = (B.length i : ℕ) := by omega
  have he := probe_strip_eq_monic
    (OutsideDeterminant.xiSet B.profile ∩ OutsideDeterminant.zetaSet B.profile) hcr
  change OutsideDeterminant.stripSchur CornerGluing.hh _ c r =
    (-1 : Lambda) ^ (B.cuts i).card * probeMonicRibbon (B.length i) (B.cuts i)
  rw [B.cuts_eq i]
  simpa only [hN'] using he

/-- A singleton band in the actual outside determinant has function `h₁`. -/
theorem singleton_entry {D : Diagram} {n : ℕ} (B : ProbeOutsideBoard D n) (i j : Fin n)
    (h : (OutsideDeterminant.xiSet B.profile \ OutsideDeterminant.zetaSet B.profile).orderEmbOfFin
      B.sink_count j =
      (OutsideDeterminant.zetaSet B.profile \ OutsideDeterminant.xiSet B.profile).orderEmbOfFin
        B.source_count i + 1) :
    B.entry i j = X 1 := by
  rw [entry, h, OutsideDeterminant.stripSchur_succ]
  exact (CornerGluing.hh_natCast 1).trans (CornerGluing.hPos_pnat 1)

private lemma schur_eq_det {D : Diagram} {n : ℕ} (B : ProbeOutsideBoard D n) :
    cellSchur D = (Matrix.of B.entry).det := by
  rw [skewCellSchur_eq_corner B.connected.1,
    OutsideDeterminant.cellSchur_eq_outside B.connected B.profile B.translation B.diagram_eq,
    OutsideDeterminant.setDet_eq _ B.sink_count B.source_count,
    ← Matrix.det_transpose]
  rfl

/-- In a ring where the component functions vanish, the actual outside determinant becomes
the product of its diagonal responses, retaining their literal top signs. -/
theorem residue_product {K : Type*} [Field K] [Algebra ℚ (MvPolynomial ℕ+ K)]
    {D : Diagram} {n : ℕ}
    (B : ProbeOutsideBoard D n) (φ : Lambda →ₐ[ℚ] MvPolynomial ℕ+ K) {G : Lambda}
    (hG : φ G = 0)
    (hband : ∀ i j : Fin n, (j : ℕ) + 1 = i → G ∣ B.entry i j) :
    φ (cellSchur D) = C (∏ i : Fin n, (-1 : K) ^ (B.cuts i).card) *
      ∏ i : Fin n, φ (B.diagonal i) := by
  let A : Matrix (Fin n) (Fin n) Lambda := Matrix.of B.entry
  have ht : (A.map φ).IsUpperTriangular := by
    intro i j hij
    change φ (B.entry i j) = 0
    have hij' : (j : ℕ) < (i : ℕ) := hij
    by_cases ha : (j : ℕ) + 1 = i
    · obtain ⟨Q, hQ⟩ := hband i j ha
      rw [hQ, map_mul, hG, zero_mul]
    · have hb := B.lower_bound i j (by omega)
      rw [entry, OutsideDeterminant.stripSchur_of_lt CornerGluing.hh
        (fun _ h => CornerGluing.hh_of_neg h) _ hb, map_zero]
  rw [B.schur_eq_det, φ.map_det]
  change (A.map φ).det = _
  rw [Matrix.det_of_isUpperTriangular ht]
  have he (i : Fin n) : (A.map φ) i i =
      C ((-1 : K) ^ (B.cuts i).card) * φ (B.diagonal i) := by
    change φ (B.entry i i) = _
    rw [B.diagonal_eq, map_mul, map_pow, map_neg, map_one]
    simp
  simp only [he, Finset.prod_mul_distrib, map_prod]

end ProbeOutsideBoard

private lemma response_affine_prime {K : Type*} [Field K] {P r : MvPolynomial ℕ+ K}
    {i : ℕ+} {c : K} (hc : c ≠ 0) (hr : r ∈ supported K {j | j < i})
    (hP : P = C c * X i + r) : Prime P := by
  let z := -(C c⁻¹ * r)
  have hz : z ∈ supported K {j | j < i} := by
    apply Subalgebra.neg_mem
    refine Subalgebra.mul_mem _ ?_ hr
    rw [← MvPolynomial.algebraMap_eq]
    exact Subalgebra.algebraMap_mem _ _
  have heq : P = C c * (X i - z) := by
    rw [hP, mul_sub]
    have hcz : C c * z = -r := by
      simp [z, ← mul_assoc, ← C_mul, hc]
    rw [hcz, sub_neg_eq_add]
  have hk : ∀ Q, responseElim i z Q = 0 ↔ (X i - z) ∣ Q := by
    intro Q
    constructor
    · intro h
      simpa only [h, sub_zero] using responseElim_dvd_sub i z Q
    · rintro ⟨W, rfl⟩
      have hz' : responseElim i z z = z :=
        aeval_eq_self_of_mem_supportedK (fun j (hj : j < i) => ite_eq_right hj.ne) hz
      rw [map_mul, map_sub, hz']
      simp [responseElim]
  have hprime : Prime (X i - z) := by
    refine ⟨?_, ?_, ?_⟩
    · have hdeg := degreeOf_affine_K (c := (1 : MvPolynomial ℕ+ K)) (L := i)
        (by simp) (degreeOf_zero_of_supported (Subalgebra.neg_mem _ hz) (lt_irrefl i)) one_ne_zero
      intro h
      rw [one_mul, ← sub_eq_add_neg, h, degreeOf_zero] at hdeg
      exact zero_ne_one hdeg
    · intro h
      have h1 := (hk 1).mpr (isUnit_iff_dvd_one.mp h)
      rw [map_one] at h1
      exact one_ne_zero h1
    · intro u v h
      have he := (hk (u * v)).mpr h
      rw [map_mul, mul_eq_zero] at he
      exact he.imp (hk u).mp (hk v).mp
  have hunit : IsUnit (C c : MvPolynomial ℕ+ K) := (isUnit_iff_ne_zero.mpr hc).map C
  rw [heq]
  exact (associated_unit_mul_right _ _ hunit).prime hprime

private lemma response_affine_associated {K : Type*} [Field K] {P Q r s : MvPolynomial ℕ+ K}
    {i j : ℕ+} {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hr : r ∈ supported K {k | k < i}) (hs : s ∈ supported K {k | k < j})
    (hP : P = C c * X i + r) (hQ : Q = C d * X j + s) (h : Associated P Q) :
    i = j ∧ C c * Q = C d * P := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, -, hv⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hv] at hu
  have hP0 (k : ℕ+) (hk : i < k) : P.degreeOf k = 0 := by
    rw [hP]
    apply degreeOf_zero_of_supported (S := {l | l < k}) _ (lt_irrefl k)
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ((supported K _).algebraMap_mem c)
      (X_mem_supported.mpr hk)) (supported_mono (fun _ h => lt_trans h hk) hr)
  have hQ0 (k : ℕ+) (hk : j < k) : Q.degreeOf k = 0 := by
    rw [hQ]
    apply degreeOf_zero_of_supported (S := {l | l < k}) _ (lt_irrefl k)
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ((supported K _).algebraMap_mem d)
      (X_mem_supported.mpr hk)) (supported_mono (fun _ h => lt_trans h hk) hs)
  have hdP : P.degreeOf i = 1 := by
    rw [hP]
    exact degreeOf_affine_K (degreeOf_C _ _) (degreeOf_zero_of_supported hr (lt_irrefl i))
      (C_ne_zero.mpr hc)
  have hdQ : Q.degreeOf j = 1 := by
    rw [hQ]
    exact degreeOf_affine_K (degreeOf_C _ _) (degreeOf_zero_of_supported hs (lt_irrefl j))
      (C_ne_zero.mpr hd)
  have hv0 : (C v : MvPolynomial ℕ+ K) ≠ 0 := hv ▸ Units.ne_zero u
  have hPd : P ≠ 0 := fun h0 => by rw [h0, degreeOf_zero] at hdP; exact zero_ne_one hdP
  have hdeg (k : ℕ+) : Q.degreeOf k = P.degreeOf k := by
    rw [← hu, degreeOf_mul_eq hPd hv0, degreeOf_C, add_zero]
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · rw [hdeg, hP0 _ h] at hdQ
      exact (zero_ne_one hdQ).elim
    · exact h
    · rw [← hdeg, hQ0 _ h] at hdP
      exact (zero_ne_one hdP).elim
  subst j
  refine ⟨rfl, ?_⟩
  have hderP : pderiv i P = C c := by
    have hr0 : pderiv i r = 0 := pderiv_eq_zero_of_notMem_vars
      (fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) (degreeOf_zero_of_supported hr (lt_irrefl i)))
    rw [hP, map_add, Derivation.leibniz, hr0, pderiv_C, pderiv_X_self]
    simp
  have hderQ : pderiv i Q = C d := by
    have hs0 : pderiv i s = 0 := pderiv_eq_zero_of_notMem_vars
      (fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) (degreeOf_zero_of_supported hs (lt_irrefl i)))
    rw [hQ, map_add, Derivation.leibniz, hs0, pderiv_C, pderiv_X_self]
    simp
  have hder := congrArg (pderiv i) hu
  rw [Derivation.leibniz, hderP, hderQ, pderiv_C] at hder
  simp only [smul_eq_mul, mul_zero, zero_add] at hder
  rw [← hu, ← hder]
  ring

private lemma probe_low_of_period {η : MarkedInner} (hη : η.IsLegal) {L j : ℕ+}
    (hL : pv (periodPNat η hη) η.width j = L) {P : Lambda}
    (hP : P ∈ supported ℚ {i : ℕ+ | (i : ℕ) < η.period.toNat}) :
    P ∈ supported ℚ {i | i < L} := by
  apply supported_mono _ hP
  intro i (hi : (i : ℕ) < η.period.toNat)
  rw [← hL]
  change (i : ℕ) < (pv (periodPNat η hη) η.width j : ℕ)
  have h := le_pv (periodPNat η hη) η.width j
  rw [periodPNat_coe] at h
  omega

private lemma probe_image_in_residue {η : MarkedInner} (hη : η.IsLegal) {L j : ℕ+}
    (z : ResponseField L) (k : ℕ+) (hL : pv (periodPNat η hη) η.width j = L) (hjk : j < k)
    {S : Finset ℕ} (hS : SkewRibbonCoarsenings.IsCutSet (k : ℕ) S) :
    ∃ (c : ResponseField L) (r : ResponsePoly L),
      c ≠ 0 ∧ r ∈ supported (ResponseField L) {i | i < pv (periodPNat η hη) η.width k} ∧
      responseResidue L z (ooGamma η hη k) = C c ∧
      responseResidue L z (compositionMap η (probeMonicRibbon k S)) =
        C c * X (pv (periodPNat η hη) η.width k) + r := by
  obtain ⟨g, hg, hG⟩ := probe_ribbon_affine k hS
  obtain ⟨r, hr, hform⟩ := response_image_affine hη hg
  obtain ⟨c, hc, hc0⟩ := responseResidue_low z (probe_low_of_period hη hL (probe_gamma_low η hη k))
  have hLk : L < pv (periodPNat η hη) η.width k := by rw [← hL]; exact pv_lt_pv hjk
  refine ⟨c, responseResidue L z r, fun h => (ooGamma_spec hη k).choose_spec.2.2.1
    (hc0.mp h), responseResidue_supported z hr, hc, ?_⟩
  rw [hG, hform, map_add, map_mul, hc, responseResidue_X z hLk]

/-- Full equality of the two actual composed parents matches the diagonal response factors
of their outside determinants, with multiplicity. The relation records the common pivot and
the residue congruence with both actual leading coefficients retained. -/
theorem probe_outside_response_matching {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {m : ℕ+} (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    {D E : Diagram} {nω nη : ℕ} (Bω : ProbeOutsideBoard D nω)
    (Bη : ProbeOutsideBoard E nη)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose E))
    {G ν : Lambda} (hinner : compositionMap η G = ν * cellSchur ω.E)
    (hωband : ∀ i j : Fin nω, (j : ℕ) + 1 = i → X 1 ∣ Bω.entry i j)
    (hηband : ∀ i j : Fin nη, (j : ℕ) + 1 = i → G ∣ Bη.entry i j)
    (hωlength : ∀ i, 1 < Bω.length i) (hηlength : ∀ i, m < Bη.length i) :
    Multiset.Rel
      (fun i j =>
        pv (periodPNat ω hω) ω.width (Bω.length i) =
          pv (periodPNat η hη) η.width (Bη.length j) ∧
        cellSchur ω.E ∣ ooGamma ω hω (Bω.length i) * compositionMap η (Bη.diagonal j) -
          ooGamma η hη (Bη.length j) * compositionMap ω (Bω.diagonal i))
      (Finset.univ : Finset (Fin nω)).val (Finset.univ : Finset (Fin nη)).val := by
  classical
  let L := pv (periodPNat ω hω) ω.width 1
  obtain ⟨z, hker⟩ := responseResidue_exists hω
  let ρ := responseResidue L z
  let Pω (i : Fin nω) := ρ (compositionMap ω (Bω.diagonal i))
  let Pη (j : Fin nη) := ρ (compositionMap η (Bη.diagonal j))
  have hF : ρ (cellSchur ω.E) = 0 := (hker _).mpr (dvd_refl _)
  let ρω := ρ.comp (compositionMap ω)
  let ρη := ρ.comp (compositionMap η)
  have hρω : ρω (X 1) = 0 := by
    change ρ (compositionMap ω (X 1)) = 0
    rw [compositionMap_X_one]
    exact hF
  have hρη : ρη G = 0 := by
    change ρ (compositionMap η G) = 0
    rw [hinner, map_mul, hF, mul_zero]
  have hD := Bω.residue_product (K := ResponseField L) ρω hρω hωband
  have hE := Bη.residue_product (K := ResponseField L) ρη hρη hηband
  let sω : ResponseField L := ∏ i : Fin nω, (-1 : ResponseField L) ^ (Bω.cuts i).card
  let sη : ResponseField L := ∏ j : Fin nη, (-1 : ResponseField L) ^ (Bη.cuts j).card
  have hsω : sω ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hsη : sη ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  change ρ (compositionMap ω (cellSchur D)) = C sω * ∏ i, Pω i at hD
  change ρ (compositionMap η (cellSchur E)) = C sη * ∏ j, Pη j at hE
  obtain ⟨cω, hNω, hcω⟩ := responseResidue_low z
    (probe_low_of_period hω (L := L) (j := 1) rfl (fullNormalizer_mem_supported hω D))
  obtain ⟨cη, hNη, hcη⟩ := responseResidue_low z
    (probe_low_of_period hη (L := L) (j := m) hL.symm (fullNormalizer_mem_supported hη E))
  have hcω0 : cω ≠ 0 := fun h => SkewRibbonPeriod.fullNormalizer_ne_zero hω D (hcω.mp h)
  have hcη0 : cη ≠ 0 := fun h => SkewRibbonPeriod.fullNormalizer_ne_zero hη E (hcη.mp h)
  have he : ρ (fullNormalizer η E) * ρ (compositionMap ω (cellSchur D)) =
      ρ (fullNormalizer ω D) * ρ (compositionMap η (cellSchur E)) := by
    rw [compositionMap_cellSchur hω Bω.connected, compositionMap_cellSchur hη Bη.connected,
      hparent, map_mul, map_mul]
    ring
  change ρ (fullNormalizer ω D) = C cω at hNω
  change ρ (fullNormalizer η E) = C cη at hNη
  rw [hD, hE, hNω, hNη, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul] at he
  have hωu : IsUnit (C (cη * sω) : ResponsePoly L) :=
    (isUnit_iff_ne_zero.mpr (mul_ne_zero hcη0 hsω)).map C
  have hηu : IsUnit (C (cω * sη) : ResponsePoly L) :=
    (isUnit_iff_ne_zero.mpr (mul_ne_zero hcω0 hsη)).map C
  have hprod : Associated (∏ i, Pω i) (∏ j, Pη j) := by
    apply (associated_isUnit_mul_left_iff hωu).mp
    rw [he]
    exact associated_unit_mul_left _ _ hηu
  have hdiagω (i : Fin nω) := probe_image_in_residue hω z (Bω.length i) rfl
    (hωlength i) (Bω.cuts_valid i)
  have hdiagη (j : Fin nη) := probe_image_in_residue hη z (Bη.length j) hL.symm
    (hηlength j) (Bη.cuts_valid j)
  let lω := (Finset.univ : Finset (Fin nω)).val
  let lη := (Finset.univ : Finset (Fin nη)).val
  have hrel : Multiset.Rel Associated (lω.map Pω) (lη.map Pη) := by
    apply prime_factors_unique
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨c, r, hc, hr, -, hP⟩ := hdiagω i
      exact response_affine_prime hc hr hP
    · intro y hy
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨c, r, hc, hr, -, hP⟩ := hdiagη j
      exact response_affine_prime hc hr hP
    · exact hprod
  apply (Multiset.rel_map.mp hrel).mono
  intro i _ j _ hij
  obtain ⟨c, r, hc, hr, hγ, hP⟩ := hdiagω i
  obtain ⟨d, s, hd, hs, hδ, hQ⟩ := hdiagη j
  obtain ⟨htop, heq⟩ := response_affine_associated hc hd hr hs hP hQ hij
  refine ⟨htop, (hker _).mp ?_⟩
  change ρ (_ * _ - _ * _) = 0
  change ρ (ooGamma ω hω (Bω.length i)) = C c at hγ
  change ρ (ooGamma η hη (Bη.length j)) = C d at hδ
  rw [map_sub, map_mul, map_mul, hγ, hδ, sub_eq_zero]
  exact heq

/-- A minimal fine response of length `a+m` matches an actual source section of length `b+1`,
with the cleared signed leading ratio required by `two_minimal_probe_relative_dvd_of_ribbons`. -/
theorem probe_match_minimal_response {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {m : ℕ+} {a b : ℕ}
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    (hperiod : b * ω.period.toNat = a * η.period.toNat)
    {D E : Diagram} {nω nη : ℕ} (Bω : ProbeOutsideBoard D nω) (Bη : ProbeOutsideBoard E nη)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose E)) {R : Finset ℕ}
    (hR : SkewRibbonCoarsenings.IsCutSet (m : ℕ) R) {ν : Lambda}
    (hν : ν ∈ supported ℚ {i : ℕ+ | (i : ℕ) < η.period.toNat})
    (hinner : compositionMap η (probeMonicRibbon m R) = ν * cellSchur ω.E)
    (hωband : ∀ i j : Fin nω, (j : ℕ) + 1 = i → X 1 ∣ Bω.entry i j)
    (hηband : ∀ i j : Fin nη, (j : ℕ) + 1 = i → probeMonicRibbon m R ∣ Bη.entry i j)
    (hωlength : ∀ i, 1 < Bω.length i) (hηlength : ∀ i, m < Bη.length i)
    (j : Fin nη) (hj : (Bη.length j : ℕ) = a + (m : ℕ)) :
    ∃ i : Fin nω, (Bω.length i : ℕ) = b + 1 ∧
      cellSchur ω.E ∣ ooChi ω ^ b * compositionMap η (Bη.diagonal j) -
        (ν * ooChi η ^ a) * compositionMap ω (Bω.diagonal i) := by
  have hrel := probe_outside_response_matching hω hη hL Bω Bη hparent hinner
    hωband hηband hωlength hηlength
  obtain ⟨i, -, hi, hmatch⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hrel)
    (show j ∈ (Finset.univ : Finset (Fin nη)).val from Finset.mem_univ j)
  let s : ℕ+ := ⟨b + 1, Nat.succ_pos b⟩
  have hpv : pv (periodPNat ω hω) ω.width s = pv (periodPNat η hη) η.width (Bη.length j) := by
    apply PNat.eq
    have he := congrArg PNat.val hL
    simp only [pv_coe, periodPNat_coe, PNat.one_coe, one_mul] at he
    change (b + 1) * ω.period.toNat + ω.width = (Bη.length j : ℕ) * η.period.toNat + η.width
    simp only [hj, Nat.add_mul, one_mul, hperiod]
    omega
  have hs : Bω.length i = s := pv_injective _ _ (hi.trans hpv.symm)
  have his : (Bω.length i : ℕ) = b + 1 := congrArg PNat.val hs
  refine ⟨i, his, ?_⟩
  obtain ⟨g, hg, hG⟩ := probe_ribbon_affine m hR
  have hratio := probe_response_leading_ratio hω hη hoω hoη
    (i := Bω.length i) (j := Bη.length j) (a := a) (b := b) (k := 1)
    (by simpa [Nat.add_comm] using his) (by simpa [Nat.add_comm] using hj) hL hg hν
    (by simpa only [← hG] using hinner)
  simp only [mul_one] at hratio
  let F := cellSchur ω.E
  let A := ooGamma ω hω (Bω.length i)
  let B := ooGamma η hη (Bη.length j)
  have hmul :
      A * (ooChi ω ^ b * compositionMap η (Bη.diagonal j) -
        (ν * ooChi η ^ a) * compositionMap ω (Bω.diagonal i)) =
      ooChi ω ^ b * (A * compositionMap η (Bη.diagonal j) -
        B * compositionMap ω (Bω.diagonal i)) := by
    change ooChi ω ^ b * B = (ν * ooChi η ^ a) * A at hratio
    linear_combination compositionMap ω (Bω.diagonal i) * hratio
  have hprod : F ∣ A * (ooChi ω ^ b * compositionMap η (Bη.diagonal j) -
      (ν * ooChi η ^ a) * compositionMap ω (Bω.diagonal i)) := by
    rw [hmul]
    exact dvd_mul_of_dvd_right hmatch _
  have hprime : Prime F := (irreducible_cellSchur_connected hω.1.1).prime
  have hnot : ¬ F ∣ A := by
    let L := pv (periodPNat ω hω) ω.width 1
    have hA := probe_low_of_period hω (L := L) (j := 1) rfl (probe_gamma_low ω hω (Bω.length i))
    have hA0 : A ≠ 0 := (ooGamma_spec hω (Bω.length i)).choose_spec.2.2.1
    have hdeg : F.degreeOf L = 1 := by
      change (cellSchur ω.E).degreeOf L = 1
      rw [← compositionMap_X_one ω]
      exact (freshPivotCoefficient hω).1 1
    rintro ⟨U, hU⟩
    have hU0 : U ≠ 0 := fun hu => hA0 (by simp [hU, hu])
    have hz := degreeOf_zero_of_supported hA (k := L) (lt_irrefl L)
    change A.degreeOf L = 0 at hz
    rw [hU, degreeOf_mul_eq hprime.ne_zero hU0, hdeg] at hz
    omega
  exact (hprime.dvd_or_dvd hprod).resolve_left hnot

/-- Both actual response matches are produced from parent equality before applying the
two-minimal-end relative congruence. No correspondence between responses is assumed. -/
theorem probe_two_minimal_relative_dvd_of_parents {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {m : ℕ+} {a b : ℕ} {d : ℤ} (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d)
    (hp : (periodPNat ω hω : ℤ) = a * d) (hq : (periodPNat η hη : ℤ) = b * d)
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    {D E : Diagram} {nω nη : ℕ} (Bω : ProbeOutsideBoard D nω) (Bη : ProbeOutsideBoard E nη)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose E)) {R : Finset ℕ}
    (hR : SkewRibbonCoarsenings.IsCutSet (m : ℕ) R) {ν : Lambda}
    (hν0 : ν ≠ 0) (hν : ν ∈ supported ℚ {i : ℕ+ | (i : ℕ) < η.period.toNat})
    (hinner : compositionMap η (probeMonicRibbon m R) = ν * cellSchur ω.E)
    (hωband : ∀ i j : Fin nω, (j : ℕ) + 1 = i → X 1 ∣ Bω.entry i j)
    (hηband : ∀ i j : Fin nη, (j : ℕ) + 1 = i → probeMonicRibbon m R ∣ Bη.entry i j)
    (hωlength : ∀ i, 1 < Bω.length i) (hηlength : ∀ i, m < Bη.length i)
    (jl jr : Fin nη) (hl : (Bη.length jl : ℕ) = a + (m : ℕ))
    (hr : (Bη.length jr : ℕ) = a + (m : ℕ)) :
    probeMonicRibbon m R ∣ Bη.diagonal jl - Bη.diagonal jr := by
  have hpq : (b : ℤ) * (periodPNat ω hω : ℤ) = (a : ℤ) * (periodPNat η hη : ℤ) := by
    rw [hp, hq]
    ring
  have hpq' : b * ω.period.toNat = a * η.period.toNat := by
    rw [← periodPNat_coe hω, ← periodPNat_coe hη]
    exact_mod_cast hpq
  have hmatch := probe_match_minimal_response hω hη hoω hoη hL hpq' Bω Bη hparent hR hν
    hinner hωband hηband hωlength hηlength
  obtain ⟨il, hil, hml⟩ := hmatch jl hl
  obtain ⟨ir, hir, hmr⟩ := hmatch jr hr
  have hsl : SkewRibbonCoarsenings.IsCutSet (b + 1) (Bω.cuts il) := hil ▸ Bω.cuts_valid il
  have hsr : SkewRibbonCoarsenings.IsCutSet (b + 1) (Bω.cuts ir) := hir ▸ Bω.cuts_valid ir
  simpa only [ProbeOutsideBoard.diagonal, hl, hr] using
    (two_minimal_probe_relative_dvd_of_ribbons hω hη hoω hoη hcop hd hp hq hL
      (YL := Bη.cuts jl) (YR := Bη.cuts jr) hsl hsr hR hν0 hν hinner
      (by simpa only [ProbeOutsideBoard.diagonal, hil, hl] using hml)
      (by simpa only [ProbeOutsideBoard.diagonal, hir, hr] using hmr))

end SkewPeriodComparison
