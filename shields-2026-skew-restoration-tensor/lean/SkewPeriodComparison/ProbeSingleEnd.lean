-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeSingleEnd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeSingleEnd.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeSingleEnd.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ProbeLongRayCollars
import SkewPeriodComparison.ProbeResponseAssembly

/-!
# The single minimal endpoint of an ordinary probe

For `thm:ordinary-probes`, subtract the matched endpoint from the full normalized short ray,
not a second endpoint. The raw Hessenberg expansion then determines the complementary pencil.
The common outer collar word comes from the independent long ray.
-/

noncomputable section

namespace SkewPeriodComparison
namespace ProbeSingleEnd

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization
open SkewRibbonCoarsenings (IsCutSet ribbon)

private lemma lower_support_of_chart_period {η : MarkedInner} (hη : η.IsLegal)
    {j L : ℕ+} (hL : pv (periodPNat η hη) η.width j = L) {P : Lambda}
    (hP : IsBelow η.period.toNat P) : P ∈ supported ℚ {i | i < L} := by
  apply supported_mono _ hP
  intro i (hi : (i : ℕ) < η.period.toNat)
  have h := le_pv (periodPNat η hη) η.width j
  rw [periodPNat_coe, hL] at h
  change (i : ℕ) < (L : ℕ)
  omega

/-- The one-end residue transfer. The first observation is the exact normalized full short
identity; the second is the single matched response congruence, with the same signed ratio. -/
theorem relative_dvd_of_short_identity {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {a b : ℕ} {d : ℤ} {m i : ℕ+}
    (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d)
    (hp : (periodPNat ω hω : ℤ) = a * d) (hq : (periodPNat η hη : ℤ) = b * d)
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    (hi : (i : ℕ) = b + 1) {R₀ S Y : Finset ℕ}
    (hR₀ : IsCutSet m R₀) (hS : IsCutSet (b + 1) S)
    {R T ν : Lambda} (hR : IsWeightedHomogeneous degWeight R (b + 1))
    (hRtop : R.coeff (Finsupp.single i 1) = 1)
    (hν0 : ν ≠ 0) (hν : IsBelow η.period.toNat ν)
    (hinner : compositionMap η (probeMonicRibbon m R₀) = ν * cellSchur ω.E)
    (hfull : ooChi ω ^ b * compositionMap η T =
      (ν * ooChi η ^ a) * compositionMap ω R)
    (hmatched : cellSchur ω.E ∣ ooChi ω ^ b *
      compositionMap η (probeMonicRibbon (a + m) Y) -
        (ν * ooChi η ^ a) * compositionMap ω (probeMonicRibbon (b + 1) S)) :
    X 1 ∣ R - probeMonicRibbon (b + 1) S ∧
      probeMonicRibbon m R₀ ∣ T - probeMonicRibbon (a + m) Y := by
  let g := probeMonicRibbon m R₀ - X m
  have hg : g ∈ supported ℚ {i | i < m} := probe_monic_ribbon_low m hR₀
  have hG : probeMonicRibbon m R₀ = X m + g := by dsimp only [g]; ring
  have hωχ := weightedCov_ordinary hω hoω
  have hηχ := weightedCov_ordinary hη hoη
  have hA := lower_support_of_chart_period hω (j := 1) rfl
    (Subalgebra.pow_mem _ (hωχ.mem_supported hω) b)
  have hB := lower_support_of_chart_period hη hL.symm
    (Subalgebra.mul_mem _ hν (Subalgebra.pow_mem _ (hηχ.mem_supported hη) a))
  have htop : (probeMonicRibbon (b + 1) S).coeff (Finsupp.single i 1) = 1 := by
    simpa only [hi] using probe_monic_ribbon_top i (hi.symm ▸ hS)
  exact two_minimal_probe_relative_dvd hω hη hcop hd hp hq hL hi hR
    (probe_monic_ribbon_weighted hS) (hRtop.trans htop.symm) hG hg hν0 hν hinner hA hB
    (pow_ne_zero _ (hωχ.ne_zero hω)) (mul_ne_zero hν0 (pow_ne_zero _ (hηχ.ne_zero hη)))
    (sub_eq_zero.mpr hfull ▸ dvd_zero _) hmatched

/-- The signed inherited factor for the same actual collar word used in the long ray. -/
def signedInnerNormalizer (η : MarkedInner) (V : Diagram) (R₀ : Finset ℕ) : Lambda :=
  (-1) ^ R₀.card * fullNormalizer η V

private lemma signed_inner_data {ω η : MarkedInner} (hη : η.IsLegal) {V : Diagram}
    (hV : Plan.IsRibbon V) {m : ℕ+} {R₀ : Finset ℕ}
    (hword : map (Int.castRingHom ℚ) (ribbon m R₀) = cellSchur V)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) :
    let ν := signedInnerNormalizer η V R₀
    ν ≠ 0 ∧ IsBelow η.period.toNat ν ∧
      compositionMap η (probeMonicRibbon m R₀) = ν * cellSchur ω.E ∧
      Associated (probeMonicRibbon m R₀) (cellSchur V) := by
  intro ν
  let ε : Lambda := (-1) ^ R₀.card
  have hε : IsSign ε := IsSign.neg_one.pow _
  have hεu : IsUnit ε := isUnit_neg_one.pow _
  have hG : probeMonicRibbon m R₀ = ε * cellSchur V := by rw [probeMonicRibbon, hword]
  refine ⟨mul_ne_zero hε.ne_zero' (SkewRibbonPeriod.fullNormalizer_ne_zero hη V),
    Subalgebra.mul_mem _ (hε.mem_supported' _) (fullNormalizer_mem_supported hη V), ?_, ?_⟩
  · change compositionMap η (probeMonicRibbon m R₀) =
      (ε * fullNormalizer η V) * cellSchur ω.E
    rw [hG, map_mul, compositionMap_cellSchur hη hV.1, hinner, mul_assoc]
    simp [ε]
  · rw [hG]
    exact associated_unit_mul_left _ _ hεu

/-- Relative congruence against the actual minimal candidate diagonal section. Parent equality
provides its matched source section; the independent input is the exact normalized short identity,
with the signed inherited normalizer. -/
theorem relative_dvd_of_actual_minimal {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {a b : ℕ} {d : ℤ} {m i : ℕ+}
    (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d)
    (hp : (periodPNat ω hω : ℤ) = a * d) (hq : (periodPNat η hη : ℤ) = b * d)
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    (hi : (i : ℕ) = b + 1) {D E V : Diagram} (hV : Plan.IsRibbon V) {nω nη : ℕ}
    (Bw : ProbeOutsideBoard D nω) (Be : ProbeOutsideBoard E nη)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose E))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) {R₀ : Finset ℕ} (hR₀ : IsCutSet m R₀)
    (hword : map (Int.castRingHom ℚ) (ribbon m R₀) = cellSchur V)
    (hbw : ∀ i j : Fin nω, (j : ℕ) + 1 = i → Bw.entry i j = X 1)
    (hbe : ∀ i j : Fin nη, (j : ℕ) + 1 = i → Be.entry i j = cellSchur V)
    (hlw : ∀ i, 1 < Bw.length i) (hle : ∀ i, m < Be.length i)
    (j : Fin nη) (hj : (Be.length j : ℕ) = a + (m : ℕ))
    {R T : Lambda} (hR : IsWeightedHomogeneous degWeight R (b + 1))
    (hRtop : R.coeff (Finsupp.single i 1) = 1)
    (hfull : ooChi ω ^ b * compositionMap η T =
      (signedInnerNormalizer η V R₀ * ooChi η ^ a) * compositionMap ω R) :
    cellSchur V ∣ T - Be.diagonal j := by
  obtain ⟨hν0, hν, hG, hAss⟩ := signed_inner_data hη hV hword hinner
  have hper : b * ω.period.toNat = a * η.period.toNat := by
    have hh : (b : ℤ) * (periodPNat ω hω : ℤ) = (a : ℤ) * (periodPNat η hη : ℤ) := by
      rw [hp, hq]
      ring
    rw [← periodPNat_coe hω, ← periodPNat_coe hη]
    exact_mod_cast hh
  have hbω (i j : Fin nω) (h : (j : ℕ) + 1 = i) : X 1 ∣ Bw.entry i j := by rw [hbw i j h]
  have hbη (i j : Fin nη) (h : (j : ℕ) + 1 = i) : probeMonicRibbon m R₀ ∣ Be.entry i j := by
    rw [hbe i j h]
    exact hAss.dvd
  obtain ⟨i₀, hi₀, hmatch⟩ := probe_match_minimal_response hω hη hoω hoη hL hper Bw Be
    hparent hR₀ hν hG hbω hbη hlw hle j hj
  have hS : IsCutSet (b + 1) (Bw.cuts i₀) := hi₀ ▸ Bw.cuts_valid i₀
  have h := (relative_dvd_of_short_identity hω hη hoω hoη hcop hd hp hq hL hi hR₀ hS
    (Y := Be.cuts j) hR hRtop hν0 hν hG hfull
    (by simpa only [ProbeOutsideBoard.diagonal, hi₀, hj] using hmatch)).2
  rw [ProbeOutsideBoard.diagonal, hj]
  exact hAss.symm.dvd.trans h

private abbrev intCuts (S : Finset ℕ) : Finset ℤ := S.image (fun x : ℕ => (x : ℤ))

private lemma mem_section_cuts {S : Finset ℕ} {c r x : ℕ} :
    x ∈ sectionCuts S c r ↔ c + x ∈ S ∧ 0 < x ∧ c + x < r := by
  simp only [sectionCuts, mem_image, mem_inter, mem_Ioo]
  constructor
  · rintro ⟨z, ⟨hz, hl, hr⟩, h⟩
    have he : c + x = z := by omega
    exact ⟨he ▸ hz, by omega, by omega⟩
  · rintro ⟨h, hl, hr⟩
    exact ⟨c + x, ⟨h, by omega, hr⟩, by omega⟩

private lemma mem_last_cuts {S : Finset ℕ} {L N x : ℕ} :
    x ∈ lastCuts S L N ↔ L + x ∈ S ∧ 0 < x ∧ x < N := by
  change x ∈ sectionCuts S L (L + N) ↔ _
  rw [mem_section_cuts]
  constructor <;> rintro ⟨hx, h0, h1⟩ <;> exact ⟨hx, h0, by omega⟩

private lemma window_last_valid (S : Finset ℕ) (L N : ℕ) :
    lastCuts S L N ⊆ Ioo 0 N := by
  intro x h
  exact mem_Ioo.mpr (mem_last_cuts.mp h).2

private lemma one_end_division {g T P Y F : Lambda} (hg : Prime g) (hy : ¬ g ∣ Y)
    {t : ℕ} (ht : 0 < t)
    (h : g ^ t * T = (-1 : Lambda) ^ t * g ^ t * F +
      (-1 : Lambda) ^ (t - 1) * g ^ (t - 1) * Y * P) :
    g ∣ P := by
  have hs : t - 1 + 1 = t := by omega
  have he : g * T = (-1 : Lambda) ^ t * g * F + (-1 : Lambda) ^ (t - 1) * Y * P := by
    apply mul_left_cancel₀ (pow_ne_zero (t - 1) hg.ne_zero)
    have hpow : g ^ t = g ^ (t - 1) * g := by rw [← pow_succ, hs]
    rw [hpow] at h
    linear_combination h
  have hd : g ∣ (-1 : Lambda) ^ (t - 1) * Y * P := by
    have hu : g ∣ g * T := dvd_mul_right _ _
    have hv : g ∣ (-1 : Lambda) ^ t * g * F := by
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hsub := dvd_sub hu hv
    rwa [he, add_sub_cancel_left] at hsub
  have hsign : ¬ g ∣ (-1 : Lambda) ^ (t - 1) := by
    intro h
    exact hg.not_isUnit (isUnit_of_dvd_unit h (isUnit_neg_one.pow _))
  exact (hg.dvd_or_dvd hd).resolve_left fun h => (hg.dvd_or_dvd h).elim hsign hy

private lemma strip_monically_affine (S : Finset ℕ) {c r : ℕ} (hcr : c < r) :
    ∃ U : Lambda, U ∈ supported ℚ {i : ℕ+ | (i : ℕ) < r - c} ∧
      let j : ℕ+ := ⟨r - c, Nat.sub_pos_of_lt hcr⟩
      OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) c r =
        (-1 : Lambda) ^ (sectionCuts S c r).card * (X j + U) := by
  let T := sectionCuts S c r
  let j : ℕ+ := ⟨r - c, Nat.sub_pos_of_lt hcr⟩
  let U := probeMonicRibbon (r - c) T - X j
  have hU := probe_monic_ribbon_low j (show IsCutSet (r - c) T from sectionCuts_interior S c r)
  refine ⟨U, hU, ?_⟩
  dsimp only
  have hs := windowRename_strip_eq_ribbonPoly S hcr
  have he := ribbonPoly_eq_rename_probeMonicRibbon (Nat.sub_pos_of_lt hcr)
    (sectionCuts_interior S c r)
  rw [he] at hs
  apply MvPolynomial.rename_injective _ PNat.coe_injective
  change windowRename (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) c r) =
    windowRename ((-1 : Lambda) ^ T.card * (X j + U))
  have hu : X j + U = probeMonicRibbon (r - c) T := by dsimp only [U]; ring
  rw [hu, map_mul, map_pow, map_neg, map_one]
  exact hs

private lemma component_not_dvd_minimal_section {V : Diagram} (hV : Plan.IsRibbon V)
    (S : Finset ℕ) {c r : ℕ} (hcr : c < r) (hspan : span V < r - c) :
    ¬ cellSchur V ∣ OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) c r := by
  let g := cellSchur V
  let j : ℕ+ := ⟨r - c, Nat.sub_pos_of_lt hcr⟩
  obtain ⟨U, hU, hform⟩ := strip_monically_affine S hcr
  change OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) c r =
    (-1 : Lambda) ^ (sectionCuts S c r).card * (X j + U) at hform
  have hgl : g ∈ supported ℚ {i : ℕ+ | (i : ℕ) < r - c} := by
    have hs : g ∈ supported ℚ {i : ℕ+ | (i : ℕ) ≤ span V} := cellSchur_mem_smallGens hV.1.1
    apply supported_mono _ hs
    intro i (hi : (i : ℕ) ≤ span V)
    exact hi.trans_lt hspan
  have hg0 := pderiv_eq_zero_of_supported_lt hgl (L := j) (by exact le_rfl)
  have hU0 := pderiv_eq_zero_of_supported_lt hU (L := j) (by exact le_rfl)
  rintro ⟨W, hW⟩
  have hd := congrArg (pderiv j) (hform.symm.trans hW)
  have hsgn : pderiv j ((-1 : Lambda) ^ (sectionCuts S c r).card) = 0 :=
    pderiv_pow_eq_zero (by simp) _
  rw [Derivation.leibniz, Derivation.leibniz, map_add, hsgn, hU0, hg0, pderiv_X_self] at hd
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hd
  have hunit : IsUnit ((-1 : Lambda) ^ (sectionCuts S c r).card) := isUnit_neg_one.pow _
  exact (irreducible_cellSchur_connected hV.1).not_isUnit
    (isUnit_of_dvd_unit ⟨_, hd⟩ hunit)

private lemma zero_weight_constant {U : Lambda} (h : IsWeightedHomogeneous degWeight U 0) :
    U = C (U.coeff 0) := by
  apply vars_eq_empty_iff_eq_C.mp
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support i).mp hi
  have hwd := h (mem_support_iff.mp hd)
  have hle := le_weight_degWeight d i
  have hn := Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi)) i.pos
  omega

private lemma recognize_complement_section {V : Diagram} (hV : Plan.IsRibbon V)
    {m L c r : ℕ} (hm : 2 ≤ m) (hspan : span V = m) (hL : 0 < L)
    (hcr : c < r) (hlen : r - c = L + m) (S : Finset ℕ)
    {Q θ : ℚ} (hθ : 0 < θ) (hθQ : θ < Q)
    (hdiv : cellSchur V ∣ pencil L Q θ
      (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) c r)) :
    firstCuts (sectionCuts S c r) m = lastCuts (sectionCuts S c r) L m := by
  let g := cellSchur V
  let T := sectionCuts S c r
  let J := OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) c r
  let F := pencil L Q θ J
  let A := firstCuts T m
  let R := lastCuts T L m
  let U : Bool := decide (m ∈ T)
  let W : Bool := decide (L ∈ T)
  have hA : A ⊆ Ioo 0 m := inter_subset_right
  have hR : R ⊆ Ioo 0 m := window_last_valid T L m
  have hm0 : 0 < m := by omega
  have hwin := BandLattice.pencil_normalized_section hcr hlen hL hm0 Q θ S
  change (-1 : MvPolynomial ℕ ℚ) ^ T.card * windowRename F = windowSum Q θ m A R U W at hwin
  have hF0 : F ≠ 0 := by
    intro hf
    have hc := ProbeHighRayRealization.window_top Q θ hm0 hA hR U W
    rw [← hwin, hf, map_zero, mul_zero] at hc
    change (0 : ℚ) = (m : ℚ) * Q + (1 - (U.toNat : ℚ) - W.toNat) * θ at hc
    have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm0
    have hpos : 0 < θ := hθ
    have hlt : θ < Q := hθQ
    have hb (b : Bool) : (b.toNat : ℚ) ≤ 1 := by cases b <;> norm_num
    have hQ : 0 ≤ Q := (hpos.trans hlt).le
    have hbase : Q ≤ (m : ℚ) * Q := by simpa using mul_le_mul_of_nonneg_right hmq hQ
    have hcorr : -(θ : ℚ) ≤ (1 - (U.toNat : ℚ) - W.toNat) * θ := by
      calc
        _ = (-1 : ℚ) * θ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hb U, hb W]) hpos.le
    linarith
  have hg0 : g ≠ 0 := (irreducible_cellSchur_connected hV.1).ne_zero
  have hgw : IsWeightedHomogeneous degWeight g m := by
    rw [← hspan, ← hV.2]
    exact isWeightedHomogeneous_cellSchur hV.1.1
  have hJw : IsWeightedHomogeneous degWeight J (r - c) := by
    have h := windowRename_strip_eq_ribbonPoly S hcr
    rw [ribbonPoly_eq_rename_probeMonicRibbon (Nat.sub_pos_of_lt hcr)
      (sectionCuts_interior S c r)] at h
    have he : J = (-1 : Lambda) ^ T.card * probeMonicRibbon (r - c) T := by
      apply MvPolynomial.rename_injective _ PNat.coe_injective
      change windowRename J = windowRename ((-1 : Lambda) ^ T.card * probeMonicRibbon (r - c) T)
      rw [map_mul, map_pow, map_neg, map_one]
      exact h
    rw [he]
    have hc : (-1 : Lambda) ^ T.card = C ((-1 : ℚ) ^ T.card) := by simp
    rw [hc]
    exact (probe_monic_ribbon_weighted (sectionCuts_interior S c r)).C_mul _
  have hFw : IsWeightedHomogeneous degWeight F m := by
    change IsWeightedHomogeneous degWeight (pencil L Q θ J) m
    rw [pencil_eq_mixedOp Q θ hL]
    simpa only [hlen, Nat.add_sub_cancel_left] using (mixedOp_homogeneous Q θ hL hJw).1
  obtain ⟨G, hG⟩ := hdiv
  change F = g * G at hG
  have hG0 : G ≠ 0 := fun hz => hF0 (by rw [hG, hz, mul_zero])
  obtain ⟨j, hGj⟩ := exists_isWeightedHomogeneous_of_mul hG0 hg0 (by
    rw [mul_comm, ← hG]
    exact hFw)
  have he := IsWeightedHomogeneous.inj_right (mul_ne_zero hg0 hG0) (hgw.mul hGj) (hG ▸ hFw)
  have hj : j = 0 := by omega
  have hG' := zero_weight_constant (hj ▸ hGj)
  let d : ℚ := (-1) ^ T.card * G.coeff 0
  have hd0 : d ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (fun he =>
    hG0 (hG'.trans (by rw [he, C_0])))
  have hR' : windowSum Q θ m A R U W = C d * windowRename g := by
    rw [← hwin, hG, hG', map_mul, algHom_C, algebraMap_eq]
    rw [show C d = (-1 : MvPolynomial ℕ ℚ) ^ T.card * C (G.coeff 0) by
      simp only [d, map_mul, map_pow, map_neg, map_one]]
    ring
  exact (recognize_full_window hm hθ hθQ hA hR U W (integral_polynomial_cell_schur hV.1.1)
    (actual_ribbon_window_top_sign hV hspan hm0) hd0 hR').1

private lemma entries_of_actual_board {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) :
    let S := stripCuts P
    cellSchur D = leadDet (B.entry (intCuts S)) (B.t + 1) ∧
      (∀ i j : Fin (B.t + 1), B.entry (intCuts S) i j = P.entry i j) ∧
      (∀ i : Fin (B.t + 1), B.source i ∉ S) ∧
      ∀ j : Fin (B.t + 1), B.sink j ∉ S := by
  let S := stripCuts P
  obtain ⟨hu, hw⟩ := hG.positions hH
  have huSet : (univ.image fun i : Fin (B.t + 1) => (B.source i : ℤ)) =
      OutsideDeterminant.zetaSet P.profile \ OutsideDeterminant.xiSet P.profile := by
    simp_rw [← hu]
    exact image_orderEmbOfFin_univ _ _
  have hwSet : (univ.image fun i : Fin (B.t + 1) => (B.sink i : ℤ)) =
      OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile := by
    simp_rw [← hw]
    exact image_orderEmbOfFin_univ _ _
  have hs : cellSchur D = P.profile.schur := by
    conv_lhs => rw [P.diagram_eq]
    rw [cellSchur_translate, skewCellSchur_eq_corner P.profile.isSkew_cells,
      CornerGluing.cellSchur_cells]
  have hcuts : intCuts S =
      OutsideDeterminant.xiSet P.profile ∩ OutsideDeterminant.zetaSet P.profile :=
    stripCuts_cast P
  change _ = leadDet (B.entry (intCuts S)) (B.t + 1) ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs, hcuts]
    exact B.schur_eq_leadDet P.profile hH
      (fun x => huSet ▸ OutsideDeterminant.mem_sources hH x)
      (fun x => hwSet ▸ OutsideDeterminant.mem_sinks hH x)
  · intro i j
    change OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) (B.source i) (B.sink j) =
      OutsideDeterminant.stripSchur CornerGluing.hh _ (outsideSource P i) (outsideSink P j)
    rw [hcuts, hu, hw]
  · intro i hi
    have hi' : (B.source i : ℤ) ∈ intCuts S :=
      mem_image_of_mem (fun x : ℕ => (x : ℤ)) hi
    have hxi := (mem_inter.mp (hcuts ▸ hi')).1
    have hζ : (B.source i : ℤ) ∈ OutsideDeterminant.zetaSet P.profile \
        OutsideDeterminant.xiSet P.profile := huSet ▸ mem_image_of_mem _ (mem_univ i)
    exact (mem_sdiff.mp hζ).2 hxi
  · intro i hi
    have hi' : (B.sink i : ℤ) ∈ intCuts S :=
      mem_image_of_mem (fun x : ℕ => (x : ℤ)) hi
    have hζ := (mem_inter.mp (hcuts ▸ hi')).2
    have hxi : (B.sink i : ℤ) ∈ OutsideDeterminant.xiSet P.profile \
        OutsideDeterminant.zetaSet P.profile := hwSet ▸ mem_image_of_mem _ (mem_univ i)
    exact (mem_sdiff.mp hxi).2 hζ

private lemma first_overlap_of_complement {B : BandLattice} {S : Finset ℕ}
    (h : firstCuts (sectionCuts S B.a B.span) B.m =
      lastCuts (sectionCuts S B.a B.span) B.shift B.m) :
    firstCuts S (B.a + B.m) ∩ Ioo B.a (B.a + B.m) =
      lastCuts S B.shift (B.a + B.m) ∩ Ioo B.a (B.a + B.m) := by
  have hspan := B.span_eq
  ext x
  simp only [firstCuts, mem_last_cuts, mem_inter, mem_Ioo]
  by_cases hx : B.a < x ∧ x < B.a + B.m
  · have he := Finset.ext_iff.mp h (x - B.a)
    simp only [firstCuts, mem_inter, mem_Ioo, mem_section_cuts, mem_last_cuts] at he
    grind
  · tauto

private lemma last_overlap_of_complement {B : BandLattice} {S : Finset ℕ}
    (h : firstCuts (sectionCuts S 0 (B.shift + B.m)) B.m =
      lastCuts (sectionCuts S 0 (B.shift + B.m)) B.shift B.m) :
    firstCuts S (B.a + B.m) ∩ Ioo 0 B.m = lastCuts S B.shift (B.a + B.m) ∩ Ioo 0 B.m := by
  ext x
  have he := Finset.ext_iff.mp h x
  simp only [firstCuts, mem_inter, mem_Ioo, mem_section_cuts, mem_last_cuts, zero_add] at he ⊢
  grind

/-- In the unique-minimal-end case polynomiality of the unnormalized short quotient forces
the complementary pencil to be a scalar times the actual component. The zero-end test then
identifies its two words literally. This proves the `EndWords` input of the realization theorem. -/
theorem endWords_of_single_minimal_pencil {E V : Diagram} (hV : Plan.IsRibbon V)
    (B : BandLattice) (P : ProbeOutsideBoard E (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (hm : 2 ≤ B.m) (hmV : span V = B.m)
    (hband : ∀ i : Fin B.t, P.entry i.succ i.castSucc = cellSchur V)
    (hmin : (B.k 0 = 1 ∧ B.k B.t ≠ 1) ∨ (B.k 0 ≠ 1 ∧ B.k B.t = 1))
    {Q θ : ℚ} (hθ : 0 < θ) (hθQ : θ < Q) {T : Lambda}
    (hQuot : pencil B.shift Q θ (cellSchur E) = cellSchur V ^ B.t * T) :
    EndWords B (stripCuts P) := by
  let S := stripCuts P
  let g := cellSchur V
  let F := pencil B.shift Q θ
  have ht := B.t_pos
  have hm0 := B.m_pos
  have ha := hm0.trans B.spacing
  have hL := hm0.trans B.component_lt_shift
  have hspan := B.span_eq
  obtain ⟨hDet, hentry, hsource, hsink⟩ := entries_of_actual_board B P hH hG
  have hb (q : ℕ) (hq : q < B.t) : B.entry (intCuts S) (q + 1) q = g := by
    let i : Fin B.t := ⟨q, hq⟩
    exact (hentry i.succ i.castSucc).trans (hband i)
  have hraw := B.pencil_leadDet_eq_three Q θ (intCuts S) g hb
  change F (leadDet (B.entry (intCuts S)) (B.t + 1)) = _ at hraw
  rw [← hDet] at hraw
  rw [hQuot] at hraw
  have hp : Prime g := (irreducible_cellSchur_connected hV.1).prime
  rcases hmin with ⟨hfirst, hnlast⟩ | ⟨hnfirst, hlast⟩
  · have ⟨h1, h2⟩ := B.first_minimal_positions hfirst
    let i : Fin (B.t + 1) := ⟨1, by omega⟩
    have hentryS : B.a ∉ S := by
      have h := hsource i
      change B.source 1 ∉ S at h
      rwa [h1] at h
    have hentryE : B.a + B.m ∉ S := by
      have h := hsink 0
      change B.sink 0 ∉ S at h
      rwa [h2] at h
    have hY : ¬ g ∣ B.entry (intCuts S) 0 0 := by
      change ¬ g ∣ OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S)
        (B.source 0 : ℤ) (B.sink 0 : ℤ)
      rw [B.source_zero, h2]
      exact component_not_dvd_minimal_section hV S (show 0 < B.a + B.m by omega)
        (by rw [hmV, Nat.sub_zero]; omega)
    have hdvd : g ∣ F (B.entry (intCuts S) 1 B.t) := by
      apply one_end_division hp hY ht
      simpa only [ite_eq_left hfirst, ite_eq_right hnlast, add_zero] using hraw
    change g ∣ F (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) (B.source 1 : ℤ)
      (B.sink B.t : ℤ)) at hdvd
    rw [h1] at hdvd
    have hword := recognize_complement_section hV hm hmV hL
      (show B.a < B.span by omega) (show B.span - B.a = B.shift + B.m by omega)
      S hθ hθQ hdvd
    exact ⟨fun _ => ⟨hentryE, fun h => hentryS (mem_inter.mp h).1,
      first_overlap_of_complement hword⟩, fun hn => (hnlast hn).elim⟩
  · have ⟨h1, h2⟩ := B.last_minimal_positions hlast
    let i : Fin (B.t + 1) := ⟨B.t - 1, by omega⟩
    have hentryS : B.shift ∉ S := by
      have h := hsource (Fin.last B.t)
      change B.source B.t ∉ S at h
      rwa [h1] at h
    have hentryE : B.shift + B.m ∉ S := by
      have h := hsink i
      change B.sink (B.t - 1) ∉ S at h
      rwa [h2] at h
    have hY : ¬ g ∣ B.entry (intCuts S) B.t B.t := by
      change ¬ g ∣ OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S)
        (B.source B.t : ℤ) (B.span : ℤ)
      rw [h1]
      exact component_not_dvd_minimal_section hV S (show B.shift < B.span by omega)
        (by rw [hmV]; omega)
    have hdvd : g ∣ F (B.entry (intCuts S) 0 (B.t - 1)) := by
      apply one_end_division hp hY ht
      simpa only [ite_eq_right hnfirst, ite_eq_left hlast, add_zero] using hraw
    change g ∣ F (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) (B.source 0 : ℤ)
      (B.sink (B.t - 1) : ℤ)) at hdvd
    rw [B.source_zero, h2] at hdvd
    have hword := recognize_complement_section hV hm hmV hL
      (show 0 < B.shift + B.m by omega) (Nat.sub_zero (B.shift + B.m)) S hθ hθQ hdvd
    exact ⟨fun hn => (hnfirst hn).elim, fun _ => ⟨hentryS,
      fun h => hentryE ((mem_last_cuts.mp h).1), last_overlap_of_complement hword⟩⟩

/-- The ordinary short ray supplies the actual endpoint words when exactly one end is
minimal. -/
theorem endWords_of_single_minimal {E V : Diagram} (hV : Plan.IsRibbon V)
    (B : BandLattice) (P : ProbeOutsideBoard E (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (hm : 2 ≤ B.m) (hmV : span V = B.m)
    (hband : ∀ i : Fin B.t, P.entry i.succ i.castSucc = cellSchur V)
    (hmin : (B.k 0 = 1 ∧ B.k B.t ≠ 1) ∨ (B.k 0 ≠ 1 ∧ B.k B.t = 1))
    (η : MarkedInner) (hθ : 0 < (ordinaryProbePhase η : ℚ))
    (hθQ : (ordinaryProbePhase η : ℚ) < probeQ η) {T : Lambda}
    (hQuot : ordinaryProbeSectionOp η B.shift (cellSchur E) = cellSchur V ^ B.t * T) :
    EndWords B (stripCuts P) :=
  endWords_of_single_minimal_pencil hV B P hH hG hm hmV hband hmin hθ hθQ
    (by rwa [pencil_eq_ordinaryProbeSectionOp η (B.m_pos.trans B.component_lt_shift)])

/-- The complete complementary pencil, with its actual scalar and optional seam,
is now available on either orientation of the unique minimal end. -/
theorem complements_of_single_minimal {E V : Diagram} (hV : Plan.IsRibbon V)
    (B : BandLattice) (P : ProbeOutsideBoard E (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (hm : 2 ≤ B.m) (hmV : span V = B.m)
    (hband : ∀ i : Fin B.t, P.entry i.succ i.castSucc = cellSchur V)
    (hmin : (B.k 0 = 1 ∧ B.k B.t ≠ 1) ∨ (B.k 0 ≠ 1 ∧ B.k B.t = 1))
    (η : MarkedInner) (hθ : 0 < (ordinaryProbePhase η : ℚ))
    (hθQ : (ordinaryProbePhase η : ℚ) < probeQ η) {T : Lambda}
    (hQuot : ordinaryProbeSectionOp η B.shift (cellSchur E) = cellSchur V ^ B.t * T) :
    B.FirstComplement (stripCuts P) (probeQ η) (ordinaryProbePhase η : ℚ) ∧
      B.LastComplement (stripCuts P) (probeQ η) (ordinaryProbePhase η : ℚ) :=
  (endWords_of_single_minimal hV B P hH hG hm hmV hband hmin η hθ hθQ hQuot).complements _ _

/-- The index of the unique minimal response, in the fine board's actual order. -/
def minimalEndIndex (B : BandLattice) : Fin (B.t + 1) :=
  if B.k 0 = 1 then 0 else Fin.last B.t

/-- The one-minimal branch supplies the endpoint congruence and the literal input for
`ordinaryProbe_realize_pair`. The reference function is read from the long-ray first collar;
the other outer collar and neither endpoint component word are additional hypotheses.
The normalized short identity and the polynomial short factorization are separate inputs. -/
theorem single_minimal_inputs_from_short_rays {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {a b : ℕ} {d : ℤ} {m i j : ℕ+}
    (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d)
    (hp : (periodPNat ω hω : ℤ) = a * d) (hq : (periodPNat η hη : ℤ) = b * d)
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    (hi : (i : ℕ) = b + 1)
    {D E V : Diagram} (hV : Plan.IsRibbon V) {nω : ℕ}
    (Bw : ProbeOutsideBoard D nω) (B : BandLattice) (P : ProbeOutsideBoard E (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (haB : B.a = a) (hmB : B.m = (m : ℕ)) (hm : 2 ≤ (m : ℕ)) (hmV : span V = (m : ℕ))
    (hband : ∀ k : Fin B.t, P.entry k.succ k.castSucc = cellSchur V)
    (hmin : (B.k 0 = 1 ∧ B.k B.t ≠ 1) ∨ (B.k 0 ≠ 1 ∧ B.k B.t = 1))
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose E))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hword : map (Int.castRingHom ℚ) (ribbon m (firstCuts (stripCuts P) m)) = cellSchur V)
    (hbw : ∀ i j : Fin nω, (j : ℕ) + 1 = i → Bw.entry i j = X 1)
    (hlw : ∀ i, 1 < Bw.length i)
    (hθ : 0 < (ordinaryProbePhase η : ℚ))
    (hθQ : (ordinaryProbePhase η : ℚ) < probeQ η) {R T : Lambda}
    (hR : IsWeightedHomogeneous degWeight R (b + 1))
    (hcR : R.coeff (Finsupp.single i 1) ≠ 0)
    (hQuot : ordinaryProbeSectionOp η B.shift (cellSchur E) = cellSchur V ^ B.t * T)
    (hfull : ooChi ω ^ b * compositionMap η ((T.coeff (Finsupp.single j 1))⁻¹ • T) =
      (signedInnerNormalizer η V (firstCuts (stripCuts P) m) * ooChi η ^ a) *
        compositionMap ω ((R.coeff (Finsupp.single i 1))⁻¹ • R)) :
    (cellSchur V ∣ (T.coeff (Finsupp.single j 1))⁻¹ • T - P.diagonal (minimalEndIndex B)) ∧
      EndWords B (stripCuts P) ∧
      B.FirstComplement (stripCuts P) (probeQ η) (ordinaryProbePhase η : ℚ) ∧
      B.LastComplement (stripCuts P) (probeQ η) (ordinaryProbePhase η : ℚ) := by
  have hm' : 2 ≤ B.m := hmB ▸ hm
  have hmV' : span V = B.m := hmB ▸ hmV
  have hw := endWords_of_single_minimal hV B P hH hG hm' hmV' hband hmin η hθ hθQ hQuot
  refine ⟨?_, hw, hw.complements _ _⟩
  have hbe (u v : Fin (B.t + 1)) (h : (v : ℕ) + 1 = u) : P.entry u v = cellSchur V := by
    obtain ⟨k, he⟩ := ProbeOutsideGeometry.lower_entry_eq_of_succ P (fun _ => cellSchur V)
      hband u v h
    exact he
  have hle (u : Fin (B.t + 1)) : m < P.length u := by
    change (m : ℕ) < (P.length u : ℕ)
    rw [hG.diagonal, hmB]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (B.m_pos.trans B.spacing) (B.k_pos u))
  have hlen : (P.length (minimalEndIndex B) : ℕ) = a + (m : ℕ) := by
    rcases hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [minimalEndIndex, ite_eq_left h1, hG.diagonal]
      simp only [Fin.val_zero, h1, mul_one, haB, hmB, Nat.add_comm]
    · rw [minimalEndIndex, ite_eq_right h1, hG.diagonal, Fin.val_last, h2, mul_one,
        haB, hmB, Nat.add_comm]
  have hR' : IsWeightedHomogeneous degWeight ((R.coeff (Finsupp.single i 1))⁻¹ • R) (b + 1) := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact hR.C_mul _
  have hRtop : (((R.coeff (Finsupp.single i 1))⁻¹ • R)).coeff (Finsupp.single i 1) = 1 := by
    rw [MvPolynomial.smul_eq_C_mul, coeff_C_mul, inv_mul_cancel₀ hcR]
  exact relative_dvd_of_actual_minimal hω hη hoω hoη hcop hd hp hq hL hi hV Bw P
    hparent hinner inter_subset_right hword hbw hbe hlw hle (minimalEndIndex B) hlen hR' hRtop hfull

end ProbeSingleEnd
end SkewPeriodComparison
