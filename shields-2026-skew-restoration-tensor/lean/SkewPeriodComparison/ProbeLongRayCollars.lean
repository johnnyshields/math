-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeLongRayCollars.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeLongRayCollars.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeLongRayCollars.lean (dependency closure of the cell admission)
import SkewPeriodComparison.SeamHighLong
import SkewPeriodComparison.ProbeHighRayRealization
import SkewPeriodComparison.RibbonWindowNecessity

/-!
# The long ordinary probe ray and its endpoint collars

The source long ray transfers to a nonzero scalar multiple of the fine component power.
At the full section shift the outside determinant reads this as one window pencil. Recognition
uses that pencil itself, independently of the relative congruence at the two minimal ends.
-/

noncomputable section

namespace SkewPeriodComparison

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open SkewGluing.Plan (pDeriv derivation_eq_zero_mul derivation_eq_zero_pow)
open OutsideHighRay (windowRename pencil firstCuts lastCuts)

private theorem probe_long_parent {η : MarkedInner} (hη : η.IsLegal)
    (ho : η.IsOrdinary) {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ} (hk : 1 ≤ k) :
    fullNormalizer η D *
      (2 * wDeriv (k * η.period.toNat) (cellSchur (η.compose D)) +
        pDeriv (k * η.period.toNat) (cellSchur (η.compose D))) =
      ooChi η ^ k * compositionMap η (ordinaryProbeSectionOp η k (cellSchur D)) := by
  have hw := vKilled_fullNormalizer hη D k hk
  have hp : pDeriv (k * η.period.toNat) (fullNormalizer η D) = 0 := by
    unfold fullNormalizer
    exact derivation_eq_zero_mul (derivation_eq_zero_pow (by simp) _)
      (normalization_killed hη.readoutLegal D hk)
  have hH := oo_hall_covariance hη ho hk (cellSchur D)
  rw [ooSigma_eq_C] at hH
  have hc := two_wDeriv_add_pDeriv (compositionMap η) (ooChi η) _ _ _ _ k (cellSchur D) hH
    (oo_weighted_covariance hη ho hk (cellSchur D))
  rw [compositionMap_cellSchur hη hD, Derivation.leibniz, Derivation.leibniz, hw, hp] at hc
  simp only [smul_eq_mul, mul_zero, add_zero] at hc
  calc
    _ = 2 * (fullNormalizer η D * wDeriv (k * η.period.toNat) (cellSchur (η.compose D))) +
        fullNormalizer η D * pDeriv (k * η.period.toNat) (cellSchur (η.compose D)) := by ring
    _ = _ := by
      unfold ordinaryProbeSectionOp ordinaryProbePhase
      push_cast
      exact hc

private theorem ordinaryProbeSectionOp_eq_pencil (η : MarkedInner) {k : ℕ} (hk : 0 < k)
    (F : Lambda) : ordinaryProbeSectionOp η k F =
      pencil k ((2 * η.period : ℤ) : ℚ) (ordinaryProbePhase η : ℚ) F := by
  rw [ProbeHighRayRealization.pencil_eq_ordinaryProbeSectionOp η hk]

/-- The positive ordinary source pencil at span minus one is a nonzero scalar times the
`h₁` power. The two weighted and Hall formulas retain both singleton endpoint corrections. -/
theorem probe_source_long_ray (ω : MarkedInner) {n t k : ℕ}
    {D : Diagram} (P : Profile (n + 1)) (v : ℤ × ℤ) (hD : D = translate v P.cells)
    (hg : ∀ j, P.g j ≤ 1) (hS : SeamHigh.SectionsAtLeastThree P)
    (ht : (∑ j, P.g j) = t) (hk : 0 < k)
    (hspan : ((k + 1 : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last (n + 1)))
    (hθ : 0 < ordinaryProbePhase ω) (hθQ : ordinaryProbePhase ω < 2 * ω.period) :
    ∃ c : ℚ, c ≠ 0 ∧ ordinaryProbeSectionOp ω k (cellSchur D) = C c * X 1 ^ (t + 1) := by
  let Q : ℚ := (2 * ω.period : ℤ)
  let θ : ℚ := ordinaryProbePhase ω
  let s : ℚ := (-1) ^ (n + 1)
  let e : ℚ := SeamHigh.endCount P
  have hQθ : θ < Q := by dsimp only [θ, Q]; exact_mod_cast hθQ
  have hθp : 0 < θ := by dsimp only [θ]; exact_mod_cast hθ
  have he0 : 0 ≤ e := by dsimp only [e]; positivity
  have he2 : e ≤ 2 := by
    have h : SeamHigh.endCount P ≤ 2 := by unfold SeamHigh.endCount; split_ifs <;> decide
    dsimp only [e]
    exact_mod_cast h
  have hcoef : 0 < Q + (1 - e) * θ := by nlinarith
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨s * (Q + (1 - e) * θ), mul_ne_zero hs hcoef.ne', ?_⟩
  have hW := SeamHigh.weightDer_discrete_long P hg (SeamHigh.thick_of_sections P hg hS)
    (M := k + 1) (by omega) hspan
  have hH := SeamHigh.hallDer_discrete_long P hg hS (M := k + 1) (by omega) hspan
  simp only [Nat.add_sub_cancel, ht] at hW hH
  rw [hD, cellSchur_translate, cellSchur_cells, ordinaryProbeSectionOp, mixedOp,
    Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply,
    wDeriv_eq_weightDer hk, pDeriv_eq_hallDer k, hW, hH]
  simp only [s, Q, θ, e, MvPolynomial.smul_eq_C_mul, map_mul, map_add, map_sub,
    map_neg, map_one, map_pow, map_natCast]
  ring

private lemma cancel_long_prime_pow {F A P : Lambda} (hF : Prime F) (hA : ¬ F ∣ A)
    (r : ℕ) (h : F ^ r ∣ A * P) : F ^ r ∣ P := by
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    have hP := (hF.dvd_or_dvd ((dvd_pow_self F (Nat.succ_ne_zero r)).trans h)).resolve_left hA
    obtain ⟨U, rfl⟩ := hP
    rw [pow_succ', mul_left_comm A F, mul_dvd_mul_iff_left hF.ne_zero] at h
    rw [pow_succ', mul_dvd_mul_iff_left hF.ne_zero]
    exact ih h

private lemma long_constant_of_weight_zero {T : Lambda} (hT : IsWeightedHomogeneous degWeight T 0) :
    T = C (T.coeff 0) := by
  apply vars_eq_empty_iff_eq_C.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨d, hd, hdem⟩ := (mem_vars_iff_mem_support j).mp hj
  have hw := hT (mem_support_iff.mp hd)
  have hle := le_weight_degWeight d j
  have hp := Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdem)) j.pos
  omega

/-- `lem:long-high-identity`: transfer the source long ray to the actual fine chart.
No finer-field hypothesis on the source multiplier is needed. After pulling back the prime
power, its weight exhausts the fine ray, so the integral grading leaves only a scalar. -/
theorem probe_fine_long_ray {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {D E V : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (hV : Plan.IsRibbon V)
    {t m s k : ℕ} (hm : span V = m) (hs : 0 < s) (hk : 0 < k)
    (hshift : s * ω.period.toNat = k * η.period.toNat)
    (hN : E.card = k + (t + 1) * m)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose E))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {c : ℚ} (hc : c ≠ 0)
    (hsource : ordinaryProbeSectionOp ω s (cellSchur D) = C c * X 1 ^ (t + 1)) :
    ∃ c' : ℚ, c' ≠ 0 ∧
      ordinaryProbeSectionOp η k (cellSchur E) = C c' * cellSchur V ^ (t + 1) := by
  let F := cellSchur ω.E
  let G := cellSchur V
  let T := ordinaryProbeSectionOp η k (cellSchur E)
  let L := pv (periodPNat ω hω) ω.width 1
  have hF : Prime F := (irreducible_cellSchur_connected hω.1.1).prime
  have hG0 : G ≠ 0 := (irreducible_cellSchur_connected hV.1).ne_zero
  have hL : (L : ℕ) = span ω.E := by
    have h := hω.1.span_eq
    rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
    have h' : span ω.E = ω.period.toNat + ω.width := by exact_mod_cast h
    simp only [L, pv_coe, PNat.one_coe, one_mul, periodPNat_coe, h']
  have hLη : span ω.E = m * η.period.toNat + η.width := by
    have he := span_eq_of_cellSchur_eq hω.1.1 (hη.isConnectedSkew_compose hV.1) hinner.symm
    have hh := MarkedInner.span_compose hV.1 hη
    rw [← he, ← Int.toNat_of_nonneg hη.period_pos.le, hm] at hh
    exact_mod_cast hh
  have hmpos : 0 < m := hm ▸ Finset.card_pos.mpr (hV.1.2.1.image content)
  have hqL : η.period.toNat ≤ (L : ℕ) := by
    rw [hL, hLη]
    nlinarith
  have hpL : ω.period.toNat ≤ (L : ℕ) := by
    simp only [L, pv_coe, PNat.one_coe, one_mul, periodPNat_coe]
    omega
  let A := fullNormalizer ω D * ooChi η ^ k
  let B := fullNormalizer η E * ooChi ω ^ s
  have hωχ := weightedCov_ordinary hω hoω
  have hηχ := weightedCov_ordinary hη hoη
  have hA0 : A ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hω D)
    (pow_ne_zero _ (hηχ.ne_zero hη))
  have hB0 : B ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hη E)
    (pow_ne_zero _ (hωχ.ne_zero hω))
  have low {s' : ℕ} {P : Lambda} (h : IsBelow s' P) (hs' : s' ≤ (L : ℕ)) :
      P ∈ supported ℚ {j : ℕ+ | j < L} :=
    supported_mono (fun _ (hj : _ < s') => lt_of_lt_of_le hj hs') h
  have hAl := Subalgebra.mul_mem _ (low (fullNormalizer_mem_supported hω D) hpL)
    (Subalgebra.pow_mem _ (low (hηχ.mem_supported hη) hqL) k)
  have hA : ¬ F ∣ A := by
    rintro ⟨U, hU⟩
    have hU0 : U ≠ 0 := fun h => hA0 (by simp [hU, h])
    have hdeg := degreeOf_zero_of_supported hAl (k := L) (lt_irrefl L)
    change A.degreeOf L = 0 at hdeg
    rw [hU, degreeOf_mul_eq hF.ne_zero hU0, degreeOf_cellSchur_span hω.1.1 L hL] at hdeg
    omega
  have hωparent := probe_long_parent hω hoω hD hs
  have hηparent := probe_long_parent hη hoη hE hk
  rw [hsource, hparent, hshift] at hωparent
  rw [map_mul, map_pow, compositionMap_X_one, compositionMap_C] at hωparent
  have hcross : A * compositionMap η T = B * (C c * F ^ (t + 1)) := by
    dsimp only [A, T, B, F]
    calc
      _ = fullNormalizer ω D *
          (ooChi η ^ k * compositionMap η (ordinaryProbeSectionOp η k (cellSchur E))) := by ring
      _ = fullNormalizer η E *
          (ooChi ω ^ s * (C c * cellSchur ω.E ^ (t + 1))) := by
            rw [← hηparent, ← hωparent]
            ring
      _ = _ := by ring
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hcross
    exact (mul_ne_zero hB0 (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hF.ne_zero))) hcross.symm
  have hdiv : F ^ (t + 1) ∣ compositionMap η T := by
    apply cancel_long_prime_pow hF hA
    rw [hcross]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hGmap : compositionMap η G = fullNormalizer η V * F := by
    rw [compositionMap_cellSchur hη hV.1, hinner]
  obtain ⟨U, hU⟩ := (pow_dvd_compositionMap_iff hη
    (SkewRibbonPeriod.fullNormalizer_ne_zero hη V) (fullNormalizer_mem_supported hη V)
    hGmap (t + 1)).mp hdiv
  have hU0 : U ≠ 0 := fun h => hT0 (by simp [hU, h])
  have hgwt : IsWeightedHomogeneous degWeight G m := by
    rw [← hm, ← hV.2]
    exact isWeightedHomogeneous_cellSchur hV.1.1
  have hgwt' : IsWeightedHomogeneous degWeight (G ^ (t + 1)) ((t + 1) * m) := by
    simpa only [Nat.nsmul_eq_mul] using hgwt.pow (t + 1)
  have hTwt : IsWeightedHomogeneous degWeight T ((t + 1) * m) := by
    have he := (mixedOp_homogeneous ((2 * η.period : ℤ) : ℚ)
      (ordinaryProbePhase η : ℚ) hk (isWeightedHomogeneous_cellSchur hE.1)).1
    have hw : E.card - k = (t + 1) * m := by omega
    exact hw ▸ he
  obtain ⟨j, hUw⟩ := exists_isWeightedHomogeneous_of_mul hU0 (pow_ne_zero _ hG0) (by
    rw [mul_comm, ← hU]
    exact hTwt)
  have hj := IsWeightedHomogeneous.inj_right (mul_ne_zero (pow_ne_zero _ hG0) hU0)
    (hgwt'.mul hUw) (hU ▸ hTwt)
  have hz : j = 0 := by omega
  have hU' := long_constant_of_weight_zero (hz ▸ hUw)
  refine ⟨U.coeff 0, fun h => hU0 (hU'.trans (by rw [h, C_0])), ?_⟩
  change T = C (U.coeff 0) * G ^ (t + 1)
  exact hU.trans (by nth_rw 1 [hU']; exact mul_comm _ _)

private def longSource {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) :
    Fin (t + 1) → ℤ :=
  (OutsideDeterminant.zetaSet B.profile \ OutsideDeterminant.xiSet B.profile).orderEmbOfFin
    B.source_count

private def longSink {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) :
    Fin (t + 1) → ℤ :=
  (OutsideDeterminant.xiSet B.profile \ OutsideDeterminant.zetaSet B.profile).orderEmbOfFin
    B.sink_count

private lemma longSource_mono {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) :
    StrictMono (longSource B) :=
  (Finset.orderEmbOfFin _ B.source_count).strictMono

private lemma longSink_mono {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) :
    StrictMono (longSink B) :=
  (Finset.orderEmbOfFin _ B.sink_count).strictMono

private lemma longSource_zero {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) :
    longSource B 0 = 0 := by
  let U := OutsideDeterminant.zetaSet B.profile \ OutsideDeterminant.xiSet B.profile
  have h0 : (0 : ℤ) ∈ U := by
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · exact mem_image.mpr ⟨Fin.last B.rows, mem_univ _, B.profile.zeta_last⟩
    · intro h
      obtain ⟨i, -, hi⟩ := mem_image.mp h
      have := B.profile.xi_pos i
      omega
  have hr : (0 : ℤ) ∈ Set.range (U.orderEmbOfFin B.source_count) := by
    rwa [range_orderEmbOfFin]
  obtain ⟨i, hi⟩ := hr
  have hle := (longSource_mono B).monotone (Fin.zero_le i)
  change longSource B i = 0 at hi
  rw [hi] at hle
  have hm := orderEmbOfFin_mem U B.source_count 0
  obtain ⟨j, -, hj⟩ := mem_image.mp (mem_sdiff.mp hm).1
  have hj' : B.profile.zeta j = longSource B 0 := hj
  exact le_antisymm hle (hj' ▸ B.profile.zeta_nonneg j)

private lemma longSink_last {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) :
    longSink B (Fin.last t) = (span D : ℤ) := by
  let W := OutsideDeterminant.xiSet B.profile \ OutsideDeterminant.zetaSet B.profile
  have h0 : B.profile.xi 0 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    intro h
    obtain ⟨i, -, hi⟩ := mem_image.mp h
    have h1 := B.profile.zeta_strictAnti.antitone (Fin.zero_le i)
    have h2 := OutsideDeterminant.zeta_lt_xi (P := B.profile) 0
    omega
  have hr : B.profile.xi 0 ∈ Set.range (W.orderEmbOfFin B.sink_count) := by
    rwa [range_orderEmbOfFin]
  obtain ⟨i, hi⟩ := hr
  have hle := (longSink_mono B).monotone (Fin.le_last i)
  change longSink B i = B.profile.xi 0 at hi
  rw [hi] at hle
  have hm := orderEmbOfFin_mem W B.sink_count (Fin.last t)
  obtain ⟨j, -, hj⟩ := mem_image.mp (mem_sdiff.mp hm).1
  have hj' : B.profile.xi j = longSink B (Fin.last t) := hj
  have hspan : (span D : ℤ) = B.profile.xi 0 := by
    conv_lhs => rw [B.diagram_eq]
    change (CornerGluing.span (CornerGluing.translate B.translation B.profile.cells) : ℤ) = _
    rw [CornerGluing.span_translate,
      CornerGluing.span_eq_of_isConnectedSkew B.profile.isConnectedSkew_cells,
      B.profile.minContent_cells, B.profile.maxContent_cells]
    omega
  rw [hspan]
  exact le_antisymm (hj' ▸ B.profile.xi_strictAnti.antitone (Fin.zero_le j)) hle

/-- The full cutting-strip cut set in its actual nonnegative content coordinates. -/
def probeLongStripCuts {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) : Finset ℕ :=
  (OutsideDeterminant.xiSet B.profile ∩ OutsideDeterminant.zetaSet B.profile).image Int.toNat

private lemma longStripCuts_image {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) :
    (probeLongStripCuts B).image (fun x : ℕ => (x : ℤ)) =
      OutsideDeterminant.xiSet B.profile ∩ OutsideDeterminant.zetaSet B.profile := by
  unfold probeLongStripCuts
  rw [image_image]
  refine (image_congr (g := id) ?_).trans image_id
  intro x hx
  obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_inter.mp (mem_coe.mp hx)).2
  exact Int.toNat_of_nonneg (B.profile.zeta_nonneg j)

private lemma longStripCuts_valid {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) :
    probeLongStripCuts B ⊆ Ioo 0 (span D) := by
  intro x hx
  have hx' : (x : ℤ) ∈
      OutsideDeterminant.xiSet B.profile ∩ OutsideDeterminant.zetaSet B.profile := by
    rw [← longStripCuts_image B]
    exact mem_image_of_mem _ hx
  obtain ⟨i, -, hi⟩ := mem_image.mp (mem_inter.mp hx').1
  obtain ⟨j, -, hj⟩ := mem_image.mp (mem_inter.mp hx').2
  have hm := B.profile.xi_pos i
  have hl := B.profile.zeta_strictAnti.antitone (Fin.zero_le j)
  have hr := OutsideDeterminant.zeta_lt_xi (P := B.profile) 0
  have hspan : (span D : ℤ) = B.profile.xi 0 := by
    conv_lhs => rw [B.diagram_eq]
    change (CornerGluing.span (CornerGluing.translate B.translation B.profile.cells) : ℤ) = _
    rw [CornerGluing.span_translate,
      CornerGluing.span_eq_of_isConnectedSkew B.profile.isConnectedSkew_cells,
      B.profile.minContent_cells, B.profile.maxContent_cells]
    omega
  exact mem_Ioo.mpr ⟨by omega, by omega⟩

private lemma band_length_of_schur {V : Diagram} (hV : IsConnectedSkew V)
    {T : Finset ℤ} {c r : ℤ}
    (h : OutsideDeterminant.stripSchur CornerGluing.hh T c r = cellSchur V) :
    r - c = (span V : ℤ) := by
  have hp := (irreducible_cellSchur_connected hV).prime
  have hcr : c < r := by
    rcases lt_trichotomy c r with hlt | rfl | hgt
    · exact hlt
    · rw [OutsideDeterminant.stripSchur_self, CornerGluing.hh_zero] at h
      exact (hp.not_isUnit (h ▸ isUnit_one)).elim
    · rw [OutsideDeterminant.stripSchur_of_lt CornerGluing.hh
        (fun _ h => CornerGluing.hh_of_neg h) _ hgt] at h
      exact (hp.ne_zero h.symm).elim
  obtain ⟨n, P, -, hx, -, hP⟩ := OutsideDeterminant.stripSchur_eq_cellSchur T hcr
  have he : cellSchur P.cells = cellSchur V := by
    rw [skewCellSchur_eq_corner P.isSkew_cells, hP, h]
  have hspan := span_eq_of_cellSchur_eq P.isConnectedSkew_cells hV he
  have ho := CornerGluing.span_eq_of_isConnectedSkew P.isConnectedSkew_cells
  rw [P.maxContent_cells, P.minContent_cells, hx] at ho
  change CornerGluing.span P.cells = span V at hspan
  rw [hspan] at ho
  omega

private lemma one_long_entry {D : Diagram} {t m k : ℕ}
    (B : ProbeOutsideBoard D (t + 1)) (ht : 0 < t)
    (hband : ∀ i : Fin t, longSink B i.castSucc - longSource B i.succ = (m : ℤ))
    (hdiag : ∀ i, 2 * m < (B.length i : ℕ)) (hspan : span D = k + m)
    {i j : Fin (t + 1)} (h : ¬(i = 0 ∧ j = Fin.last t)) :
    longSink B j - longSource B i < (k : ℤ) := by
  have hs := longSource_zero B
  have hr := longSink_last B
  have hsl := (longSource_mono B).monotone (Fin.zero_le i)
  have hrl := (longSink_mono B).monotone (Fin.le_last j)
  by_cases hi : i = 0
  · have hj : j ≠ Fin.last t := fun he => h ⟨hi, he⟩
    let jj : Fin t := ⟨j, by
      have := j.isLt
      have hne : (j : ℕ) ≠ t := fun he => hj (Fin.ext he)
      omega⟩
    let a : Fin t := ⟨t - 1, by omega⟩
    have ha : a.succ = Fin.last t := Fin.ext (by simp [a]; omega)
    have hja : jj.castSucc ≤ a.castSucc := Fin.le_iff_val_le_val.mpr (by
      change (j : ℕ) ≤ t - 1
      exact Nat.le_sub_one_of_lt jj.isLt)
    have hw := (longSink_mono B).monotone hja
    have hba := hband a
    have hd : (B.length (Fin.last t) : ℤ) =
        longSink B (Fin.last t) - longSource B (Fin.last t) := B.length_eq _
    have hde : (2 : ℤ) * m < (B.length (Fin.last t) : ℤ) := by exact_mod_cast hdiag _
    rw [ha] at hba
    change longSink B j ≤ longSink B a.castSucc at hw
    rw [hspan] at hr
    push_cast at hr
    omega
  · let a : Fin t := ⟨0, ht⟩
    have ha : a.castSucc = (0 : Fin (t + 1)) := Fin.ext rfl
    have hai : a.succ ≤ i := Fin.le_iff_val_le_val.mpr (by
      change 1 ≤ (i : ℕ)
      by_contra hn
      exact hi (Fin.ext (by simp only [Fin.val_zero]; omega)))
    have hs' := (longSource_mono B).monotone hai
    have hba := hband a
    have hd : (B.length 0 : ℤ) = longSink B 0 - longSource B 0 := B.length_eq _
    have hde : (2 : ℤ) * m < (B.length 0 : ℤ) := by exact_mod_cast hdiag _
    rw [ha] at hba
    rw [hspan] at hr
    push_cast at hr
    omega

private lemma long_board_det {D : Diagram} {t : ℕ} (B : ProbeOutsideBoard D (t + 1)) :
    cellSchur D = (Matrix.of B.entry).det := by
  rw [skewCellSchur_eq_corner B.connected.1,
    OutsideDeterminant.cellSchur_eq_outside B.connected B.profile B.translation B.diagram_eq,
    OutsideDeterminant.setDet_eq _ B.sink_count B.source_count, ← Matrix.det_transpose]
  rfl

private lemma long_board_cofactor {D : Diagram} {t : ℕ}
    (B : ProbeOutsideBoard D (t + 1)) {g : Lambda}
    (hg : ∀ i : Fin t, B.entry i.succ i.castSucc = g) :
    cof (Matrix.of B.entry) 0 (Fin.last t) = (-1 : Lambda) ^ t * g ^ t := by
  classical
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) Lambda := Matrix.of B.entry
  let a (i j : ℕ) := if hi : i < t + 1 then
    if hj : j < t + 1 then B.entry ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have ha (i j : Fin (t + 1)) : a i j = B.entry i j := by
    simp only [a, dite_eq_left i.isLt, dite_eq_left j.isLt]
  have hM : M = Matrix.of (fun i j : Fin (t + 1) => a i j) := by
    apply Matrix.ext
    intro i j
    exact (ha i j).symm
  rw [show Matrix.of B.entry = Matrix.of (fun i j : Fin (t + 1) => a i j) from hM]
  have he := SeamHigh.cof_hessenberg a (m := t) (i := 0) (j := t)
    (fun i j hi hij => by
      have hj : j < t + 1 := by omega
      let i' : Fin (t + 1) := ⟨i, hi⟩
      let j' : Fin (t + 1) := ⟨j, hj⟩
      rw [show a i j = B.entry i' j' from ha i' j', ProbeOutsideBoard.entry]
      exact OutsideDeterminant.stripSchur_of_lt CornerGluing.hh
        (fun _ h => CornerGluing.hh_of_neg h) _ (B.lower_bound i' j' hij))
    (Nat.zero_le _) (Nat.lt_succ_self t)
  change cof _ 0 (Fin.last t) = _ at he
  rw [he]
  have hprod : (∏ i ∈ range t, a (i + 1) i) = g ^ t := by
    calc
      _ = ∏ _i ∈ range t, g := by
        refine prod_congr rfl fun i hi => ?_
        let j : Fin t := ⟨i, mem_range.mp hi⟩
        exact (ha j.succ j.castSucc).trans (hg j)
      _ = _ := by rw [prod_const, card_range]
  simp [hprod, leadDet_zero]

private lemma pencil_det_of_one_entry {n : ℕ} (F : Derivation ℚ Lambda Lambda)
    (M : Matrix (Fin n) (Fin n) Lambda) (i j : Fin n)
    (h : ∀ u v, ¬(u = i ∧ v = j) → F (M u v) = 0) :
    F M.det = F (M i j) * cof M i j := by
  classical
  rw [SkewRibbonPeriod.derivation_det F M]
  rw [← sum_product', univ_product_univ,
    sum_eq_single (i, j)]
  · intro p _ hp
    have hn : ¬ (p.1 = i ∧ p.2 = j) := fun he => hp (Prod.ext he.1 he.2)
    rw [h _ _ hn, zero_mul]
  · exact fun hp => (hp (mem_univ _)).elim

/-- At the full section shift every marked entry except the full strip is too short.
Its cofactor is the signed product of the actual first lower band. -/
theorem probe_pencil_full_entry {D : Diagram} {t m k : ℕ}
    (B : ProbeOutsideBoard D (t + 1)) (ht : 0 < t) (hk : 0 < k)
    (hband : ∀ i : Fin t, longSink B i.castSucc - longSource B i.succ = (m : ℤ))
    (hdiag : ∀ i, 2 * m < (B.length i : ℕ)) (hspan : span D = k + m)
    (Q θ : ℚ) {g : Lambda} (hg : ∀ i : Fin t, B.entry i.succ i.castSucc = g) :
    pencil k Q θ (cellSchur D) =
      (-1 : Lambda) ^ t * g ^ t *
        pencil k Q θ (OutsideDeterminant.stripSchur CornerGluing.hh
          ((probeLongStripCuts B).image (fun s : ℕ => (s : ℤ))) 0 ((k + m : ℕ) : ℤ)) := by
  have hz (i j : Fin (t + 1)) (h : ¬(i = 0 ∧ j = Fin.last t)) :
      pencil k Q θ ((Matrix.of B.entry) i j) = 0 :=
    OutsideHighRay.pencil_stripSchur_zero_of_lt hk Q θ _
      (one_long_entry B ht hband hdiag hspan h)
  have he := pencil_det_of_one_entry (pencil k Q θ) (Matrix.of B.entry) 0 (Fin.last t) hz
  rw [← long_board_det B, long_board_cofactor B hg] at he
  have hentry : (Matrix.of B.entry) 0 (Fin.last t) =
      OutsideDeterminant.stripSchur CornerGluing.hh
        ((probeLongStripCuts B).image (fun s : ℕ => (s : ℤ))) 0 ((k + m : ℕ) : ℤ) := by
    change OutsideDeterminant.stripSchur CornerGluing.hh _
      (longSource B 0) (longSink B (Fin.last t)) = _
    rw [longSource_zero, longSink_last, hspan, longStripCuts_image]
  rw [hentry, mul_comm] at he
  exact he

private lemma positive_window_top {Q θ : ℚ} (hθ : 0 < θ) (hQ : θ < Q)
    {m : ℕ} (hm : 0 < m) (U V : Bool) :
    0 < (m : ℚ) * Q + (1 - (U.toNat : ℚ) - V.toNat) * θ := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hqp : 0 < Q := hθ.trans hQ
  cases U <;> cases V <;> norm_num <;> nlinarith

lemma recognize_full_window {Q θ : ℚ} {m : ℕ} (hm : 2 ≤ m)
    (hθ : 0 < θ) (hθQ : θ < Q) {A Cw : Finset ℕ}
    (hA : A ⊆ Ioo 0 m) (hC : Cw ⊆ Ioo 0 m) (U V : Bool)
    {g : Lambda} (hg : IntegralPolynomial g)
    (hsgn : (windowRename g).coeff (Finsupp.single m 1) = 1 ∨
      (windowRename g).coeff (Finsupp.single m 1) = -1)
    {c : ℚ} (hc : c ≠ 0)
    (h : windowSum Q θ m A Cw U V = C c * windowRename g) :
    A = Cw ∧ ∃ d : ℚ, d ≠ 0 ∧ ribbonPoly m A = C d * windowRename g := by
  let D := (m : ℚ) * Q + (1 - (U.toNat : ℚ) - V.toNat) * θ
  have hD : D ≠ 0 := (positive_window_top hθ hθQ (by omega) U V).ne'
  have htop := ProbeHighRayRealization.window_top Q θ (by omega : 0 < m) hA hC U V
  rw [h, coeff_C_mul] at htop
  change c * (windowRename g).coeff (Finsupp.single m 1) = D at htop
  let f : ℚ →+* ℝ := algebraMap ℚ ℝ
  let P : MvPolynomial ℕ ℤ := rename (fun i : ℕ+ => (i : ℕ)) (liftZ g)
  have he : map f (windowRename g) = map (Int.castRingHom ℝ) P := by
    conv_lhs => rw [← map_liftZ hg]
    rw [windowRename, ← MvPolynomial.map_rename, MvPolynomial.map_map]
    exact congrArg (fun φ : ℤ →+* ℝ => map φ P) (Subsingleton.elim _ _)
  have hw : WindowTopIntegral (f D) (map f (windowSum Q θ m A Cw U V)) := by
    rw [h, map_mul, map_C, he]
    rcases hsgn with hs | hs
    · refine ⟨P, ?_⟩
      rw [hs, mul_one] at htop
      rw [← htop]
    · refine ⟨-P, ?_⟩
      rw [hs, mul_neg, mul_one] at htop
      rw [← htop, map_neg, map_neg, map_neg, neg_mul_neg]
  have hr := ProbeHighRayRealization.map_window Q θ m A Cw U V
  change map f (windowSum Q θ m A Cw U V) = windowSum (f Q) (f θ) m A Cw U V at hr
  rw [hr] at hw
  have hp : (0 : ℝ) < f θ := by change (0 : ℝ) < (θ : ℝ); exact_mod_cast hθ
  have hq : f θ < f Q := by change (θ : ℝ) < (Q : ℝ); exact_mod_cast hθQ
  have hAC := windowSum_cut_eq_of_topIntegral hp hq hm hA hC
    (by simpa only [D, map_add, map_mul, map_sub, map_natCast, map_one] using hw)
  refine ⟨hAC, c / D, div_ne_zero hc hD, ?_⟩
  rw [← hAC, windowSum_self Q θ (by omega) hA, MvPolynomial.smul_eq_C_mul] at h
  change C D * ribbonPoly m A = _ at h
  apply mul_left_cancel₀ (C_ne_zero.mpr hD)
  rw [h, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hD]

lemma actual_ribbon_window_top_sign {G : Diagram} (hG : Plan.IsRibbon G) {m : ℕ}
    (hm : span G = m) (hm0 : 0 < m) :
    (windowRename (cellSchur G)).coeff (Finsupp.single m 1) = 1 ∨
      (windowRename (cellSchur G)).coeff (Finsupp.single m 1) = -1 := by
  let j : ℕ+ := ⟨m, hm0⟩
  have hj : (j : ℕ) = m := rfl
  have hw : IsWeightedHomogeneous degWeight (cellSchur G) (j : ℕ) := by
    rw [hj, ← hm, ← hG.2]
    exact isWeightedHomogeneous_cellSchur hG.1.1
  have ht := (homogeneous_top hw).2
  have hg := CornerGluing.pderiv_cellSchur_corner hG.1 j (hj.trans hm.symm)
  rw [← skewCellSchur_eq_corner hG.1.1,
    ← skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hG.1.1),
    interior_ribbon hG, cellSchur_empty, mul_one] at hg
  have he : (windowRename (cellSchur G)).coeff (Finsupp.single m 1) =
      (cellSchur G).coeff (Finsupp.single j 1) := by
    change (rename (fun i : ℕ+ => (i : ℕ)) (cellSchur G)).coeff _ = _
    rw [← hj, ← Finsupp.mapDomain_single, coeff_rename_mapDomain _ PNat.coe_injective]
  rw [he]
  have hs : IsSign (C ((cellSchur G).coeff (Finsupp.single j 1)) : Lambda) := by
    rw [← ht, hg]
    exact IsSign.neg_one.pow _
  exact hs.imp (fun h => C_injective ℕ+ ℚ (by simpa using h))
    (fun h => C_injective ℕ+ ℚ (by simpa using h))

/-- A nonzero long pencil proportional to the common component power identifies the actual
outer collar words and recovers their ribbon Schur function. -/
theorem probe_outer_collars_of_fine_pencil {E V : Diagram} (hV : Plan.IsRibbon V)
    {t m k : ℕ} (B : ProbeOutsideBoard E (t + 1)) (ht : 0 < t) (hm : 2 ≤ m)
    (hspanV : span V = m) (hk : 0 < k) (hspan : span E = k + m)
    (hdiag : ∀ i, 2 * m < (B.length i : ℕ))
    (hband : ∀ i : Fin t, B.entry i.succ i.castSucc = cellSchur V)
    {Q θ : ℚ} (hθ : 0 < θ) (hθQ : θ < Q) {c : ℚ} (hc : c ≠ 0)
    (hRay : pencil k Q θ (cellSchur E) = C c * cellSchur V ^ (t + 1)) :
    let S := probeLongStripCuts B
    let A := firstCuts S m
    A = lastCuts S k m ∧ A ⊆ Ioo 0 m ∧
      MvPolynomial.map (Int.castRingHom ℚ) (SkewRibbonCoarsenings.ribbon m A) = cellSchur V := by
  let S := probeLongStripCuts B
  let A := firstCuts S m
  let R := lastCuts S k m
  let U : Bool := decide (m ∈ S)
  let W : Bool := decide (k ∈ S)
  let g := cellSchur V
  let J := OutsideDeterminant.stripSchur CornerGluing.hh
    (S.image (fun s : ℕ => (s : ℤ))) 0 ((k + m : ℕ) : ℤ)
  have hbandlen (i : Fin t) : longSink B i.castSucc - longSource B i.succ = (m : ℤ) := by
    have he := band_length_of_schur hV.1 (hband i)
    rw [hspanV] at he
    exact he
  have hS : S ⊆ Ioo 0 (k + m) := hspan ▸ longStripCuts_valid B
  have hA : A ⊆ Ioo 0 m := inter_subset_right
  have hR : R ⊆ Ioo 0 m := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨hj1, hj2⟩ := mem_Ioo.mp (mem_inter.mp hj).2
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hcof := probe_pencil_full_entry B ht hk hbandlen hdiag hspan Q θ hband
  have hg0 : g ≠ 0 := (irreducible_cellSchur_connected hV.1).ne_zero
  have hsign (n : ℕ) : (-1 : Lambda) ^ n * (-1 : Lambda) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hstrip : pencil k Q θ J = (-1 : Lambda) ^ t * (C c * g) := by
    have hs0 : (-1 : Lambda) ^ t ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    apply mul_left_cancel₀ (mul_ne_zero hs0 (pow_ne_zero _ hg0))
    change (-1 : Lambda) ^ t * g ^ t * pencil k Q θ J =
      (-1 : Lambda) ^ t * g ^ t * ((-1 : Lambda) ^ t * (C c * g))
    rw [← hcof, hRay, pow_succ]
    calc
      _ = ((-1 : Lambda) ^ t * (-1 : Lambda) ^ t) * (C c * (g ^ t * g)) := by
        rw [hsign, one_mul]
      _ = _ := by ring
  have hw := OutsideHighRay.pencil_normalized_strip_eq_windowSum hk (by omega : 0 < m) Q θ hS
  change (-1 : MvPolynomial ℕ ℚ) ^ S.card * windowRename (pencil k Q θ J) =
    windowSum Q θ m A R U W at hw
  rw [hstrip, map_mul, map_mul, map_pow, map_neg, map_one, algHom_C, algebraMap_eq] at hw
  let c₁ : ℚ := (-1) ^ S.card * (-1) ^ t * c
  have hc₁ : c₁ ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hc
  have hpoly : windowSum Q θ m A R U W = C c₁ * windowRename g := by
    rw [← hw, show C c₁ = ((-1 : MvPolynomial ℕ ℚ) ^ S.card * (-1) ^ t) * C c by
      simp only [c₁, map_mul, map_pow, map_neg, map_one]]
    ring
  obtain ⟨hAR, d, hd, hAg⟩ := recognize_full_window hm hθ hθQ hA hR U W
    (integral_polynomial_cell_schur hV.1.1)
    (actual_ribbon_window_top_sign hV hspanV (by omega)) hc₁ hpoly
  let Z := OutsideDeterminant.stripSchur CornerGluing.hh
    (S.image (fun s : ℕ => (s : ℤ))) 0 (m : ℤ)
  have hA' : OutsideHighRay.sectionCuts S 0 m = A := by
    simp [OutsideHighRay.sectionCuts, A, firstCuts]
  have hZ := OutsideHighRay.windowRename_strip_eq_ribbonPoly S (c := 0) (r := m) (by omega)
  rw [hA', Nat.sub_zero, hAg] at hZ
  change windowRename Z = (-1 : MvPolynomial ℕ ℚ) ^ A.card *
    (C d * windowRename g) at hZ
  let ε : ℚ := (-1) ^ A.card * d
  have hε : ε ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hd
  have hZG : Z = ε • g := by
    apply MvPolynomial.rename_injective _ PNat.coe_injective
    change windowRename Z = windowRename (ε • g)
    rw [hZ, MvPolynomial.smul_eq_C_mul, map_mul, algHom_C, algebraMap_eq]
    simp [ε, map_mul, map_pow]
    ring
  obtain ⟨z, P, -, -, -, hP⟩ := OutsideDeterminant.stripSchur_eq_cellSchur
    (S.image (fun s : ℕ => (s : ℤ))) (c := 0) (r := (m : ℤ)) (by omega)
  have hSchurZ : SkewGluing.cellSchur P.cells = Z := by
    rw [skewCellSchur_eq_corner P.isSkew_cells, hP]
  have hfunc : Z = g := by
    calc
      Z = SkewMarkedFactor.primitive Z := by
        rw [← hSchurZ]
        simpa only [one_smul] using
          (primitive_cellSchur_scalar P.isSkew_cells (1 : ℚ) one_ne_zero).symm
      _ = g := by rw [hZG]; exact primitive_cellSchur_scalar hV.1.1 ε hε
  have hmono := probe_strip_eq_monic (S.image (fun s : ℕ => (s : ℤ)))
    (c := 0) (r := (m : ℤ)) (by omega)
  have hAcuts : (OutsideDeterminant.innerCuts (S.image (fun s : ℕ => (s : ℤ))) 0 (m : ℤ)).image
      (fun x => (x - 0).toNat) = A := by
    ext i
    simp only [OutsideDeterminant.innerCuts, A, firstCuts, mem_image, mem_filter, mem_inter,
      mem_Ioo]
    constructor
    · rintro ⟨x, ⟨⟨j, hj, rfl⟩, hl, hr⟩, hi⟩
      simp only [sub_zero, Int.toNat_natCast] at hi
      subst i
      exact ⟨hj, by omega, by omega⟩
    · rintro ⟨hi, hl, hr⟩
      exact ⟨i, ⟨⟨i, hi, rfl⟩, by omega, by omega⟩, by simp⟩
  change Z = (-1 : Lambda) ^ _ * probeMonicRibbon _ _ at hmono
  rw [hAcuts, sub_zero, Int.toNat_natCast, probeMonicRibbon, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul] at hmono
  have he : Z = map (Int.castRingHom ℚ) (SkewRibbonCoarsenings.ribbon m A) := by
    simpa only [neg_one_sq, one_pow, one_mul] using hmono
  exact ⟨hAR, hA, he.symm.trans hfunc⟩

/-- The ordinary long ray identifies the actual outer collar words and recovers their
ribbon Schur function. -/
theorem probe_outer_collars_of_fine_long_ray {E V : Diagram} (hV : Plan.IsRibbon V)
    {t m k : ℕ} (B : ProbeOutsideBoard E (t + 1)) (ht : 0 < t) (hm : 2 ≤ m)
    (hspanV : span V = m) (hk : 0 < k) (hspan : span E = k + m)
    (hdiag : ∀ i, 2 * m < (B.length i : ℕ))
    (hband : ∀ i : Fin t, B.entry i.succ i.castSucc = cellSchur V)
    {η : MarkedInner} (hθ : 0 < ordinaryProbePhase η)
    (hθQ : ordinaryProbePhase η < 2 * η.period)
    {c : ℚ} (hc : c ≠ 0)
    (hRay : ordinaryProbeSectionOp η k (cellSchur E) = C c * cellSchur V ^ (t + 1)) :
    let S := probeLongStripCuts B
    let A := firstCuts S m
    A = lastCuts S k m ∧ A ⊆ Ioo 0 m ∧
      MvPolynomial.map (Int.castRingHom ℚ) (SkewRibbonCoarsenings.ribbon m A) = cellSchur V :=
  probe_outer_collars_of_fine_pencil hV B ht hm hspanV hk hspan hdiag hband
    (by exact_mod_cast hθ : 0 < (ordinaryProbePhase η : ℚ))
    (by exact_mod_cast hθQ : (ordinaryProbePhase η : ℚ) < ((2 * η.period : ℤ) : ℚ))
    hc ((ordinaryProbeSectionOp_eq_pencil η hk _).symm.trans hRay)

/-- At the actual source board's full shift, the remaining one-cell window contributes a
nonzero scalar. The diagonal bounds are the positive source section grid with `b ≥ 2`. -/
theorem probe_source_long_ray_of_board {D : Diagram} (ω : MarkedInner) {t s : ℕ}
    (B : ProbeOutsideBoard D (t + 1)) (ht : 0 < t) (hs : 0 < s)
    (hspan : span D = s + 1) (hdiag : ∀ i, 2 < (B.length i : ℕ))
    (hband : ∀ i : Fin t, B.entry i.succ i.castSucc = X 1)
    (hθ : 0 < ordinaryProbePhase ω) (hθQ : ordinaryProbePhase ω < 2 * ω.period) :
    ∃ c : ℚ, c ≠ 0 ∧ ordinaryProbeSectionOp ω s (cellSchur D) = C c * X 1 ^ (t + 1) := by
  let Q : ℚ := ((2 * ω.period : ℤ) : ℚ)
  let θ : ℚ := ordinaryProbePhase ω
  let S := probeLongStripCuts B
  let u : Bool := decide (1 ∈ S)
  let v : Bool := decide (s ∈ S)
  have hS : S ⊆ Ioo 0 (s + 1) := hspan ▸ longStripCuts_valid B
  have hb (i : Fin t) : longSink B i.castSucc - longSource B i.succ = (1 : ℤ) := by
    have he : OutsideDeterminant.stripSchur CornerGluing.hh
        (OutsideDeterminant.xiSet B.profile ∩ OutsideDeterminant.zetaSet B.profile)
        (longSource B i.succ) (longSink B i.castSucc) = cellSchur ({(0, 0)} : Diagram) := by
      change B.entry i.succ i.castSucc = _
      simpa only [cellSchur_singleton] using hband i
    have hlen := band_length_of_schur (isConnectedSkew_singleton (0, 0)) he
    simpa [span, contents, content] using hlen
  have hd (i : Fin (t + 1)) : 2 * 1 < (B.length i : ℕ) := hdiag i
  have hcof := probe_pencil_full_entry B ht hs hb hd hspan Q θ hband
  have hcutL : firstCuts S 1 = ∅ := by
    ext x
    simp only [firstCuts, mem_inter, mem_Ioo, notMem_empty, iff_false, not_and]
    omega
  have hcutR : lastCuts S s 1 = ∅ := by
    ext x
    simp only [lastCuts, mem_image, mem_inter, mem_Ioo, notMem_empty, iff_false]
    rintro ⟨j, ⟨-, h1, h2⟩, -⟩
    omega
  let q0 : ℚ := Q + (1 - (u.toNat : ℚ) - v.toNat) * θ
  have hθp : 0 < θ := by dsimp only [θ]; exact_mod_cast hθ
  have hθq : θ < Q := by dsimp only [θ, Q]; exact_mod_cast hθQ
  have hq0 : q0 ≠ 0 := by
    simpa only [Nat.cast_one, one_mul] using
      (positive_window_top hθp hθq (m := 1) Nat.zero_lt_one u v).ne'
  let J := OutsideDeterminant.stripSchur CornerGluing.hh
    (S.image (fun s : ℕ => (s : ℤ))) 0 ((s + 1 : ℕ) : ℤ)
  have hwin := OutsideHighRay.pencil_normalized_strip_eq_windowSum hs Nat.zero_lt_one Q θ hS
  change (-1 : MvPolynomial ℕ ℚ) ^ S.card * windowRename (pencil s Q θ J) =
    windowSum Q θ 1 (firstCuts S 1) (lastCuts S s 1) u v at hwin
  rw [hcutL, hcutR, windowSum_self Q θ Nat.zero_lt_one (empty_subset _) u v] at hwin
  have hrow : ribbonPoly (R := ℚ) 1 ∅ = X 1 := by
    simp [ribbonPoly, chainProd_pair (Nat.zero_le 1), SkewPeriodComparison.hh]
  rw [hrow, MvPolynomial.smul_eq_C_mul] at hwin
  have he : windowRename (pencil s Q θ J) =
      (-1 : MvPolynomial ℕ ℚ) ^ S.card * (C q0 * X 1) := by
    have hsq : (-1 : MvPolynomial ℕ ℚ) ^ S.card * (-1) ^ S.card = 1 := by
      rw [← mul_pow]
      norm_num
    simp only [Nat.cast_one, one_mul] at hwin
    change (-1 : MvPolynomial ℕ ℚ) ^ S.card * windowRename (pencil s Q θ J) =
      C q0 * X 1 at hwin
    rw [← hwin, ← mul_assoc, hsq, one_mul]
  have hj : pencil s Q θ J = (-1 : Lambda) ^ S.card * (C q0 * X 1) := by
    apply MvPolynomial.rename_injective _ PNat.coe_injective
    change windowRename (pencil s Q θ J) = windowRename ((-1 : Lambda) ^ S.card * (C q0 * X 1))
    rw [he]
    simp [windowRename]
  let c : ℚ := ((-1) ^ (t + S.card)) * q0
  refine ⟨c, mul_ne_zero (pow_ne_zero _ (by norm_num)) hq0, ?_⟩
  rw [ordinaryProbeSectionOp_eq_pencil ω hs]
  change pencil s Q θ (cellSchur D) = _
  rw [hcof]
  change (-1 : Lambda) ^ t * X 1 ^ t * pencil s Q θ J = _
  rw [hj, pow_succ]
  dsimp only [c]
  rw [map_mul, map_pow, map_neg, map_one, pow_add]
  ring

private lemma sum_diagonal_lengths {D : Diagram} {t m : ℕ}
    (B : ProbeOutsideBoard D (t + 1))
    (hband : ∀ i : Fin t, longSink B i.castSucc - longSource B i.succ = (m : ℤ)) :
    (∑ i : Fin (t + 1), (B.length i : ℕ)) = span D + t * m := by
  have hd (i : Fin (t + 1)) : (B.length i : ℤ) = longSink B i - longSource B i := B.length_eq i
  have hdZ : (∑ i : Fin (t + 1), (B.length i : ℤ)) = (span D : ℤ) + (t : ℤ) * m := by
    simp_rw [hd]
    rw [sum_sub_distrib, Fin.sum_univ_castSucc (longSink B), Fin.sum_univ_succ (longSource B),
      longSink_last, longSource_zero, zero_add]
    have hsum : (∑ i : Fin t, (longSink B i.castSucc - longSource B i.succ)) =
        ∑ _i : Fin t, (m : ℤ) := sum_congr rfl (fun i _ => hband i)
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  exact_mod_cast hdZ

private lemma span_of_diagonal_grid {D : Diagram} {t m a : ℕ}
    (B : ProbeOutsideBoard D (t + 1)) (k : Fin (t + 1) → ℕ)
    (hband : ∀ i : Fin t, longSink B i.castSucc - longSource B i.succ = (m : ℤ))
    (hgrid : ∀ i, (B.length i : ℕ) = m + a * k i) :
    span D = a * (∑ i, k i) + m := by
  have hn := sum_diagonal_lengths B hband
  simp_rw [hgrid] at hn
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hn
  change (t + 1) * m + a * (∑ i, k i) = span D + t * m at hn
  rw [Nat.add_mul, one_mul] at hn
  omega

private lemma first_collar_eq_board {D : Diagram} {t m : ℕ}
    (B : ProbeOutsideBoard D (t + 1)) (hm : m ≤ (B.length 0 : ℕ)) :
    B.cuts 0 ∩ Ioo 0 m = firstCuts (probeLongStripCuts B) m := by
  rw [B.cuts_eq 0]
  change (OutsideDeterminant.innerCuts _ (longSource B 0) (longSink B 0)).image
    (fun x => (x - longSource B 0).toNat) ∩ _ = _
  have hw := B.length_eq (0 : Fin (t + 1))
  change (B.length 0 : ℤ) = longSink B 0 - longSource B 0 at hw
  rw [longSource_zero] at hw ⊢
  ext x
  simp only [OutsideDeterminant.innerCuts, firstCuts, probeLongStripCuts, mem_inter, mem_Ioo,
    mem_image, mem_filter, sub_zero]
  constructor
  · rintro ⟨⟨j, ⟨hj, -, -⟩, rfl⟩, hx, hxm⟩
    exact ⟨⟨j, hj, rfl⟩, hx, hxm⟩
  · rintro ⟨⟨j, hj, rfl⟩, hx, hxm⟩
    exact ⟨⟨j, ⟨hj, by omega, by omega⟩, rfl⟩, hx, hxm⟩

private lemma last_collar_eq_board {D : Diagram} {t k a m : ℕ}
    (B : ProbeOutsideBoard D (t + 1)) (hspan : span D = k + m)
    (hlen : (B.length (Fin.last t) : ℕ) = a + m) :
    B.cuts (Fin.last t) ∩ Ioo a (a + m) =
      (lastCuts (probeLongStripCuts B) k m).image (a + ·) := by
  let u := longSource B (Fin.last t)
  have hL := B.length_eq (Fin.last t)
  change (B.length (Fin.last t) : ℤ) = longSink B (Fin.last t) - u at hL
  rw [longSink_last B, hspan] at hL
  have hpos : 0 ≤ u := by
    have h := (longSource_mono B).monotone (Fin.zero_le (Fin.last t))
    rw [longSource_zero] at h
    exact h
  have hu : u + a = k := by omega
  rw [B.cuts_eq (Fin.last t)]
  change (OutsideDeterminant.innerCuts _ u (longSink B (Fin.last t))).image
    (fun x => (x - u).toNat) ∩ _ = _
  rw [longSink_last B, hspan]
  ext x
  simp only [OutsideDeterminant.innerCuts, lastCuts, probeLongStripCuts, mem_inter, mem_Ioo,
    mem_image, mem_filter]
  constructor
  · rintro ⟨⟨j, ⟨hj, hju, hjt⟩, rfl⟩, h1, h2⟩
    refine ⟨j.toNat - k, ⟨j.toNat, ⟨⟨j, hj, rfl⟩, by omega, by omega⟩, rfl⟩, by omega⟩
  · rintro ⟨x, ⟨y, ⟨⟨j, hj, hy⟩, hy1, hy2⟩, rfl⟩, rfl⟩
    refine ⟨⟨j, ⟨hj, by omega, by omega⟩, by omega⟩, by omega, by omega⟩

/-- The ordered section grids from the actual ordinary charts determine the two full shifts.
The inherited ribbon and the parent equality determine a common outer collar word `R`.
Its literal identifications apply to the first and last diagonal responses in the two-minimal
case, exactly in the orientation used by `probe_responses_and_endpoint_words`. -/
theorem probe_long_collars_of_section_grids {ω η : MarkedInner} (hω : ω.IsLegal)
    (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {D E V : Diagram} (hV : Plan.IsRibbon V) {t m a b K : ℕ}
    (ht : 0 < t) (hm : 2 ≤ m) (hmV : span V = m) (hma : m < a) (hb : 2 ≤ b)
    (hperiod : b * ω.period.toNat = a * η.period.toNat)
    (Bw : ProbeOutsideBoard D (t + 1)) (Be : ProbeOutsideBoard E (t + 1))
    (kw ke : Fin (t + 1) → ℕ) (hw : ∀ i, 0 < kw i) (he : ∀ i, 0 < ke i)
    (hKw : (∑ i, kw i) = K) (hKe : (∑ i, ke i) = K)
    (hGw : ∀ i, (Bw.length i : ℕ) = 1 + b * kw i)
    (hGe : ∀ i, (Be.length i : ℕ) = m + a * ke i)
    (hBw : ∀ i : Fin t, Bw.entry i.succ i.castSucc = X 1)
    (hBe : ∀ i : Fin t, Be.entry i.succ i.castSucc = cellSchur V)
    (hcount : (CornerGluing.edgeComponents (CornerGluing.diagramInterior E)).card = t)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior E),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose E))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hwθ : 0 < ordinaryProbePhase ω) (hwQ : ordinaryProbePhase ω < 2 * ω.period)
    (heθ : 0 < ordinaryProbePhase η) (heQ : ordinaryProbePhase η < 2 * η.period) :
    ∃ R : Finset ℕ, R ⊆ Ioo 0 m ∧
      MvPolynomial.map (Int.castRingHom ℚ) (SkewRibbonCoarsenings.ribbon m R) = cellSchur V ∧
      R = firstCuts (probeLongStripCuts Be) m ∧ R = lastCuts (probeLongStripCuts Be) (a * K) m ∧
      ((Be.length 0 : ℕ) = a + m → Be.cuts 0 ∩ Ioo 0 m = R) ∧
      ((Be.length (Fin.last t) : ℕ) = a + m →
        Be.cuts (Fin.last t) ∩ Ioo a (a + m) = R.image (a + ·)) := by
  have hBwlen (i : Fin t) : longSink Bw i.castSucc - longSource Bw i.succ = (1 : ℤ) := by
    have h0 : OutsideDeterminant.stripSchur CornerGluing.hh
        (OutsideDeterminant.xiSet Bw.profile ∩ OutsideDeterminant.zetaSet Bw.profile)
        (longSource Bw i.succ) (longSink Bw i.castSucc) = cellSchur ({(0, 0)} : Diagram) := by
      change Bw.entry i.succ i.castSucc = _
      simpa only [cellSchur_singleton] using hBw i
    simpa [span, contents, content] using band_length_of_schur (isConnectedSkew_singleton (0, 0)) h0
  have hBelen (i : Fin t) : longSink Be i.castSucc - longSource Be i.succ = (m : ℤ) := by
    have h := band_length_of_schur hV.1 (hBe i)
    rw [hmV] at h
    exact h
  have hDspan := span_of_diagonal_grid Bw kw hBwlen hGw
  have hEspan := span_of_diagonal_grid Be ke hBelen hGe
  rw [hKw] at hDspan
  rw [hKe] at hEspan
  have hK : 0 < K := by
    rw [← hKw]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_univ _, hw 0⟩
  have hs : 0 < b * K := Nat.mul_pos (by omega) hK
  have hk : 0 < a * K := Nat.mul_pos (by omega) hK
  have hDw (i : Fin (t + 1)) : 2 < (Bw.length i : ℕ) := by
    rw [hGw]
    have := hw i
    nlinarith
  have hEe (i : Fin (t + 1)) : 2 * m < (Be.length i : ℕ) := by
    rw [hGe]
    have := he i
    nlinarith
  have hshift : (b * K) * ω.period.toNat = (a * K) * η.period.toNat := by
    calc
      _ = K * (b * ω.period.toNat) := by ring
      _ = K * (a * η.period.toNat) := by rw [hperiod]
      _ = _ := by ring
  have hcard : E.card = a * K + (t + 1) * m := by
    have hi := CornerGluing.card_eq_span_add_interior Be.connected.1
    change E.card = span E + (CornerGluing.diagramInterior E).card at hi
    rw [hi, hEspan, CornerGluing.card_eq_sum_edgeComponents]
    have hh : ∑ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior E),
        Z.card = t * m := by
      rw [show (∑ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior E), Z.card) =
        ∑ _Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior E), m by
          refine sum_congr rfl fun Z hZ => ?_
          obtain ⟨hz, hf⟩ := hcomp Z hZ
          rw [hz.2, span_eq_of_cellSchur_eq hz.1 hV.1 hf, hmV],
        sum_const, hcount, nsmul_eq_mul]
      rfl
    rw [hh]
    ring
  obtain ⟨c, hc, hsrc⟩ := probe_source_long_ray_of_board ω Bw ht hs hDspan hDw hBw hwθ hwQ
  obtain ⟨c', hc', hfin⟩ := probe_fine_long_ray hω hη hoω hoη Bw.connected Be.connected hV hmV
    hs hk hshift hcard hparent hinner hc hsrc
  obtain ⟨hwords, hr, hfun⟩ := probe_outer_collars_of_fine_long_ray hV Be ht hm hmV hk hEspan
    hEe hBe heθ heQ hc' hfin
  refine ⟨_, hr, hfun, rfl, hwords, ?_, ?_⟩
  · intro hlen
    exact first_collar_eq_board Be (by omega)
  · intro hlen
    rw [last_collar_eq_board Be hEspan hlen, ← hwords]

end SkewPeriodComparison
