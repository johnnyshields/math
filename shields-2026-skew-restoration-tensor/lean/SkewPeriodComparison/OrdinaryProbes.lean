-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OrdinaryProbes.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OrdinaryProbes.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OrdinaryProbes.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ProbeNormalizedIntegrality
import SkewPeriodComparison.ProbeLongRayCollars
import SkewPeriodComparison.ProbeResponseAssembly
import SkewPeriodComparison.ProbeSingleEnd
import SkewPeriodComparison.ProbeGaugeTransport

/-!
# Smaller ordinary probes

The source and fine quotients, section grids, and ribbon outputs of `thm:ordinary-probes`
are assembled from the actual charts.
-/

noncomputable section

namespace SkewPeriodComparison.OrdinaryProbes

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization ProbeCompositeFinish ProbeNormalizedIntegrality

private abbrev NatPoly := MvPolynomial ℕ ℚ

private def unrename : NatPoly →ₐ[ℚ] Lambda :=
  aeval fun j : ℕ => if h : 0 < j then X ⟨j, h⟩ else 0

private lemma unrename_rename (P : Lambda) : unrename (windowRename P) = P := by
  have he : unrename.comp windowRename = AlgHom.id ℚ Lambda := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, windowRename, rename_X, unrename, aeval_X,
      j.pos, dite_true]
    rfl
  exact congrArg (fun f : Lambda →ₐ[ℚ] Lambda => f P) he

private lemma ignoreZero_hh (k : ℤ) :
    windowRename (unrename (SkewPeriodComparison.hh k)) = SkewPeriodComparison.hh k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp [SkewPeriodComparison.hh, h]
  · simp
  · have hp : 0 < k.toNat := by omega
    simp [SkewPeriodComparison.hh, h.not_gt, h.ne', unrename, windowRename, hp]
    exact rename_X _ _

private lemma ignoreZero_ribbon (N : ℕ) (S : Finset ℕ) :
    windowRename (unrename (ribbonPoly N S)) = ribbonPoly N S := by
  simp [ribbonPoly, chainProd, map_sum, map_prod, ignoreZero_hh]

private lemma ignoreZero_window (Q θ : ℚ) (N : ℕ) (A Cw : Finset ℕ) (U V : Bool) :
    windowRename (unrename (windowSum Q θ N A Cw U V)) = windowSum Q θ N A Cw U V := by
  simp only [windowSum, map_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  split_ifs <;> simp [ignoreZero_hh, ignoreZero_ribbon]

private lemma ignoreZero_corrected (B : BandLattice) (S : Finset ℕ) (Q θ : ℚ) :
    windowRename (unrename (B.correctedWindow S Q θ)) = B.correctedWindow S Q θ := by
  unfold BandLattice.correctedWindow
  split_ifs <;> simp [ignoreZero_window, ignoreZero_ribbon, map_smul]

private lemma firstCuts_valid (S : Finset ℕ) (N : ℕ) : firstCuts S N ⊆ Ioo 0 N := inter_subset_right

private lemma lastCuts_valid (S : Finset ℕ) (L N : ℕ) : lastCuts S L N ⊆ Ioo 0 N := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨h₁, h₂⟩ := mem_Ioo.mp (mem_inter.mp hy).2
  exact mem_Ioo.mpr ⟨by omega, by omega⟩

private lemma ribbon_linear_top {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : S ⊆ Ioo 0 N) :
    (ribbonPoly (R := ℚ) N S).coeff (Finsupp.single N 1) = 1 := by
  let j : ℕ+ := ⟨N, hN⟩
  rw [ribbonPoly_eq_rename_probeMonicRibbon hN hS]
  change (rename (fun k : ℕ+ => (k : ℕ)) (probeMonicRibbon N S)).coeff
    (Finsupp.single (j : ℕ) 1) = 1
  rw [← Finsupp.mapDomain_single (f := fun k : ℕ+ => (k : ℕ)),
    coeff_rename_mapDomain _ PNat.coe_injective]
  exact probe_monic_ribbon_top j hS

private lemma correctedWindow_top_pos (B : BandLattice) (S : Finset ℕ) {Q θ : ℚ}
    (hθ : 0 < θ) (hθQ : θ < Q) (hEnds : EndWords B S) :
    0 < (B.correctedWindow S Q θ).coeff (Finsupp.single (B.a + B.m) 1) := by
  let N := B.a + B.m
  let A := firstCuts S N
  let Cw := lastCuts S B.shift N
  let U := decide (N ∈ S)
  let V := decide (B.shift ∈ S)
  let e := decide (B.a ∈ Cw)
  let u := decide (B.m ∈ A)
  let W := windowSum Q θ N A Cw U V
  let i := Finsupp.single N (1 : ℕ)
  have hm := B.m_pos
  have hma := B.spacing
  have ha : 0 < B.a := hm.trans hma
  have hN : 0 < N := by omega
  have hA : A ⊆ Ioo 0 N := firstCuts_valid S N
  have hC : Cw ⊆ Ioo 0 N := lastCuts_valid S B.shift N
  have hTop : W.coeff i = (N : ℚ) * Q + (1 - (U.toNat : ℚ) - V.toNat) * θ :=
    window_top Q θ hN hA hC U V
  have hTA : (ribbonPoly (R := ℚ) N A).coeff i = 1 := ribbon_linear_top hN hA
  have hTC : (ribbonPoly (R := ℚ) N Cw).coeff i = 1 := ribbon_linear_top hN hC
  have hma' : (B.m : ℚ) + 1 ≤ B.a := by exact_mod_cast hma
  have ha' : (1 : ℚ) ≤ B.a := by exact_mod_cast ha
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  have hQ := hθ.trans hθQ
  have hab := mul_le_mul_of_nonneg_right hma' hQ.le
  have haa := mul_le_mul_of_nonneg_right ha' hQ.le
  have hnn := mul_le_mul_of_nonneg_right hN' hQ.le
  change 0 < (W -
    (if B.k 0 = 1 then ((B.m : ℚ) * Q + (1 - (e.toNat : ℚ)) * θ) • ribbonPoly N A else 0) -
    (if B.k B.t = 1 then ((B.m : ℚ) * Q + (1 - (u.toNat : ℚ)) * θ) • ribbonPoly N Cw else 0)).coeff i
  by_cases hf : B.k 0 = 1 <;> by_cases hl : B.k B.t = 1
  · have hU : U = false := by simp [U, N, (hEnds.first hf).1]
    have hV : V = false := by simp [V, (hEnds.last hl).1]
    simp only [hf, hl, ite_true, coeff_sub, coeff_smul, smul_eq_mul, hTop, hTA, hTC,
      hU, hV, mul_one, N, Nat.cast_add]
    cases e <;> cases u <;> norm_num <;> nlinarith
  · have hU : U = false := by simp [U, N, (hEnds.first hf).1]
    simp only [hf, hl, ite_true, ite_false, sub_zero, coeff_sub, coeff_smul, smul_eq_mul,
      hTop, hTA, hU, mul_one, N, Nat.cast_add]
    cases e <;> cases V <;> norm_num <;> nlinarith
  · have hV : V = false := by simp [V, (hEnds.last hl).1]
    simp only [hf, hl, ite_true, ite_false, sub_zero, coeff_sub, coeff_smul, smul_eq_mul,
      hTop, hTC, hV, mul_one, N, Nat.cast_add]
    cases u <;> cases U <;> norm_num <;> nlinarith
  · simp only [hf, hl, ite_false, sub_zero, hTop]
    cases U <;> cases V <;> norm_num <;> linarith

private theorem source_quotient_of_actual_grid {D : Diagram} (ω : MarkedInner)
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (hm : B.m = 1) (hband : ∀ i : Fin B.t, P.entry i.succ i.castSucc = X 1)
    (hθ : 0 < (ordinaryProbePhase ω : ℚ)) (hθQ : (ordinaryProbePhase ω : ℚ) < probeQ ω) :
    ∃ R : Lambda, ordinaryProbeSectionOp ω B.shift (cellSchur D) = X 1 ^ B.t * R ∧
      R.coeff (Finsupp.single (⟨B.a + 1, Nat.succ_pos _⟩ : ℕ+) 1) ≠ 0 := by
  let W := B.correctedWindow (stripCuts P) (probeQ ω) (ordinaryProbePhase ω : ℚ)
  let e : Lambda := (-1) ^ P.rows
  let R := e * unrename W
  let j : ℕ+ := ⟨B.a + 1, Nat.succ_pos _⟩
  let Dp := ordinaryProbeSectionOp ω B.shift (cellSchur D)
  have hEnds := sourceEndWords hH hG hm
  obtain ⟨hf, hl⟩ := hEnds.complements (probeQ ω) (ordinaryProbePhase ω : ℚ)
  have h := correctedRay_of_actual_board B P hH hG (X 1) hband ω hf hl
  change (-1 : NatPoly) ^ P.rows * windowRename Dp = (windowRename (X (1 : ℕ+))) ^ B.t * W at h
  have he : e * e = 1 := by dsimp [e]; rw [← mul_pow]; norm_num
  have hs : e * Dp = X 1 ^ B.t * unrename W := by
    have h' := congrArg unrename h
    simpa only [map_mul, map_pow, map_neg, map_one, unrename_rename] using h'
  have hQ : Dp = X 1 ^ B.t * R := by
    dsimp [R]
    calc
      _ = e * (e * Dp) := by rw [← mul_assoc, he, one_mul]
      _ = _ := by rw [hs]; ring
  have hR : windowRename R = (-1 : NatPoly) ^ P.rows * W := by
    simp only [R, e, map_mul, map_pow, map_neg, map_one]
    exact congrArg (fun X => (-1 : NatPoly) ^ P.rows * X) (ignoreZero_corrected B (stripCuts P) _ _)
  have ht : 0 < W.coeff (Finsupp.single (j : ℕ) 1) := by
    simpa [W, j, hm] using correctedWindow_top_pos B (stripCuts P) hθ hθQ hEnds
  have hc : (windowRename R).coeff (Finsupp.single (j : ℕ) 1) = R.coeff (Finsupp.single j 1) := by
    unfold windowRename
    rw [← Finsupp.mapDomain_single (f := fun k : ℕ+ => (k : ℕ)),
      coeff_rename_mapDomain _ PNat.coe_injective]
  refine ⟨R, hQ, ?_⟩
  change R.coeff (Finsupp.single j 1) ≠ 0
  rw [← hc, hR, show ((-1 : NatPoly) ^ P.rows) = C ((-1 : ℚ) ^ P.rows) by simp, coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ht.ne'

private lemma prime_pow_cancel {f A : Lambda} (hf : Prime f) (hA : ¬ f ∣ A) :
    ∀ {t : ℕ} {B : Lambda}, f ^ t ∣ A * B → f ^ t ∣ B := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro B h
    obtain ⟨V, rfl⟩ := (hf.dvd_or_dvd ((dvd_pow_self f (Nat.succ_ne_zero t)).trans h)).resolve_left hA
    rw [pow_succ', mul_left_comm A f] at h
    rw [pow_succ', mul_dvd_mul_iff_left hf.ne_zero]
    exact ih ((mul_dvd_mul_iff_left hf.ne_zero).mp h)

private theorem inherited_data {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V : Diagram} (hV : Plan.IsRibbon V) (hinner : cellSchur (η.compose V) = cellSchur ω.E) :
    span ω.E = ω.period.toNat + ω.width ∧
      span ω.E = span V * η.period.toNat + η.width ∧
      compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E := by
  have hs := hω.1.span_eq
  have hp := Int.toNat_of_nonneg hω.period_pos.le
  rw [← hp] at hs
  have hspan := span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV.1) hω.1.1 hinner
  have h := MarkedInner.span_compose hV.1 hη
  rw [hspan, ← Int.toNat_of_nonneg hη.period_pos.le] at h
  exact ⟨by exact_mod_cast hs, by exact_mod_cast h,
    by rw [compositionMap_cellSchur hη hV.1, hinner]⟩

private theorem fine_quotient_of_actual_parent {ω η : MarkedInner} (hω : ω.IsLegal)
    (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {D Y V : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y) (hV : Plan.IsRibbon V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {s k t : ℕ} (hs : 0 < s) (hk : 0 < k) (hℓ : s * ω.period.toNat = k * η.period.toNat)
    {R : Lambda} (hR0 : R ≠ 0)
    (hR : ordinaryProbeSectionOp ω s (cellSchur D) = X 1 ^ t * R) :
    ∃ T : Lambda, T ≠ 0 ∧ ordinaryProbeSectionOp η k (cellSchur Y) = cellSchur V ^ t * T := by
  let f := cellSchur ω.E
  let g := cellSchur V
  let F := ordinaryProbeSectionOp η k (cellSchur Y)
  let A := fullNormalizer ω D * ooChi η ^ k
  let B := fullNormalizer η Y * ooChi ω ^ s
  let L : ℕ+ := ⟨span ω.E, Finset.card_pos.mpr (hω.1.1.2.1.image content)⟩
  have hf : Prime f := (irreducible_cellSchur_connected hω.1.1).prime
  have hωχ := weightedCov_ordinary hω hoω
  have hηχ := weightedCov_ordinary hη hoη
  obtain ⟨hLω, hLη, hΦg⟩ := inherited_data hω hη hV hinner
  have hωL : ω.period.toNat ≤ (L : ℕ) := by
    change ω.period.toNat ≤ span ω.E
    rw [hLω]
    exact Nat.le_add_right _ _
  have hηL : η.period.toNat ≤ (L : ℕ) := by
    have hVpos : 0 < span V := Finset.card_pos.mpr (hV.1.2.1.image content)
    have h := Nat.le_mul_of_pos_left η.period.toNat hVpos
    change η.period.toNat ≤ span ω.E
    rw [hLη]
    exact h.trans (Nat.le_add_right _ _)
  have hlo {d : ℕ} {P : Lambda} (hd : d ≤ (L : ℕ)) (hP : IsBelow d P) : IsBelow (L : ℕ) P :=
    supported_mono (fun _ (h : _ < d) => h.trans_le hd) hP
  have hAl : IsBelow (L : ℕ) A :=
    (hlo hωL (fullNormalizer_mem_supported hω D)).mul ((hlo hηL (hηχ.mem_supported hη)).pow k)
  have hA0 : A ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hω D)
    (pow_ne_zero _ (hηχ.ne_zero hη))
  have hB0 : B ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hη Y)
    (pow_ne_zero _ (hωχ.ne_zero hω))
  have hnot : ¬ f ∣ A := by
    rintro ⟨U, hu⟩
    have hU0 : U ≠ 0 := fun h => hA0 (by simp [hu, h])
    have hdeg := degreeOf_zero_of_supported hAl (k := L) (lt_irrefl (L : ℕ))
    rw [hu, degreeOf_mul_eq hf.ne_zero hU0, degreeOf_cellSchur_span hω.1.1 L rfl] at hdeg
    omega
  have hωp := ordinary_parentShift_eq hω hoω hD hs
  have hηp := ordinary_parentShift_eq hη hoη hY hk
  rw [hR, map_mul, map_pow, compositionMap_X_one] at hωp
  rw [← hℓ, ← hPar] at hηp
  have hcross : A * compositionMap η F = B * (f ^ t * compositionMap ω R) := by
    change fullNormalizer ω D * ooChi η ^ k * compositionMap η F = _
    calc
      _ = fullNormalizer ω D * (ooChi η ^ k * compositionMap η F) := by ring
      _ = fullNormalizer ω D * (fullNormalizer η Y *
          parentShift (s * ω.period.toNat) (cellSchur (ω.compose D))) := by rw [hηp]
      _ = fullNormalizer η Y * (fullNormalizer ω D *
          parentShift (s * ω.period.toNat) (cellSchur (ω.compose D))) := by ring
      _ = _ := by
        rw [hωp]
        dsimp only [B, f]
        ring
  have hdiv : f ^ t ∣ compositionMap η F := by
    apply prime_pow_cancel hf hnot
    rw [hcross]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨T, hT⟩ := (pow_dvd_compositionMap_iff hη
    (SkewRibbonPeriod.fullNormalizer_ne_zero hη V) (fullNormalizer_mem_supported hη V) hΦg t).mp hdiv
  refine ⟨T, ?_, hT⟩
  intro hz
  have hR' : compositionMap ω R ≠ 0 :=
    fun h => hR0 (compositionMap_injective hω (h.trans (map_zero _).symm))
  have h' : F = 0 := by simp [hT, hz]
  rw [h', map_zero, mul_zero] at hcross
  exact mul_ne_zero hB0 (mul_ne_zero (pow_ne_zero _ hf.ne_zero) hR') hcross.symm

private theorem quotient_weight {ω : MarkedInner} {D : Diagram} (hD : IsSkew D)
    {G R : Lambda} {s n w : ℕ} (hs : 0 < s) (hG0 : G ≠ 0) (hR0 : R ≠ 0)
    (hG : IsWeightedHomogeneous degWeight G w)
    (hR : ordinaryProbeSectionOp ω s (cellSchur D) = G * R)
    (hcard : D.card - s = w + n) :
    IsWeightedHomogeneous degWeight R n := by
  have he := (mixedOp_homogeneous (probeQ ω) (ordinaryProbePhase ω : ℚ) hs
    (isWeightedHomogeneous_cellSchur hD)).1
  change IsWeightedHomogeneous degWeight (ordinaryProbeSectionOp ω s (cellSchur D)) _ at he
  rw [hR, hcard] at he
  obtain ⟨j, hj⟩ := exists_isWeightedHomogeneous_of_mul hR0 hG0 (by rwa [mul_comm])
  have hjn : j = n := Nat.add_left_cancel
    (IsWeightedHomogeneous.inj_right (mul_ne_zero hG0 hR0) (hG.mul hj) he)
  simpa only [hjn] using hj

private def boardLattice (t a m : ℕ) (ht : 0 < t) (hm : 0 < m) (hma : m < a)
    (k : Fin (t + 1) → ℕ) (hk : ∀ i, 0 < k i) : BandLattice where
  t := t
  a := a
  m := m
  k i := if hi : i < t + 1 then k ⟨i, hi⟩ else 1
  t_pos := ht
  m_pos := hm
  spacing := hma
  k_pos i := by
    split_ifs
    · exact hk _
    · decide

private lemma boardLattice_k {t a m : ℕ} {ht : 0 < t} {hm : 0 < m} {hma : m < a}
    {k : Fin (t + 1) → ℕ} {hk : ∀ i, 0 < k i} (i : Fin (t + 1)) :
    (boardLattice t a m ht hm hma k hk).k i = k i := by
  change (if h : (i : ℕ) < t + 1 then k ⟨i, h⟩ else 1) = k i
  rw [dite_eq_left i.isLt]

private lemma boardLattice_total {t a m K : ℕ} {ht : 0 < t} {hm : 0 < m} {hma : m < a}
    {k : Fin (t + 1) → ℕ} {hk : ∀ i, 0 < k i} (hK : (∑ i, k i) = K) :
    ∑ i ∈ range (t + 1), (boardLattice t a m ht hm hma k hk).k i = K := by
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [boardLattice_k] using hK

private lemma board_span {D : Diagram} (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P) :
    span D = B.span := by
  have he : (B.span : ℤ) ∈ OutsideDeterminant.xiSet P.profile \
      OutsideDeterminant.zetaSet P.profile := by
    have h := orderEmbOfFin_mem _ P.sink_count (Fin.last B.t)
    change outsideSink P (Fin.last B.t) ∈ _ at h
    rw [(hG.positions hH).2] at h
    exact h
  have hx : P.profile.xi 0 = (B.span : ℤ) := by
    rcases (OutsideDeterminant.mem_sinks hH _).mp he with hx | hx
    · exact hx.symm
    have hEnd : P.profile.xi 0 ∈ OutsideDeterminant.xiSet P.profile \
        OutsideDeterminant.zetaSet P.profile :=
      (OutsideDeterminant.mem_sinks hH _).mpr (Or.inl rfl)
    have hr : P.profile.xi 0 ∈ Set.range
        ((OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile).orderEmbOfFin
          P.sink_count) := by rwa [range_orderEmbOfFin]
    obtain ⟨i, hi⟩ := hr
    change outsideSink P i = _ at hi
    let S := OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile
    have hle := (S.orderEmbOfFin P.sink_count).monotone (Fin.le_last i)
    change outsideSink P i ≤ outsideSink P (Fin.last B.t) at hle
    rw [hi, (hG.positions hH).2] at hle
    obtain ⟨j, _, hj⟩ := mem_image.mp (mem_sdiff.mp he).1
    have hmax := P.profile.xi_strictAnti.antitone (Fin.zero_le j)
    change P.profile.xi 0 ≤ (B.span : ℤ) at hle
    omega
  have hnat : CornerGluing.span P.profile.cells = B.span := by
    rw [P.profile.span_cells_eq_topVar]
    apply Nat.cast_injective (R := ℤ)
    simpa only [P.profile.topVar_coe] using hx
  have h := congrArg SkewGluing.span P.diagram_eq
  rw [span_translate] at h
  exact h.trans hnat

private lemma board_span_total (B : BandLattice) {K : ℕ}
    (hK : ∑ i ∈ range (B.t + 1), B.k i = K) : B.span = B.m + B.a * K := by
  simp only [BandLattice.span, BandLattice.sink, BandLattice.source, hK]

private lemma unit_count {D : Diagram} (hd : CornerGluing.HasDiscreteInterior D) :
    (CornerGluing.diagramInterior D).card =
      (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card := by
  rw [CornerGluing.card_eq_sum_edgeComponents]
  simpa using (sum_congr rfl fun Z hZ => hd Z hZ)

private lemma fine_interior_card {Y V : Diagram} (hV : Plan.IsRibbon V) {t : ℕ}
    (hcount : (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = t)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V) :
    (CornerGluing.diagramInterior Y).card = t * span V := by
  rw [CornerGluing.card_eq_sum_edgeComponents]
  calc
    _ = ∑ _Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y), span V := by
      refine sum_congr rfl fun Z hZ => ?_
      obtain ⟨hr, hs⟩ := hcomp Z hZ
      rw [hr.2, span_eq_of_cellSchur_eq hr.1 hV.1 hs]
    _ = _ := by rw [sum_const, hcount, Nat.nsmul_eq_mul]

private lemma heightTwo_source {D : Diagram} {d : ℕ} (P : ProbeOutsideBoard D d)
    (hd : CornerGluing.HasDiscreteInterior D) : OutsideDeterminant.HeightTwo P.profile := by
  apply heightTwo_of_board_components P
  intro Z hZ
  obtain ⟨x, rfl⟩ := card_eq_one.mp (hd Z hZ)
  exact ⟨isConnectedSkew_singleton x, by simp [span, contents]⟩

private lemma inherited_pivot {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {m : ℕ+} (hLω : span ω.E = ω.period.toNat + ω.width)
    (hLη : span ω.E = (m : ℕ) * η.period.toNat + η.width) :
    pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m := by
  apply PNat.eq
  simpa only [pv_coe, PNat.one_coe, one_mul, periodPNat_coe] using hLω.symm.trans hLη

private lemma min_first_cuts {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) (hk : B.k 0 = 1) :
    P.cuts 0 = firstCuts (stripCuts P) (B.a + B.m) := by
  have ⟨hs, hw⟩ := B.first_minimal_positions hk
  have hp := P.cuts_eq (0 : Fin (B.t + 1))
  change P.cuts 0 = (OutsideDeterminant.innerCuts
    (OutsideDeterminant.xiSet P.profile ∩ OutsideDeterminant.zetaSet P.profile)
    (outsideSource P 0) (outsideSink P 0)).image (fun x => (x - outsideSource P 0).toNat) at hp
  rw [(hG.positions hH).1, (hG.positions hH).2] at hp
  change P.cuts 0 = (OutsideDeterminant.innerCuts _ (B.source 0 : ℤ) (B.sink 0 : ℤ)).image
    (fun x => (x - (B.source 0 : ℤ)).toNat) at hp
  rw [B.source_zero, hw] at hp
  rw [hp]
  ext x
  simp only [OutsideDeterminant.innerCuts, stripCuts, firstCuts, mem_image, mem_inter,
    mem_filter, mem_Ioo, sub_zero, Nat.cast_zero]
  constructor
  · rintro ⟨j, ⟨hj, h0, hN⟩, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, by omega, by omega⟩
  · rintro ⟨⟨j, hj, rfl⟩, h0, hN⟩
    exact ⟨j, ⟨hj, by omega, by omega⟩, rfl⟩

private lemma min_last_cuts {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) (hk : B.k B.t = 1) :
    P.cuts (Fin.last B.t) = lastCuts (stripCuts P) B.shift (B.a + B.m) := by
  have ⟨hs, hw⟩ := B.last_minimal_positions hk
  have hp := P.cuts_eq (Fin.last B.t)
  change P.cuts (Fin.last B.t) = (OutsideDeterminant.innerCuts
    (OutsideDeterminant.xiSet P.profile ∩ OutsideDeterminant.zetaSet P.profile)
    (outsideSource P (Fin.last B.t)) (outsideSink P (Fin.last B.t))).image
      (fun x => (x - outsideSource P (Fin.last B.t)).toNat) at hp
  rw [(hG.positions hH).1, (hG.positions hH).2] at hp
  change P.cuts (Fin.last B.t) = (OutsideDeterminant.innerCuts _
    (B.source B.t : ℤ) (B.span : ℤ)).image
      (fun x => (x - (B.source B.t : ℤ)).toNat) at hp
  rw [hs, B.span_eq] at hp
  rw [hp]
  ext x
  simp only [OutsideDeterminant.innerCuts, stripCuts, lastCuts, mem_image, mem_inter,
    mem_filter, mem_Ioo]
  constructor
  · rintro ⟨j, ⟨hj, h0, hN⟩, rfl⟩
    exact ⟨j.toNat, ⟨⟨j, hj, rfl⟩, by omega, by omega⟩, by omega⟩
  · rintro ⟨y, ⟨⟨j, hj, rfl⟩, h0, hN⟩, rfl⟩
    exact ⟨j, ⟨hj, by omega, by omega⟩, by omega⟩

private lemma image_pivot_top {η : MarkedInner} (hη : η.IsLegal) {F : Lambda} {j : ℕ+}
    (hF : IsWeightedHomogeneous degWeight F (j : ℕ)) :
    pderiv (pv (periodPNat η hη) η.width j) (compositionMap η F) =
      C (F.coeff (Finsupp.single j 1)) * ooGamma η hη j := by
  obtain ⟨c, d, -, hc, hd, -, -, hform⟩ := compositionMap_primitive_form hη
  obtain ⟨hFs, hFd⟩ := homogeneous_top hF
  have h1 := pderiv_aeval_top hc hd j hFs
  rw [← hform, hFd, ← hform, compositionMap_C] at h1
  have he : ooGamma η hη j = c j := by
    unfold ooGamma
    rw [hform, aeval_X, map_add, Derivation.leibniz, pderiv_pv_low (hc j), pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported' (hd j) (by simp))]
    simp
  rw [h1, he]

private lemma normalized_short_identity {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {V : Diagram} {m i j : ℕ+} {a b : ℕ} {R₀ : Finset ℕ}
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hi : (i : ℕ) = b + 1) (hj : (j : ℕ) = a + (m : ℕ))
    (hR₀ : R₀ ⊆ Ioo 0 m)
    (hMono : compositionMap η (probeMonicRibbon m R₀) =
      ProbeSingleEnd.signedInnerNormalizer η V R₀ * cellSchur ω.E)
    {R T ε : Lambda} (hε : IsSign ε)
    (hR : IsWeightedHomogeneous degWeight R (i : ℕ))
    (hT : IsWeightedHomogeneous degWeight T (j : ℕ))
    (hcR : R.coeff (Finsupp.single i 1) ≠ 0)
    (hcT : T.coeff (Finsupp.single j 1) ≠ 0)
    (hId : ooChi ω ^ b * compositionMap η T =
      ε * fullNormalizer η V * ooChi η ^ a * compositionMap ω R) :
    ooChi ω ^ b * compositionMap η ((T.coeff (Finsupp.single j 1))⁻¹ • T) =
      (ProbeSingleEnd.signedInnerNormalizer η V R₀ * ooChi η ^ a) *
        compositionMap ω ((R.coeff (Finsupp.single i 1))⁻¹ • R) := by
  let ν := ProbeSingleEnd.signedInnerNormalizer η V R₀
  let n := fullNormalizer η V
  let r := R.coeff (Finsupp.single i 1)
  let s := T.coeff (Finsupp.single j 1)
  let L := pv (periodPNat ω hω) ω.width i
  let A := ooChi ω ^ b
  let B := ooChi η ^ a
  have hωχ := weightedCov_ordinary hω hoω
  have hηχ := weightedCov_ordinary hη hoη
  have hPiv : L = pv (periodPNat η hη) η.width j := by
    have h := congrArg PNat.val hL
    simp only [pv_coe, periodPNat_coe, PNat.one_coe, one_mul] at h
    apply PNat.eq
    simp only [L, pv_coe, periodPNat_coe, hi, hj, Nat.add_mul, one_mul]
    omega
  have hωL : ω.period.toNat ≤ (L : ℕ) := by
    exact (Nat.le_add_right _ _).trans (by
      simpa only [L, periodPNat_coe] using (le_pv (periodPNat ω hω) ω.width i))
  have hηL : η.period.toNat ≤ (L : ℕ) := by
    rw [hPiv]
    exact (Nat.le_add_right _ _).trans (by
      simpa only [periodPNat_coe] using (le_pv (periodPNat η hη) η.width j))
  have hνlow : IsBelow η.period.toNat ν := by
    unfold ν ProbeSingleEnd.signedInnerNormalizer
    exact Subalgebra.mul_mem _ ((IsSign.neg_one.pow R₀.card).mem_supported' _)
      (fullNormalizer_mem_supported hη V)
  have hmono : probeMonicRibbon m R₀ = X m + (probeMonicRibbon m R₀ - X m) := by ring
  have hlead := probe_response_leading_ratio hω hη hoω hoη
    (i := i) (j := j) (a := a) (b := b) (k := 1)
    (by simpa [Nat.add_comm] using hi) (by simpa [Nat.add_comm] using hj) hL
    (probe_monic_ribbon_low m hR₀) hνlow (by rwa [← hmono])
  change ooChi ω ^ (b * 1) * ooGamma η hη j =
    (ν * ooChi η ^ (a * 1)) * ooGamma ω hω i at hlead
  simp only [mul_one] at hlead
  have hAkill : pderiv L A = 0 :=
    pderiv_pow_eq_zero (pderiv_eq_zero_of_supported_lt (hωχ.mem_supported hω) hωL) _
  have hBkill : pderiv L B = 0 :=
    pderiv_pow_eq_zero (pderiv_eq_zero_of_supported_lt (hηχ.mem_supported hη) hηL) _
  have hnkill : pderiv L n = 0 :=
    pderiv_eq_zero_of_supported_lt (fullNormalizer_mem_supported hη V) hηL
  have hεkill : pderiv L ε = 0 := by rcases hε with rfl | rfl <;> simp
  have hhigh : A * compositionMap η T = ε * n * B * compositionMap ω R := hId
  have hdt : pderiv L (compositionMap η T) = C s * ooGamma η hη j := by
    rw [hPiv]; exact image_pivot_top hη hT
  have hdr : pderiv L (compositionMap ω R) = C r * ooGamma ω hω i := image_pivot_top hω hR
  have he := congrArg (pderiv L) hhigh
  simp only [Derivation.leibniz, smul_eq_mul, hAkill, hBkill, hnkill, hεkill, hdt, hdr,
    mul_zero, add_zero] at he
  have hγ := (ooGamma_spec hω i).choose_spec.2.2.1
  have hrel : C s * (ν * B) = C r * (ε * n * B) := by
    apply mul_right_cancel₀ hγ
    change C s * (ν * B) * ooGamma ω hω i = _
    have hlead' : A * ooGamma η hη j = (ν * B) * ooGamma ω hω i := hlead
    linear_combination he - C s * hlead'
  have hrel' : C s⁻¹ * (ε * n * B) = C r⁻¹ * (ν * B) := by
    have hcs : C s ≠ (0 : Lambda) := C_ne_zero.mpr hcT
    have hcr : C r ≠ (0 : Lambda) := C_ne_zero.mpr hcR
    apply mul_left_cancel₀ (mul_ne_zero hcs hcr)
    have hs : C s * (C s⁻¹ : Lambda) = 1 := by rw [← C_mul, mul_inv_cancel₀ hcT, map_one]
    have hr : C r * (C r⁻¹ : Lambda) = 1 := by rw [← C_mul, mul_inv_cancel₀ hcR, map_one]
    linear_combination -hrel + C r * (ε * n * B) * hs - C s * (ν * B) * hr
  rw [map_smul, map_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  change A * (C s⁻¹ * compositionMap η T) = (ν * B) * (C r⁻¹ * compositionMap ω R)
  calc
    _ = C s⁻¹ * (A * compositionMap η T) := by ring
    _ = (C s⁻¹ * (ε * n * B)) * compositionMap ω R := by rw [hhigh, mul_assoc (C s⁻¹)]
    _ = _ := by rw [hrel']; ring

/-- The actual-chart construction in positive ordinary readings. The section increments, both
short quotients, and the literal words at all minimal ends are derived. A one-cell fine
component has empty endpoint cut intervals, so it needs no long-collar comparison. -/
theorem ordinary_probes_positive {ω η : MarkedInner} {D Y V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hwθ : 0 < ordinaryProbePhase ω) (hwQ : ordinaryProbePhase ω < 2 * ω.period)
    (heθ : 0 < ordinaryProbePhase η) (heQ : ordinaryProbePhase η < 2 * η.period)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hd : CornerGluing.HasDiscreteInterior D)
    (hDpos : 0 < (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card)
    (hYpos : 0 < (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card)
    (hV : Plan.IsRibbon V) (hm₀ : 0 < span V)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b : ℕ} {d : ℤ} (hcop : IsCoprime (a : ℤ) b) (hd₀ : 0 < d) (hb : 2 ≤ b)
    (hp : ω.period = a * d) (hq : η.period = b * d) :
    ∃ K : ℕ, (CornerGluing.diagramInterior D).card + 1 ≤ K ∧
      span D = 1 + b * K ∧ span Y = span V + a * K ∧
      ∃ J B₀ : Diagram, Plan.IsRibbon J ∧ Plan.IsRibbon B₀ ∧
        J.card = b + 1 ∧ B₀.card = a + span V ∧
        (Chart.mk J ω).IsProperLegal ∧ (Chart.mk B₀ η).IsProperLegal ∧
        IsConnectedSkew (ω.compose J) ∧ IsConnectedSkew (η.compose B₀) ∧
        cellSchur (ω.compose J) = cellSchur (η.compose B₀) ∧
        (ω.compose J).card = (η.compose B₀).card ∧
        (ω.compose J).card ≤ (ω.compose D).card - b * ω.period.toNat * (K - 1) ∧
        (ω.compose D).card - b * ω.period.toNat * (K - 1) < (ω.compose D).card := by
  classical
  have hωl : ω.IsLegal := hω.2.2.2
  have hηl : η.IsLegal := hη.2.2.2
  have ha : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    have := hωl.period_pos
    simp [ha0] at hp
    omega
  have hp' : (periodPNat ω hωl : ℤ) = a * d := by
    change (ω.period.toNat : ℤ) = _
    rw [Int.toNat_of_nonneg hωl.period_pos.le, hp]
  have hq' : (periodPNat η hηl : ℤ) = b * d := by
    change (η.period.toNat : ℤ) = _
    rw [Int.toNat_of_nonneg hηl.period_pos.le, hq]
  have hℓ : b * ω.period.toNat = a * η.period.toNat := by
    have h : (b : ℤ) * (ω.period.toNat : ℤ) = (a : ℤ) * (η.period.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hωl.period_pos.le, Int.toNat_of_nonneg hηl.period_pos.le, hp, hq]
      ring
    exact_mod_cast h
  let m : ℕ+ := ⟨span V, hm₀⟩
  obtain ⟨hLω, hLη, hΦg⟩ := inherited_data hωl hηl hV hinner
  have hL := inherited_pivot hωl hηl (m := m) hLω hLη
  have hma : span V < a := by
    have h1 : (span ω.E : ℤ) = ω.period + ω.width := hωl.1.span_eq
    have h2 : (span ω.E : ℤ) = (span V : ℤ) * η.period + η.width := by
      rw [← Int.toNat_of_nonneg hηl.period_pos.le]
      exact_mod_cast hLη
    have hw : (ω.width : ℤ) < ω.period := hωl.2.2.1.2
    rw [hp] at h1 hw
    rw [hq] at h2
    have he : (span V : ℤ) * (b * d) + η.width = a * d + ω.width := h2.symm.trans h1
    exact_mod_cast selected_span_lt hd₀ (by exact_mod_cast hb : (2 : ℤ) ≤ b)
      (Int.natCast_nonneg η.width) hw (Int.natCast_nonneg (span V)) he
  let t := (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card
  let t' := (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card
  obtain ⟨Bw, hbw, hlw⟩ := ProbeOutsideGeometry.exists_source_board_of_discrete hω.1 hd hDpos
  obtain ⟨Be, hbe, hle⟩ := ProbeOutsideGeometry.exists_fine_board_of_uniform_ribbons hη.1 hV hcomp hYpos
  have hwDvd (i j : Fin (t + 1)) (h : (j : ℕ) + 1 = i) : X 1 ∣ Bw.entry i j := by rw [hbw i j h]
  have heDvd (i j : Fin (t' + 1)) (h : (j : ℕ) + 1 = i) : cellSchur V ∣ Be.entry i j := by
    rw [hbe i j h]
  have hmatch := probe_outside_response_matching hωl hηl hL Bw Be hPar hΦg
    hwDvd heDvd (fun i => hlw i) (fun i => hle i)
  have hcount : t' = t := by
    have h := Multiset.card_eq_card_of_rel hmatch
    simp only [Finset.card_val, card_univ, Fintype.card_fin] at h
    omega
  change (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = t at hcount
  obtain ⟨Be, hbe, hle, hmatch⟩ :
      ∃ Be' : ProbeOutsideBoard Y (t + 1),
        (∀ i j : Fin (t + 1), (j : ℕ) + 1 = i → Be'.entry i j = cellSchur V) ∧
        (∀ i, span V < (Be'.length i : ℕ)) ∧
        Multiset.Rel (fun i j =>
          pv (periodPNat ω hωl) ω.width (Bw.length i) =
            pv (periodPNat η hηl) η.width (Be'.length j) ∧
          cellSchur ω.E ∣ ooGamma ω hωl (Bw.length i) * compositionMap η (Be'.diagonal j) -
            ooGamma η hηl (Be'.length j) * compositionMap ω (Bw.diagonal i))
          (Finset.univ : Finset (Fin (t + 1))).val (Finset.univ : Finset (Fin (t + 1))).val := by
    have cast_board {n n' : ℕ} (h : n = n') (P : ProbeOutsideBoard Y n)
        (hsub : ∀ i j : Fin n, (j : ℕ) + 1 = i → P.entry i j = cellSchur V)
        (hlen : ∀ i, span V < (P.length i : ℕ))
        (hrel : Multiset.Rel (fun i j =>
          pv (periodPNat ω hωl) ω.width (Bw.length i) =
            pv (periodPNat η hηl) η.width (P.length j) ∧
          cellSchur ω.E ∣ ooGamma ω hωl (Bw.length i) * compositionMap η (P.diagonal j) -
            ooGamma η hηl (P.length j) * compositionMap ω (Bw.diagonal i))
          (Finset.univ : Finset (Fin (t + 1))).val (Finset.univ : Finset (Fin n)).val) :
        ∃ P' : ProbeOutsideBoard Y n',
          (∀ i j : Fin n', (j : ℕ) + 1 = i → P'.entry i j = cellSchur V) ∧
          (∀ i, span V < (P'.length i : ℕ)) ∧
          Multiset.Rel (fun i j =>
            pv (periodPNat ω hωl) ω.width (Bw.length i) =
              pv (periodPNat η hηl) η.width (P'.length j) ∧
            cellSchur ω.E ∣ ooGamma ω hωl (Bw.length i) * compositionMap η (P'.diagonal j) -
              ooGamma η hηl (P'.length j) * compositionMap ω (Bw.diagonal i))
            (Finset.univ : Finset (Fin (t + 1))).val (Finset.univ : Finset (Fin n')).val := by
      subst n'
      exact ⟨P, hsub, hlen, hrel⟩
    exact cast_board (congrArg (· + 1) hcount) Be hbe hle hmatch
  have hYt : (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = t := hcount
  have hgrid := hmatch.mono (fun i _ j _ h =>
    probe_section_grid_of_same_pivot hcop hd₀ (by omega) hp' hq' hL h.1 (hlw i))
  obtain ⟨_, K, hK, _, hKw, hKe⟩ := probe_grid_index_inventory Bw Be ha (by omega) hgrid
  let kw (i : Fin (t + 1)) := ((Bw.length i : ℕ) - 1) / b
  let ke (i : Fin (t + 1)) := ((Be.length i : ℕ) - (m : ℕ)) / a
  have hwGrid (i : Fin (t + 1)) : 0 < kw i ∧ (Bw.length i : ℕ) = 1 + b * kw i := by
    obtain ⟨j, _, k, hk, h1, h2⟩ := Multiset.exists_mem_of_rel_of_mem hgrid
      (show i ∈ (Finset.univ : Finset (Fin (t + 1))).val from mem_univ i)
    have he : kw i = k := by simp [kw, h1, Nat.mul_div_cancel_left _ (show 0 < b by omega)]
    exact ⟨he ▸ hk, he ▸ h1⟩
  have heGrid (i : Fin (t + 1)) : 0 < ke i ∧ (Be.length i : ℕ) = (m : ℕ) + a * ke i := by
    obtain ⟨j, _, k, hk, h1, h2⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hgrid)
      (show i ∈ (Finset.univ : Finset (Fin (t + 1))).val from mem_univ i)
    have he : ke i = k := by simp [ke, h2, Nat.mul_div_cancel_left _ ha]
    exact ⟨he ▸ hk, he ▸ h2⟩
  have ht : 0 < t := hDpos
  let W := boardLattice t b 1 ht (by omega) (by omega) kw (fun i => (hwGrid i).1)
  let E := boardLattice t a (span V) ht hm₀ hma ke (fun i => (heGrid i).1)
  have hbw' : ∀ i : Fin t, Bw.entry i.succ i.castSucc = X 1 := fun i => hbw _ _ rfl
  have hbe' : ∀ i : Fin t, Be.entry i.succ i.castSucc = cellSchur V := fun i => hbe _ _ rfl
  have hGW : SectionGrid W Bw := SectionGrid.of_singletons W Bw rfl
    (fun i => by
      change (Bw.length i : ℕ) = 1 + b * W.k i
      rw [show W.k i = kw i from boardLattice_k i]
      exact (hwGrid i).2) hbw'
  have hGE : SectionGrid E Be := SectionGrid.of_component E Be hV.1 rfl
    (fun i => by
      change (Be.length i : ℕ) = (m : ℕ) + a * E.k i
      rw [show E.k i = ke i from boardLattice_k i]
      exact (heGrid i).2) hbe'
  have hHW := heightTwo_source Bw hd
  have hHE := heightTwo_of_board_components Be (fun Z hZ => (hcomp Z hZ).1)
  have hWtotal : ∑ i ∈ range (W.t + 1), W.k i = K := boardLattice_total hKw.symm
  have hEtotal : ∑ i ∈ range (E.t + 1), E.k i = K := boardLattice_total hKe.symm
  have hsW : W.shift = b * (K - 1) := shift_eq_of_total W hWtotal
  have hsE : E.shift = a * (K - 1) := shift_eq_of_total E hEtotal
  have hND : span D = 1 + b * K := (board_span W Bw hHW hGW).trans (board_span_total W hWtotal)
  have hNE : span Y = span V + a * K := (board_span E Be hHE hGE).trans (board_span_total E hEtotal)
  have hDt : (CornerGluing.diagramInterior D).card = t := unit_count hd
  have hK₂ : 2 ≤ K := by omega
  have hwθ' : 0 < (ordinaryProbePhase ω : ℚ) := by exact_mod_cast hwθ
  have heθ' : 0 < (ordinaryProbePhase η : ℚ) := by exact_mod_cast heθ
  have hwQ' : (ordinaryProbePhase ω : ℚ) < probeQ ω := by exact_mod_cast hwQ
  have heQ' : (ordinaryProbePhase η : ℚ) < probeQ η := by exact_mod_cast heQ
  let i : ℕ+ := ⟨b + 1, Nat.succ_pos _⟩
  let j : ℕ+ := ⟨a + span V, by omega⟩
  obtain ⟨R, hR, hcR⟩ := source_quotient_of_actual_grid ω W Bw hHW hGW rfl hbw' hwθ' hwQ'
  have hcR' : R.coeff (Finsupp.single i 1) ≠ 0 := hcR
  have hR0 : R ≠ 0 := fun h => hcR' (by simp [h])
  have hs : 0 < W.shift := W.m_pos.trans W.component_lt_shift
  have hk : 0 < E.shift := E.m_pos.trans E.component_lt_shift
  have hℓ' : W.shift * ω.period.toNat = E.shift * η.period.toNat := by
    rw [hsW, hsE, mul_right_comm b, mul_right_comm a, hℓ]
  obtain ⟨T, hT0, hT⟩ := fine_quotient_of_actual_parent hωl hηl hoω hoη hω.1 hη.1 hV
    hPar hinner hs hk hℓ' hR0 hR
  have hR' := hR
  rw [hsW] at hR'
  have hT' := hT
  rw [hsE] at hT'
  have hCD : D.card = 1 + b * K + t := by
    have h := CornerGluing.card_eq_span_add_interior hω.1.1
    change D.card = span D + _ at h
    rwa [hND, hDt] at h
  have hCY : Y.card = span V + a * K + t * span V := by
    have h := CornerGluing.card_eq_span_add_interior hη.1.1
    change Y.card = span Y + _ at h
    rwa [hNE, fine_interior_card hV hYt hcomp] at h
  have hgg := (irreducible_cellSchur_connected hV.1).ne_zero
  have hXwt : IsWeightedHomogeneous degWeight ((X 1 : Lambda) ^ t) t := by
    simpa [degWeight, Nat.nsmul_eq_mul] using (isWeightedHomogeneous_X ℚ degWeight 1).pow t
  have hGwt : IsWeightedHomogeneous degWeight (cellSchur V ^ t) (t * span V) := by
    simpa only [hV.2, Nat.nsmul_eq_mul] using (isWeightedHomogeneous_cellSchur hV.1.1).pow t
  have hRwt := quotient_weight hω.1.1 hs (pow_ne_zero t (X_ne_zero 1)) hR0 hXwt hR
    (n := b + 1) (by
      have h := Nat.mul_le_mul_left b (show 1 ≤ K by omega)
      simp only [Nat.mul_one] at h
      rw [hCD, hsW, Nat.mul_sub, Nat.mul_one]
      omega)
  have hTwt := quotient_weight hη.1.1 hk (pow_ne_zero t hgg) hT0 hGwt hT
    (n := a + span V) (by
      have h := Nat.mul_le_mul_left a (show 1 ≤ K by omega)
      simp only [Nat.mul_one] at h
      rw [hCY, hsE, Nat.mul_sub, Nat.mul_one]
      omega)
  obtain ⟨ε, hε, hId⟩ := ordinary_probe_signed_high_identity hω hη hoω hoη hPar hV hinner.symm
    hd hcomp ha (by omega) hK₂ ht hℓ hDt hYt hND hNE hR' hT'
  obtain ⟨z, hz, htop⟩ := top_coeff_eq hωl hηl (weightedCov_ordinary hωl hoω)
    (weightedCov_ordinary hηl hoη) hV hℓ hLη hΦg i j rfl rfl hRwt hTwt hε hId
  have hcT : T.coeff (Finsupp.single j 1) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (by rcases hz with rfl | rfl <;> norm_num) hcR'
  obtain ⟨hIR, hIT⟩ := ordinary_probe_normalized_integrality hω hη hoω hoη hV hd hcomp hPar
    hinner.symm ha hb hcop hℓ W Bw hHW hGW rfl rfl hbw' hε (i := i) (j := j)
    rfl rfl hRwt hTwt hcR' hR hId
  have hEnds : EndWords E (stripCuts Be) := by
    by_cases hOne : span V = 1
    · exact sourceEndWords hHE hGE hOne
    have hm : 2 ≤ span V := by omega
    obtain ⟨R₀, hR₀, hword, hfirst, hlast, outL, outR⟩ :=
      probe_long_collars_of_section_grids hωl hηl hoω hoη hV ht hm rfl hma hb hℓ Bw Be kw ke
        (fun i => (hwGrid i).1) (fun i => (heGrid i).1) hKw.symm hKe.symm
        (fun i => (hwGrid i).2) (fun i => (heGrid i).2) hbw' hbe' hYt hcomp hPar hinner
        hwθ hwQ heθ heQ
    have hwordm : map (Int.castRingHom ℚ) (SkewRibbonCoarsenings.ribbon m R₀) = cellSchur V := hword
    have hfirstm : R₀ = firstCuts (stripCuts Be) m := hfirst
    let ν := ProbeSingleEnd.signedInnerNormalizer η V R₀
    have hν0 : ν ≠ 0 := mul_ne_zero ((IsSign.neg_one.pow R₀.card).ne_zero')
      (SkewRibbonPeriod.fullNormalizer_ne_zero hηl V)
    have hν : IsBelow η.period.toNat ν := Subalgebra.mul_mem _
      ((IsSign.neg_one.pow R₀.card).mem_supported' _) (fullNormalizer_mem_supported hηl V)
    have hMono : compositionMap η (probeMonicRibbon m R₀) = ν * cellSchur ω.E := by
      rw [probeMonicRibbon, hwordm, map_mul, compositionMap_cellSchur hηl hV.1, hinner]
      simp [ν, ProbeSingleEnd.signedInnerNormalizer, mul_assoc]
    have hFdiv : probeMonicRibbon m R₀ ∣ cellSchur V := by
      refine ⟨(-1) ^ R₀.card, ?_⟩
      rw [probeMonicRibbon, hwordm, mul_comm ((-1 : Lambda) ^ R₀.card) (cellSchur V),
        mul_assoc, (IsSign.neg_one.pow R₀.card).mul_self, mul_one]
    have hMinL : E.k 0 = 1 → (Be.length 0 : ℕ) = a + span V := by
      intro h
      have he := hGE.diagonal (0 : Fin (t + 1))
      change (Be.length 0 : ℕ) = span V + a * E.k 0 at he
      simpa [h, add_comm] using he
    have hMinR : E.k E.t = 1 → (Be.length (Fin.last t) : ℕ) = a + span V := by
      intro h
      have he := hGE.diagonal (Fin.last t)
      change (Be.length (Fin.last t) : ℕ) = span V + a * E.k E.t at he
      simpa [h, add_comm] using he
    by_cases hL₁ : E.k 0 = 1 <;> by_cases hR₁ : E.k E.t = 1
    · have hRel := probe_two_minimal_relative_dvd_of_parents hωl hηl hoω hoη
        hcop hd₀ hp' hq' hL Bw Be hPar hR₀ hν0 hν hMono hwDvd
        (fun i j h => (hbe i j h).symm ▸ hFdiv) (fun i => hlw i) (fun i => hle i)
        0 (Fin.last t) (hMinL hL₁) (hMinR hR₁)
      obtain ⟨hLeft, hRight⟩ := literal_end_cuts_of_relative Be ht hbe hV
        (m := m) rfl hma hR₀ hword (hMinL hL₁) (hMinR hR₁)
        (outL (hMinL hL₁)) (outR (hMinR hR₁)) hRel
      have hFL := min_first_cuts E Be hHE hGE hL₁
      have hFR := min_last_cuts E Be hHE hGE hR₁
      apply endWords_of_matches hHE hGE
      · intro _
        rw [← hFL, ← hFR]
        exact hLeft.trans (outR (hMinR hR₁)).symm
      · intro _
        rw [← hFL, ← hFR]
        exact (outL (hMinL hL₁)).trans hRight.symm
    all_goals
      first
      | exact ⟨fun h => (hL₁ h).elim, fun h => (hR₁ h).elim⟩
      | have hword' : map (Int.castRingHom ℚ)
            (SkewRibbonCoarsenings.ribbon m (firstCuts (stripCuts Be) m)) = cellSchur V := by
          rwa [← hfirstm]
        have hfull := normalized_short_identity hωl hηl hoω hoη hL hℓ
          (i := i) (j := j) (V := V) (R₀ := firstCuts (stripCuts Be) m)
          rfl rfl inter_subset_right (by rwa [← hfirstm]) hε hRwt hTwt hcR' hcT hId
        have hMin :
            (E.k 0 = 1 ∧ E.k E.t ≠ 1) ∨ (E.k 0 ≠ 1 ∧ E.k E.t = 1) := by
          first | exact Or.inl ⟨hL₁, hR₁⟩ | exact Or.inr ⟨hL₁, hR₁⟩
        exact (ProbeSingleEnd.single_minimal_inputs_from_short_rays hωl hηl hoω hoη hcop hd₀ hp' hq'
          hL (i := i) rfl hV Bw E Be hHE hGE rfl rfl hm rfl hbe' hMin
          hPar hinner hword' hbw (fun i => hlw i) heθ' heQ' hRwt hcR' hT hfull).2.1
  obtain ⟨J, B₀, hJ, hB₀, hJsize, hB₀size, cR, cT, hcR₀, hcT₀, hRJ, hTB⟩ :=
    ordinaryProbe_realize_pair ω η W E Bw Be hHW hHE hGW hGE rfl rfl rfl rfl rfl rfl hV
      hbw' hbe' hwθ' hwQ' heθ' heQ' hEnds (i := i) (j := j) rfl rfl hR hT hcR' hcT hIR hIT
  obtain ⟨hJl, hBl, hJc, hBc, _, _, hEq, harea, _, _, hle', hlt⟩ :=
    ordinary_probe_composite_finish hω hη hoω hoη hJ hB₀ hV ha hb hK₂ hℓ hJsize hB₀size
      hinner.symm hε hcR₀ hcT₀ hRJ hTB hR' hId
  exact ⟨K, by omega, hND, hNE, J, B₀, hJ, hB₀, hJsize, hB₀size, hJl, hBl,
    hJc, hBc, hEq, harea, hle', hlt⟩

private theorem inventory_of_corner_power {Y V : Diagram} (hY : IsSkew Y) (hV : Plan.IsRibbon V)
    {t : ℕ} (hκ : cellSchur (CornerGluing.diagramInterior Y) = cellSchur V ^ t) :
    (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = t ∧
      ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
        Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V := by
  classical
  let I := CornerGluing.diagramInterior Y
  let F := CornerGluing.edgeComponents I
  have hI := CornerGluing.IsSkew.interior hY
  have hprod : cellSchur I = ∏ Z ∈ F.attach, cellSchur Z.val := by
    rw [SkewRibbonPeriod.skewCellSchur_eq_corner hI, CornerGluing.cellSchur]
    refine prod_congr rfl fun Z _ => ?_
    have hZ := CornerGluing.isConnectedSkew_component hI Z.property
    rw [← CornerGluing.cellSchur_eq_connected hZ, ← SkewRibbonPeriod.skewCellSchur_eq_corner hZ.1]
  have hu : ∀ Z ∈ F, Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V := by
    intro Z hZ
    have hZc : IsConnectedSkew Z := CornerGluing.isConnectedSkew_component hI hZ
    have hprime := (irreducible_cellSchur_connected hZc).prime
    have hdiv : cellSchur Z ∣ cellSchur I := by
      let z : ↥F := ⟨Z, hZ⟩
      have hz : z ∈ F.attach := mem_attach F z
      refine ⟨∏ u ∈ F.attach.erase z, cellSchur u.val, ?_⟩
      rw [hprod]
      exact (Finset.mul_prod_erase F.attach (fun u : ↥F => cellSchur u.val) hz).symm
    have hdiv' : cellSchur Z ∣ cellSchur V ^ t :=
      (show cellSchur I = cellSchur V ^ t from hκ) ▸ hdiv
    have he : Associated (cellSchur Z) (cellSchur V) :=
      hprime.irreducible.associated_of_dvd (irreducible_cellSchur_connected hV.1)
        (hprime.dvd_of_dvd_pow hdiv')
    obtain ⟨u, hu⟩ := he
    obtain ⟨r, hr, heu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    have hs : cellSchur Z = cellSchur V := by
      apply eq_of_scaled_cellSchur hZc.1 hV.1.1 hr.ne_zero one_ne_zero
      rw [one_smul, ← hu, heu, MvPolynomial.smul_eq_C_mul, mul_comm]
    have hsize := SkewGluing.card_eq_of_cellSchur_eq hV.1 hZc.1 hs
    have hspan := span_eq_of_cellSchur_eq hZc hV.1 hs
    exact ⟨⟨hZc, hsize.trans (hV.2.trans hspan.symm)⟩, hs⟩
  have he : cellSchur V ^ F.card = cellSchur V ^ t := by
    have hconst : (∏ Z ∈ F.attach, cellSchur Z.val) = ∏ _Z ∈ F.attach, cellSchur V :=
      prod_congr rfl (fun Z _ => (hu Z.val Z.property).2)
    have hi : cellSchur I = cellSchur V ^ F.card := by
      rw [hprod, hconst, prod_const, card_attach]
    exact hi.symm.trans hκ
  have hm : 0 < V.card := card_pos.mpr hV.1.2.1
  have hV0 := (irreducible_cellSchur_connected hV.1).ne_zero
  have hwt := isWeightedHomogeneous_cellSchur hV.1.1
  have hew := (hwt.pow F.card).inj_right (pow_ne_zero _ hV0)
    (by rw [he]; exact hwt.pow t)
  simp only [Nat.nsmul_eq_mul] at hew
  exact ⟨Nat.eq_of_mul_eq_mul_right hm hew, hu⟩

/-- `thm:ordinary-probes` on supplied proper charts. The two positive readings are constructed
independently; the final ribbon outers are returned through the actual placement maps. -/
theorem ordinary_probes {ω η : MarkedInner} {D Y V : Diagram}
    (hω : (Chart.mk D ω).IsProperReadoutLegal) (hη : (Chart.mk Y η).IsProperReadoutLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hd : CornerGluing.HasDiscreteInterior D)
    (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hV : Plan.IsRibbon V)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y))
    (hm : 0 < span V)
    (hκ : cellSchur (CornerGluing.diagramInterior Y) =
      cellSchur V ^ (CornerGluing.diagramInterior D).card)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b : ℕ} {d : ℤ} (hcop : IsCoprime (a : ℤ) b) (hd₀ : 0 < d) (hb : 2 ≤ b)
    (hp : ω.period = a * d) (hq : η.period = b * d) :
    ∃ K : ℕ, (CornerGluing.diagramInterior D).card + 1 ≤ K ∧
      span D = 1 + b * K ∧ span Y = span V + a * K ∧
      ∃ J B₀ : Diagram, Plan.IsRibbon J ∧ Plan.IsRibbon B₀ ∧
        J.card = b + 1 ∧ B₀.card = a + span V ∧
        (Chart.mk J ω).IsProperReadoutLegal ∧ (Chart.mk B₀ η).IsProperReadoutLegal ∧
        IsConnectedSkew (ω.compose J) ∧ IsConnectedSkew (η.compose B₀) ∧
        cellSchur (ω.compose J) = cellSchur (η.compose B₀) ∧
        (ω.compose J).card = (η.compose B₀).card ∧
        (ω.compose J).card ≤ (ω.compose D).card - b * ω.period.toNat * (K - 1) ∧
        (ω.compose D).card - b * ω.period.toNat * (K - 1) < (ω.compose D).card := by
  obtain ⟨hcount, hcomp⟩ := inventory_of_corner_power hη.1.1 hV hκ
  obtain ⟨W⟩ := ProbeGaugeTransport.exists_positiveReading hω.2.2.2 hoω
  obtain ⟨E⟩ := ProbeGaugeTransport.exists_positiveReading hη.2.2.2 hoη
  obtain ⟨hD', hY', hPar', hIn', hd', hDt', hYt', hV', -, hVm, hComp', -⟩ :=
    ProbeGaugeTransport.transport_probe_inputs W E hω hη hV hVmem hPar hinner hd rfl hcount hcomp
  have hDpos' : 0 < (CornerGluing.edgeComponents
      (CornerGluing.diagramInterior (ProbeGaugeTransport.gaugeOuter W.flipped D))).card := by
    rw [← unit_count hd', hDt']
    exact ht
  have hYpos' : 0 < (CornerGluing.edgeComponents
      (CornerGluing.diagramInterior (ProbeGaugeTransport.gaugeOuter E.flipped Y))).card :=
    hYt' ▸ ht
  obtain ⟨K, hK, hDs, hYs, J, B₀, hJ, hB, hsJ, hsB, hpJ, hpB, -, -, hEq, hArea, hBound, hStrict⟩ :=
    ordinary_probes_positive hD' hY' W.ordinary E.ordinary W.phase_pos W.phase_lt E.phase_pos
      E.phase_lt hPar' hd' hDpos' hYpos' hV' (hVm ▸ hm) hComp' hIn' hcop hd₀ hb
      (W.period_eq.trans hp) (E.period_eq.trans hq)
  have hparent := W.parent_eq hω.1.2.1
  change W.mark.compose (ProbeGaugeTransport.gaugeOuter W.flipped D) = ω.compose D at hparent
  rw [hparent, W.period_eq] at hBound hStrict
  obtain ⟨hJ', hB', hsJ', hsB', hpJ', hpB', hJc', hBc', -, -, hEq', hArea', hBound', hStrict'⟩ :=
    ProbeGaugeTransport.return_probe_pair W E hω.2.2.2 hη.2.2.2 hJ hB hpJ hpB
      hEq hArea hBound hStrict
  refine ⟨K, ?_, ?_, ?_, ProbeGaugeTransport.gaugeOuter W.flipped J,
    ProbeGaugeTransport.gaugeOuter E.flipped B₀, hJ', hB', hsJ'.trans hsJ, ?_,
    hpJ', hpB', hJc', hBc', hEq', hArea', hBound', hStrict'⟩
  · simpa only [hDt'] using hK
  · simpa only [ProbeGaugeTransport.gaugeOuter_span] using hDs
  · simpa only [ProbeGaugeTransport.gaugeOuter_span, hVm] using hYs
  · exact hsB'.trans (by simpa only [hVm] using hsB)

end SkewPeriodComparison.OrdinaryProbes
