-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OrdinaryNarrowFinish.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OrdinaryNarrowFinish.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OrdinaryNarrowFinish.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ProbeResidueReduction
import SkewPeriodComparison.ProbeHighRayRealization
import SkewPeriodComparison.SeamHighQuotient

/-!
# Original short ray for a narrow ordinary comparison

The actual discrete-source board gives the signed quotient in `prop:oo-residue-reduction`.
The window arithmetic is used at the supplied phase, not after changing the ordinary reading.
-/

noncomputable section

namespace SkewPeriodComparison.OrdinaryNarrowFinish

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization

private theorem pencil_eq_mixedOp (p ρ : ℚ) {s : ℕ} (hs : 0 < s) :
    pencil s p ρ = mixedOp p ρ s := by
  have hV : Response.weightDer s = SkewMarkedFactor.wDeriv s := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [← SkewGluing.hh_pnat j, Response.weightDer_hh hs, SkewGluing.hh_pnat,
      SkewMarkedFactor.wDeriv_X]
    push_cast
    simp only [map_sub, map_natCast]
  have hδ : Response.hallDer s = SkewGluing.Plan.pDeriv s := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [← SkewGluing.hh_pnat j, Response.hallDer_hh hs, SkewGluing.hh_pnat,
      SkewGluing.Plan.pDeriv_X]
  rw [pencil, mixedOp, hV, hδ]

private theorem actual_pencil {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) (hm : B.m = 1)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = X 1) (p ρ : ℚ) :
    (-1 : MvPolynomial ℕ ℚ) ^ P.rows * windowRename (mixedOp p ρ B.shift (cellSchur D)) =
      (X 1 : MvPolynomial ℕ ℚ) ^ B.t * B.correctedWindow (stripCuts P) p ρ := by
  obtain ⟨hu, hw⟩ := hG.positions hH
  have huSet : (univ.image fun i : Fin (B.t + 1) => (B.source i : ℤ)) =
      OutsideDeterminant.zetaSet P.profile \ OutsideDeterminant.xiSet P.profile := by
    simp_rw [← hu]
    apply image_orderEmbOfFin_univ
  have hwSet : (univ.image fun i : Fin (B.t + 1) => (B.sink i : ℤ)) =
      OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile := by
    simp_rw [← hw]
    apply image_orderEmbOfFin_univ
  have hsub : ∀ q < B.t, B.entry ((stripCuts P).image (fun j : ℕ => (j : ℤ))) (q + 1) q = X 1 := by
    intro q hq
    let i : Fin B.t := ⟨q, hq⟩
    have h := hg i
    change OutsideDeterminant.stripSchur CornerGluing.hh _ (outsideSource P i.succ)
      (outsideSink P i.castSucc) = X 1 at h
    rw [hu, hw] at h
    simpa only [stripCuts_cast P, BandLattice.entry, i, Fin.val_succ, Fin.val_castSucc] using h
  obtain ⟨hf, hl⟩ := (sourceEndWords hH hG hm).complements p ρ
  have h := B.pencil_schur_eq_correctedWindow P.profile hH
    (fun x => huSet ▸ OutsideDeterminant.mem_sources hH x)
    (fun x => hwSet ▸ OutsideDeterminant.mem_sinks hH x)
    (stripCuts_valid P hH hG) (stripCuts_cast P) (X 1) hsub p ρ hf hl
  have hSchur : cellSchur D = P.profile.schur := by
    calc
      _ = cellSchur (translate P.translation P.profile.cells) :=
        congrArg cellSchur P.diagram_eq
      _ = _ := by
        rw [SkewGluing.cellSchur_translate, SkewRibbonPeriod.skewCellSchur_eq_corner
          P.profile.isSkew_cells, CornerGluing.cellSchur_cells]
  rw [hSchur]
  simpa only [pencil_eq_mixedOp p ρ (B.m_pos.trans B.component_lt_shift),
    show windowRename (X (1 : ℕ+)) = (X 1 : MvPolynomial ℕ ℚ) from rename_X _ _] using h

private theorem ribbon_top {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : S ⊆ Ioo 0 N) :
    (ribbonPoly (R := ℚ) N S).coeff (Finsupp.single N 1) = 1 := by
  let j : ℕ+ := ⟨N, hN⟩
  rw [ribbonPoly_eq_rename_probeMonicRibbon hN hS]
  change (rename (fun k : ℕ+ => (k : ℕ)) (probeMonicRibbon N S)).coeff
    (Finsupp.single (j : ℕ) 1) = 1
  rw [← Finsupp.mapDomain_single (f := fun k : ℕ+ => (k : ℕ)),
    coeff_rename_mapDomain _ PNat.coe_injective]
  exact probe_monic_ribbon_top j hS

private theorem source_window_top_pos (B : BandLattice) (S : Finset ℕ) {p ρ : ℚ}
    (hm : B.m = 1) (hb : 2 ≤ B.a) (hρ : |ρ| < p) (hEnds : EndWords B S) :
    0 < (B.correctedWindow S p ρ).coeff (Finsupp.single (B.a + B.m) 1) := by
  let N := B.a + B.m
  let A := firstCuts S N
  let Cw := lastCuts S B.shift N
  let U := decide (N ∈ S)
  let V := decide (B.shift ∈ S)
  let e := decide (B.a ∈ Cw)
  let u := decide (B.m ∈ A)
  let W := windowSum p ρ N A Cw U V
  let i := Finsupp.single N (1 : ℕ)
  have hN : 0 < N := by dsimp [N]; omega
  have hA : A ⊆ Ioo 0 N := inter_subset_right
  have hC : Cw ⊆ Ioo 0 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨h₁, h₂⟩ := mem_Ioo.mp (mem_inter.mp hy).2
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hTop : W.coeff i = (N : ℚ) * p + (1 - (U.toNat : ℚ) - V.toNat) * ρ :=
    window_top p ρ hN hA hC U V
  have hTA : (ribbonPoly (R := ℚ) N A).coeff i = 1 := ribbon_top hN hA
  have hTC : (ribbonPoly (R := ℚ) N Cw).coeff i = 1 := ribbon_top hN hC
  have hp : 0 < p := (abs_nonneg ρ).trans_lt hρ
  obtain ⟨hρl, hρr⟩ := abs_lt.mp hρ
  have hab := mul_le_mul_of_nonneg_right (show (2 : ℚ) ≤ B.a by exact_mod_cast hb) hp.le
  have hmc : (B.m : ℚ) = 1 := by exact_mod_cast hm
  have hNc : (N : ℚ) = (B.a : ℚ) + 1 := by simp [N, hm]
  change 0 < (W -
    (if B.k 0 = 1 then ((B.m : ℚ) * p + (1 - (e.toNat : ℚ)) * ρ) • ribbonPoly N A else 0) -
    (if B.k B.t = 1 then ((B.m : ℚ) * p + (1 - (u.toNat : ℚ)) * ρ) • ribbonPoly N Cw else 0)).coeff i
  by_cases hf : B.k 0 = 1 <;> by_cases hl : B.k B.t = 1
  · have hU : U = false := by simp [U, N, (hEnds.first hf).1]
    have hV : V = false := by simp [V, (hEnds.last hl).1]
    simp only [hf, hl, ite_true, coeff_sub, coeff_smul, smul_eq_mul, hTop, hTA, hTC,
      hU, hV, mul_one, hmc, hNc, one_mul]
    cases e <;> cases u <;> norm_num <;> linarith
  · have hU : U = false := by simp [U, N, (hEnds.first hf).1]
    simp only [hf, hl, ite_true, ite_false, sub_zero, coeff_sub, coeff_smul, smul_eq_mul,
      hTop, hTA, hU, mul_one, hmc, hNc, one_mul]
    cases e <;> cases V <;> norm_num <;> linarith
  · have hV : V = false := by simp [V, (hEnds.last hl).1]
    simp only [hf, hl, ite_true, ite_false, sub_zero, coeff_sub, coeff_smul, smul_eq_mul,
      hTop, hTC, hV, mul_one, hmc, hNc, one_mul]
    cases u <;> cases U <;> norm_num <;> linarith
  · simp only [hf, hl, ite_false, sub_zero, hTop, hNc]
    cases U <;> cases V <;> norm_num <;> linarith

private def unrename : MvPolynomial ℕ ℚ →ₐ[ℚ] Lambda :=
  aeval fun j : ℕ => if h : 0 < j then X ⟨j, h⟩ else 0

private theorem unrename_rename (P : Lambda) : unrename (windowRename P) = P := by
  have h : unrename.comp windowRename = AlgHom.id ℚ Lambda := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, windowRename, rename_X, unrename, aeval_X,
      j.pos, dite_true]
    rfl
  exact DFunLike.congr_fun h P

/-- The actual one-cell bands give the original weighted short quotient and its nonzero
scalar top, even at zero or negative phase. No ribbon recognition is used. -/
theorem source_short_quotient {p₀ ρ₀ : ℤ} (hρ : |(ρ₀ : ℚ)| < (p₀ : ℚ))
    {D : Diagram} (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (hm : B.m = 1) (hb : 2 ≤ B.a) (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = X 1) :
    ∃ R : Lambda,
      mixedOp (p₀ : ℚ) (ρ₀ : ℚ) B.shift (cellSchur D) = X 1 ^ B.t * R ∧
      IntegralPolynomial R ∧ ¬ X 1 ∣ R ∧
      R.coeff (Finsupp.single B.a.succPNat 1) ≠ 0 := by
  let p : ℚ := p₀
  let ρ : ℚ := ρ₀
  let W := B.correctedWindow (stripCuts P) p ρ
  let e : Lambda := (-1) ^ P.rows
  let F := mixedOp p ρ B.shift (cellSchur D)
  let R := e * unrename W
  have h := actual_pencil B P hH hG hm hg p ρ
  change (-1 : MvPolynomial ℕ ℚ) ^ P.rows * windowRename F = X 1 ^ B.t * W at h
  have hr : windowRename (X (1 : ℕ+)) = (X 1 : MvPolynomial ℕ ℚ) := rename_X _ _
  have h1 : unrename (X 1 : MvPolynomial ℕ ℚ) = X 1 := by rw [← hr, unrename_rename]
  have he : e * e = 1 := by dsimp [e]; rw [← mul_pow]; norm_num
  have hF : e * F = X 1 ^ B.t * unrename W := by
    have h' := congrArg unrename h
    simpa only [map_mul, map_pow, map_neg, map_one, unrename_rename, h1] using h'
  have hQ : F = X 1 ^ B.t * R := by
    calc
      F = e * (e * F) := by rw [← mul_assoc, he, one_mul]
      _ = _ := by rw [hF]; dsimp only [R]; ring
  have hW : windowRename (unrename W) = W := by
    apply mul_left_cancel₀ (pow_ne_zero B.t (X_ne_zero (1 : ℕ)))
    have h' := congrArg windowRename hF
    have h'' : (-1 : MvPolynomial ℕ ℚ) ^ P.rows * windowRename F =
        X 1 ^ B.t * windowRename (unrename W) := by
      simpa only [map_mul, map_pow, map_neg, map_one, e, hr] using h'
    exact h''.symm.trans h
  have hRen : windowRename R = (-1 : MvPolynomial ℕ ℚ) ^ P.rows * W := by
    simp only [R, e, map_mul, map_pow, map_neg, map_one, hW]
  have hc : 0 < W.coeff (Finsupp.single (B.a + B.m) 1) :=
    source_window_top_pos B (stripCuts P) hm hb hρ (sourceEndWords hH hG hm)
  have ht : R.coeff (Finsupp.single B.a.succPNat 1) ≠ 0 := by
    have hcn : (windowRename R).coeff (Finsupp.single (B.a.succPNat : ℕ) 1) =
        R.coeff (Finsupp.single B.a.succPNat 1) := by
      unfold windowRename
      rw [← Finsupp.mapDomain_single (f := fun k : ℕ+ => (k : ℕ)),
        coeff_rename_mapDomain _ PNat.coe_injective]
    rw [← hcn, hRen, show (-1 : MvPolynomial ℕ ℚ) ^ P.rows = C ((-1 : ℚ) ^ P.rows) by simp,
      coeff_C_mul, show (B.a.succPNat : ℕ) = B.a + B.m by simp [hm]]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hc.ne'
  have hFi : IntegralPolynomial F := by
    have hI := isInt_of_integral (integral_polynomial_cell_schur P.connected.1)
    have hV := (isInt_weightDer (s := B.shift) hI).smul_int p₀
    have hδ := (isInt_hallDer (s := B.shift) hI).smul_int ρ₀
    rw [← wDeriv_eq_weightDer (B.m_pos.trans B.component_lt_shift)] at hV
    rw [← pDeriv_eq_hallDer B.shift] at hδ
    simpa only [IntegralPolynomial, F, p, ρ, mixedOp, Derivation.add_apply,
      Derivation.smul_apply] using (hV.add hδ).coeff
  have hP : IsPrimitiveIntegral (X (1 : ℕ+) : Lambda) :=
    isPrimitiveIntegral_of_coeff (integral_polynomial_X _) (Or.inl (coeff_X_same _))
  have hRi : IntegralPolynomial R := integral_of_mul_primitive (hP.pow B.t) (hQ ▸ hFi)
  refine ⟨R, hQ, hRi, SeamHigh.not_X_one_dvd ?_ ht, ht⟩
  intro h
  have h' := congrArg PNat.val h
  simp at h'
  omega

/-- The original short quotient in a supplied ordinary reading. -/
theorem original_source_short_quotient {ω : MarkedInner} (hω : ω.IsLegal)
    {D : Diagram} (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (hm : B.m = 1) (hb : 2 ≤ B.a) (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = X 1) :
    ∃ R : Lambda,
      mixedOp (ω.period : ℚ) (ordTheta ω : ℚ) B.shift (cellSchur D) = X 1 ^ B.t * R ∧
      IntegralPolynomial R ∧ ¬ X 1 ∣ R ∧
      R.coeff (Finsupp.single B.a.succPNat 1) ≠ 0 := by
  obtain ⟨hl, hu⟩ := ordTheta_bound hω
  have hρ : |(ordTheta ω : ℚ)| < (ω.period : ℚ) :=
    abs_lt.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  exact source_short_quotient hρ B P hH hG hm hb hg

/-- The actual source span is the end-to-end distance of its section lattice. -/
theorem source_span_on_grid {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) : span D = B.span := by
  let S := OutsideDeterminant.xiSet P.profile \ OutsideDeterminant.zetaSet P.profile
  have hEnd : P.profile.xi 0 ∈ S := (OutsideDeterminant.mem_sinks hH _).mpr (Or.inl rfl)
  have hRange : P.profile.xi 0 ∈ Set.range (S.orderEmbOfFin P.sink_count) := by
    rwa [range_orderEmbOfFin]
  obtain ⟨i, hi⟩ := hRange
  have hLast := orderEmbOfFin_mem S P.sink_count (Fin.last B.t)
  obtain ⟨j, _, hj⟩ := mem_image.mp (mem_sdiff.mp hLast).1
  have hle := (S.orderEmbOfFin P.sink_count).monotone (Fin.le_last i)
  rw [hi, ← hj] at hle
  have h := le_antisymm (P.profile.xi_strictAnti.antitone (Fin.zero_le j)) hle
  have he : P.profile.xi 0 = (B.span : ℤ) := by
    calc
      P.profile.xi 0 = P.profile.xi j := h.symm
      _ = outsideSink P (Fin.last B.t) := hj
      _ = _ := (hG.positions hH).2 (Fin.last B.t)
  have hD := congrArg SkewGluing.span P.diagram_eq
  rw [span_translate] at hD
  refine hD.trans ?_
  change CornerGluing.span P.profile.cells = B.span
  rw [P.profile.span_cells_eq_topVar]
  apply Nat.cast_injective (R := ℤ)
  simpa only [P.profile.topVar_coe] using he

/-- With the strict-entry section lengths on the actual source board and the corresponding
candidate span, the original ordinary narrow comparison has uniform ribbon inventory. -/
theorem narrow_inventory_of_section_grid {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {D C V : Diagram} (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (hw : ω.width < η.period.toNat)
    (hu : 0 < η.width) (hmV : 2 ≤ span V)
    {a b d K : ℕ} (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hG : SectionGrid B P) (hm : B.m = 1) (hBa : B.a = b)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = X 1)
    (ht : (CornerGluing.diagramInterior D).card = B.t)
    (hK : ∑ i ∈ range (B.t + 1), B.k i = K)
    (hCspan : span C = span V + a * K) :
    Plan.IsRibbon V ∧ cellSchur (CornerGluing.diagramInterior C) = cellSchur V ^ B.t := by
  have hH : OutsideDeterminant.HeightTwo P.profile :=
    OutsideDeterminant.heightTwo_of_discrete P.translation P.diagram_eq hdis
  obtain ⟨R, hR, -, hRnot, hRtop⟩ := original_source_short_quotient hω B P hH hG hm
    (by rwa [hBa]) hg
  have hK' : B.t + 1 ≤ K := by
    rw [← hK]
    simpa using (Finset.sum_le_sum (s := range (B.t + 1))
      (f := fun _ => 1) (g := B.k) (fun i _ => B.k_pos i))
  have hs := shift_eq_of_total B hK
  rw [hBa] at hs
  have hDspan : span D = 1 + b * K := (source_span_on_grid B P hH hG).trans (by
    simp only [BandLattice.span, BandLattice.sink, BandLattice.source, hK, hm, hBa])
  have hK₂ : 2 ≤ K := by have := B.t_pos; omega
  have hpos : 0 < ω.period.toNat := by have := hω.period_pos; omega
  have ha : 0 < a := by
    rw [hp] at hpos
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
  have haK : a * (K - 1) + a = a * K := by
    rw [← Nat.mul_succ]
    congr 1 <;> omega
  have hbK : b * (K - 1) + b = b * K := by
    rw [← Nat.mul_succ]
    congr 1 <;> omega
  have hclock : B.shift * ω.period.toNat = (a * (K - 1)) * η.period.toNat := by
    rw [hs, hp, hq]
    ring
  have hst : B.t ≤ B.shift := by
    have he := Nat.mul_le_mul_right (K - 1) (show 1 ≤ b by omega)
    simp only [one_mul] at he
    omega
  have hspan_le (S : Diagram) : span S ≤ S.card := Finset.card_image_le
  have hD₂ : 2 ≤ D.card := by
    have h := Nat.mul_le_mul_right K (show 1 ≤ b by omega)
    simp only [one_mul] at h
    have := hspan_le D
    omega
  have hC₂ : 2 ≤ C.card := by have := hspan_le C; omega
  have hV₂ : 2 ≤ V.card := by have := hspan_le V; omega
  refine ProbeResidueReduction.narrow_inventory_of_residue_arithmetic hω hη hoω hoη
    P.connected hC hV hD₂ hC₂ hV₂ hparent hinner hdis hw hu
    (B.m_pos.trans B.component_lt_shift) (Nat.mul_pos ha (by omega)) hst hclock ht
    (by omega) (by omega) hb hcop ?_ hR hRnot hRtop
  change B.a + 1 = b + 1
  rw [hBa]

/-- Consume the strict-entry section lengths when the actual discrete source board has
already been chosen. The lattice and its shift are derived from the supplied lengths. -/
theorem narrow_inventory_of_board_entry {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {D C V : Diagram} (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (hw : ω.width < η.period.toNat)
    (hu : 0 < η.width) (hmV : 2 ≤ span V) {t a b d K : ℕ} (ht : 0 < t)
    (hcard : (CornerGluing.diagramInterior D).card = t)
    (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (P : ProbeOutsideBoard D (t + 1)) (hg : ∀ i : Fin t, P.entry i.succ i.castSucc = X 1)
    (k : Fin (t + 1) → ℕ) (hk : ∀ i, 0 < k i ∧ (P.length i : ℕ) = 1 + b * k i)
    (hK : ∑ i, k i = K) (hCspan : span C = span V + a * K) :
    Plan.IsRibbon V ∧ cellSchur (CornerGluing.diagramInterior C) = cellSchur V ^ t := by
  let B : BandLattice :=
    { t := t
      a := b
      m := 1
      k := fun i => if hi : i < t + 1 then k ⟨i, hi⟩ else 1
      t_pos := ht
      m_pos := by decide
      spacing := by omega
      k_pos := by
        intro i
        split_ifs
        · exact (hk _).1
        · decide }
  have hik (i : Fin (t + 1)) : B.k i = k i := by simp [B, i.isLt]
  have hG : SectionGrid B P := SectionGrid.of_singletons B P rfl
    (fun i => by change (P.length i : ℕ) = 1 + b * B.k i; rw [hik]; exact (hk i).2) hg
  have hK' : ∑ i ∈ range (B.t + 1), B.k i = K := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun i _ => hik i).trans hK
  exact narrow_inventory_of_section_grid hω hη hoω hoη hC hV hparent hinner hdis hw hu hmV
    hb hcop hp hq B P hG rfl rfl hg hcard hK' hCspan

/-- The strict-entry spacing is stated for the actual source board, not for an independently
supplied lattice. A board and its lower band are constructed from the discrete source. -/
theorem narrow_inventory_of_strict_entry {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hV : IsConnectedSkew V) (hparent : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (hw : ω.width < η.period.toNat)
    (hu : 0 < η.width) (hmV : 2 ≤ span V) (ht : 0 < (CornerGluing.diagramInterior D).card)
    {a b d K : ℕ} (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hCspan : span C = span V + a * K)
    (hentry : let t := (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card
      ∀ P : ProbeOutsideBoard D (t + 1),
        (∀ i : Fin t, P.entry i.succ i.castSucc = X 1) →
        ∃ k : Fin (t + 1) → ℕ, (∀ i, 0 < k i ∧ (P.length i : ℕ) = 1 + b * k i) ∧
          ∑ i, k i = K) :
    Plan.IsRibbon V ∧ cellSchur (CornerGluing.diagramInterior C) =
      cellSchur V ^ (CornerGluing.diagramInterior D).card := by
  classical
  let t := (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card
  have hcard : (CornerGluing.diagramInterior D).card = t := by
    rw [CornerGluing.card_eq_sum_edgeComponents]
    simpa only [t, sum_const, Nat.nsmul_eq_mul, mul_one] using
      (sum_congr rfl fun Z hZ => hdis Z hZ)
  have ht' : 0 < t := hcard ▸ ht
  obtain ⟨P, hsub, -⟩ := ProbeOutsideGeometry.exists_source_board_of_discrete hD hdis ht'
  have hg (i : Fin t) : P.entry i.succ i.castSucc = X 1 := hsub _ _ rfl
  obtain ⟨k, hk, hK⟩ := hentry P hg
  rw [hcard]
  exact narrow_inventory_of_board_entry hω hη hoω hoη hC hV hparent hinner hdis hw hu hmV
    ht' hcard hb hcop hp hq P hg k hk hK hCspan

end SkewPeriodComparison.OrdinaryNarrowFinish
