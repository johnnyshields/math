/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.TerminalSignedMarked
import SkewRibbonRecognition.Children.TwoCopyPairMarked
import SkewRibbonRecognition.Children.MixedUpperEndpointProof
import SkewRibbonRecognition.Children.OrdinaryOppositeShape
import SkewRibbonRecognition.Cofaces.EmptyToepPair
import SkewRibbonRecognition.Completion.PrincipalStar
import SkewRibbonRecognition.Completion.RecognitionSR
import SkewRibbonRecognition.Completion.SelfInnerSplit
import SkewRibbonRecognition.Completion.RecognitionNF

/-! Standalone physical exits from the marked finite comparisons. -/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison
  SkewRibbonRecognition.Endpoints SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Polynomial

/-- An actual improving root of the finer lifts to proper lower-score charts of both held
sources. This conclusion keeps the charts, not just the contradiction to minimality. -/
theorem aligned_improvement_witnesses (L : LandingData) (h : ImprovingChart L) :
    ∃ A B : Chart, A.IsProperLegal ∧ B.IsProperLegal ∧ A.IsChartOf L.E ∧ B.IsChartOf L.U ∧
      A.ω = B.ω ∧ cellSchur A.D = cellSchur B.D ∧
      A.score < (Chart.mk L.V L.μ).score ∧ B.score < (Chart.mk L.V' L.μ).score := by
  obtain ⟨κ, hκ, hκJ, hdvd, hlt⟩ := h
  obtain ⟨κ', hκ', hJ, -, hper, -, -, -⟩ := Chart.exists_parent_eq hκ hκJ
  have hdiv : κ'.period ∣ L.μ.period := by rwa [hper]
  have hlt' : κ'.period < L.μ.period := by rwa [hper]
  obtain ⟨ν, γ, hre, hγ⟩ := aligned_finish_lift hκ' L.legal hJ.symm hdiv
  have hV2 : ∀ V : Diagram, 3 ≤ span V → 2 ≤ V.card := fun V hV =>
    le_trans (by omega : 2 ≤ SkewGluing.span V) (by unfold SkewGluing.span contents; exact Finset.card_image_le)
  have hV'2 := hV2 L.V' (by rw [← L.span_eq]; exact L.span_ge)
  have hκpos : 0 < κ'.period := hκ'.2.2.2.period_pos
  have hdvdN : κ'.period.toNat ∣ L.μ.period.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg hκpos.le, L.legal.period_toNat_cast]
    exact hdiv
  have hltN : κ'.period.toNat < L.μ.period.toNat := by
    have := L.legal.period_pos
    omega
  have make (V : Diagram) (hV : IsConnectedSkew V) (hV2 : 2 ≤ V.card) :
      let A : Chart := ⟨ν.compose (γ V), κ'.ω⟩
      A.IsProperLegal ∧ A.IsChartOf (L.μ.compose V) ∧
        A.score < (Chart.mk V L.μ).score := by
    dsimp only
    have hγV := (hγ V V hV hV rfl).1
    have hγcard : (γ V).card = V.card := by
      rcases hre.gamma with h | ⟨h, -⟩
      · rw [h]; rfl
      · rw [h]; exact card_antitranspose V
    have hVν : (Chart.mk (γ V) ν).IsProperLegal :=
      ⟨hγV, by rwa [hγcard], by
        change 2 ≤ ν.E.card
        rw [hre.inner]; exact hκ'.2.1, hre.legal⟩
    have ha := (SkewRibbonPeriod.strict_area hVν).2.1
    change (γ V).card < (ν.compose (γ V)).card at ha
    have hB2 : 2 ≤ (ν.compose (γ V)).card := by omega
    have hA : (Chart.mk (ν.compose (γ V)) κ'.ω).IsProperLegal :=
      ⟨hre.legal.isConnectedSkew_compose hγV, hB2, hκ'.2.2.1, hκ'.2.2.2⟩
    have hof : (Chart.mk (ν.compose (γ V)) κ'.ω).IsChartOf (L.μ.compose V) :=
      ⟨0, by rw [SkewGluing.translate_zero]; exact hre.compose_eq V hV⟩
    have hχ : (Chart.mk V L.μ).IsProperLegal := ⟨hV, hV2, L.minimal.1.2.2.1, L.legal⟩
    have hχof : (Chart.mk V L.μ).IsChartOf (L.μ.compose V) :=
      ⟨0, by
        change L.μ.compose V = SkewGluing.translate 0 (L.μ.compose V)
        rw [SkewGluing.translate_zero]⟩
    refine ⟨hA, hof, ?_⟩
    rw [hA.score_eq hof, hχ.score_eq hχof]
    exact score_lt_of_dvd hdvdN hltN
  obtain ⟨a1, a2, a3⟩ := make L.V L.connV (hV2 _ L.span_ge)
  obtain ⟨b1, b2, b3⟩ := make L.V' L.connV' hV'2
  exact ⟨_, _, a1, b1, a2, b2, rfl, (hγ _ _ L.connV L.connV' L.schur_eq).2, a3, b3⟩

/-- The physical `00`-splice of `ge:endpoint-splice` is earned at the actual off-fiber landing;
the caps, strict children, end windows and true seams are retained in the output. -/
theorem endpoint_splice_physical_off {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hoff : ¬ MainFiber H χ) (hy : EndpointHyp L) :
    EndpointSplicePartA L n ∧ EndpointSplicePartB L ∧ EndpointSpliceConclusion L := by
  have hs := endpointSpliceStatementOff_of_scalar
    (endpointSpliceScalarOff_of_star_off principalStar_proved
      (mixedUpperEndpointOff_of_principalStar principalStar_proved)) n F H χ ψ L hb hoff
  exact ⟨(hs hy).1, (hs hy).2, endpoint_splice_proved L n hy hs hb.1.joint⟩

/-- With the complete endpoint identity retained, the geometric consumer has no off-fiber
premise. Its improving alternative contains charts on both original finer sources. -/
theorem endpoint_splice_aligned (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hphys : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n) :
    Reflection L ∨
      ∃ A B : Chart, A.IsProperLegal ∧ B.IsProperLegal ∧ A.IsChartOf L.E ∧ B.IsChartOf L.U ∧
        A.ω = B.ω ∧ cellSchur A.D = cellSchur B.D ∧
        A.score < (Chart.mk L.V L.μ).score ∧ B.score < (Chart.mk L.V' L.μ).score := by
  rcases endpoint_splice_proved L n hy hphys hJ with h | h
  · exact Or.inl h
  · exact Or.inr (aligned_improvement_witnesses L h)

/-- The separate signed-terminal comparison on the actual case-(a) marked branch, with the
positive, EMPTY and mixed upper endpoint exits supplied. -/
theorem terminal_signed_marked_off : TerminalSignedOffMarked :=
  terminalSignedOffMarked_of
    (terminalEndpointOff_of_off
      (fun n F H χ ψ L hb hoff hy => by
        obtain ⟨hA, hB, -⟩ := endpoint_splice_physical_off hb hoff hy
        exact ⟨hA, hB⟩)
      (mixedUpperEndpointOff_of_principalStar principalStar_proved))

/-- The actual row-two composite is strictly smaller than the held source, for the horizontal
ordinary or EMPTY finer. -/
theorem two_copy_card_lt_landing (L : LandingData) (hca : L.μ.case = .a) :
    (twoCopy L.μ).card < L.E.card := by
  have hdom : ∃ d ∈ L.V, d + (0, 1) ∈ L.V := by
    by_contra hno
    push Not at hno
    exact landing_outer_not_column_cur L (column_of_no_domino L.connV hno)
  obtain ⟨d, hd, hd'⟩ := hdom
  have ho : ¬ L.μ.case.IsMixed := by simp [hca, AttachCase.IsMixed]
  let u := content d • L.μ.v + d.1 • eCell
  have sub : translate u (twoCopy L.μ) ⊆ L.E := by
    intro y hy
    rw [mem_translate] at hy
    change y - u ∈ L.μ.compose row2 at hy
    obtain ⟨x, hx, hxE⟩ := (MarkedInner.compose_of_ordinary row2_connected.2.1 ho).1 hy
    change y ∈ L.μ.compose L.V
    refine (MarkedInner.compose_of_ordinary L.connV.2.1 ho).2 ⟨d + x, ?_, ?_⟩
    · simp only [row2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rwa [show d + ((0 : ℤ), (0 : ℤ)) = d from add_zero d]
      · exact hd'
    · have orig : ∀ (A : Diagram) (a : ℤ × ℤ),
          L.μ.origin A a = content a • L.μ.v + a.1 • eCell := by
        intro A a
        unfold MarkedInner.origin
        rw [hca]
      rw [mem_translate, orig] at hxE ⊢
      convert hxE using 1
      simp only [u, content_add, Prod.fst_add, add_smul]
      abel
  have hsz : (span (twoCopy L.μ) : ℤ) < span L.E := by
    change (span (L.μ.compose row2) : ℤ) < span (L.μ.compose L.V)
    rw [MarkedInner.span_compose row2_connected L.legal,
      MarkedInner.span_compose L.connV L.legal, isDomino_row2.span]
    have hper := L.legal.period_pos
    have hV : (3 : ℤ) ≤ span L.V := by exact_mod_cast L.span_ge
    have hmul := mul_lt_mul_of_pos_right (show (2 : ℤ) < span L.V by omega) hper
    push_cast
    omega
  rw [← SkewGluing.card_translate u (twoCopy L.μ)]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, fun he => ?_⟩)
  have e := congrArg SkewGluing.span he
  rw [span_translate] at e
  exact (ne_of_lt hsz) (by exact_mod_cast e)

/-- The positive ordinary amplified comparison with the two-copy equation and finite shape
supplied. `CurrentEq` is the retained physical current at the active landing. -/
theorem ordinary_amplified_marked_actual {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℤ} {jk : Fin (cellProfile L.μ.E).1} {jk' : Fin (cellProfile L.μ.rotate.E).1} {i : ℤ}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hph : L.μ.IsPhases s t)
    (hpair : OrdinaryPairMarked L.μ s t L.δ jk jk' i) (hpriv : PrivatePair L.μ s t L.δ jk i) :
    (twoCopy L.μ).card < L.E.card ∧ (Reflection L ∨ ImprovingChart L) := by
  have hsh := (landingShapesCur_of_I landingBranchIInput_of_opposite_columns).ordinaryShape
    n F H χ ψ L hb hcur hW hca s t hph
  exact ⟨two_copy_card_lt_landing L hca,
    ordinaryAmplifiedMarked_of ordinaryTwoCopyPairMarked_of n F H χ ψ L s t jk jk' i hW hca hph
      hb hcur hsh (ordinary_twoCopy_coframes L.legal hW hca hph) hpair hpriv⟩

/-- The EMPTY amplified comparison uses its own two-copy equation. -/
theorem empty_amplified_actual : EmptyAmplifiedCur :=
  emptyAmplifiedCur_of empty_twoCopy_pair_cur

/-- The EMPTY amplified comparison derives its finite shape and retains the strict area of `Z`. -/
theorem empty_amplified_actual_with_area {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ)
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hW : L.μ.W = ∅)
    (hj : properCols (cellProfile L.μ.rotate.E).2 jk' = properCols (cellProfile L.μ.E).2 jk)
    (hi : ∀ x, (cellProfile L.μ.E).2.xi x ≠ i)
    (hi' : ∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ i)
    (hpair : ∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧
      cofaceG (cellProfile L.μ.rotate.E).2 jk' =
        (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
      cofaceP (cellProfile L.μ.rotate.E).2 i =
        (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 i)
    (hi0 : 0 < i) (hj0 : 0 < properCols (cellProfile L.μ.E).2 jk)
    (hir : i < L.μ.period) (hjr : properCols (cellProfile L.μ.E).2 jk < L.μ.period)
    (heq : i + properCols (cellProfile L.μ.E).2 jk = L.μ.period - L.w) :
    (twoCopy L.μ).card < L.E.card ∧ (Reflection L ∨ ImprovingChart L) := by
  have hsh := (landingShapesCur_of_I landingBranchIInput_of_opposite_columns).emptyShape
    n F H χ ψ L hb hcur hW
  exact ⟨two_copy_card_lt_landing L (MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩),
    empty_amplified_actual n F H χ ψ L jk jk' i hb hcur hsh hW hj hi hi' hpair hi0 hj0 hir hjr heq⟩

/-- The literal self-reflection hypothesis of `rt:self-inner` gives the full marked reflection in
the unchanged ordinary or EMPTY gauge, and hence the prescribed fiber. -/
theorem self_inner_literal_fiber {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hord : ¬ L.μ.case.IsMixed)
    (hJ : ∃ t, SkewGluing.rotate L.μ.E = translate t L.μ.E) : MainFiber H χ := by
  have hcases : L.μ.case = .a ∨ L.μ.case = .b := by
    cases h : L.μ.case <;> simp_all [AttachCase.IsMixed]
  obtain ⟨t, ht⟩ := hJ
  exact selfInner_of_two principalStar_proved selfInnerReader_proved n F H χ ψ L hb
    (rotate_equivTranslate_of_diagram L.legal hcases ht)

/-- The positive no-reader residue data give the actual full fold before invoking any source
minimum. The coprime possibility is excluded by the orbit of the occupied phase `s`. -/
theorem self_inner_positive_fold (L : LandingData) {s t : ℤ} (hW : L.μ.W.Nonempty)
    (hca : L.μ.case = .a) (hph : L.μ.IsPhases s t) (hshift : FullShift L s) : ImprovingChart L := by
  have hrc := L.legal.period_toNat_cast
  obtain ⟨hpos, hlt⟩ := shiftNat_pos_lt L (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩)
  set r := L.μ.period.toNat
  set d := shiftNat L
  set g := Nat.gcd d r
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
  have hg2 : 2 ≤ g := by
    by_contra hn
    have hcop : Nat.Coprime d r := by unfold Nat.Coprime; omega
    let _ : NeZero r := ⟨by omega⟩
    let T := toZMod r (nativeRowSet L.μ.E r s.toNat)
    have hsT : (s.toNat : ZMod r) ∈ T :=
      Finset.mem_image.2 ⟨s.toNat, Finset.mem_insert_self _ _, rfl⟩
    have orbit : ∀ j : ℕ, (s.toNat : ZMod r) + j * (d : ZMod r) ∈ T := by
      intro j
      induction j with
      | zero => simpa using hsT
      | succ j ih =>
        have := hshift.1 _ ih
        push_cast
        rwa [add_one_mul, ← add_assoc]
    have hu : IsUnit (d : ZMod r) := (ZMod.unitOfCoprime d hcop).isUnit
    have h0 := orbit ((-(s.toNat : ZMod r)) * hu.unit⁻¹).val
    rw [ZMod.natCast_zmod_val, mul_assoc,
      show ((hu.unit⁻¹ : (ZMod r)ˣ) : ZMod r) * (d : ZMod r) = 1 from hu.val_inv_mul, mul_one,
      add_neg_cancel] at h0
    obtain ⟨k, hk, hk0⟩ := Finset.mem_image.1 h0
    have hs1 := hph.1
    have hs2 := hph.2.1
    have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
    have hvr := (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩).width_lt_period
    have hkr : k < r := by
      rcases Finset.mem_insert.1 hk with rfl | hk
      · omega
      · exact Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    have : k = 0 := by
      have := (ZMod.natCast_eq_natCast_iff' k 0 r).1 (by rw [hk0]; simp)
      rwa [Nat.mod_eq_of_lt hkr, Nat.zero_mod] at this
    subst this
    rcases Finset.mem_insert.1 hk with h | h
    · omega
    · exact absurd (Finset.mem_filter.1 h).2.1 (by norm_num)
  have hsh : NativeShift L s t := ⟨fun b hb _ => hshift.1 b hb, fun c hc _ => hshift.2 c hc⟩
  obtain ⟨hB, hC⟩ := nativeCycles L s t L.legal hW hca hph hsh hg2
  have hgr : g ∣ r := Nat.gcd_dvd_right _ _
  have hglt : g < r := lt_of_le_of_lt (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hlt
  obtain ⟨κ, hκ, hJ, hp, -⟩ := ordinary_fold L.legal hW hca hph hg2 hgr hglt hB hC
  refine ⟨κ, hκ, hJ, ?_, ?_⟩
  · rw [hp, ← hrc]; exact_mod_cast hgr
  · rw [hp, ← hrc]; exact_mod_cast hglt

/-- The actual no-reader geometry before the minimum is invoked. In the EMPTY coprime case
the inner is a line; in the other cases one obtains the proper divisor root. -/
theorem self_inner_no_reader_geometry (L : LandingData) (hno : SelfInnerNoReader L)
    (hca : L.μ.W = ∅ ∨ L.μ.case = .a) : LineInner L.μ ∨ ImprovingChart L := by
  rcases hno with ⟨hW, hd, hk⟩ | ⟨hW, s, t, hph, hshift⟩
  · rcases Nat.lt_or_ge (Nat.gcd L.μ.period.toNat L.w) 2 with hg1 | hg2
    · have hg : Nat.gcd L.μ.period.toNat L.w = 1 := by
        have := Nat.gcd_pos_of_pos_right L.μ.period.toNat hd.w_pos
        omega
      have hall := empty_all_rows hd hk hg
      have hsp := hd.span_eq
      refine Or.inl (line_of_const hd.conn (by have := hd.w_pos; have := hd.w_lt; omega)
        (b := 1) (Or.inr rfl) (Or.inl fun j hj => ?_))
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
      rw [closedX_interior (by omega) h2]
      exact hall j (by omega) (by omega)
    · obtain ⟨K, A, u, hK, hA, hspK, -, hJ, hA2, hK2, -, -⟩ := hd.exists_chart hg2
      have hKl : (emptyMarkH K).IsLegal := emptyMarkH_isLegal hK
      have hper : (emptyMarkH K).period = (Nat.gcd L.μ.period.toNat L.w : ℤ) := by
        rw [OrdinaryFold.emptyMarkH_period hK, hspK]
      have hrc := L.legal.period_toNat_cast
      refine Or.inr ⟨⟨A, emptyMarkH K⟩, ⟨hA, hA2, hK2, hKl⟩, ⟨u, hJ⟩, ?_, ?_⟩
      · change (emptyMarkH K).period ∣ _
        rw [hper, ← hrc]; exact_mod_cast Nat.gcd_dvd_left _ _
      · change (emptyMarkH K).period < _
        rw [hper, ← hrc]; exact_mod_cast hd.gcd_lt
  · exact Or.inr (self_inner_positive_fold L hW
      (hca.resolve_left (Finset.nonempty_iff_ne_empty.mp hW)) hph hshift)

end SkewRibbonRecognition
