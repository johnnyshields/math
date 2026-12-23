-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ActualSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ActualSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ActualSupport.lean (dependency closure of the cell admission)
import SkewGluing.Decoder
import SkewCoframeRigidity.Coframe.Algebra
import SkewCoframeRigidity.Coframe.Coherent
import SkewRibbonRecognition.Comparison.SourceChart
import SkewRibbonRecognition.Endpoints.BitsBetas
import SkewRibbonRecognition.Endpoints.SplicePartA

/-!
# The source-chart support from the actual finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-flags`, `ph:mixed-flags`, `ph:source-chart`).

The support hypotheses `ChartSupport` and `MixedChartSupport` of the returned-coordinate charts
are discharged for the actual finer `J = μ.E` of a legal marked inner `μ` of period `r`, width
`v` and phases `(s, t)`, with seed the actual normalized rational chart `H = P'/G'` of `J`: the
numerator `P' = [HG']_{<N_J}` and the right coframe `G'` of the profile of `J`.

* The returned exponent.  Composing `μ` with a single cell reproduces `J` up to translation, so
  the port table at block `1` reads the closed words of `J` at `r + s` against those of a cell:
  in case (a) the row word is `1` there (`ordinary_rs_mem_betaX`), and in case (d) the column
  word is `0` (`mixed_rs_not_mem_betaY`).  This is `r + X_W ⊆ X_J` at the contact `s ∈ X_W`
  of `ph:ordinary-flags`, and `r + s ∉ Y_J` of `ph:mixed-flags`.
* The seed.  The numerator vanishes at every row of `J` (the null record, with the top row
  beyond the truncation), the coframe vanishes at every absent column, and both have degree
  below `N_J`.

`chartSupport_actual` and `mixedChartSupport_actual` assemble the support hypotheses over any
field of letters, the ordinary one where the proper determinant is nonzero;
`chartSupport_actual_coh` instantiates it at the coherent letters, where the proper determinant
of a connected board is nonzero.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Polynomial

/-! ### The closed words of the finer at the returned exponent -/

theorem span_eq_xi_zero {D : Diagram} (hD : IsConnectedSkew D) :
    (span D : ℤ) = (cellProfile D).2.xi 0 := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have := span_translate (D := (cellProfile D).2.cells) v
  rw [← hv] at this
  rw [this]
  exact Profile.span_cells _

theorem Xw_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k ≤ (span D : ℤ)) : Xw (translate v D) k = Xw D k := by
  rcases h2.lt_or_eq with h2 | h2
  · rw [Xw_of_mem h1 (by rwa [span_translate]), Xw_of_mem h1 h2, wordB_translate hD v h1 h2]
  · subst h2
    have := Xw_span (P := translate v D) (by rw [span_translate]; omega)
    rw [span_translate] at this
    rw [this, Xw_span h1]

theorem Yw_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k ≤ (span D : ℤ)) : Yw (translate v D) k = Yw D k := by
  rcases h2.lt_or_eq with h2 | h2
  · rw [Yw_of_mem h1 (by rwa [span_translate]), Yw_of_mem h1 h2, wordA_translate hD v h1 h2]
  · subst h2
    have := Yw_span (P := translate v D) (by rw [span_translate]; omega)
    rw [span_translate] at this
    rw [this, Yw_span h1]

/-- The single cell. -/
def cell1 : Diagram := {(0, 0)}

theorem cell1_connected : IsConnectedSkew cell1 := isConnectedSkew_singleton _

theorem span_cell1 : (span cell1 : ℤ) = 1 := by
  have := span_eq_of_isConnectedSkew cell1_connected
  have h1 : maxContent cell1 = 0 := by decide
  have h2 : minContent cell1 = 0 := by decide
  omega

/-- The phases of a legal marked inner lie in `[0, w]`. -/
theorem hasPhases_bounds {μ : MarkedInner} {s t : ℤ} (hph : μ.HasPhases s t) :
    0 ≤ s ∧ s ≤ μ.width ∧ 0 ≤ t ∧ t ≤ μ.width := by
  rcases hph with ⟨-, rfl, rfl⟩ | ⟨-, h⟩
  · omega
  · obtain ⟨h1, h2, h3, h4, -⟩ := h
    unfold MarkedInner.widthZ at h2 h4
    omega

/-- The period of a legal marked inner is positive and its span is `r + w`. -/
theorem period_span {μ : MarkedInner} (hμ : μ.IsLegal) :
    1 ≤ μ.period ∧ (span μ.E : ℤ) = μ.period + μ.width := by
  have hnar := hμ.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  exact ⟨by omega, hμ.1.span_eq⟩

/-- The block-one port of the single-cell composite: the closed words of the inner at `r + s`
and `r + t` read the closed words `X = 1`, `Y = 0` of a cell at its end. -/
theorem port_one {μ : MarkedInner} (hμ : μ.IsLegal) {s t : ℤ} (hph : μ.HasPhases s t) :
    portDecode μ.case s t μ.period μ.E 1 = (1, 0) := by
  have hp := hμ.compose_ports hph cell1_connected 1 (by omega) (by rw [span_cell1])
  have h1 : Xw cell1 1 = 1 := by have := Xw_span (P := cell1) (by rw [span_cell1]); rwa [span_cell1] at this
  have h2 : Yw cell1 1 = 0 := by have := Yw_span (P := cell1) (by rw [span_cell1]); rwa [span_cell1] at this
  rw [h1, h2, cell1, MarkedInner.compose_singleton'] at hp
  obtain ⟨hr, hsp⟩ := period_span hμ
  obtain ⟨hs0, hsw, ht0, htw⟩ := hasPhases_bounds hph
  have hE := hμ.1.1
  have e1 : ∀ x, 0 ≤ x → x ≤ (μ.width : ℤ) →
      Xw (translate (μ.origin {(0, 0)} (0, 0)) μ.E) (1 * μ.period + x) = Xw μ.E (1 * μ.period + x) :=
    fun x h0 h1 => Xw_translate hE _ (by omega) (by omega)
  have e2 : ∀ x, 0 ≤ x → x ≤ (μ.width : ℤ) →
      Yw (translate (μ.origin {(0, 0)} (0, 0)) μ.E) (1 * μ.period + x) = Yw μ.E (1 * μ.period + x) :=
    fun x h0 h1 => Yw_translate hE _ (by omega) (by omega)
  cases hc : μ.case <;> rw [hc] at hp <;> simp only [portDecode] at hp ⊢ <;>
    simpa only [e1 _ hs0 hsw, e1 _ ht0 htw, e2 _ hs0 hsw, e2 _ ht0 htw] using hp

/-- A position `1 ≤ k ≤ N_D` with closed row word `1` is a row beta of a connected `D`. -/
theorem mem_betaX_of_Xw {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k ≤ (span D : ℤ)) (hX : Xw D k = 1) : k ∈ betaX D := by
  rcases h2.lt_or_eq with h2 | h2
  · rw [Xw_of_mem h1 h2, Endpoints.wordB_eq_betaX hD h1 h2] at hX
    by_contra h
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)] at hX
    exact absurd hX (by norm_num)
  · rw [h2, span_eq_xi_zero hD]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

/-- A position `1 ≤ k ≤ N_D` with closed column word `0` is not a column beta of `D`. -/
theorem not_mem_betaY_of_Yw {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k ≤ (span D : ℤ)) (hY : Yw D k = 0) : k ∉ betaY D := by
  rcases h2.lt_or_eq with h2 | h2
  · rw [Yw_of_mem h1 h2, Endpoints.wordA_eq_betaY hD h1 h2] at hY
    intro h
    rw [if_pos h] at hY
    exact absurd hY (by norm_num)
  · rw [h2, span_eq_xi_zero hD]
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    set P := (cellProfile D).2
    have h3 := P.xi_sub_zeta j
    have h4 := P.r_pos j
    have h5 : P.xi j ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le j)
    omega

/-- **`ph:ordinary-flags`, the returned row.**  For a legal marked inner of case (a) with
phases `(s, t)`, `r + s` is a row of the finer: `s ∈ X_W` and `r + X_W ⊆ X_J`. -/
theorem ordinary_rs_mem_betaX {μ : MarkedInner} (hμ : μ.IsLegal) {s t : ℤ}
    (hph : μ.HasPhases s t) (hc : μ.case = .a) : μ.period + s ∈ betaX μ.E := by
  have hp := port_one hμ hph
  rw [hc] at hp
  simp only [portDecode, Prod.mk.injEq, one_mul] at hp
  obtain ⟨hr, hsp⟩ := period_span hμ
  obtain ⟨hs0, hsw, -, -⟩ := hasPhases_bounds hph
  exact mem_betaX_of_Xw hμ.1.1 (by omega) (by omega) hp.1

/-- **`ph:mixed-flags`, the returned column.**  For a legal marked inner of case (d) with phases
`(s, t)`, `r + s` is not a column of the finer. -/
theorem mixed_rs_not_mem_betaY {μ : MarkedInner} (hμ : μ.IsLegal) {s t : ℤ}
    (hph : μ.HasPhases s t) (hc : μ.case = .d) : μ.period + s ∉ betaY μ.E := by
  have hp := port_one hμ hph
  rw [hc] at hp
  simp only [portDecode, Prod.mk.injEq, one_mul] at hp
  obtain ⟨hr, hsp⟩ := period_span hμ
  obtain ⟨hs0, hsw, -, -⟩ := hasPhases_bounds hph
  exact not_mem_betaY_of_Yw hμ.1.1 (by omega) (by omega) (by omega)

/-! ### The seed of the actual normalized chart -/

section Seed

open SkewCoframeRigidity.Coframe

variable {L : Type*} [Field L] (h : ℕ → L) {n : ℕ} (P : Profile n)

theorem span_betaDiagramOf : (SkewCoframeRigidity.Coframe.span (betaDiagramOf P) : ℤ) = P.xi 0 := by
  rw [span_cast]
  unfold SkewCofactorIndependence.BetaDiagram.largestLabel
  simp [betaDiagramOf, P.zeta_last]

theorem rowPos_betaDiagramOf (i : Fin n) : (rowPos (betaDiagramOf P) i : ℤ) = P.xi i.succ := by
  rw [rowPos_cast]; simp [betaDiagramOf, P.zeta_last]

theorem colPos_betaDiagramOf (j : Fin n) :
    (colPos (betaDiagramOf P) j : ℤ) = P.zeta j.castSucc := by
  rw [colPos_cast]; simp [betaDiagramOf, P.zeta_last]

/-- The numerator `P' = [HG']_{<N}` vanishes at every row of the profile: at the top row by
truncation, at the others by the null record. -/
theorem numerator_null (hT : (properMatrixOf h (betaDiagramOf P)).det ≠ 0) (x : ℕ)
    (hx : ∃ i, P.xi i = x) : (numeratorOfProfile h P).coeff x = 0 := by
  obtain ⟨i, hi⟩ := hx
  unfold numeratorOfProfile
  have hsp := span_betaDiagramOf P
  refine Fin.cases (motive := fun i => P.xi i = x → (numeratorOf h (betaDiagramOf P)).coeff x = 0)
    (fun h0 => ?_) (fun i hi => ?_) i hi
  · rw [numeratorOf_coeff, ite_eq_right (by omega)]
  · have := rowPos_betaDiagramOf P i
    have e : rowPos (betaDiagramOf P) i = x := by omega
    rw [← e]
    exact numeratorOf_coeff_rowPos h _ hT i

/-- The numerator has degree below `N`. -/
theorem natDegree_numerator_lt : (numeratorOfProfile h P).natDegree < (P.xi 0).toNat := by
  have hsp := span_betaDiagramOf P
  have hpos := SkewCoframeRigidity.Coframe.span_pos (betaDiagramOf P)
  have hlt : (numeratorOfProfile h P).natDegree < SkewCoframeRigidity.Coframe.span (betaDiagramOf P) := by
    by_cases h0 : numeratorOfProfile h P = 0
    · rw [h0, natDegree_zero]; exact hpos
    · by_contra hge
      push_neg at hge
      apply leadingCoeff_ne_zero.mpr h0
      unfold leadingCoeff numeratorOfProfile
      rw [numeratorOf_coeff, ite_eq_right (by unfold numeratorOfProfile at hge; omega)]
  omega

/-- The right coframe vanishes at every positive non-column. -/
theorem coframe_null (y : ℕ) (hy0 : 0 < y) (hy : ¬ ∃ j, P.zeta j = y) :
    (rightCoframe h P).coeff y = 0 := by
  unfold rightCoframe
  rw [coframeOf_eq_uniPoly]
  refine uniPoly_coeff_of_ne _ _ y hy0 fun j hj => hy ⟨j.castSucc, ?_⟩
  have := colPos_betaDiagramOf P j
  omega

/-- The right coframe has degree below `N`. -/
theorem natDegree_coframe_lt : (rightCoframe h P).natDegree < (P.xi 0).toNat := by
  have hsp := span_betaDiagramOf P
  have hpos := SkewCoframeRigidity.Coframe.span_pos (betaDiagramOf P)
  set D := betaDiagramOf P
  have hlt : (uniPoly (coframeVecOf h D) (colPos D)).natDegree
      < SkewCoframeRigidity.Coframe.span D := by
    rw [Polynomial.natDegree_lt_iff_degree_lt (by
      intro h0
      have := congrArg (fun p => Polynomial.coeff p 0) h0
      simp only [uniPoly_coeff_zero_of_pos _ _ (colPos_pos D), Polynomial.coeff_zero] at this
      exact one_ne_zero this)]
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    have hm' : SkewCoframeRigidity.Coframe.span D ≤ m := by exact_mod_cast hm
    rw [uniPoly_coeff, ite_eq_right (by omega), zero_add]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => ?_
    have := colPos_lt_span D j
    omega
  change (uniPoly (coframeVecOf h D) (colPos D)).natDegree < _
  omega

end Seed

/-! ### Assembly -/

section Assembly

open SkewCoframeRigidity.Coframe

variable {L : Type*} [Field L] (h : ℕ → L)

theorem natCast_toNat_mem_betaX {D : Diagram} {x : ℤ} (hx0 : 0 ≤ x) (hx : x ∈ betaX D) :
    x.toNat ∈ betaXNat D := by
  rw [mem_betaXNat, Int.toNat_of_nonneg hx0]; exact hx

theorem natCast_toNat_not_mem_betaY {D : Diagram} {x : ℤ} (hx0 : 0 ≤ x) (hx : x ∉ betaY D) :
    x.toNat ∉ betaYNat D := by
  rw [mem_betaYNat, Int.toNat_of_nonneg hx0]; exact hx

theorem coeff_C_mul_eq_zero {p : L[X]} {c : L} {k : ℕ} (hp : p.coeff k = 0) :
    (C c * p).coeff k = 0 := by
  rw [coeff_C_mul, hp, mul_zero]

/-- **`ph:source-chart`, the ordinary support from the actual finer.**  For a legal marked inner
`μ` of case (a), period `r`, width `v` and phases `(s, t)`, and any scalar multiple of the actual
normalized chart `(P', G')` of the finer `J = μ.E` over letters with nonzero proper determinant,
the ordinary chart on the missing-row and present-column outside sets of `J` satisfies the
support hypotheses. -/
theorem chartSupport_actual {μ : MarkedInner} (hμ : μ.IsLegal) {s t : ℤ}
    (hph : μ.HasPhases s t) (hc : μ.case = .a)
    (hT : (properMatrixOf h (betaDiagramOf (cellProfile μ.E).2)).det ≠ 0) (M : ℕ) (c : L) :
    ChartSupport M μ.period.toNat s.toNat
      (ordinaryWaveSet M μ.period.toNat μ.width (betaXNat μ.E))
      (presentWaveSet M μ.period.toNat μ.width (betaYNat μ.E))
      (C c * numeratorOfProfile h (cellProfile μ.E).2) (C c * rightCoframe h (cellProfile μ.E).2) := by
  obtain ⟨hr, hsp⟩ := period_span hμ
  obtain ⟨hs0, hsw, -, -⟩ := hasPhases_bounds hph
  have hnar := hμ.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hxi := span_eq_xi_zero hμ.1.1
  have hrs := ordinary_rs_mem_betaX hμ hph hc
  refine chartSupport_of_flags (by omega) (by omega) _ _ _ _ ?_ ?_ ?_ ?_
  · have := natCast_toNat_mem_betaX (by omega) hrs
    rwa [show (μ.period + s).toNat = μ.period.toNat + s.toNat by omega] at this
  · intro x hx
    refine coeff_C_mul_eq_zero (numerator_null h _ hT x ?_)
    rw [mem_betaXNat] at hx
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, hi⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    have := natDegree_numerator_lt h (cellProfile μ.E).2
    omega
  · refine (natDegree_C_mul_le _ _).trans ?_
    have := natDegree_coframe_lt h (cellProfile μ.E).2
    omega

/-- **`ph:source-chart`, the mixed support from the actual finer.**  For a legal marked inner of
case (d), the mixed chart on the actual finer satisfies the support hypotheses. -/
theorem mixedChartSupport_actual {μ : MarkedInner} (hμ : μ.IsLegal) {s t : ℤ}
    (hph : μ.HasPhases s t) (hc : μ.case = .d) (M : ℕ) (c : L) :
    MixedChartSupport M μ.period.toNat s.toNat
      (missingWaveSet M μ.period.toNat μ.width (betaXNat μ.E))
      (presentWaveSet M μ.period.toNat μ.width (betaYNat μ.E))
      (C c * numeratorOfProfile h (cellProfile μ.E).2) (C c * rightCoframe h (cellProfile μ.E).2) := by
  obtain ⟨hr, hsp⟩ := period_span hμ
  obtain ⟨hs0, hsw, -, -⟩ := hasPhases_bounds hph
  have hnar := hμ.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hxi := span_eq_xi_zero hμ.1.1
  have hrs := mixed_rs_not_mem_betaY hμ hph hc
  refine mixedChartSupport_of_flags (by omega) (by omega) _ _ _ _ ?_ ?_ ?_ ?_
  · have := natCast_toNat_not_mem_betaY (by omega) hrs
    rwa [show (μ.period + s).toNat = μ.period.toNat + s.toNat by omega] at this
  · intro y _ hy
    refine coeff_C_mul_eq_zero (coframe_null h _ y ?_ ?_)
    · rcases Nat.eq_zero_or_pos y with rfl | hy0
      · exfalso
        apply hy
        rw [mem_betaYNat]
        exact Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, by
          simp [(cellProfile μ.E).2.zeta_last]⟩
      · exact hy0
    · rintro ⟨j, hj⟩
      apply hy
      rw [mem_betaYNat]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    have := natDegree_numerator_lt h (cellProfile μ.E).2
    omega
  · refine (natDegree_C_mul_le _ _).trans ?_
    have := natDegree_coframe_lt h (cellProfile μ.E).2
    omega

/-- The ordinary support at the coherent letters, where the proper determinant of the connected
finer is nonzero. -/
theorem chartSupport_actual_coh {μ : MarkedInner} (hμ : μ.IsLegal) {s t : ℤ}
    (hph : μ.HasPhases s t) (hc : μ.case = .a) (M : ℕ) (c : CohField) :
    ChartSupport M μ.period.toNat s.toNat
      (ordinaryWaveSet M μ.period.toNat μ.width (betaXNat μ.E))
      (presentWaveSet M μ.period.toNat μ.width (betaYNat μ.E))
      (C c * numeratorOfProfile cohLetters (cellProfile μ.E).2)
      (C c * rightCoframe cohLetters (cellProfile μ.E).2) :=
  chartSupport_actual cohLetters hμ hph hc
    (properDet_cohLetters_ne_zero (Endpoints.betaDiagramOf_connected _)) M c

end Assembly

end SkewRibbonRecognition.Comparison
