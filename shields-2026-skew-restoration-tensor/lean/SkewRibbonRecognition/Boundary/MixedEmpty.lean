-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmpty.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmpty.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmpty.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.WholeRotation
import SkewRibbonRecognition.Reduction.ProbeSmall
import SkewRibbonPeriod.Empty.RowCount
import SkewRibbonPeriod.Empty.WeightedPeeling
import SkewRibbonRecognition.Comparison.TwoCopyWords
import SkewRibbonRecognition.Children.ChartBridge
import SkewRibbonRecognition.Endpoints.BitsBetas

/-!
# An empty upper over a mixed inner: the domino selectors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the first two paragraphs of the proof: the alignment
of the actual EMPTY uppers, the agreement of the domino selectors by the row count, and the
two-junction identity `rt:empty-junction`.

* `empty_junction`: for the empty mark on a connected `E`,
  `s_E² = s_{Row₂ ∘_∅ E} + s_{Col₂ ∘_∅ E}`.
* `empty_domino`: an empty mark over a domino outer gives the row-domino parent with
  `2t - 1` rows or the column-domino parent with `2t` rows, `t` the row count of the inner.
* `twoCopy_eq_of_ctx`: on a landing with empty original upper and a two-cell original outer, the
  row-domino parents of `E` and `U` have equal functions.
* `shiftClosed_mixed`, `mixed_empty_pencil`: on a type-(d) finer the row labels of `E` are closed
  under subtracting `r` while positive, and the substitution `h_j ↦ h_j + ζ h_{j-r}` gives the
  pencil `rt:mixed-empty-pencil`: `[ζ^{L+1}] P_E = (-1)^L ∑_{b=1}^r ℓ_{b+Lr} Q_b`.
* `MixedEmptyCore` is the remaining assertion of `rt:mixed-empty`: on a type-(d) finer, the
  equality of the row-domino parents and `s_V = s_V'` force `V' = V` up to translation.
  `mixedEmptyUpper_of_core` derives the branch input `MixedEmptyUpper` from it, with type (c)
  reduced to type (d) by whole rotation.

**Differs from the paper's route.**  The paper obtains the domino upper from the span identity
`N + (k - 1) p' = 2N`; here the competing upper has width zero by the width equality of
`RibbonWidth`, and the span of its outer is read off the span of the composite.  The two-junction
identity is proved through the composition homomorphism of the marked-factor theory, which sends
`h₁` to `s_E` and has normalizer one at an empty mark over a ribbon, instead of by Laplace
expansion.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonRecognition.Comparison

/-! ### Empty marks -/

/-- A legal mark of width zero is the horizontal empty mark of its inner. -/
theorem eq_emptyMarkH_of_width {η : MarkedInner} (hη : η.IsLegal) (hw : η.width = 0) :
    η = emptyMarkH η.E := by
  have hW : η.W = ∅ := by
    unfold MarkedInner.width span contents at hw
    exact Finset.image_eq_empty.mp (Finset.card_eq_zero.mp hw)
  obtain ⟨h1, h2, h3⟩ := (show η.IsLegalEmpty from ⟨hη, hW⟩).isEmptyMark
  cases η
  simp_all [emptyMarkH]

theorem emptyMarkH_translate (t : ℤ × ℤ) (X : Diagram) :
    emptyMarkH (translate t X) = (emptyMarkH X).translate t := by
  unfold emptyMarkH MarkedInner.translate
  rw [MarkedInner.vH_translate]; simp [SkewGluing.translate]

/-- The row-domino parent `Row₂ ∘_∅ X` of the empty mark. -/
def emptyRow (X : Diagram) : Diagram := (emptyMarkH X).compose (rowCells 0 2)

theorem cellSchur_emptyRow_translate (t : ℤ × ℤ) (X : Diagram) :
    cellSchur (emptyRow (translate t X)) = cellSchur (emptyRow X) := by
  unfold emptyRow
  rw [emptyMarkH_translate, MarkedInner.compose_translate, cellSchur_translate]

theorem emptyRow_eq_twoCopy (X : Diagram) : emptyRow X = twoCopy (emptyMarkH X) := by
  unfold emptyRow twoCopy row2
  rw [rowTwo_eq]

/-- A diagram of two cells holds no `2 × 2` block. -/
theorem gaugeRibbon_of_card_two {D : Diagram} (hD : IsConnectedSkew D) (h2 : D.card = 2) :
    GaugeExample.IsRibbon D := by
  refine ⟨hD, fun x hx hblk => ?_⟩
  obtain ⟨h1, h2', -⟩ := hblk
  have hsub : ({x, x + (0, 1), x + (1, 0)} : Finset (ℤ × ℤ)) ⊆ D := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have h3 : ({x, x + (0, 1), x + (1, 0)} : Finset (ℤ × ℤ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; simp [Prod.ext_iff] at h
    · simp [Prod.ext_iff]
  have := Finset.card_le_card hsub
  omega

/-- The composition homomorphism of an empty mark agrees with the composite over a domino. -/
theorem compositionMap_empty_domino {X : Diagram} (hX : IsConnectedSkew X) {D : Diagram}
    (hD : IsDomino D) :
    compositionMap (emptyMarkH X) (cellSchur D) = cellSchur ((emptyMarkH X).compose D) := by
  rw [compositionMap_cellSchur (emptyMarkH_isLegal hX) hD.connected,
    SkewRibbonPeriod.fullNormalizer_empty_ribbon (gaugeRibbon_of_card_two hD.connected hD.card),
    one_mul]

/-- **`rt:empty-junction`.**  For the empty mark on a connected `X`,
`s_X² = s_{Row₂ ∘_∅ X} + s_{Col₂ ∘_∅ X}`. -/
theorem empty_junction {X : Diagram} (hX : IsConnectedSkew X) :
    cellSchur X ^ 2 = cellSchur (emptyRow X) +
      cellSchur ((emptyMarkH X).compose (antitranspose (rowCells 0 2))) := by
  have hrow : IsDomino (rowCells 0 2) := ⟨0, Or.inl translate_zero.symm⟩
  have hcol : IsDomino (antitranspose (rowCells 0 2)) := ⟨0, Or.inr translate_zero.symm⟩
  have e1 := compositionMap_empty_domino hX hrow
  have e2 := compositionMap_empty_domino hX hcol
  rw [cellSchur_rowTwo'] at e1
  rw [cellSchur_antitranspose, cellSchur_rowTwo', schurInvolution_hPos, elem_two_eq,
    pPoly_one, map_sub, map_pow, compositionMap_h_one] at e2
  have hE : (emptyMarkH X).E = X := rfl
  rw [hE] at e2
  unfold emptyRow
  rw [← e1, ← e2]; ring

theorem numRows_rowCells_two : numRows (rowCells 0 2) = 1 := by
  rw [rowTwo_eq]; decide

theorem numRows_antitranspose_rowCells_two : numRows (antitranspose (rowCells 0 2)) = 2 := by
  rw [antitranspose_rowTwo]; decide

/-- **The two domino parents.**  The empty mark over a domino outer gives either the row-domino
parent, with `2t - 1` rows, or the complementary function `s_X² - s_{Row₂ ∘_∅ X}`, with `2t`
rows, where `t` is the row count of `X`. -/
theorem empty_domino {X : Diagram} (hX : IsConnectedSkew X) {D : Diagram} (hD : IsDomino D) :
    (cellSchur ((emptyMarkH X).compose D) = cellSchur (emptyRow X) ∧
        (numRows ((emptyMarkH X).compose D) : ℤ) = 2 * numRows X - 1) ∨
      (cellSchur ((emptyMarkH X).compose D) = cellSchur X ^ 2 - cellSchur (emptyRow X) ∧
        (numRows ((emptyMarkH X).compose D) : ℤ) = 2 * numRows X) := by
  have hemp : (emptyMarkH X).IsEmptyMark := ⟨rfl, rfl, rfl⟩
  have hrows := SkewRibbonPeriod.numRows_compose_empty_ribbon (ω := emptyMarkH X) hX hemp
    (gaugeRibbon_of_card_two hD.connected hD.card)
  rw [hD.card] at hrows
  have hE : (emptyMarkH X).E = X := rfl
  rw [hE] at hrows
  have hJ := empty_junction hX
  obtain ⟨t, rfl | rfl⟩ := hD
  · left
    have hne : (rowCells 0 2 : Diagram).Nonempty := ⟨(0, 0), by rw [rowTwo_eq]; simp⟩
    rw [MarkedInner.compose_translate_outer t hne, MN.numRows_translate, MN.numRows_translate,
      numRows_rowCells_two] at hrows
    rw [MarkedInner.compose_translate_outer t hne, cellSchur_translate, MN.numRows_translate]
    exact ⟨rfl, by push_cast at hrows; linarith⟩
  · right
    have hne : (antitranspose (rowCells 0 2) : Diagram).Nonempty :=
      ⟨(0, 0), by rw [antitranspose_rowTwo]; simp⟩
    rw [MarkedInner.compose_translate_outer t hne, MN.numRows_translate, MN.numRows_translate,
      numRows_antitranspose_rowCells_two] at hrows
    rw [MarkedInner.compose_translate_outer t hne, cellSchur_translate, MN.numRows_translate]
    exact ⟨by rw [hJ]; ring, by push_cast at hrows; linarith⟩

/-- The rotation of the empty mark is the empty mark of the rotation. -/
theorem emptyMarkH_rotate {X : Diagram} (hX : IsConnectedSkew X) :
    (emptyMarkH X).rotate = emptyMarkH (SkewGluing.rotate X) := by
  have h := eq_emptyMarkH_of_width (MarkedInner.isLegal_rotate (emptyMarkH_isLegal hX))
    (by rw [MarkedInner.width_rotate]; simp [MarkedInner.width, emptyMarkH, span, contents])
  rw [h]; rfl

theorem rotate_rowCells_two :
    SkewGluing.rotate (rowCells 0 2) = translate (0, -1) (rowCells 0 2) := by
  rw [rowTwo_eq]; decide

theorem cellSchur_emptyRow_rotate {X : Diagram} (hX : IsConnectedSkew X) :
    cellSchur (emptyRow (SkewGluing.rotate X)) = cellSchur (emptyRow X) := by
  have hne : (rowCells 0 2 : Diagram).Nonempty := ⟨(0, 0), by rw [rowTwo_eq]; simp⟩
  have h := MarkedInner.rotate_compose hne (emptyMarkH X)
  rw [emptyMarkH_rotate hX, rotate_rowCells_two, MarkedInner.compose_translate_outer _ hne] at h
  unfold emptyRow
  rw [← cellSchur_rotate ((emptyMarkH X).compose (rowCells 0 2)), ← h, cellSchur_translate]

/-! ### The reduction to the type-(d) recovery -/

/-- **The recovery of `rt:mixed-empty`.**  On a type-(d) finer, equality of the row-domino
parents of `E = V ∘_μ J` and `U = V' ∘_μ J` contradicts `V' ≠ V` up to translation. -/
def MixedEmptyCore : Prop :=
  ∀ L : LandingData, L.μ.case = .d → ¬ LineInner L.μ →
    cellSchur (emptyRow L.E) = cellSchur (emptyRow L.U) → False

theorem connected_E (L : LandingData) : IsConnectedSkew L.E :=
  isConnectedSkew_compose L.legal L.connV

theorem connected_U (L : LandingData) : IsConnectedSkew L.U :=
  isConnectedSkew_compose L.legal L.connV'

theorem cellSchur_E_eq_U (L : LandingData) : cellSchur L.E = cellSchur L.U :=
  cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq

/-- The span of a chart parent: `N_D q + w`. -/
theorem span_parent_eq {χ : Chart} (hχ : χ.IsProperLegal) :
    (span χ.parent : ℤ) = (span χ.D : ℤ) * χ.ω.period + χ.ω.width :=
  MarkedInner.span_compose hχ.1 hχ.2.2.2

/-- **The aligned EMPTY uppers.**  On a landing with empty original upper and a two-cell original
outer, the row-domino parents of `E` and `U` have equal functions. -/
theorem emptyRow_eq_of_ctx {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hctx : BranchCtx n F H χ ψ L) (hw0 : L.w = 0) (h2 : χ.D.card = 2) :
    cellSchur (emptyRow L.E) = cellSchur (emptyRow L.U) := by
  obtain ⟨hO, hp, ⟨hrib, hwid⟩, -, ⟨b, ⟨t1, hE⟩, ⟨t2, hU⟩, hwL⟩, -⟩ := hctx
  have hχ := hO.properF
  have hψ := hO.properH
  have hχw : χ.ω.width = 0 := by omega
  have hψw : ψ.ω.width = 0 := by omega
  set X := χ.ω.E with hX
  set Y := ψ.ω.E with hY
  have hXc : IsConnectedSkew X := hχ.2.2.2.1.1
  have hYc : IsConnectedSkew Y := hψ.2.2.2.1.1
  have hχe : χ.ω = emptyMarkH X := eq_emptyMarkH_of_width hχ.2.2.2 hχw
  have hψe : ψ.ω = emptyMarkH Y := eq_emptyMarkH_of_width hψ.2.2.2 hψw
  -- the two outers are dominoes
  have hDχ : IsDomino χ.D := ribbon_two_isDomino hO.ribbon h2
  obtain ⟨tF, hF⟩ := hO.minF.2.1
  obtain ⟨tH, hH⟩ := hO.minH.2.1
  have hFc : IsConnectedSkew χ.parent := isConnectedSkew_compose hχ.2.2.2 hχ.1
  have hHc : IsConnectedSkew ψ.parent := isConnectedSkew_compose hψ.2.2.2 hψ.1
  have hsch : cellSchur χ.parent = cellSchur ψ.parent := by
    have := hO.schur
    rwa [hF, hH, cellSchur_translate, cellSchur_translate] at this
  have hspan := span_eq_of_cellSchur_eq hFc hHc hsch
  have e1 := span_parent_eq hχ
  have e2 := span_parent_eq hψ
  have hper : χ.ω.period = ψ.ω.period := hp
  have hq := hχ.2.2.2.period_pos
  have hsD : (span χ.D : ℤ) = span ψ.D := by
    rw [hχw, hper] at e1
    rw [hψw] at e2
    have : (span χ.D : ℤ) * ψ.ω.period = (span ψ.D : ℤ) * ψ.ω.period := by
      have : (span χ.parent : ℤ) = span ψ.parent := by exact_mod_cast hspan
      push_cast at e1 e2
      linarith
    exact mul_right_cancel₀ (by rw [← hper]; exact hq.ne') this
  have hDψ : IsDomino ψ.D := by
    refine ribbon_two_isDomino hrib ?_
    have := hrib.2
    have := hDχ.span
    omega
  -- the two parents through the dichotomy
  have hpχ : χ.parent = (emptyMarkH X).compose χ.D := congrArg (fun ω => ω.compose χ.D) hχe
  have hpψ : ψ.parent = (emptyMarkH Y).compose ψ.D := congrArg (fun ω => ω.compose ψ.D) hψe
  have hrows := numRows_eq_of_cellSchur_eq hFc hHc hsch
  have hEX : L.E = translate t1 X := hE
  have hsX : cellSchur L.E = cellSchur X := by rw [hEX, cellSchur_translate]
  have hrX : cellSchur (emptyRow L.E) = cellSchur (emptyRow X) := by
    rw [hEX, cellSchur_emptyRow_translate]
  have hsY : cellSchur L.U = cellSchur Y ∧ cellSchur (emptyRow L.U) = cellSchur (emptyRow Y) := by
    cases b
    · have hUY : L.U = translate t2 Y := hU
      rw [hUY, cellSchur_translate, cellSchur_emptyRow_translate]; exact ⟨rfl, rfl⟩
    · have hUY : L.U = translate t2 (SkewGluing.rotate Y) := hU
      rw [hUY, cellSchur_translate, cellSchur_emptyRow_translate, cellSchur_rotate,
        cellSchur_emptyRow_rotate hYc]
      exact ⟨rfl, rfl⟩
  have hXY : cellSchur X = cellSchur Y := by rw [← hsX, ← hsY.1]; exact cellSchur_E_eq_U L
  have hnXY : numRows X = numRows Y := numRows_eq_of_cellSchur_eq hXc hYc hXY
  rw [hrX, hsY.2]
  rw [hpχ, hpψ] at hsch hrows
  rcases empty_domino hXc hDχ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases empty_domino hYc hDψ with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [← a1, ← b1]; exact hsch
  · exfalso; rw [hrows, hnXY] at a2; omega
  · exfalso; rw [hrows, hnXY] at a2; omega
  · have := hsch; rw [a1, b1, hXY] at this
    exact sub_right_injective this

/-- **`rt:mixed-empty`.**  At a mixed finer with empty upper, the prescribed fiber. -/
theorem mixedEmptyUpper_of_core (hcore : MixedEmptyCore) : MixedEmptyUpper := by
  intro n F H χ ψ L hctx hmix hw0
  have hχ := hctx.1.properF
  by_cases h3 : 3 ≤ χ.D.card
  · exact dominoProbeLarge n F H χ ψ hctx.1 hctx.2.1 h3
  have h2 : χ.D.card = 2 := by have := hχ.2.1; omega
  have hrow := emptyRow_eq_of_ctx hctx hw0 h2
  exfalso
  rcases hmix with hc | hd
  · refine hcore L.rotate (by change L.μ.case.rotate = .d; rw [hc]; rfl)
      (not_lineInner_rotate hctx.2.2.2.1) ?_
    rw [LandingData.rotate_E, LandingData.rotate_U, cellSchur_emptyRow_rotate (connected_E L),
      cellSchur_emptyRow_rotate (connected_U L)]
    exact hrow
  · exact hcore L hd hctx.2.2.2.1 hrow

/-! ### The actual pencil -/

theorem width_emptyMarkH (X : Diagram) : (emptyMarkH X).width = 0 := by
  simp [MarkedInner.width, emptyMarkH, span, contents]

theorem legalNonempty_of_d {μ : MarkedInner} (hμ : μ.IsLegal) (hd : μ.case = .d) :
    μ.IsLegalNonempty := by
  refine ⟨hμ, Finset.nonempty_iff_ne_empty.2 fun hW => ?_⟩
  have := (show μ.IsLegalEmpty from ⟨hμ, hW⟩).case_a
  rw [hd] at this; exact absurd this (by decide)

/-- On a type-(d) finer, the row labels of `E` are closed under subtracting `r` while positive. -/
theorem shiftClosed_mixed (L : LandingData) (hd : L.μ.case = .d) {n : ℕ} {P : Profile n}
    (hP : cellProfile L.E = ⟨n, P⟩) : ShiftClosed P L.μ.period.toNat := by
  have hl := legalNonempty_of_d L.legal hd
  have hE := connected_E L
  obtain ⟨hN, -, hper⟩ := mixed_bridge_d hl L.connV hd (by have := L.span_ge; omega)
  change span L.E = _ at hN
  change ∀ x, x + L.μ.period.toNat ≤ span L.E →
    closedX L.E (x + L.μ.period.toNat) = closedX L.E x at hper
  have hG := period_toNat hl.1
  have hG0 := hl.1.period_pos
  intro i
  have hmem : P.xi i ∈ betaX L.E := (mem_betaX_profile hP _).2 ⟨i, rfl⟩
  obtain ⟨h1, h2, -⟩ := (mem_betaX_iff_Xw hE _).1 hmem
  by_cases hneg : P.xi i - L.μ.period.toNat < 0
  · exact Or.inl hneg
  right
  set k := P.xi i with hk
  set x : ℕ := (k - L.μ.period.toNat).toNat with hx
  have hxk : (x : ℤ) = k - L.μ.period.toNat := by rw [hx]; omega
  have hxN : x + L.μ.period.toNat ≤ span L.E := by omega
  have hck : closedX L.E (x + L.μ.period.toNat) = 1 := by
    have e : ((x + L.μ.period.toNat : ℕ) : ℤ) = k := by push_cast; omega
    by_cases hkN : x + L.μ.period.toNat = span L.E
    · rw [hkN]; exact closedX_span (by omega)
    · rw [closedX_interior (by omega) (by omega),
        Endpoints.wordB_eq_betaX hE (by rw [e]; exact h1) (by omega), e, if_pos hmem]
  have hc := hper x hxN
  rw [hck] at hc
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, closedX_zero] at hc; omega
  have hcx : wordB L.E x = 1 := by
    rw [closedX_interior (by omega) (by omega)] at hc; exact hc.symm
  rw [Endpoints.wordB_eq_betaX hE (by omega) (by omega)] at hcx
  split_ifs at hcx with hxm
  · obtain ⟨i', hi'⟩ := (mem_betaX_profile hP _).1 hxm
    exact ⟨i', by rw [hi', hxk]⟩
  · omega

/-- **`rt:mixed-empty-pencil`.**  On a type-(d) finer, with `ℓ_x` the cofactors at column zero and
`R_y` those at the top row of the Jacobi--Trudi matrix of `E`, the substitution
`h_j ↦ h_j + ζ h_{j-r}` sends the row-domino parent `P_E` to a polynomial whose coefficient of
`ζ^{L+1}` is `(-1)^L ∑_{b=1}^r ℓ_{b+Lr} Q_b`, `Q_b = Φ(N + b - r) = ∑_y R_y h_{N+b-r-ζ_y}`. -/
theorem mixed_empty_pencil (L : LandingData) (hd : L.μ.case = .d) {n : ℕ} {P : Profile n}
    (hP : cellProfile L.E = ⟨n, P⟩) (k : ℕ) :
    (Comparison.shiftSub L.μ.period.toNat (cellSchur (emptyRow L.E))).coeff (k + 1)
      = (-1) ^ k * ∑ b ∈ Finset.Icc (1 : ℤ) L.μ.period.toNat,
          Comparison.ellAt P (b + k * L.μ.period.toNat) *
            ∑ y, hh ((span L.E : ℤ) + b - L.μ.period.toNat - P.zeta y) *
              Matrix.adjugate (Comparison.jtMatrix P 0) y 0 := by
  have hE := connected_E L
  have hendR : EndRows (emptyMarkH L.E) := by
    intro k hk; rw [width_emptyMarkH] at hk; omega
  have h := coeff_cellSchur_twoCopy_shift (twoCopyFlags_of_endRows hendR)
    (emptyMarkH_isLegal hE) rfl hE hP (L.legal.period_pos |> fun h0 => by omega)
    (shiftClosed_mixed L hd hP) k
  rw [width_emptyMarkH, Nat.cast_zero, sub_zero] at h
  rw [emptyRow_eq_twoCopy]
  exact h

end SkewRibbonRecognition
