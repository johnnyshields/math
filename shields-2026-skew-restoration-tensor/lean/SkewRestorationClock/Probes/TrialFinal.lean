/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialFinal.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.TrialBoard
import SkewRestorationClock.Probes.TrialMate
import SkewRestorationClock.Probes.PrivateReturnFinal4
import SkewRestorationClock.Grid.PrivateBandsFormulas
import SkewRestorationClock.Grid.LargeExtremesReduction
import SkewRestorationClock.Grid.LargeOnGridOcc
import SkewRestorationClock.Grid.SortedPairings
import SkewRestorationClock.Probes.FreeHeadCutsFinal
import SkewRestorationClock.Windows.BordersWinTwoLayouts
import SkewRestorationClock.Probes.MixedCut
import SkewRestorationClock.Probes.MixedEnd

/-!
# `lem:private-return` for the mate with the genuine trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`): the formulas of the mate on every whole large interval from those of the trial
`T_K`, which "has precisely the same whole large blocks as `H`".

`trialBoardStrip_of_mate` is `trialBoard_of_mate` together with the facts of the board of the trial on the
index set of the mate that the final theorem consumes: the turned unit and last row, the identification of
the units with `diagU T` and the turned unit of `T`, and `StripBounds` of the trial from the strip
identities of its outer.  `lemPrivateReturn_final_of_trial` is the integration statement: the occurrence
data of the `Setting` (charts `cellOf (i + 1) = translate v (ω.compose (D i))` on the grid), the layout
of the coarse children, the source readings and the layouts of the two readings of the mate, and the
calibration of the ratios as named inputs; the trial board, `hcutT`, `hsel`, `hint`, `hcov`, `hUT`, `hS`,
`hR`, `hR'`, `hrows` and `hlarge` are derived.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries

variable {ω : MarkedInner} {s0 t0 p : ℕ} {r M : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}

/-- The large intervals of the trial: `[a i p, (a i + l_i) p + w]` of the children. -/
def trialLarge (r : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram) : ℕ → ℕ → Prop := fun a' l' =>
  ∃ i, i < r ∧ a' = a i ∧ l' = span (D i)

/-- The proper profile of the trial. -/
noncomputable abbrev trialProf (ω : MarkedInner) (r M : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram) :
    Profile (cellProfile (ω.compose (trialOuter r M a D))).1 :=
  (cellProfile (ω.compose (trialOuter r M a D))).2

/-- The ratio `U_H / U_T` of the forward units of the mate and of the trial. -/
noncomputable def trialRatio {n : ℕ} (PH : Profile n) (T : Diagram) : LambdaField⟦X⟧ :=
  unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries * (diagU T)⁻¹

/-- The ratio of the turned units of the mate and of the trial. -/
noncomputable def trialRatio' {n : ℕ} (PH : Profile n) (T : Diagram) : LambdaField⟦X⟧ :=
  unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries *
    (unitU (Prof.span (cellProfile T).2) (antiT (bdL T)) jtSeries)⁻¹

/-- **The board of the trial on the index set of the mate**, with the strip bounds. -/
theorem trialBoardStrip_of_mate {n : ℕ} (PH : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) (hph : ω.HasPhases s0 t0) (hlay : TrialLayout r M a D)
    (hm : Prof.span PH = M * p + ω.width)
    (hmate : ∀ i, i < r → ∀ j, j ≤ span (D i) * p + ω.width →
      wordX PH.cells (a i * p + j) = wordX (ω.compose (D i)) j ∧
        wordY PH.cells (a i * p + j) = wordY (ω.compose (D i)) j)
    {N : ℕ} {Rrow : Diagram} {l l' : LambdaField⟦X⟧}
    (hRrow' : IsConnectedSkew Rrow) (hspR : span Rrow = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0) (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < M * p →
      coeff k (diagU (ω.compose (trialOuter r M a D))) =
        coeff k (diagU (ω.compose Rrow) * gridExpand p l))
    (hstrip' : ∀ k, k < M * p →
      coeff k (unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
          (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (ω.compose Rrow)).2)
          (antiT (bdL (ω.compose Rrow))) jtSeries * gridExpand p l')) :
    ∃ (LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField)
      (CT IT : Finset (Fin (Prof.span PH + 1))),
      IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LT CT IT ∧ (0 : Fin (Prof.span PH + 1)) ∉ CT ∧
      Fin.last (Prof.span PH) ∉ IT ∧
      constantCoeff (unitU (Prof.span PH) LT jtSeries) ≠ 0 ∧
      constantCoeff (unitU (Prof.span PH) (antiT LT) jtSeries) ≠ 0 ∧
      unitU (Prof.span PH) LT jtSeries = diagU (ω.compose (trialOuter r M a D)) ∧
      unitU (Prof.span PH) (antiT LT) jtSeries =
        unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
          (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries ∧
      (∀ i, i < r → IsCut LT (a i * p) ∧ IsCut LT (a i * p + (span (D i) * p + ω.width + 1))) ∧
      (∀ i, i < r → ∀ hw : a i * p + (span (D i) * p + ω.width + 1) ≤ Prof.span PH + 1,
        winSel (a i * p) (span (D i) * p + ω.width) hw
            (Finset.univ.image (Prof.properCol PH)) =
          winSel (a i * p) (span (D i) * p + ω.width) hw CT ∧
        winSel (a i * p) (span (D i) * p + ω.width) hw
            (Finset.univ.image (Prof.properRow PH)) =
          winSel (a i * p) (span (D i) * p + ω.width) hw IT) ∧
      StripBounds (projOp (Prof.span PH) LT jtSeries)
        (kOp LT (unitU (Prof.span PH) LT jtSeries) (unitU (Prof.span PH) (antiT LT) jtSeries))
        p ω.width M := by
  have hp0 : 0 < p := by omega
  have hA := trialOuter_connected hlay
  have hC := hω.isConnectedSkew_compose hA
  have hspT := trial_span hω hp hlay
  have hsp : Prof.span (trialProf ω r M a D) = Prof.span PH := by
    show Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2 = Prof.span PH
    rw [span_cellProfile hC, hspT, hm]
  have hmemY : ∀ u : Fin (Prof.span (trialProf ω r M a D) + 1),
      u ∈ Finset.univ.image (Prof.properCol (trialProf ω r M a D)) ↔
        wordY (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ 0 := by
    intro u
    rw [mem_properCol_iff, ← wordY_cellProfile hC]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
  have hmemX : ∀ u : Fin (Prof.span (trialProf ω r M a D) + 1),
      u ∈ Finset.univ.image (Prof.properRow (trialProf ω r M a D)) ↔
        wordX (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ Prof.span (trialProf ω r M a D) := by
    intro u
    rw [mem_properRow_iff, ← wordX_cellProfile hC]
    simp only [ne_eq, Fin.ext_iff, Fin.val_last]
  have key : ∀ (m : ℕ) (hmm : Prof.span (trialProf ω r M a D) = m),
      ∃ (LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CT IT : Finset (Fin (m + 1))),
        IsPaddedInverse (mulMat m jtSeries) LT CT IT ∧ (0 : Fin (m + 1)) ∉ CT ∧
        Fin.last m ∉ IT ∧
        constantCoeff (unitU m LT jtSeries) ≠ 0 ∧
        constantCoeff (unitU m (antiT LT) jtSeries) ≠ 0 ∧
        unitU m LT jtSeries = diagU (ω.compose (trialOuter r M a D)) ∧
        unitU m (antiT LT) jtSeries =
          unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
            (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries ∧
        (∀ i, i < r → IsCut LT (a i * p) ∧ IsCut LT (a i * p + (span (D i) * p + ω.width + 1))) ∧
        (∀ u : Fin (m + 1), u ∈ CT ↔
          wordY (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ 0) ∧
        (∀ u : Fin (m + 1), u ∈ IT ↔
          wordX (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ m) ∧
        StripBounds (projOp m LT jtSeries)
          (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p ω.width M := by
    intro m hmm
    subst hmm
    have hH := Prof.isPaddedInverse_properPaddedInverse (P := (trialProf ω r M a D))
    have h0H := Prof.properPadded_zero_notMem (P := (trialProf ω r M a D))
    have hlast := Prof.properPadded_last_notMem (P := (trialProf ω r M a D))
    obtain ⟨hL', h0', -⟩ := board_antiT hH h0H hlast
    refine ⟨Prof.properPaddedInverse (trialProf ω r M a D), Finset.univ.image (Prof.properCol (trialProf ω r M a D)),
      Finset.univ.image (Prof.properRow (trialProf ω r M a D)), hH, h0H, hlast, ?_, ?_, rfl, rfl,
      fun i hi => trial_cuts hω hp hf hlay hi, hmemY, hmemX,
      stripBounds_of_strip hω hp hf hA hRrow' (trialOuter_span hlay) hspR hMN hRrow hl0 hl0'
        hstrip hstrip'⟩
    · rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
    · rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  obtain ⟨LT, CT, IT, hT, h0, hlastT, hU, hU', hUe, hUe', hcut, hCT, hIT, hS⟩ :=
    key (Prof.span PH) hsp
  refine ⟨LT, CT, IT, hT, h0, hlastT, hU, hU', hUe, hUe', hcut, fun i hi hw => ?_, hS⟩
  have hst := hlay.start i hi
  have hfin := hlay.fin i hi
  have hMp : (a i + span (D i) + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have e1 : (a i + span (D i) + 1) * p = a i * p + span (D i) * p + p := by ring
  have hap : 1 ≤ a i * p := Nat.mul_pos hst hp0
  have hw' := width_lt_of_legal hω hp
  constructor
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properCol PH hw j (by omega), hCT]
    have hj := j.2
    obtain ⟨m1, m2⟩ := hmate i hi j (by omega)
    obtain ⟨t1, t2⟩ := trial_words_large hω hp hf hph hlay hi (j := j) (by omega)
    simp only [winEmb]
    rw [m2, t2]
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro h; exact h.1
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    have hj := j.2
    rw [word_iff_mem_properRow PH hw j (by omega), hIT]
    obtain ⟨m1, m2⟩ := hmate i hi j (by omega)
    obtain ⟨t1, t2⟩ := trial_words_large hω hp hf hph hlay hi (j := j) (by omega)
    simp only [winEmb]
    rw [m1, t1]
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro h; exact h.1

/-- **`lem:private-return` for the mate with the genuine trial** (the integration statement).

The occurrence data of the `Setting` `S` (the charts `cellOf (i + 1) = translate v (ω.compose (D i))`
of the large components on the pitch grid, `S.O₂.a (i + 1) = a i * p`), the coarse layout `(r, M, a, D)` of
the children, the source readings `SFp`, `SFm` with `stp`, `stm`, `hΔ`, the layouts `Lp`, `Lm` of the two
readings of the mate, the free cuts and run starts `hfree`, `hstart`, the strip identities of the outer of
the trial (`lem:strip`), and the calibration of the two ratios `U_H / U_T` (gridded below `t p`, equal to
`1` below `p`) are the inputs.  The trial `T_K = ω.compose (trialOuter r M a D)` supplies its board
`(LT, CT, IT)`, `hcutT`, `hsel`, `hUT`, `hS`; the mate supplies `hint` (the occurrences are positive
components) and `hcov` (its large blocks are the composites of the children); `hR`, `hR'` are the definitions
of the ratios and `hrows` is `Grid.localRowsAgree_of_formulas`. -/
theorem lemPrivateReturn_final_of_trial {n₁ n₂ : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} {w sO t : ℕ} (S : Windows.Setting p w sO f P₁ P₂)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s0 t0)
    (hww : ω.width = w) (hlay : TrialLayout r M a D) (hr : S.O₂.r = r)
    (hchart : ∀ i, i < r → ∃ v, S.cellOf (i + 1) = translate v (ω.compose (D i)))
    (ha : ∀ i, i < r → S.O₂.a (i + 1) = a i * p)
    (hs : ∀ i, i < r → span (D i) * p + w = sO)
    (hw : w + 2 ≤ p) (hMw : 2 ≤ M) (hm : Prof.span P₂ = M * p + w)
    {LF : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span P₂ + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span P₂) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span P₂) ∉ IF)
    (hχ : coeff (Prof.span P₂) (valueV (Prof.span P₂) LF jtSeries) =
      coeff (Prof.span P₂) (valueV (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries))
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span P₂) LF jtSeries) nFp p w M)
    (SFm : StripHyp (projOp (Prof.span P₂) (antiT LF) jtSeries) nFm p w M)
    (large' : ℕ → ℕ → Prop)
    (Lp : ReadingLayout (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) nHp p w M
      (trialLarge r a D))
    (Lm : ReadingLayout (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) nHm
      p w M large')
    (stp : ∀ i ≤ M - 1, blk (projOp (Prof.span P₂) LF jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span P₂) LF jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (stm : ∀ i ≤ M - 1, blk (projOp (Prof.span P₂) (antiT LF) jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span P₂) (antiT LF) jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (hΔ : ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            ((w + 1) + (M - 1) * p) ((w + 1) + (M - 1) * p) (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1)))
    (hocc : LargeAreOccurrences S)
    (hlayM : LargeExtremes (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      large' p w)
    (hsrcS : ∀ i ≤ M, SourceCrossZero (projOp (Prof.span P₂) LF jtSeries)
      (projOp (Prof.span P₂) (antiT LF) jtSeries) (i * p) p)
    (hsrcE : ∀ i ≤ M, ¬ ((∃ a' l', trialLarge r a D a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
        (∃ a' l', large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
      SourceCrossZero (projOp (Prof.span P₂) LF jtSeries)
          (projOp (Prof.span P₂) (antiT LF) jtSeries) (i * p + (w + 1)) p)
    (hrefl : ∀ a' l', large' a' l' ↔ (a' + l' ≤ M ∧ trialLarge r a D (M - a' - l') l'))
    (hstart : ∀ i < M, ¬ (∃ a' l', trialLarge r a D a' l' ∧ a' ≤ i ∧ i < a' + l') →
      (i = 0 ∨ ¬ ¬ (∃ a' l', trialLarge r a D a' l' ∧ a' ≤ i - 1 ∧ i - 1 < a' + l')) →
        PrivateWindowWords P₂.cells ω.E p w i)
    (ht : ∀ i, i < r → span (D i) ≤ t)
    {N : ℕ} {Rrow : Diagram} {l l' : LambdaField⟦X⟧}
    (hRrow' : IsConnectedSkew Rrow) (hspR : span Rrow = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0) (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < M * p →
      coeff k (diagU (ω.compose (trialOuter r M a D))) =
        coeff k (diagU (ω.compose Rrow) * gridExpand p l))
    (hstrip' : ∀ k, k < M * p →
      coeff k (unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
          (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (ω.compose Rrow)).2)
          (antiT (bdL (ω.compose Rrow))) jtSeries * gridExpand p l'))
    (hRg : GriddedBelow p (t * p) (trialRatio P₂ (ω.compose (trialOuter r M a D))))
    (hRg' : GriddedBelow p (t * p) (trialRatio' P₂ (ω.compose (trialOuter r M a D))))
    (hR1 : AgreeBelow p (trialRatio P₂ (ω.compose (trialOuter r M a D))) 1)
    (hR1' : AgreeBelow p (trialRatio' P₂ (ω.compose (trialOuter r M a D))) 1) :
    ∃ LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField,
      PrivateReturnFinal P₂ ω.E LT (trialRatio P₂ (ω.compose (trialOuter r M a D)))
        (trialRatio' P₂ (ω.compose (trialOuter r M a D))) p w M (trialLarge r a D) := by
  subst hww
  have hp0 : 0 < p := by omega
  have hmate : ∀ i, i < r → ∀ j, j ≤ span (D i) * p + ω.width →
      wordX P₂.cells (a i * p + j) = wordX (ω.compose (D i)) j ∧
        wordY P₂.cells (a i * p + j) = wordY (ω.compose (D i)) j := by
    intro i hi j hj
    obtain ⟨v, hv⟩ := hchart i hi
    exact hmate_of_setting S (hlay.conn i hi) hω hp (i := i) (by omega) hv (hs i hi) (ha i hi)
      (by rw [← hs i hi]; exact hj)
  obtain ⟨LT, CT, IT, hT, h0T, hlastT, hUT, hUT', hUe, hUe', hcut, hsel, hS⟩ :=
    trialBoardStrip_of_mate P₂ hω hp hf hph hlay hm hmate hRrow' hspR hMN hRrow hl0 hl0' hstrip
      hstrip'
  refine ⟨LT, ?_⟩
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := P₂)
  have h0H := Prof.properPadded_zero_notMem (P := P₂)
  have hlastH := Prof.properPadded_last_notMem (P := P₂)
  have hint : ∀ a' l', trialLarge r a D a' l' →
      IsCut (Prof.properPaddedInverse P₂) (a' * p) ∧
        IsCut (Prof.properPaddedInverse P₂) (a' * p + (l' * p + ω.width + 1)) := by
    rintro a' l' ⟨i, hi, rfl, rfl⟩
    refine compLarge_cuts P₂ (p := p) (w := ω.width) ?_
    have hc := S.O₂.flags.comp i (by omega)
    have e := S.O₂.e_eq i (by omega)
    have e2 : S.O₂.e i = (a i + span (D i)) * p + ω.width := by
      rw [e, ha i hi, ← hs i hi]; ring
    rw [ha i hi, e2] at hc
    exact hc
  have hlayP : LargePosComps P₂ (trialLarge r a D) p ω.width := by
    intro A B hAB hspan
    obtain ⟨i, hi, rfl, rfl⟩ := hocc A B hAB hspan
    have hi' : i < r := hr ▸ hi
    refine ⟨a i, span (D i), ⟨i, hi', rfl, rfl⟩, ?_, ?_⟩
    · rw [ha i hi']
    · rw [S.O₂.e_eq i hi, ha i hi', ← hs i hi']
      exact le_of_eq (by ring)
  have hfree : ∀ j ≤ M, (¬ ∃ a' l', trialLarge r a D a' l' ∧ a' ≤ j ∧ j ≤ a' + l') →
      IsCut (Prof.properPaddedInverse P₂) (j * p) ∧
        IsCut (Prof.properPaddedInverse P₂) (j * p + (ω.width + 1)) := by
    obtain ⟨⟨eH, heH⟩, ⟨eH', heH'⟩⟩ := exists_sorted_pairings P₂
    have hboth := Windows.freeHeadCuts_of_two_layouts hF hH h0F h0H hlastF hlastH hχ eH heH eH' heH'
      hp0 (by omega) (trialLarge r a D) large' (largeExtremes_projOp P₂ hp0 hlayP) hlayM
      (fun i hi hn => ⟨hsrcS i hi, hsrcE i hi hn⟩)
    intro j hj hnc
    by_cases hc' : ∃ a' l', large' a' l' ∧ a' ≤ j ∧ j ≤ a' + l'
    · obtain ⟨a', l', hl', h1, h2⟩ := hc'
      obtain ⟨T, KT, S', R', R2, Mt, hC, -⟩ := Lm.hpack a' l' hl'
      refine ⟨?_, ?_⟩
      swap
      · obtain ⟨hb, hf⟩ := (hrefl a' l').1 hl'
        obtain ⟨T2, KT2, S2, R3, R4, Mt2, hC2, -⟩ := Lp.hpack (M - a' - l') l' hf
        have hnfree : ¬ ∃ a₁ l₁, large' a₁ l₁ ∧ a₁ ≤ M - j ∧ M - j ≤ a₁ + l₁ := by
          rintro ⟨a₁, l₁, hl₁, g1, g2⟩
          obtain ⟨hb₁, hf₁⟩ := (hrefl a₁ l₁).1 hl₁
          exact hnc ⟨M - a₁ - l₁, l₁, hf₁, by omega, by omega⟩
        exact isCut_end_of_forward_covered hF hH h0F h0H hlastF hlastH hχ hm (i := j) (j := M - j)
          (by omega) (hsmall_start hp0 (by omega) hlayM hnfree) hC2 (by omega) (by omega)
          (hsrcS (M - j) (by omega))
      refine isCut_start_of_turned_zero hF hH h0F h0H hlastF hlastH hχ (j * p) p ?_ ?_ (hsrcS j hj)
      · exact hsmall_start hp0 (by omega) (largeExtremes_projOp P₂ hp0 hlayP) hnc
      · intro a b ha hb hr
        have := hC.crossZero h1 h2 (k := a) (j := b) ha hb hr
        rwa [Operators.ext_fin] at this
    · exact hboth j hj (by rintro (h | h); exacts [hnc h, hc' h])
  have hcutT : ∀ a' l', trialLarge r a D a' l' →
      IsCut LT (a' * p) ∧ IsCut LT (a' * p + (l' * p + ω.width + 1)) := by
    rintro a' l' ⟨i, hi, rfl, rfl⟩
    exact hcut i hi
  have hselL : ∀ a' l', trialLarge r a D a' l' →
      ∀ hw : a' * p + (l' * p + ω.width + 1) ≤ Prof.span P₂ + 1,
      winSel (a' * p) (l' * p + ω.width) hw (Finset.univ.image (Prof.properCol P₂)) =
          winSel (a' * p) (l' * p + ω.width) hw CT ∧
        winSel (a' * p) (l' * p + ω.width) hw (Finset.univ.image (Prof.properRow P₂)) =
          winSel (a' * p) (l' * p + ω.width) hw IT := by
    rintro a' l' ⟨i, hi, rfl, rfl⟩ hw
    exact hsel i hi hw
  have hcov : ∀ i' < M, (∃ a' l', trialLarge r a D a' l' ∧ a' ≤ i' ∧ i' < a' + l') →
      PrivateWindowWords P₂.cells ω.E p ω.width i' := by
    rintro i' hi' ⟨a', l', ⟨i, hi, rfl, rfl⟩, h1, h2⟩ r' hr1 hr2
    have hq : i' - a i < span (D i) := by omega
    have hjle : (i' - a i) * p + r' ≤ span (D i) * p + ω.width := by
      have h3 : (i' - a i + 1) * p ≤ span (D i) * p := Nat.mul_le_mul_right p (by omega)
      have e : (i' - a i + 1) * p = (i' - a i) * p + p := by ring
      omega
    obtain ⟨m1, m2⟩ := hmate i hi _ hjle
    obtain ⟨c1, c2⟩ := privateWindowWords_compose hω hp hf hph (hlay.conn i hi) hq r' hr1 hr2
    have e : i' * p + r' = a i * p + ((i' - a i) * p + r') := by
      have h4 : i' = a i + (i' - a i) := by omega
      conv_lhs => rw [h4]
      ring
    rw [e]
    exact ⟨m1.trans c1, m2.trans c2⟩
  have hlarge : ∀ a' l', trialLarge r a D a' l' → a' + l' ≤ M ∧ l' ≤ t := by
    rintro a' l' ⟨i, hi, rfl, rfl⟩
    exact ⟨by have := hlay.fin i hi; omega, ht i hi⟩
  have hUT2 : constantCoeff (diagU (ω.compose (trialOuter r M a D))) ≠ 0 := by
    rw [← hUe]; exact hUT
  have hUT2' : constantCoeff (unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
      (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries) ≠ 0 := by
    rw [← hUe']; exact hUT'
  have hR : unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries =
      trialRatio P₂ (ω.compose (trialOuter r M a D)) * unitU (Prof.span P₂) LT jtSeries := by
    unfold trialRatio
    rw [hUe, mul_assoc, PowerSeries.inv_mul_cancel _ hUT2, mul_one]
  have hR' : unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries =
      trialRatio' P₂ (ω.compose (trialOuter r M a D)) *
        unitU (Prof.span P₂) (antiT LT) jtSeries := by
    unfold trialRatio'
    rw [hUe', mul_assoc, PowerSeries.inv_mul_cancel _ hUT2', mul_one]
  have hUH : constantCoeff (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hrows : ∀ a' l', trialLarge r a D a' l' →
      LocalRowsAgree (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (projOp (Prof.span P₂) LT jtSeries)
        (kOp (Prof.properPaddedInverse P₂)
          (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries))
        (kOp LT (unitU (Prof.span P₂) LT jtSeries) (unitU (Prof.span P₂) (antiT LT) jtSeries))
        (a' * p) ω.width := by
    intro a' l' hl
    obtain ⟨i, hi, rfl, rfl⟩ := hl
    have hfin := hlay.fin i hi
    have hMp : (a i + span (D i) + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    have e1 : (a i + span (D i) + 1) * p = a i * p + span (D i) * p + p := by ring
    exact localRowsAgree_of_formulas (m := Prof.span P₂) (M := M) hm hp0.ne'
      (width_lt_of_legal hω hp)
      (fun a'' l'' hl'' hw'' => private_return_projection hH hT hw'' (hint a'' l'' hl'').1
        (hint a'' l'' hl'').2 (hcutT a'' l'' hl'').1 (hcutT a'' l'' hl'').2
        (hselL a'' l'' hl'' hw'').1 (hselL a'' l'' hl'' hw'').2 hR)
      (fun a'' l'' hl'' hw'' => private_return_kernel hH hT hw'' (hint a'' l'' hl'').1
        (hint a'' l'' hl'').2 (hcutT a'' l'' hl'').1 (hcutT a'' l'' hl'').2
        (hselL a'' l'' hl'' hw'').1 (hselL a'' l'' hl'' hw'').2 hUH hUT hR hR')
      hS ⟨i, hi, rfl, rfl⟩ (by omega) (by omega) hR1 hR1'
  have hc0 : constantCoeff (trialRatio P₂ (ω.compose (trialOuter r M a D))) ≠ 0 := by
    have := hR1 0 hp0
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_one] at this
    rw [this]; exact one_ne_zero
  have hc0' : constantCoeff (trialRatio' P₂ (ω.compose (trialOuter r M a D))) ≠ 0 := by
    have := hR1' 0 hp0
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_one] at this
    rw [this]; exact one_ne_zero
  exact lemPrivateReturn_final_layoutdata P₂ ω.E hF h0F hlastF hχ hw hMw hm (trialLarge r a D) SFp
    SFm large' Lp Lm stp stm hΔ hfree hint hcov hstart hT hcutT hselL hUT hR hR' hrows hS hlarge
    (hRg.inv hp0.ne' hc0) (hRg'.inv hp0.ne' hc0')

/-- **The strip identity of the outer of the trial** (`hstrip` of `trialBoardStrip_of_mate`) from the
coarse square of its flags: `Strip.strip_formula_unitU` with `A := trialOuter r M a D`, the coarse input
`l = unitU _ Lc Hc` for a padded inverse `Lc` of the coarse square of the trial's outer.  The row outer,
`σ_0 ≠ 0` and the coarse letters `H_c` are those of the source readings. -/
theorem trial_strip_of_coarse {s' t' : ℕ} {N : ℕ} {Rrow : Diagram} {Hc : LambdaField⟦X⟧}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s' t')
    (hlay : TrialLayout r M a D) (hRrow' : IsConnectedSkew Rrow) (hspR : span Rrow = N)
    (hMN : M ≤ N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0)
    (hσ : coeff s' (diagSignal (ω.compose Rrow) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s') (diagSignal (ω.compose Rrow) (xPortLabel ω.case)) /
      coeff s' (diagSignal (ω.compose Rrow) (xPortLabel ω.case)))
    {Lc : Matrix (Fin (Prof.span (cellProfile (trialOuter r M a D)).2 + 1))
      (Fin (Prof.span (cellProfile (trialOuter r M a D)).2 + 1)) LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile (trialOuter r M a D)).2) Hc) Lc
      (Finset.univ.image (Prof.properCol (cellProfile (trialOuter r M a D)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (trialOuter r M a D)).2))) :
    ∀ k, k < M * p →
      coeff k (diagU (ω.compose (trialOuter r M a D))) =
        coeff k (diagU (ω.compose Rrow) *
          gridExpand p (unitU (Prof.span (cellProfile (trialOuter r M a D)).2) Lc Hc)) :=
  strip_formula_unitU hω hp hf hph (trialOuter_connected hlay) hRrow' (trialOuter_span hlay) hspR
    hMN hRrow hσ hHc hLc

/-- **The turned strip identity of the outer of the trial** (`hstrip'` of `trialBoardStrip_of_mate`): the
turned analog of `trial_strip_of_coarse`.  `Strip.strip_formula_unitU` for the half-turned mark and the
outers `rotate (trialOuter ..)`, `rotate Rrow`, with the coarse input `l' = unitU _ Lc' Hc'` for a padded
inverse `Lc'` of the coarse square of `rotate (trialOuter ..)`, read on the turned boards. -/
theorem trial_strip_turned_of_coarse {s' t' : ℕ} {N : ℕ} {Rrow : Diagram} {Hc' : LambdaField⟦X⟧}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph' : ω.rotate.HasPhases s' t')
    (hlay : TrialLayout r M a D) (hRrow' : IsConnectedSkew Rrow) (hspR : span Rrow = N)
    (hMN : M ≤ N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0)
    (hσ' : coeff s' (diagSignal (ω.rotate.compose (rotate Rrow)) (xPortLabel ω.rotate.case)) ≠ 0)
    (hHc' : ∀ i, coeff i Hc' = coeff (i * p + s')
        (diagSignal (ω.rotate.compose (rotate Rrow)) (xPortLabel ω.rotate.case)) /
      coeff s' (diagSignal (ω.rotate.compose (rotate Rrow)) (xPortLabel ω.rotate.case)))
    {Lc : Matrix (Fin (Prof.span (cellProfile (rotate (trialOuter r M a D))).2 + 1))
      (Fin (Prof.span (cellProfile (rotate (trialOuter r M a D))).2 + 1)) LambdaField}
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate (trialOuter r M a D))).2) Hc') Lc
      (Finset.univ.image (Prof.properCol (cellProfile (rotate (trialOuter r M a D))).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate (trialOuter r M a D))).2))) :
    ∀ k, k < M * p →
      coeff k (unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
          (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (ω.compose Rrow)).2)
          (antiT (bdL (ω.compose Rrow))) jtSeries *
          gridExpand p (unitU (Prof.span (cellProfile (rotate (trialOuter r M a D))).2) Lc Hc')) := by
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hA := trialOuter_connected hlay
  have hAr : IsConnectedSkew (rotate (trialOuter r M a D)) := isConnectedSkew_rotate hA
  have hRr : IsConnectedSkew (rotate Rrow) := isConnectedSkew_rotate hRrow'
  have key := strip_formula_unitU hωr hpr hf hph' hAr hRr
    (by rw [span_rotate]; exact trialOuter_span hlay) (by rw [span_rotate]; exact hspR) hMN
    (wordY_rotate_row hRrow' hspR hRrow) hσ' hHc' hLc
  have hCA := hω.isConnectedSkew_compose hA
  have hCR := hω.isConnectedSkew_compose hRrow'
  rw [MarkedInner.rotate_compose hA.2.1 ω, MarkedInner.rotate_compose hRrow'.2.1 ω,
    diagU_rotate hCA, diagU_rotate hCR] at key
  exact key

end SkewRestorationClock.Probes
