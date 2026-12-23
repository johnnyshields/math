/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialWp1.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.TrialMixed

/-!
# `lem:private-return` when the private window is empty (`w = p - 1`)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`), at `p = w + 1`.

The private interval `I_i = i p + [w + 1, p - 1]` is empty, so the private bits and the private rows and
columns are vacuous, and the blocks of size `p - w - 2 + 1` of `PrivateReturnFinal` (truncated to `1` at
`w = p - 1`) have no counterpart.  `PrivateReturnFinalW` is `PrivateReturnFinal` without the `upper` field.
`lemPrivateReturn_final_of_trial_mixed_wp1` is `lemPrivateReturn_final_of_trial_mixed` with `w + 1 = p`, without
`stp`, `stm`, `hΔ`, `hstart`, the gridding of the ratios and the bound `ht`; the other hypotheses are unchanged.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries

variable {ω : MarkedInner} {s0 t0 p : ℕ} {r M : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}

section Final

variable {n : ℕ}

/-- **The conclusions of `lem:private-return`, without the upper triangles of the private blocks.** -/
structure PrivateReturnFinalW (PH : Profile n) (K : Diagram)
    (LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField)
    (R R' : LambdaField⟦X⟧) (p w Mw : ℕ) (large : ℕ → ℕ → Prop) : Prop where
  freeCuts : FreeHeadCuts (Prof.properPaddedInverse PH) p w Mw
    (fun i => ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l)
  bits : PrivateBitsFromK p w Mw PH.cells K
  formulas : PrivateReturn jtSeries (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
    (unitU (Prof.span PH) LT jtSeries)
    (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
    (unitU (Prof.span PH) (antiT LT) jtSeries) R R' (Prof.properPaddedInverse PH) LT p w large
  rowsCols : PrivateRowsColumnsZero
    (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
    (kOp (Prof.properPaddedInverse PH)
      (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)) p w Mw

/-- **`lem:private-return` for the mate with the genuine trial, for several large primes.** -/
theorem lemPrivateReturn_final_of_trial_mixed_wp1 {n₂ : ℕ} {P₂ : Profile n₂} {w : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s0 t0)
    (hww : ω.width = w) (hlay : TrialLayout r M a D)
    (hchildren : ∀ i, i < r → ChildSetting P₂ ω p (D i) (a i))
    (hkids : LargeAreChildren P₂ p ω.width r a (fun i => span (D i)))
    (hw : w + 1 = p) (hMw : 2 ≤ M) (hm : Prof.span P₂ = M * p + w)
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
    (hlayM : LargeExtremes (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      large' p w)
    (hsrcS : ∀ i ≤ M, SourceCrossZero (projOp (Prof.span P₂) LF jtSeries)
      (projOp (Prof.span P₂) (antiT LF) jtSeries) (i * p) p)
    (hsrcE : ∀ i ≤ M, ¬ ((∃ a' l', trialLarge r a D a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
        (∃ a' l', large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
      SourceCrossZero (projOp (Prof.span P₂) LF jtSeries)
          (projOp (Prof.span P₂) (antiT LF) jtSeries) (i * p + (w + 1)) p)
    (hrefl : ∀ a' l', large' a' l' ↔ (a' + l' ≤ M ∧ trialLarge r a D (M - a' - l') l'))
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
    (hR1 : AgreeBelow p (trialRatio P₂ (ω.compose (trialOuter r M a D))) 1)
    (hR1' : AgreeBelow p (trialRatio' P₂ (ω.compose (trialOuter r M a D))) 1) :
    ∃ LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField,
      PrivateReturnFinalW P₂ ω.E LT (trialRatio P₂ (ω.compose (trialOuter r M a D)))
        (trialRatio' P₂ (ω.compose (trialOuter r M a D))) p w M (trialLarge r a D) := by
  subst hww
  have hp0 : 0 < p := by omega
  have hmate : ∀ i, i < r → ∀ j, j ≤ span (D i) * p + ω.width →
      wordX P₂.cells (a i * p + j) = wordX (ω.compose (D i)) j ∧
        wordY P₂.cells (a i * p + j) = wordY (ω.compose (D i)) j := by
    intro i hi j hj
    exact hmate_of_childSetting hω hp (hlay.conn i hi) (hchildren i hi) hj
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
    exact compLarge_cuts P₂ (p := p) (w := ω.width) (isPosComp_of_childSetting (hchildren i hi))
  have hlayP : LargePosComps P₂ (trialLarge r a D) p ω.width :=
    largePosComps_of_children hkids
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
  exact ⟨fun i hi hnc => hfree i hi hnc, fun i _ r hr1 hr2 => by omega,
    lem_private_return hH hT hint hcutT hselL hUH hUT hR hR' hrows,
    fun i _ r hr1 hr2 => by omega⟩

/-- **The same with the turned layout the reflection of the forward one.** -/
theorem lemPrivateReturn_final_of_trial_mixed_refl_wp1 {n₂ : ℕ} {P₂ : Profile n₂} {w : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s0 t0)
    (hww : ω.width = w) (hlay : TrialLayout r M a D)
    (hchildren : ∀ i, i < r → ChildSetting P₂ ω p (D i) (a i))
    (hkids : LargeAreChildren P₂ p ω.width r a (fun i => span (D i)))
    (hw : w + 1 = p) (hMw : 2 ≤ M) (hm : Prof.span P₂ = M * p + w)
    {LF : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span P₂ + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span P₂) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span P₂) ∉ IF)
    (hχ : coeff (Prof.span P₂) (valueV (Prof.span P₂) LF jtSeries) =
      coeff (Prof.span P₂) (valueV (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries))
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span P₂) LF jtSeries) nFp p w M)
    (SFm : StripHyp (projOp (Prof.span P₂) (antiT LF) jtSeries) nFm p w M)
    (Lp : ReadingLayout (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) nHp p w M
      (trialLarge r a D))
    (Lm : ReadingLayout (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) nHm
      p w M (trialLargeRefl r M a D))
    (hsrcS : ∀ i ≤ M, SourceCrossZero (projOp (Prof.span P₂) LF jtSeries)
      (projOp (Prof.span P₂) (antiT LF) jtSeries) (i * p) p)
    (hsrcE : ∀ i ≤ M, ¬ ((∃ a' l', trialLarge r a D a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
        (∃ a' l', (trialLargeRefl r M a D) a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
      SourceCrossZero (projOp (Prof.span P₂) LF jtSeries)
          (projOp (Prof.span P₂) (antiT LF) jtSeries) (i * p + (w + 1)) p)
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
    (hR1 : AgreeBelow p (trialRatio P₂ (ω.compose (trialOuter r M a D))) 1)
    (hR1' : AgreeBelow p (trialRatio' P₂ (ω.compose (trialOuter r M a D))) 1) :
    ∃ LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField,
      PrivateReturnFinalW P₂ ω.E LT (trialRatio P₂ (ω.compose (trialOuter r M a D)))
        (trialRatio' P₂ (ω.compose (trialOuter r M a D))) p w M (trialLarge r a D) := by
  subst hww
  have hp0 : 0 < p := by omega
  have hlayM0 : LargeExtremes (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      (trialLargeRefl r M a D) p ω.width :=
    largeExtremes_projOp_antiT P₂ hp0 (largePosCompsRefl_of_children hlay hm hkids)
  exact lemPrivateReturn_final_of_trial_mixed_wp1 (large' := trialLargeRefl r M a D)
    (hlayM := hlayM0) (hrefl := fun _ _ => Iff.rfl) (hω := hω) (hp := hp) (hf := hf) (hph := hph)
    (hww := rfl) (hlay := hlay) (hchildren := hchildren) (hkids := hkids) (hw := hw) (hMw := hMw)
    (hm := hm) (hF := hF) (h0F := h0F) (hlastF := hlastF) (hχ := hχ) (SFp := SFp) (SFm := SFm)
    (Lp := Lp) (Lm := Lm) (hsrcS := hsrcS) (hsrcE := hsrcE) (hRrow' := hRrow') (hspR := hspR)
    (hMN := hMN) (hRrow := hRrow) (hl0 := hl0) (hl0' := hl0') (hstrip := hstrip)
    (hstrip' := hstrip') (hR1 := hR1) (hR1' := hR1')

end Final

end SkewRestorationClock.Probes
