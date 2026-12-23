/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialRefl.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.TrialFinal

/-!
# `lem:private-return` with the turned layout the reflection of the forward one

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

The positive components of the half-turn `PH.rotate` of the mate are the reflections of those of `PH`
(`Grid.isPosComp_reflect`).  So the turned layout is `trialLargeRefl r M a D`, the reflection
`(a, l) ↦ (M - a - l, l)` of the forward one, and its `LargeExtremes` for the turned projection
(`hlayM`) follows from `LargeAreOccurrences` of the forward layout (`largeExtremes_projOp_antiT`).
`lemPrivateReturn_final_of_trial_refl` is `lemPrivateReturn_final_of_trial` with `large'` set to the
reflection: the inputs `large'`, `hlayM`, `hrefl` are no longer needed.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries

variable {ω : MarkedInner} {s0 t0 p : ℕ} {r M : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}

/-- The turned layout: the reflection `(a, l) ↦ (M - a - l, l)` of the forward large intervals. -/
def trialLargeRefl (r M : ℕ) (a : ℕ → ℕ) (D : ℕ → Diagram) : ℕ → ℕ → Prop := fun a' l' =>
  a' + l' ≤ M ∧ trialLarge r a D (M - a' - l') l'

theorem lemPrivateReturn_final_of_trial_refl {n₁ n₂ : ℕ} {f : Lambda} {P₁ : Profile n₁}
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
    (Lp : ReadingLayout (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) nHp p w M
      (trialLarge r a D))
    (Lm : ReadingLayout (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) nHm
      p w M (trialLargeRefl r M a D))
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
    (hsrcS : ∀ i ≤ M, SourceCrossZero (projOp (Prof.span P₂) LF jtSeries)
      (projOp (Prof.span P₂) (antiT LF) jtSeries) (i * p) p)
    (hsrcE : ∀ i ≤ M, ¬ ((∃ a' l', trialLarge r a D a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
        (∃ a' l', (trialLargeRefl r M a D) a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
      SourceCrossZero (projOp (Prof.span P₂) LF jtSeries)
          (projOp (Prof.span P₂) (antiT LF) jtSeries) (i * p + (w + 1)) p)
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
  have hp0 : 0 < p := by omega
  have hlayM0 : LargeExtremes (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      (trialLargeRefl r M a D) p w := by
    refine largeExtremes_projOp_antiT P₂ hp0 ?_
    intro A B hAB hspan
    obtain ⟨i, hi, rfl, rfl⟩ := hocc A B hAB hspan
    have hi' : i < r := hr ▸ hi
    have hfin := hlay.fin i hi'
    obtain ⟨c, hc⟩ : ∃ c, M = c + a i + span (D i) := ⟨M - a i - span (D i), by omega⟩
    have e : M * p = c * p + a i * p + span (D i) * p := by rw [hc]; ring
    have e2 : (c + span (D i)) * p = c * p + span (D i) * p := by ring
    have e3 : (a i + span (D i)) * p = a i * p + span (D i) * p := by ring
    refine ⟨c, span (D i), ⟨by omega, ?_⟩, ?_, ?_⟩
    · have : M - c - span (D i) = a i := by omega
      rw [this]; exact ⟨i, hi', rfl, rfl⟩
    · rw [S.O₂.e_eq i hi, ha i hi', ← hs i hi', hm]
      omega
    · rw [ha i hi', hm]
      have := hs i hi'
      omega
  exact lemPrivateReturn_final_of_trial (large' := trialLargeRefl r M a D) (hlayM := hlayM0)
    (hrefl := fun _ _ => Iff.rfl) (S := S) (hω := hω) (hp := hp) (hf := hf) (hph := hph) (hww := hww) (hlay := hlay) (hr := hr) (hchart := hchart) (ha := ha) (hs := hs) (hw := hw) (hMw := hMw) (hm := hm) (hF := hF) (h0F := h0F) (hlastF := hlastF) (hχ := hχ) (SFp := SFp) (SFm := SFm) (Lp := Lp) (Lm := Lm) (stp := stp) (stm := stm) (hΔ := hΔ) (hocc := hocc) (hsrcS := hsrcS) (hsrcE := hsrcE) (hstart := hstart) (ht := ht) (hRrow' := hRrow') (hspR := hspR) (hMN := hMN) (hRrow := hRrow) (hl0 := hl0) (hl0' := hl0') (hstrip := hstrip) (hstrip' := hstrip') (hRg := hRg) (hRg' := hRg') (hR1 := hR1) (hR1' := hR1')

end SkewRestorationClock.Probes
