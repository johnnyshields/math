/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsExtendsRatio.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsLayoutBridge
import SkewRestorationClock.Grid.CalibrationComposites

/-!
# `ExtendsThrough` of the calibration ratios of the mate profile, for the trial's children

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, `lem:calibration`).

For a mate profile `P₂` with `ω ∘ A` a translate of `P₂.cells`, a trial `ω ∘ T` and a family of
trial children `(a i, D i)`, `i < r`, each with `ChildData P₂ ω p (D i) (a i)`, and any family
`large` of intervals each of which is the interval of a child (`hchildren`),
`extendsThrough_ratioP` is `Grid.ExtendsThrough p ω.width large (ratioP P₂ (ω.compose T))`.
`extendsThrough_ratioM` is the turned read for a family `large` of reflected intervals
(`hchildren`: `a' = M - a i - span (D i)`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Grid
  SkewRestorationClock.Probes SkewRestorationClock.Windows PowerSeries

theorem extendsThrough_ratioP {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p r : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {A R T : Diagram} {M N : ℕ}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hT : IsConnectedSkew T)
    (hspA : span A = M) (hspR : span R = N) (hspT : span T = M) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hv : ∃ v, ω.compose A = translate v P₂.cells) {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hD : ∀ i, i < r → IsConnectedSkew (D i))
    (hch : ∀ i, i < r → ChildData P₂ ω p (D i) (a i)) (large : ℕ → ℕ → Prop)
    (hchildren : ∀ a' l, large a' l → ∃ i, i < r ∧ a i = a' ∧ span (D i) = l) :
    ExtendsThrough p ω.width large (ratioP P₂ (ω.compose T)) := by
  obtain ⟨v, hv'⟩ := hv
  have hcp : cellProfile (ω.compose A) = ⟨n₂, P₂⟩ :=
    cellProfile_compose_of_cells (hω.isConnectedSkew_compose hA) (t := -v) (eq_translate_symm hv')
  have eF : unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries = diagU (ω.compose A) :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) hcp).symm
  unfold ratioP
  rw [eF]
  have h := extendsThrough_of_childData hω hper hf hA hR hT hspA hspR hspT hMN hRrow ⟨v, hv'⟩ hD hch
  intro a' l hl ha hb
  obtain ⟨i, hi, rfl, rfl⟩ := hchildren a' l hl
  exact h (a i) (span (D i)) ⟨i, hi, rfl, rfl⟩ ha hb

theorem extendsThrough_ratioM {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p r : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {A R T : Diagram} {M N : ℕ}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hT : IsConnectedSkew T)
    (hspA : span A = M) (hspR : span R = N) (hspT : span T = M) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hv : ∃ v, ω.compose A = translate v P₂.cells) {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hD : ∀ i, i < r → IsConnectedSkew (D i))
    (hch : ∀ i, i < r → ChildData P₂ ω p (D i) (a i)) (large : ℕ → ℕ → Prop)
    (hchildren : ∀ a' l, large a' l → ∃ i, i < r ∧ a' + l ≤ M ∧ M - a' - l = a i ∧
      span (D i) = l) :
    ExtendsThrough p ω.width large (ratioM P₂ (ω.compose T)) := by
  obtain ⟨v, hv'⟩ := hv
  have hcp : cellProfile (ω.compose A) = ⟨n₂, P₂⟩ :=
    cellProfile_compose_of_cells (hω.isConnectedSkew_compose hA) (t := -v) (eq_translate_symm hv')
  have eG : unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries =
      unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) hcp).symm
  unfold ratioM
  rw [eG, ← diagU_rotate_compose_gen hω hA, ← diagU_rotate_compose_gen hω hT]
  have h := extendsThrough_rot_of_childData hω hper hf hA hR hT hspA hspR hspT hMN hRrow
    ⟨v, hv'⟩ hD hch
  intro a' l hl ha hb
  obtain ⟨i, hi, hle, he, rfl⟩ := hchildren a' l hl
  exact h a' (span (D i)) ⟨hle, i, hi, he, rfl⟩ ha hb

/-- **Instance**: the forward statement at the `p = 3` pair, for the trial `markP3W1 ∘ p3TrialOuter`
and the family `trialLarge 1 p3A (fun _ => cellD)`. -/
theorem p3_extendsThrough_ratioP :
    ExtendsThrough 3 1 (trialLarge 1 p3A (fun _ => cellD))
      (ratioP p3Mate (markP3W1.compose p3TrialOuter)) :=
  extendsThrough_ratioP (ω := markP3W1) (p := 3) (r := 1) (A := matP3A) (R := skewOf [8] [])
    (T := p3TrialOuter) (M := 7) (N := 8) markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.2.1 p3w1_row_words.1 (trialOuter_connected p3Layout)
    outers_span.2.2.2.1 (by decide +kernel) (trialOuter_span p3Layout) (by norm_num)
    (by decide +kernel) p3Mate_hv (fun _ _ => cellD_connected)
    (fun _ _ => childData_of_childSetting markP3W1_legal markP3W1_period cellD_connected
      p3_childSetting) _ (by rintro a' l ⟨i, hi, rfl, rfl⟩; exact ⟨i, hi, rfl, rfl⟩)

/-- **Instance**: the turned statement at the `p = 3` pair, for `p3Large'`. -/
theorem p3_extendsThrough_ratioM :
    ExtendsThrough 3 1 p3Large' (ratioM p3Mate (markP3W1.compose p3TrialOuter)) :=
  extendsThrough_ratioM (ω := markP3W1) (p := 3) (r := 1) (A := matP3A) (R := skewOf [8] [])
    (T := p3TrialOuter) (M := 7) (N := 8) markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.2.1 p3w1_row_words.1 (trialOuter_connected p3Layout)
    outers_span.2.2.2.1 (by decide +kernel) (trialOuter_span p3Layout) (by norm_num)
    (by decide +kernel) p3Mate_hv (fun _ _ => cellD_connected)
    (fun _ _ => childData_of_childSetting markP3W1_legal markP3W1_period cellD_connected
      p3_childSetting) _ (by
      rintro a' l ⟨hle, i, hi, e1, rfl⟩
      exact ⟨i, hi, hle, e1, rfl⟩)

end SkewRestorationClock.Strip
