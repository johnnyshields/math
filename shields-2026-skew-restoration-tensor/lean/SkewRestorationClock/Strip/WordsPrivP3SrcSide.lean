/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivP3SrcSide.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsPrivP3Reading

/-!
# The source side of `lem:private-return` at the `p = 3`, `w = 1`, `N = 22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

The source `p3Src` is the composite `markP3W1 ∘ srcP3`.  On its own index set (`Prof.span p3Src`)
this module proves the inputs that `lemPrivateReturn_final_of_trial_mixed` takes from the source
board: `p3Src_stripHyp`, `p3Src_stp`, `p3Src_stm` (`compositeStrip_full` at the outer `srcP3`,
`p3w1_uniform`), `p3Src_hsrcS`, `p3Src_hsrcE` (`sourceCrossZero_*`; the outer `srcP3` has height `1`
at `0, 1, 5, 6`), and `p3_chi`: the top coefficients `χ` of the two proper boards agree
(`Prof.det_full_eq`, equal Schur functions and equal proper determinants).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

theorem p3Src_cellProfile : cellProfile (markP3W1.compose srcP3) = ⟨18, p3Src⟩ := by
  obtain ⟨v, hv⟩ := p3Src_hv
  exact cellProfile_compose_of_cells (markP3W1_legal.isConnectedSkew_compose
    outers_connected.2.2.1) (t := -v) (eq_translate_symm hv)

theorem p3Src_cast {Q : (Σ n, Profile n) → Prop} (h : Q (cellProfile (markP3W1.compose srcP3))) :
    Q ⟨18, p3Src⟩ := p3Src_cellProfile ▸ h

/-- **The strip restrictions of both readings of the composite `markP3W1 ∘ srcP3`.** -/
theorem p3Src_stripComposite :
    (StripRows (projOp (Prof.span (cellProfile (markP3W1.compose srcP3)).2)
        (bdL (markP3W1.compose srcP3)) jtSeries) 3 7 ∧
      StripPeriodic (projOp (Prof.span (cellProfile (markP3W1.compose srcP3)).2)
        (bdL (markP3W1.compose srcP3)) jtSeries) 3 7) ∧
    (StripRows (projOp (Prof.span (cellProfile (markP3W1.compose srcP3)).2)
        (antiT (bdL (markP3W1.compose srcP3))) jtSeries) 3 7 ∧
      StripPeriodic (projOp (Prof.span (cellProfile (markP3W1.compose srcP3)).2)
        (antiT (bdL (markP3W1.compose srcP3))) jtSeries) 3 7) := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', hLs⟩ := p3w1_uniform
  obtain ⟨hR, hspR, hRrow⟩ := row8_facts
  have hA := outers_connected.2.2.1
  have hspA := outers_span.2.2.1
  obtain ⟨⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := hLs srcP3 hA (by rw [hspA])
  have hω := markP3W1_legal
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : markP3W1.rotate.period = ((3 : ℕ) : ℤ) := by
    simpa [MarkedInner.period_rotate] using markP3W1_period
  have hAr := isConnectedSkew_rotate hA
  have hRr := isConnectedSkew_rotate hR
  have e1 := strip_formula_unitU (m := 7) (N := 8) hω markP3W1_period (by norm_num) hph hA hR
    hspA hspR (by norm_num) hRrow hσ hHc hLc
  have e2 := strip_formula_unitU (m := 7) (N := 8) hωr hpr (by norm_num) hph' hAr hRr
    (by rw [span_rotate, hspA]) (by rw [span_rotate, hspR]) (by norm_num)
    (wordY_rotate_row hR hspR hRrow) hσ' hHc' hLc'
  exact compositeStrip_full hω markP3W1_period (by norm_num) hph hph' hA hR hspA hspR
    (by norm_num) hRrow (unitU_flags _ hLc).1 (unitU_flags _ hLc').1 e1 e2

theorem p3Src_stripCases :
    (StripRows (projOp (Prof.span p3Src) (Prof.properPaddedInverse p3Src) jtSeries) 3 7 ∧
      StripPeriodic (projOp (Prof.span p3Src) (Prof.properPaddedInverse p3Src) jtSeries) 3 7) ∧
    (StripRows (projOp (Prof.span p3Src) (antiT (Prof.properPaddedInverse p3Src)) jtSeries) 3 7 ∧
      StripPeriodic (projOp (Prof.span p3Src) (antiT (Prof.properPaddedInverse p3Src)) jtSeries)
        3 7) :=
  p3Src_cast (Q := fun c =>
    (StripRows (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries) 3 7 ∧
      StripPeriodic (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries) 3 7) ∧
    (StripRows (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) 3 7 ∧
      StripPeriodic (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) 3 7))
    p3Src_stripComposite

/-- **`StripHyp` of both readings of the source.** -/
theorem p3Src_stripHyp :
    StripHyp (projOp (Prof.span p3Src) (Prof.properPaddedInverse p3Src) jtSeries)
      (compN (Prof.properPaddedInverse p3Src)) 3 1 7 ∧
    StripHyp (projOp (Prof.span p3Src) (antiT (Prof.properPaddedInverse p3Src)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse p3Src))) 3 1 7 := by
  obtain ⟨⟨r1, p1⟩, ⟨r2, p2⟩⟩ := p3Src_stripCases
  exact stripHyp_of_mateStrip (Prof.isPaddedInverse_properPaddedInverse (P := p3Src))
    (Prof.properPadded_zero_notMem (P := p3Src)) (Prof.properPadded_last_notMem (P := p3Src))
    (by norm_num) (by norm_num) (by rw [p3Src_span]) ⟨r1, r2, p1.mono (by norm_num),
      p2.mono (by norm_num)⟩

theorem p3Src_stp : ∀ i ≤ 7 - 1, blk (projOp (Prof.span p3Src) (Prof.properPaddedInverse p3Src)
      jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3) (3 - 1 - 2 + 1) =
    blk (projOp (Prof.span p3Src) (Prof.properPaddedInverse p3Src) jtSeries) (1 + 1) (1 + 1)
      (3 - 1 - 2 + 1) :=
  stp_of_periodic _ (by norm_num) (by norm_num) (by norm_num) p3Src_stripCases.1.2

theorem p3Src_stm : ∀ i ≤ 7 - 1, blk (projOp (Prof.span p3Src)
      (antiT (Prof.properPaddedInverse p3Src)) jtSeries) ((1 + 1) + i * 3) ((1 + 1) + i * 3)
      (3 - 1 - 2 + 1) =
    blk (projOp (Prof.span p3Src) (antiT (Prof.properPaddedInverse p3Src)) jtSeries) (1 + 1)
      (1 + 1) (3 - 1 - 2 + 1) :=
  stp_of_periodic _ (by norm_num) (by norm_num) (by norm_num) p3Src_stripCases.2.2

theorem srcP3_heights : ∀ k < 8, (k = 0 ∨ k = 1 ∨ k = 5 ∨ k = 6) → heightB srcP3 k = 1 := by
  decide +kernel

/-- `SourceCrossZero` of both readings of `markP3W1 ∘ srcP3` at a head start. -/
theorem p3Src_hsrcS_composite {i : ℕ} (hi : i ≤ 7) :
    SourceCrossZero (projOp (Prof.span (cellProfile (markP3W1.compose srcP3)).2)
        (bdL (markP3W1.compose srcP3)) jtSeries)
      (projOp (Prof.span (cellProfile (markP3W1.compose srcP3)).2)
        (antiT (bdL (markP3W1.compose srcP3))) jtSeries) (i * 3) 3 := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', hLs⟩ := p3w1_uniform
  obtain ⟨hR, hspR, hRrow⟩ := row8_facts
  have hA := outers_connected.2.2.1
  have hspA := outers_span.2.2.1
  obtain ⟨⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := hLs srcP3 hA (by rw [hspA])
  have hω := markP3W1_legal
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : markP3W1.rotate.period = ((3 : ℕ) : ℤ) := by
    simpa [MarkedInner.period_rotate] using markP3W1_period
  have hAr := isConnectedSkew_rotate hA
  have hRr := isConnectedSkew_rotate hR
  have e1 := strip_formula_unitU (m := 7) (N := 8) hω markP3W1_period (by norm_num) hph hA hR
    hspA hspR (by norm_num) hRrow hσ hHc hLc
  have e2 := strip_formula_unitU (m := 7) (N := 8) hωr hpr (by norm_num) hph' hAr hRr
    (by rw [span_rotate, hspA]) (by rw [span_rotate, hspR]) (by norm_num)
    (wordY_rotate_row hR hspR hRrow) hσ' hHc' hLc'
  rw [diagU_rotate_compose_gen hω hA, diagU_rotate_compose_gen hω hR] at e2
  exact sourceCrossZero_headStart (M := 7) (N := 8) hω markP3W1_period (by norm_num) hA hR hspA
    hspR (by norm_num) hRrow (unitU_flags _ hLc).1 (unitU_flags _ hLc').1 e1 e2 hi

theorem p3Src_hsrcS : ∀ i ≤ 7,
    SourceCrossZero (projOp (Prof.span p3Src) (Prof.properPaddedInverse p3Src) jtSeries)
      (projOp (Prof.span p3Src) (antiT (Prof.properPaddedInverse p3Src)) jtSeries) (i * 3) 3 :=
  fun i hi => p3Src_cast (Q := fun c =>
    SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
      (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) (i * 3) 3)
    (p3Src_hsrcS_composite hi)

theorem p3Src_hsrcE_composite {i : ℕ} (hi : i = 0 ∨ i = 1 ∨ i = 6) :
    SourceCrossZero (projOp (Prof.span (cellProfile (markP3W1.compose srcP3)).2)
        (bdL (markP3W1.compose srcP3)) jtSeries)
      (projOp (Prof.span (cellProfile (markP3W1.compose srcP3)).2)
        (antiT (bdL (markP3W1.compose srcP3))) jtSeries) (i * 3 + (1 + 1)) 3 := by
  have e : i * 3 + (1 + 1) = i * 3 + markP3W1.width + 1 := by rw [markP3W1_width]
  rw [e]
  exact sourceCrossZero_headEnd_of_heights markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.1 (M := 7) outers_span.2.2.1 (by omega)
    (srcP3_heights i (by omega) (by omega))
    (srcP3_heights (7 - 1 - i) (by omega) (by rcases hi with rfl | rfl | rfl <;> simp))

theorem p3Src_hsrcE : ∀ i ≤ 7,
    ¬ ((∃ a' l', trialLarge 1 p3A (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', p3Large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span p3Src) (Prof.properPaddedInverse p3Src) jtSeries)
      (projOp (Prof.span p3Src) (antiT (Prof.properPaddedInverse p3Src)) jtSeries)
      (i * 3 + (1 + 1)) 3 := by
  intro i hi hnc
  rcases p3_free_cases hi hnc with h | h | h | h
  all_goals try subst h
  · exact p3Src_cast (Q := fun c =>
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
          (0 * 3 + (1 + 1)) 3) (p3Src_hsrcE_composite (Or.inl rfl))
  · exact p3Src_cast (Q := fun c =>
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
          (1 * 3 + (1 + 1)) 3) (p3Src_hsrcE_composite (Or.inr (Or.inl rfl)))
  · exact p3Src_cast (Q := fun c =>
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
          (6 * 3 + (1 + 1)) 3) (p3Src_hsrcE_composite (Or.inr (Or.inr rfl)))
  · intro a b ha hb hd
    have hbm := b.2
    have hsp : Prof.span p3Src = 22 := p3Src_span
    omega

/-- **The top coefficients `χ` of the proper boards of the source and of the mate agree.** -/
theorem p3_chi :
    coeff (Prof.span p3Src) (valueV (Prof.span p3Src) (Prof.properPaddedInverse p3Src) jtSeries) =
      coeff (Prof.span p3Mate) (valueV (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate)
        jtSeries) := by
  have h1 := Prof.det_full_eq p3Src
  have h2 := Prof.det_full_eq p3Mate
  rw [p3Schur, h2] at h1
  have hP := properDet_eq_of_schur_eq p3Schur p3_xi_zero
  rw [hP] at h1
  have hne : algebraMap Lambda LambdaField
      (jtMatrix (p3Mate.xi ∘ Fin.succ) (p3Mate.zeta ∘ Fin.castSucc)).det ≠ 0 := by
    intro h
    apply Prof.det_properSquare_ne_zero p3Mate
    rw [Prof.det_properSquare]; exact h
  have hne' : ((-1 : LambdaField) ^ 18 * algebraMap Lambda LambdaField
      (jtMatrix (p3Mate.xi ∘ Fin.succ) (p3Mate.zeta ∘ Fin.castSucc)).det) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
  exact (mul_left_cancel₀ hne' h1).symm

end SkewRestorationClock.Strip
