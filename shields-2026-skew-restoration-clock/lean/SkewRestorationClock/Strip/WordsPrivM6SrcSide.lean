/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsPrivM6Eng
import SkewRestorationClock.Strip.WordsPrivM6Reading
import SkewRestorationClock.Grid.TrialMixed
import SkewRestorationClock.Strip.WordsPrivP3SrcSide

/-!
# The source side of `lem:private-return` at the `p = 4`, `w = 1`, `N = 25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

The source `m6Src` is the composite `markP4W1 ∘ m6SrcOuter`.  On its own index set this module
proves the inputs that `lemPrivateReturn_final_of_trial_mixed` takes from the source board:
`m6Src_stripHyp`, `m6Src_stp`, `m6Src_stm` (`compositeStrip_full` at the outer `m6SrcOuter`,
`p4w1_uniform`), `m6Src_hsrcS`, `m6Src_hsrcE` (the outer has height `1` at `0` and `5`), and
`m6_chi` (`Prof.det_full_eq`, equal Schur functions and proper determinants).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

theorem m6Src_cellProfile : cellProfile (markP4W1.compose m6SrcOuter) = ⟨16, m6Src⟩ := by
  obtain ⟨v, hv⟩ := m6Src_hv
  exact cellProfile_compose_of_cells (markP4W1_legal.isConnectedSkew_compose m6_outers.1)
    (t := -v) (eq_translate_symm hv)

theorem m6Src_cast {Q : (Σ n, Profile n) → Prop}
    (h : Q (cellProfile (markP4W1.compose m6SrcOuter))) : Q ⟨16, m6Src⟩ := m6Src_cellProfile ▸ h

/-- **The strip restrictions of both readings of the composite `markP4W1 ∘ m6SrcOuter`.** -/
theorem m6Src_stripComposite :
    (StripRows (projOp (Prof.span (cellProfile (markP4W1.compose m6SrcOuter)).2)
        (bdL (markP4W1.compose m6SrcOuter)) jtSeries) 4 6 ∧
      StripPeriodic (projOp (Prof.span (cellProfile (markP4W1.compose m6SrcOuter)).2)
        (bdL (markP4W1.compose m6SrcOuter)) jtSeries) 4 6) ∧
    (StripRows (projOp (Prof.span (cellProfile (markP4W1.compose m6SrcOuter)).2)
        (antiT (bdL (markP4W1.compose m6SrcOuter))) jtSeries) 4 6 ∧
      StripPeriodic (projOp (Prof.span (cellProfile (markP4W1.compose m6SrcOuter)).2)
        (antiT (bdL (markP4W1.compose m6SrcOuter))) jtSeries) 4 6) := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', hLs⟩ := p4w1_uniform
  obtain ⟨hR, hspR, hRrow⟩ := row7_facts
  have hA := m6_outers.1
  have hspA := m6_outers.2.2.1
  obtain ⟨⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := hLs m6SrcOuter hA (by rw [hspA])
  have hω := markP4W1_legal
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : markP4W1.rotate.period = ((4 : ℕ) : ℤ) := by
    simpa [MarkedInner.period_rotate] using markP4W1_period
  have hAr := isConnectedSkew_rotate hA
  have hRr := isConnectedSkew_rotate hR
  have e1 := strip_formula_unitU (m := 6) (N := 7) hω markP4W1_period (by norm_num) hph hA hR
    hspA hspR (by norm_num) hRrow hσ hHc hLc
  have e2 := strip_formula_unitU (m := 6) (N := 7) hωr hpr (by norm_num) hph' hAr hRr
    (by rw [span_rotate, hspA]) (by rw [span_rotate, hspR]) (by norm_num)
    (wordY_rotate_row hR hspR hRrow) hσ' hHc' hLc'
  exact compositeStrip_full hω markP4W1_period (by norm_num) hph hph' hA hR hspA hspR
    (by norm_num) hRrow (unitU_flags _ hLc).1 (unitU_flags _ hLc').1 e1 e2

theorem m6Src_stripCases :
    (StripRows (projOp (Prof.span m6Src) (Prof.properPaddedInverse m6Src) jtSeries) 4 6 ∧
      StripPeriodic (projOp (Prof.span m6Src) (Prof.properPaddedInverse m6Src) jtSeries) 4 6) ∧
    (StripRows (projOp (Prof.span m6Src) (antiT (Prof.properPaddedInverse m6Src)) jtSeries) 4 6 ∧
      StripPeriodic (projOp (Prof.span m6Src) (antiT (Prof.properPaddedInverse m6Src)) jtSeries)
        4 6) :=
  m6Src_cast (Q := fun c =>
    (StripRows (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries) 4 6 ∧
      StripPeriodic (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries) 4 6) ∧
    (StripRows (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) 4 6 ∧
      StripPeriodic (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) 4 6))
    m6Src_stripComposite

/-- **`StripHyp` of both readings of the source.** -/
theorem m6Src_stripHyp :
    StripHyp (projOp (Prof.span m6Src) (Prof.properPaddedInverse m6Src) jtSeries)
      (compN (Prof.properPaddedInverse m6Src)) 4 1 6 ∧
    StripHyp (projOp (Prof.span m6Src) (antiT (Prof.properPaddedInverse m6Src)) jtSeries)
      (compN (antiT (Prof.properPaddedInverse m6Src))) 4 1 6 := by
  obtain ⟨⟨r1, p1⟩, ⟨r2, p2⟩⟩ := m6Src_stripCases
  exact stripHyp_of_mateStrip (Prof.isPaddedInverse_properPaddedInverse (P := m6Src))
    (Prof.properPadded_zero_notMem (P := m6Src)) (Prof.properPadded_last_notMem (P := m6Src))
    (by norm_num) (by norm_num) (by rw [m6Src_span]) ⟨r1, r2, p1.mono (by norm_num),
      p2.mono (by norm_num)⟩

theorem m6Src_stp : ∀ i ≤ 6 - 1, blk (projOp (Prof.span m6Src) (Prof.properPaddedInverse m6Src)
      jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1) =
    blk (projOp (Prof.span m6Src) (Prof.properPaddedInverse m6Src) jtSeries) (1 + 1) (1 + 1)
      (4 - 1 - 2 + 1) :=
  stp_of_periodic _ (by norm_num) (by norm_num) (by norm_num) m6Src_stripCases.1.2

theorem m6Src_stm : ∀ i ≤ 6 - 1, blk (projOp (Prof.span m6Src)
      (antiT (Prof.properPaddedInverse m6Src)) jtSeries) ((1 + 1) + i * 4) ((1 + 1) + i * 4)
      (4 - 1 - 2 + 1) =
    blk (projOp (Prof.span m6Src) (antiT (Prof.properPaddedInverse m6Src)) jtSeries) (1 + 1)
      (1 + 1) (4 - 1 - 2 + 1) :=
  stp_of_periodic _ (by norm_num) (by norm_num) (by norm_num) m6Src_stripCases.2.2

theorem m6SrcOuter_heights : ∀ k < 7, (k = 0 ∨ k = 5) → heightB m6SrcOuter k = 1 := by
  decide +kernel

/-- `SourceCrossZero` of both readings of `markP4W1 ∘ m6SrcOuter` at a head start. -/
theorem m6Src_hsrcS_composite {i : ℕ} (hi : i ≤ 6) :
    SourceCrossZero (projOp (Prof.span (cellProfile (markP4W1.compose m6SrcOuter)).2)
        (bdL (markP4W1.compose m6SrcOuter)) jtSeries)
      (projOp (Prof.span (cellProfile (markP4W1.compose m6SrcOuter)).2)
        (antiT (bdL (markP4W1.compose m6SrcOuter))) jtSeries) (i * 4) 4 := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', hLs⟩ := p4w1_uniform
  obtain ⟨hR, hspR, hRrow⟩ := row7_facts
  have hA := m6_outers.1
  have hspA := m6_outers.2.2.1
  obtain ⟨⟨Lc, hLc⟩, ⟨Lc', hLc'⟩⟩ := hLs m6SrcOuter hA (by rw [hspA])
  have hω := markP4W1_legal
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : markP4W1.rotate.period = ((4 : ℕ) : ℤ) := by
    simpa [MarkedInner.period_rotate] using markP4W1_period
  have hAr := isConnectedSkew_rotate hA
  have hRr := isConnectedSkew_rotate hR
  have e1 := strip_formula_unitU (m := 6) (N := 7) hω markP4W1_period (by norm_num) hph hA hR
    hspA hspR (by norm_num) hRrow hσ hHc hLc
  have e2 := strip_formula_unitU (m := 6) (N := 7) hωr hpr (by norm_num) hph' hAr hRr
    (by rw [span_rotate, hspA]) (by rw [span_rotate, hspR]) (by norm_num)
    (wordY_rotate_row hR hspR hRrow) hσ' hHc' hLc'
  rw [diagU_rotate_compose_gen hω hA, diagU_rotate_compose_gen hω hR] at e2
  exact sourceCrossZero_headStart (M := 6) (N := 7) hω markP4W1_period (by norm_num) hA hR hspA
    hspR (by norm_num) hRrow (unitU_flags _ hLc).1 (unitU_flags _ hLc').1 e1 e2 hi

theorem m6Src_hsrcS : ∀ i ≤ 6,
    SourceCrossZero (projOp (Prof.span m6Src) (Prof.properPaddedInverse m6Src) jtSeries)
      (projOp (Prof.span m6Src) (antiT (Prof.properPaddedInverse m6Src)) jtSeries) (i * 4) 4 :=
  fun i hi => m6Src_cast (Q := fun c =>
    SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
      (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) (i * 4) 4)
    (m6Src_hsrcS_composite hi)

theorem m6Src_hsrcE_composite :
    SourceCrossZero (projOp (Prof.span (cellProfile (markP4W1.compose m6SrcOuter)).2)
        (bdL (markP4W1.compose m6SrcOuter)) jtSeries)
      (projOp (Prof.span (cellProfile (markP4W1.compose m6SrcOuter)).2)
        (antiT (bdL (markP4W1.compose m6SrcOuter))) jtSeries) (0 * 4 + (1 + 1)) 4 := by
  have e : 0 * 4 + (1 + 1) = 0 * 4 + markP4W1.width + 1 := by rw [markP4W1_width]
  rw [e]
  exact sourceCrossZero_headEnd_of_heights markP4W1_legal markP4W1_period (by norm_num)
    m6_outers.1 (M := 6) m6_outers.2.2.1 (by omega)
    (m6SrcOuter_heights 0 (by omega) (Or.inl rfl))
    (m6SrcOuter_heights (6 - 1 - 0) (by omega) (Or.inr rfl))

theorem m6Src_hsrcE : ∀ i ≤ 6,
    ¬ ((∃ a' l', trialLarge 2 m6A (fun _ => cellD) a' l' ∧ a' ≤ i ∧ i ≤ a' + l') ∨
      (∃ a' l', m6Large' a' l' ∧ a' ≤ i ∧ i ≤ a' + l')) →
    SourceCrossZero (projOp (Prof.span m6Src) (Prof.properPaddedInverse m6Src) jtSeries)
      (projOp (Prof.span m6Src) (antiT (Prof.properPaddedInverse m6Src)) jtSeries)
      (i * 4 + (1 + 1)) 4 := by
  intro i hi hnc
  rcases m6_free_cases hi hnc with h | h
  · subst h
    exact m6Src_cast (Q := fun c =>
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries)
          (0 * 4 + (1 + 1)) 4) m6Src_hsrcE_composite
  · subst h
    intro a b ha hb hd
    have hbm := b.2
    have hsp : Prof.span m6Src = 25 := m6Src_span
    omega

/-- **The top coefficients `χ` of the proper boards of the source and of the mate agree.** -/
theorem m6_chi :
    coeff (Prof.span m6Src) (valueV (Prof.span m6Src) (Prof.properPaddedInverse m6Src) jtSeries) =
      coeff (Prof.span m6Mate) (valueV (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate)
        jtSeries) := by
  have h1 := Prof.det_full_eq m6Src
  have h2 := Prof.det_full_eq m6Mate
  rw [m6Schur, h2] at h1
  have hP := properDet_eq_of_schur_eq m6Schur m6_xi_zero
  rw [hP] at h1
  have hne : algebraMap Lambda LambdaField
      (jtMatrix (m6Mate.xi ∘ Fin.succ) (m6Mate.zeta ∘ Fin.castSucc)).det ≠ 0 := by
    intro h
    apply Prof.det_properSquare_ne_zero m6Mate
    rw [Prof.det_properSquare]; exact h
  have hne' : ((-1 : LambdaField) ^ 16 * algebraMap Lambda LambdaField
      (jtMatrix (m6Mate.xi ∘ Fin.succ) (m6Mate.zeta ∘ Fin.castSucc)).det) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
  exact (mul_left_cancel₀ hne' h1).symm

end SkewRestorationClock.Strip
