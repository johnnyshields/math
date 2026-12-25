/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/EmptyRowRestoration.lean (cited tensor)
import SkewGluing.Coding.Empty
import SkewRestorationTensor.RestorationExit
import SkewRestorationTensor.RibbonTrace
import SkewRestorationTensor.RowFiber

/-!
# Restoration for an empty row mark

Formalizes the empty-overlap row-inner case of `thm:restoration` in `sec:transfer`. The row action
produces a chart on the mate; the empty-mark coding bounds variation in its actual closed words.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- The two actual private words repeat at every positive phase of a chart with an empty mark. -/
theorem chart_empty_private_words {B : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hB : χ.IsChartOf B) (hp : χ.period = p) (hempty : χ.ω.W = ∅) :
    ∀ i < span χ.D, ∀ r, 0 < r → r < p →
      wordX B (i * p + r) = wordX B r ∧ wordY B (i * p + r) = wordY B r := by
  obtain ⟨t, ht⟩ := hB
  let P := χ.ω.compose χ.D
  have hP : IsConnectedSkew P := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have he : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, hempty⟩
  have hpω : χ.ω.period = (p : ℤ) := hp
  have hw : χ.ω.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hempty
  have hN : span P = span χ.D * p := by
    have e := MarkedInner.span_compose hχ.1 he.1
    rw [hpω, hw, Nat.cast_zero, add_zero] at e
    exact_mod_cast e
  obtain ⟨hAy, hBx⟩ := he.periodExcept hχ.1
  rw [hpω, Int.toNat_natCast] at hAy hBx
  have step_repeat {f : ℤ → ℤ} (h : PeriodWords.PeriodExcept (span P - 1) p {0} f)
      {r : ℕ} (hr : 0 < r) (hrp : r < p) (i : ℕ) (hi : i < span χ.D) :
      f ((i * p + r : ℕ) : ℤ) = f r := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hvalid : (i + 1) * p + r < span P := by
        rw [hN]
        have hm := Nat.mul_le_mul_right p (show i + 2 ≤ span χ.D by omega)
        rw [show (i + 2) * p = (i + 1) * p + p by ring] at hm
        omega
      have hl : (i * p + r : ℕ) % p = r := by simp [Nat.mod_eq_of_lt hrp]
      have hm : ((i * p + r : ℕ) : ℤ) % (p : ℤ) = (r : ℤ) := by exact_mod_cast hl
      have hcast : (((i + 1) * p + r : ℕ) : ℤ) = ((i * p + r : ℕ) : ℤ) + p := by
        push_cast; ring
      have hNpos : 0 < span P := SkewRestorationClock.Words.span_pos hP
      have hvalidZ : (((i + 1) * p + r : ℕ) : ℤ) < (span P : ℤ) := by exact_mod_cast hvalid
      rw [hcast] at hvalidZ ⊢
      have hne : ((i * p + r : ℕ) : ℤ) % (p : ℤ) ∉ ({0} : Finset ℤ) := by
        rw [hm, Finset.mem_singleton]
        exact_mod_cast hr.ne'
      rw [← h ((i * p + r : ℕ) : ℤ) (Finset.mem_Icc.mpr (by omega)) hne]
      exact ih (by omega)
  intro i hi r hr hrp
  have hposK : 0 < i * p + r := by omega
  have hk : i * p + r < span P := by
    rw [hN]
    have e := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at e
    omega
  have hrN : r < span P := by omega
  change B = translate t P at ht
  rw [ht]
  constructor
  · simpa only [wordX_translate hP t hk.le, wordX_translate hP t hrN.le,
      ← wordB_eq_wordX hposK hk, ← wordB_eq_wordX hr hrN] using step_repeat hBx hr hrp i hi
  · simpa only [wordY_translate hP t hk.le, wordY_translate hP t hrN.le,
      ← wordA_eq_wordY hposK hk, ← wordA_eq_wordY hr hrN] using step_repeat hAy hr hrp i hi

/-- A chart with an empty mark has no varying slot of positive phase, including the two caps
in the variation test. -/
theorem chart_at_most_two_slots_of_empty {B : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hB : χ.IsChartOf B) (hp : χ.period = p) (hempty : χ.ω.W = ∅) :
    (diagramVariesSet B p).card ≤ 2 := by
  have hp0 : 0 < p := by
    have hpos := hχ.2.2.2.period_pos
    change χ.ω.period = (p : ℤ) at hp
    omega
  have hspan := (chart_numerics_of_isChartOf hp.symm hχ hB).1
  rw [MarkedInner.width_eq_zero_of_eq_empty hempty, add_zero] at hspan
  apply (ribbon_two_slots_of_private_repeat hp0 hspan ?_).2
  intro l r hr hrp i hi
  obtain ⟨hX, hY⟩ := chart_empty_private_words hχ hB hp hempty i hi r hr hrp
  cases l
  · exact congrArg (1 - ·) hX
  · exact hY

/-- The empty-row case of `thm:restoration`, with the mark certified by the row geometry. -/
theorem restore_of_empty_row {F H : Diagram} {χ : Chart} {p : ℕ} {s : RowShift} {u : ℤ × ℤ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hF : χ.IsChartOf F)
    (hrow : χ.ω.IsRowMark s u) (hempty : χ.ω.W = ∅)
    (hH : IsConnectedSkew H) (hHF : cellSchur H = cellSchur F) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  obtain ⟨ψ, hψ, hψH, hω, -⟩ := exists_row_chart_of_schur_eq hχ hrow hF hH hHF
  have hψp : ψ.period = p := by rw [Chart.period, hω]; exact hp
  apply restore_of_at_most_two_slots hχ hp hF hH hHF
  exact chart_at_most_two_slots_of_empty hψ hψH hψp (hω.symm ▸ hempty)

/-- For a proper empty-overlap chart the row hypothesis can be stated on its cells, without
supplying the placed row-mark parameters. -/
theorem restore_of_empty_row_inner {F H : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hF : χ.IsChartOf F)
    (hrow : ∃ i : ℤ, ∀ x ∈ χ.ω.E, x.1 = i) (hempty : χ.ω.W = ∅)
    (hH : IsConnectedSkew H) (hHF : cellSchur H = cellSchur F) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  obtain ⟨_, _, hr⟩ := exists_row_mark_of_row_inner hχ.2.2.2 hχ.2.2.1 hrow
  exact restore_of_empty_row hχ hp hF hr hempty hH hHF

end SkewRestorationTensor
