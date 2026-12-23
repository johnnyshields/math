/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChartMate.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartSplit
import SkewRestorationClock.Ribbon.MateCount
import SkewRestorationClock.Ribbon.PoleDataBoard

/-!
# `lem:private-count` on an actual chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`): for a proper legal chart `F = D ∘_ω E` with
ribbon outer and a Schur-equal connected mate `H`, the individual first private counts of every color
on the mate equal those on the source, in both readings (`chart_private_count`), for every prime `s`
of `Λ`: the pole data (`LinForm`, the expansion, the span) of a color that occurs on one of the four
boards come from a block of the color (`exists_poleData`), and a color that occurs on none has no
starts.  The colors of span zero are not covered.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

theorem chart_private_count {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ)) :
    ∃ hm : Prof.span PH = Prof.span PF, ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (0 : Fin (Prof.span PF + 1)) ∉ CH ∧ Fin.last (Prof.span PF) ∉ IH ∧
      coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
        coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ∧
      ∀ (eH : CH ≃ IH)
        (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
        (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ)),
      ∀ s : Lambda, Prime s →
      ∃ n : ℕ, n = ((startsColor e s).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
        ((startsColor eH s).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card = n ∧
          ((startsColor (turnPair eH) s).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card = n := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hm : Prof.span PH = Prof.span PF := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set Lp : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH Lp hsp (Prof.span PF) hm
  have hχF := chi_eq_schur_div_pderiv PF Lp rfl
  have hχ' : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  refine ⟨hm, CH, IH, hH, h0H, hlH, hχ', fun eH heH hwH s hs0 => ?_⟩
  obtain ⟨hmJ, -⟩ := chart_cuts_of_pairing hχ hF hD PF PH v hFeq hS (by omega) e he hweak
  obtain ⟨hm0, c0F, c0H⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 0) (by
    obtain ⟨-, -, hM, -, -⟩ := hχ.span_data hF; omega)
  obtain ⟨hm1, c1F, c1H⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS (i := 1) (by
    obtain ⟨-, -, hM, -, -⟩ := hχ.span_data hF; omega)
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  obtain ⟨k, hk⟩ : ∃ k, span χ.D = k + 1 := ⟨span χ.D - 1, by omega⟩
  have hkk : span χ.D - 1 = k := by omega
  have hkp0 : 0 < k * p := Nat.mul_pos (by omega) (by omega)
  rw [hkk] at hmJ
  -- the colors that occur on none of the four boards have no starts
  by_cases hnone : startsColor e s = ∅ ∧ startsColor (turnPair e) s = ∅ ∧ startsColor eH s = ∅ ∧
    startsColor (turnPair eH) s = ∅
  · obtain ⟨h1, h2, h3, h4⟩ := hnone
    exact ⟨0, by simp [h1], by simp [h3], by simp [h4]⟩
  obtain ⟨σ, b, a₀, R₀, hCS, hs, ι, hι⟩ : ∃ (σ : ℕ) (b : ℕ+) (a₀ R₀ : Lambda), ColorSpan s σ ∧
      LinForm b s a₀ R₀ ∧ ∃ ι : LambdaField →+* LaurentSeries KK,
        ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom b (expPoint a₀ R₀) q := by
    by_cases h1 : (startsColor e s).Nonempty
    · obtain ⟨a, ha⟩ := h1; exact exists_poleData he hweak hs0 ha
    by_cases h2 : (startsColor (turnPair e) s).Nonempty
    · obtain ⟨a, ha⟩ := h2
      exact exists_poleData (turnPair_mono e he) (turnPair_weak e hweak) hs0 ha
    by_cases h3 : (startsColor eH s).Nonempty
    · obtain ⟨a, ha⟩ := h3; exact exists_poleData heH hwH hs0 ha
    by_cases h4 : (startsColor (turnPair eH) s).Nonempty
    · obtain ⟨a, ha⟩ := h4
      exact exists_poleData (turnPair_mono eH heH) (turnPair_weak eH hwH) hs0 ha
    exact absurd ⟨Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2,
      Finset.not_nonempty_iff_eq_empty.mp h3, Finset.not_nonempty_iff_eq_empty.mp h4⟩ hnone
  have hirr : Irreducible s := hs0.irreducible
  have hsrcAll : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor e s) qf x →
      Enum (startsColor (turnPair e) s) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ rp rn n : ℕ, rp = ((startsColor e s).filter fun t => t < χ.ω.width + 1).card ∧
        rn = ((startsColor (turnPair e) s).filter fun t => t < χ.ω.width + 1).card ∧
        n = ((startsColor e s).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
        n = ((startsColor (turnPair e) s).filter fun t => χ.ω.width + 1 ≤ t ∧ t < p).card ∧
        ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' →
          p + χ.ω.width - σ ≤ x i + x' j :=
    fun hx hx' hx0 hx0' => chart_split_bound hχ hF hD PF PH v hFeq hS hw2 e he hweak hirr.prime hCS
      hx hx' hx0 hx0'
  obtain ⟨L, rfl⟩ : ∃ L, p = χ.ω.width + 1 + L + 1 := ⟨p - χ.ω.width - 2, by omega⟩
  have hkP : χ.ω.width + 1 + L + 1 ≤ k * (χ.ω.width + 1 + L + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have := mate_private_counts (Prof.isPaddedInverse_properPaddedInverse PF) hH
    (Prof.properPadded_zero_notMem PF) h0H (Prof.properPadded_last_notMem PF) hlH hχ' e eH he hweak
    heH hwH (w := χ.ω.width) (L := L) (σ := σ) (by omega) (by omega)
    (by simpa using c0F.2.1) (by simpa using c1F.1) (by simpa using c0F.2.2.2) (by simpa using c1F.2.2.1)
    (by simpa using c0H.2.1) (by simpa using c1H.1) (by simpa using c0H.2.2.2) (by simpa using c1H.2.2.1)
    hs hirr ι hι hCS hsrcAll
  exact this

end SkewRestorationClock.Ribbon
