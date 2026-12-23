/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedEnd.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTurnedComp
import SkewRestorationClock.Compensation.Comp2PairCoveredTurned
import SkewRestorationClock.Compensation.Comp2ComponentWindows

/-!
# `CoveredTurnedDev` when the covered mirror is the end head of a large component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(the clause "a free head opposite a covered one is native").

`component_flags_of_windowsAgree`: for a positive component `[g, y]`, `g + p ≤ y`, of the flags of a
profile whose first and last `p`-windows agree with those of the profile, the four window flags hold
(`words_of_windowsAgree`, `trailing_window_words`).  No induction hypothesis is used: the agreement is
the hypothesis.

`CoveredTurnedDevEnd` is `Compensation.CoveredTurnedDev` with one extra hypothesis: the mirror
`M' + 1 - j` is the end head of a large component whose end windows agree with those of the mate.
`coveredTurnedDevEnd` proves it.  `coveredTurnedDev_of_end_rest` splits `CoveredTurnedDev` into this
end case and the remaining cases.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

theorem component_flags_of_windowsAgree {n p w g y : ℕ} (P : Profile n)
    (hpc : IsPosComp (profRows P, profCols P) g y) (hS : g + p ≤ y) (hwp : w < p)
    (hwin : WindowsAgree p (compProfile hpc).cells P.cells) :
    (∀ c, 1 ≤ c → c < p → (c ∈ profCols P ↔ g + c ∈ profCols P)) ∧
    (∀ c, c < p → (c ∈ profRows P ↔ g + c ∈ profRows P)) ∧
    (∀ c, 1 ≤ c → c < p → (Prof.span P - c ∈ profRows P ↔ y - c ∈ profRows P)) ∧
    (∀ c, c < p → (Prof.span P - c ∈ profCols P ↔ y - c ∈ profCols P)) := by
  have hp0 : 0 < p := by omega
  have hY := isConnectedSkew_compProfile hpc
  have hPc := P.isConnectedSkew_cells
  have hspY : span (compProfile hpc).cells = y - g := by
    rw [Prof.span_cells]; exact span_compProfile (h := hpc)
  have hspPc : span P.cells = Prof.span P := Prof.span_cells
  have hbs : y < Prof.span P := rows_lt_span P (posComp_b hpc).1
  obtain ⟨f1, f2⟩ := words_of_windowsAgree hY hPc hp0 (by omega) (by omega) hwin
  refine flags_of_window_words P hS hpc (by omega) hwp ?_ ?_
  · intro k hk
    have t := trailing_window_words P hpc (j := k) (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [Nat.add_zero] at t
      rw [Nat.add_zero, t.1, t.2, wordX_zero, wordX_zero, wordY_zero, wordY_zero]
      exact ⟨rfl, rfl⟩
    · rw [t.1, t.2, (f1 k hk1 hk).1, (f1 k hk1 hk).2]
      exact ⟨rfl, rfl⟩
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have t := trailing_window_words P hpc (j := y - g) le_rfl
      have e : g + (y - g) = y := by omega
      rw [e] at t
      rw [Nat.sub_zero, Nat.sub_zero, t.1, t.2, ← hspY, wordX_span hY, wordY_span hY,
        ← hspPc, wordX_span hPc, wordY_span hPc]
      exact ⟨rfl, rfl⟩
    · have t := trailing_window_words P hpc (j := y - g - k) (by omega)
      have e : g + (y - g - k) = y - k := by omega
      rw [e] at t
      have a2 := f2 k hk1 hk
      rw [hspY, hspPc] at a2
      rw [t.1, t.2, a2.1, a2.2]
      exact ⟨rfl, rfl⟩

/-- **The component of a child has the end windows of the mate**, from the child data and the
windows of the mark (no private bit). -/
theorem windowsAgree_component_of_childData {n : ℕ} (P : Profile n) {ω : MarkedInner} {p ai : ℕ}
    {Di : Diagram} (hω : ω.IsLegal) (hper : ω.period = p) (hDi : IsConnectedSkew Di)
    (hKwin : WindowsAgree p ω.E P.cells) (hcd : ChildData P ω p Di ai) :
    WindowsAgree p (compProfile hcd.2).cells P.cells := by
  have hflags := component_flags_of_childData P hω hper hDi hKwin hcd
  obtain ⟨hwords, hpc⟩ := hcd
  have hw := width_lt_of_legal hω hper
  have hp0 : 0 < p := by omega
  have hB := hω.isConnectedSkew_compose hDi
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspB : span (ω.compose Di) = span Di * p + ω.width := span_compose_nat hω hper hDi
  have hspE : span ω.E = p + ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hper] at h
    exact_mod_cast h
  have hDpos := Words.span_pos hDi
  have hPc := P.isConnectedSkew_cells
  have hbs : (ai + span Di) * p + ω.width < Prof.span P := rows_lt_span P (posComp_b hpc).1
  have hspan1 : p ≤ span Di * p := Nat.le_mul_of_pos_left p hDpos
  have hpP : p ≤ Prof.span P := by
    have : (ai + span Di) * p ≥ span Di * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hspPc : span P.cells = Prof.span P := Prof.span_cells
  have hwinB : WindowsAgree p (ω.compose Di) ω.E :=
    windowsAgree_composite_inner (u := 0) hω hDi hper (by rw [translate_zero])
  obtain ⟨b1, b2⟩ := words_of_windowsAgree hB hE hp0 (by omega) (by omega) hwinB
  obtain ⟨e1, e2⟩ := words_of_windowsAgree hE hPc hp0 (by omega) (by omega) hKwin
  have hgb : ∀ j, j ≤ span Di * p + ω.width → wordX P.cells (ai * p + j) = wordX (ω.compose Di) j ∧
      wordY P.cells (ai * p + j) = wordY (ω.compose Di) j := fun j hj => hwords j (by omega)
  have hyeq : (ai + span Di) * p + ω.width = ai * p + (span Di * p + ω.width) := by ring
  refine windowsAgree_of_mate_words P (d := ai * p) (b := (ai + span Di) * p + ω.width) hpc
    (by omega) hpP ?_ ?_
  · intro k hk1 hk
    have a1 := hgb k (by omega)
    have a2 := b1 k hk1 hk
    have a3 := e1 k hk1 hk
    rw [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    exact ⟨rfl, rfl⟩
  · intro k hk1 hk
    rw [hyeq]
    have a1 := hgb (span Di * p + ω.width - k) (by omega)
    have a2 := b2 k hk1 hk
    have a3 := e2 k hk1 hk
    have e : ai * p + (span Di * p + ω.width - k) = ai * p + (span Di * p + ω.width) - k := by
      omega
    rw [e] at a1
    rw [hspB] at a2
    rw [hspPc] at a3
    rw [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    exact ⟨rfl, rfl⟩

/-- `CoveredTurnedDev` with the extra hypothesis that the covered mirror `M' + 1 - j` is the end head
of a large component of the mate whose end windows agree with those of the mate. -/
def CoveredTurnedDevEnd : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      (∃ (a₀ l : ℕ) (hc : IsPosComp (profRows PH, profCols PH) (a₀ * p) ((a₀ + l) * p + w)),
        1 ≤ l ∧ a₀ + l = M' + 1 - j ∧ WindowsAgree p (compProfile hc).cells PH.cells) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

theorem coveredTurnedDevEnd : CoveredTurnedDevEnd := by
  classical
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir hend
  subst hwid
  obtain ⟨a₀, l, hc, hl1, hmj, hwinc⟩ := hend
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hspP₁ : Prof.span PF = span χ.D * p + χ.ω.width := by
    have : span PF.cells = span F := by rw [hu, SkewGluing.span_translate]
    exact (Prof.span_cells (P := PF)).symm.trans (this.trans hspF)
  have hspPH : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_eq_of_schur_eq' PH PF hS'.symm, hspP₁, hM']
  obtain ⟨⟨-, cwT⟩, ⟨-, cpT⟩, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := PF) (P₂ := PH)
    hS' hχ.1 hch hχ.2 rfl hp2 (by omega) hwp
    (by rw [← hM']; exact (Prof.span_cells (P := PF)).trans hspP₁)
  have hys : (a₀ + l) * p + χ.ω.width < Prof.span PH := rows_lt_span PH (posComp_b hc).1
  have hgp : a₀ * p + p ≤ (a₀ + l) * p + χ.ω.width := by
    have e : (a₀ + l) * p = a₀ * p + l * p := by ring
    have : p ≤ l * p := Nat.le_mul_of_pos_left p hl1
    omega
  obtain ⟨hC, hI, hCT, hIT⟩ := component_flags_of_windowsAgree PH hc hgp hwp hwinc
  refine headDev_turned_of_comp PH (g := a₀ * p) (y := (a₀ + l) * p + χ.ω.width) (a := j)
    (by omega) hys.le hc hgp hwp ?_ cwT cpT hC hI hCT hIT
  rw [hspPH]
  have h1 : (M' + 1) * p = (a₀ + l + j) * p := by
    have : M' + 1 = a₀ + l + j := by omega
    rw [this]
  have h2 : (a₀ + l + j) * p = (a₀ + l) * p + j * p := by ring
  omega

/-- `CoveredTurnedDev` without the end-component hypothesis, its conclusion required only when the
covered mirror is not the end head of such a component. -/
def CoveredTurnedDevRest : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      ¬ (∃ (a₀ l : ℕ) (hc : IsPosComp (profRows PH, profCols PH) (a₀ * p) ((a₀ + l) * p + w)),
        1 ≤ l ∧ a₀ + l = M' + 1 - j ∧ WindowsAgree p (compProfile hc).cells PH.cells) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

/-- **`CoveredTurnedDev` splits into the end case, proved, and the remaining cases.** -/
theorem coveredTurnedDev_of_end_rest (hR : CoveredTurnedDevRest) : CoveredTurnedDev := by
  classical
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir
  by_cases hend : ∃ (a₀ l : ℕ) (hc : IsPosComp (profRows PH, profCols PH) (a₀ * p) ((a₀ + l) * p + w)),
      1 ≤ l ∧ a₀ + l = M' + 1 - j ∧ WindowsAgree p (compProfile hc).cells PH.cells
  · exact coveredTurnedDevEnd F χ p hχ hF hD H hH hS hwin PH v hHv hwid hM' j hj1 hjM c1 c2 hmir hend
  · exact hR F χ p hχ hF hD H hH hS hwin PH v hHv hwid hM' j hj1 hjM c1 c2 hmir hend

end SkewRestorationClock.Grid
