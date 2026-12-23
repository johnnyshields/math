/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceCapsChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeadSumsChart
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Operators.ChartFamilies

/-!
# The caps of the source parent at the internal heads of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`) and `lem:include`: the head of the source board at an internal
window `t = j p` agrees off the first row with the initial head, for any binary outer bits at `j`.

* `initialCap_of_incl`: the board form of `lem:include`: two boards with the same low selections,
  the source inclusions at the window `t` and the cuts of the window give `InitialCap`.
* `chart_P1_cuts`: the cuts of the board of a chart source at `w + 1`, `p`, `p + w + 1`, `M' p`,
  `M' p + w + 1` and `(M' + 1) p`, from the heights of the outer.
* `chart_source_capA`, `chart_source_capB`, `chart_source_capEnd`: the caps of the parent at `p`
  against the initial head (plus read and turned read), and at `M' p`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- **The board form of `lem:include`.**  The head of `L₁` at the window `[t, t + w]` agrees off the
first row with the initial head of `L₂` when the selections of the two boards agree at the positions
`≤ w` and the selections of `L₁` at the window satisfy the inclusions initial `⊆` head `⊆` terminal. -/
theorem initialCap_of_incl {m₁ m₂ w t : ℕ}
    {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField} {C₁ I₁ : Finset (Fin (m₁ + 1))}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField} {C₂ I₂ : Finset (Fin (m₂ + 1))}
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁) (h0₁ : (0 : Fin (m₁ + 1)) ∉ C₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (h0₂ : (0 : Fin (m₂ + 1)) ∉ C₂)
    (hw₁ : t + (w + 1) ≤ m₁ + 1) (hw₂ : 0 + (w + 1) ≤ m₂ + 1) (hw₁₀ : 0 + (w + 1) ≤ m₁ + 1)
    (c₁ : IsCut L₁ t) (c₁' : IsCut L₁ (t + (w + 1))) (c₂' : IsCut L₂ (0 + (w + 1)))
    (hlowC : ∀ c < w + 1, c ∈ posSet C₁ ↔ c ∈ posSet C₂)
    (hlowI : ∀ ρ < w + 1, ρ ∈ posSet I₁ ↔ ρ ∈ posSet I₂)
    (hI : winSel 0 w hw₁₀ I₁ ⊆ winSel t w hw₁ I₁)
    (hC : winSel t w hw₁ C₁ ⊆ insert 0 (winSel 0 w hw₁₀ C₁)) :
    InitialCap (Operators.blk (projOp m₂ L₂ jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m₁ L₁ jtSeries) t t (w + 1)) := by
  have eqSel : ∀ {S₁ : Finset (Fin (m₁ + 1))} {S₂ : Finset (Fin (m₂ + 1))},
      (∀ c < w + 1, c ∈ posSet S₁ ↔ c ∈ posSet S₂) →
      winSel 0 w hw₂ S₂ = winSel 0 w hw₁₀ S₁ := by
    intro S₁ S₂ h
    ext j
    have hj := j.2
    have e : ∀ S : Finset (Fin (w + 1)), j ∈ S ↔ (j : ℕ) ∈ posSet S := fun S =>
      ⟨fun h => ⟨j.2, h⟩, fun ⟨_, h⟩ => h⟩
    rw [e, e, mem_posSet_winSel_zero hw₂ S₂ hj, mem_posSet_winSel_zero hw₁₀ S₁ hj]
    exact (h _ hj).symm
  refine initialCap_of_windows hL₁ h0₁ hL₂ h0₂ hw₁ hw₂ c₁ c₁' c₂' hlowC hlowI ?_ ?_
  · rw [eqSel hlowI]; exact hI
  · rw [eqSel hlowC]; exact hC

/-- **The cuts of the board of a chart source** at `w + 1`, `p`, `p + w + 1`, `M' p`, `M' p + w + 1`
and `(M' + 1) p`, from the heights of the outer at `1` and `M' - 1`. -/
theorem chart_P1_cuts {r p w M' : ℕ} {P₁ : Profile (r + 1)} {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M') (hw : w < p) (hh1 : heightB χ.D 1 = 1)
    (hh : heightB χ.D (M' - 1) = 1) :
    Prof.span P₁ = (M' + 1) * p + w ∧ IsCut (Prof.properPaddedInverse P₁) (w + 1) ∧
      IsCut (Prof.properPaddedInverse P₁) p ∧ IsCut (Prof.properPaddedInverse P₁) (p + (w + 1)) ∧
      IsCut (Prof.properPaddedInverse P₁) (M' * p) ∧
      IsCut (Prof.properPaddedInverse P₁) (M' * p + (w + 1)) ∧
      IsCut (Prof.properPaddedInverse P₁) ((M' + 1) * p) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  obtain ⟨hDM, -, -, -, hfacts⟩ :=
    chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp2 (by omega : 2 ≤ M' + 1) hw hN
  have a0 := hfacts 0 (by omega)
  have a1 := hfacts 1 (by omega)
  have a2 := hfacts (M' - 1) (by omega)
  have a3 := hfacts M' (by omega)
  have z1 : heightB χ.D 0 = 1 := heightB_zero _
  have z2 : heightB χ.D M' = 1 := by
    have := heightB_pred hχ.1
    rwa [hDM, Nat.add_sub_cancel] at this
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hM'p : 1 ≤ M' * p := Nat.mul_pos (by omega) (by omega)
  have hw0 : heightB P₁.cells w = 1 := by
    have := a0.1.symm.trans z1; simpa using this
  have hp1 : heightB P₁.cells (p - 1) = 1 := by
    have h0 : heightB P₁.cells (0 * p + w) = 1 := a0.1.symm.trans z1
    have h1 := a0.2.1.symm.trans h0
    rwa [show (0 + 1) * p - 1 = p - 1 by omega] at h1
  have hhc1 : heightB P₁.cells (p + w) = 1 := by
    have := a1.1.symm.trans hh1
    rwa [one_mul] at this
  have hhc2 : heightB P₁.cells (M' * p - 1) = 1 := by
    have h1 := a2.2.1.symm.trans (a2.1.symm.trans hh)
    rwa [show (M' - 1 + 1) * p - 1 = M' * p - 1 by rw [Nat.sub_add_cancel hM1]] at h1
  have hhc3 : heightB P₁.cells (M' * p + w) = 1 := a3.1.symm.trans z2
  have hMm : heightB P₁.cells ((M' + 1) * p - 1) = 1 := a3.2.1.symm.trans hhc3
  refine ⟨hspan, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCut_properPadded P₁ (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hw0)
  · exact isCut_properPadded P₁ (by omega) (by omega) hp1
  · exact isCut_properPadded P₁ (by omega) (by omega)
      (by rw [show p + (w + 1) - 1 = p + w by omega]; exact hhc1)
  · exact isCut_properPadded P₁ hM'p (by omega) hhc2
  · exact isCut_properPadded P₁ (by omega) (by omega)
      (by rw [show M' * p + (w + 1) - 1 = M' * p + w by omega]; exact hhc3)
  · exact isCut_properPadded P₁ (by omega) (by omega) hMm

/-- **The turned head of a source board is the adjoint of the head at the reflected window.** -/
theorem blk_antiT_adj_profile {n w t t' : ℕ} (P : Profile n)
    (hmwa : t + (w + 1) + t' = Prof.span P + 1)
    (c1 : IsCut (Prof.properPaddedInverse P) t)
    (c2 : IsCut (Prof.properPaddedInverse P) (t + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P)) t')
    (k2 : IsCut (antiT (Prof.properPaddedInverse P)) (t' + (w + 1))) :
    Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) t' t'
        (w + 1) =
      adj (gram w (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries))
        (Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) t t (w + 1)) := by
  have hLp := Prof.isPaddedInverse_properPaddedInverse P
  have hU : constantCoeff (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hLp (Prof.properPadded_zero_notMem P)]; exact one_ne_zero
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hLp (Prof.properPadded_zero_notMem P)
    (Prof.properPadded_last_notMem P)
  have hU' : constantCoeff
      (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL' h0']; exact one_ne_zero
  have key := blk_projOp_antiT_adj (w := w) (m := Prof.span P) (a := t) (a' := t') hmwa c1 c2 k1
    k2 hU hU'
  unfold boardW wOf
  rw [← mul_assoc]
  exact key

/-- **The source inclusions of `lem:include` for the proper board of a chart source**, at every
internal window `j p`, `1 ≤ j < span D`, in the form of `InclAt` for the proper selections. -/
theorem chart_P1_incl {r p w : ℕ} {P₁ : Profile (r + 1)} {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w) :
    ∀ t, (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t = j * p) →
      ∀ hws : t + (w + 1) ≤ Prof.span P₁ + 1,
        InclAt (Finset.univ.image (Prof.properCol P₁)) (Finset.univ.image (Prof.properRow P₁)) t w
          hws := by
  subst hwid
  exact chart_source_incl (F := P₁.cells) ⟨hχ, hper⟩ hch P₁ 0
    (by rw [SkewGluing.translate_zero]) _ _ (Prof.isPaddedInverse_properPaddedInverse P₁)

/-- **The caps of the parent of a chart source.**  The head at `p` agrees off the first row with the
initial head (any binary outer bits at `1`); the turned initial head agrees with the adjoint of the
head at `p`; the head at `M' p` agrees with the initial head. -/
theorem chart_source_caps {r p w M' : ℕ} {P₁ : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M') (hw : w < p)
    (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1) :
    InitialCap
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p
          (w + 1)) ∧
      InitialCap
        (Operators.blk (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) 0 0
          (w + 1))
        (adj (gram w (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries))
          (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p
            (w + 1))) ∧
      InitialCap
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) (M' * p)
          (M' * p) (w + 1)) := by
  obtain ⟨hspan, cw, cp, cpw, ca, caw, cb⟩ := chart_P1_cuts hχ hch hper hwid hM hM1 hw hh1 hh
  have hL := Prof.isPaddedInverse_properPaddedInverse P₁
  have h0 := Prof.properPadded_zero_notMem P₁
  have hl := Prof.properPadded_last_notMem P₁
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL h0 hl
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hpw : p + (w + 1) + M' * p = Prof.span P₁ + 1 := by rw [hspan, hMp]; omega
  have hw₀ : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hwp : p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hwM : M' * p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have cw' : IsCut (Prof.properPaddedInverse P₁) (0 + (w + 1)) := by simpa using cw
  have hinc := chart_P1_incl hχ hch hper hwid
  have i1 := hinc p ⟨1, le_rfl, by omega, (one_mul p).symm⟩ hwp
  have i2 := hinc (M' * p) ⟨M', hM1, by omega, rfl⟩ hwM
  refine ⟨?_, ?_, ?_⟩
  · exact initialCap_of_incl hL h0 hL h0 hwp hw₀ hw₀ cp cpw cw' (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) i1.1 i1.2.1
  · have k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) (M' * p) :=
      Cell.isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - M' * p = p + (w + 1) by omega]; exact cpw)
    have k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (M' * p + (w + 1)) :=
      Cell.isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - (M' * p + (w + 1)) = p by omega]; exact cp)
    have k0 : IsCut (antiT (Prof.properPaddedInverse P₁)) (0 + (w + 1)) :=
      Cell.isCut_antiT_of _ (by
        rw [show Prof.span P₁ + 1 - (0 + (w + 1)) = (M' + 1) * p by omega]; exact cb)
    rw [← blk_antiT_adj_profile P₁ hpw cp cpw k1 k2]
    exact initialCap_of_incl hL' h0' hL' h0' hwM hw₀ hw₀ k1 k2 k0 (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) i2.2.2.1 i2.2.2.2
  · exact initialCap_of_incl hL h0 hL h0 hwM hw₀ hw₀ ca caw cw' (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) i2.1 i2.2.1

end SkewRestorationClock.Cell
