/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.N20LineData
import SkewRestorationClock.Grid.FreeHeadsBetweenP4

/-!
# `NativeLineData` at the free head `1` of the flipped `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (a free head is one of the two neutral
choices) at the window `[4, 5]` of `p4Src`.

For a series `H` with `H_0 = 1`, `H_1 = a ≠ 0` the neutral padded inverses of `mulMat 1 H` have the flags `Z_1` (columns
`{0, 1}`, rows `{0, 1}`) and `Z_0` (columns `{0}`, rows `{1}`); the initial window has columns `{1}`, rows `{1}`.
With the gauge `U = 1 - a z` and `W = 1 - a z`, `P_{Z_1} - P_{Z_0} = (-1/a) E_0` (`native_diff_p4`).
`p4_nativeLineData` is `NativeLineData` for the head `1` of `p4Src`; `p4_head_neutral` applies
`headNeutral_of_inputs` there.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Compensation SkewRestorationClock.Cell
  PowerSeries Matrix

section Alg

variable {F : Type*} [Field F]

noncomputable def p4NatU (a : F) : F⟦X⟧ := 1 - PowerSeries.C a * PowerSeries.X

noncomputable def p4NatW (a : F) : F⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if n = 1 then -a else 0

noncomputable def p4NatL1 (a : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -a
    else if i = 1 ∧ j = 1 then 1 else 0

noncomputable def p4NatL0 (a : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 / a else 0

noncomputable def p4NatLA : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j => if i = 1 ∧ j = 1 then 1 else 0

theorem native_diff_p4 {H : F⟦X⟧} {a : F} (h0 : coeff 0 H = 1) (h1 : coeff 1 H = a) (ha : a ≠ 0) :
    projOpOf (p4NatL1 a) H (p4NatU a) - projOpOf (p4NatL0 a) H (p4NatU a) = (-1 / a) • E0 1 (p4NatW a) := by
  have hUi : ∀ n, coeff n (p4NatU a)⁻¹ = a ^ n := by
    intro n
    unfold p4NatU
    rw [inv_one_sub_C_X]
    simp
  have hHU : ∀ n, coeff n (H * p4NatU a) = if n = 0 then 1 else if n = 1 then 0
      else coeff n H - a * coeff (n - 1) H := by
    intro n
    unfold p4NatU
    rw [mul_sub, mul_one, map_sub]
    rcases n with _ | n
    · simp [h0]
    · rw [show H * (PowerSeries.C a * PowerSeries.X) = PowerSeries.C a * (H * PowerSeries.X) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]
      rcases n with _ | n
      · simp [h0, h1]
      · simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projOpOf, mulMat, Matrix.mul_apply, Fin.sum_univ_two, p4NatL1, p4NatL0, E0, e0, rhoRow, p4NatW,
      hUi, hHU, Matrix.vecMulVec_apply, PowerSeries.coeff_mk, Pi.single_apply] <;> field_simp <;> ring

theorem p4NatL1_padded {H : F⟦X⟧} {a : F} (h0 : coeff 0 H = 1) (h1 : coeff 1 H = a) :
    IsPaddedInverse (mulMat 1 H) (p4NatL1 a) ({0, 1} : Finset (Fin 2)) {0, 1} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    fin_cases c <;> simp_all
  · intro c i hi
    fin_cases i <;> simp_all
  · intro c hc c' hc'
    fin_cases c <;> fin_cases c' <;>
      simp [p4NatL1, mulMat, h0, h1, Fin.sum_univ_two] <;> ring
  · intro i hi i' hi'
    fin_cases i <;> fin_cases i' <;>
      simp [p4NatL1, mulMat, h0, h1, Fin.sum_univ_two] <;> ring

theorem p4NatL0_padded {H : F⟦X⟧} {a : F} (h1 : coeff 1 H = a) (ha : a ≠ 0) :
    IsPaddedInverse (mulMat 1 H) (p4NatL0 a) ({0} : Finset (Fin 2)) {1} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    fin_cases c <;> simp_all [p4NatL0]
  · intro c i hi
    fin_cases i <;> simp_all [p4NatL0]
  · intro c hc c' hc'
    simp only [Finset.mem_singleton] at hc hc'
    subst hc; subst hc'
    simp [p4NatL0, mulMat, h1, ha]
  · intro i hi i' hi'
    simp only [Finset.mem_singleton] at hi hi'
    subst hi; subst hi'
    simp [p4NatL0, mulMat, h1, ha]

theorem p4NatLA_padded {H : F⟦X⟧} {a : F} (h0 : coeff 0 H = 1) :
    IsPaddedInverse (mulMat 1 H) (p4NatLA : Matrix (Fin 2) (Fin 2) F) ({1} : Finset (Fin 2)) {1} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    fin_cases c <;> simp_all [p4NatLA]
  · intro c i hi
    fin_cases i <;> simp_all [p4NatLA]
  · intro c hc c' hc'
    simp only [Finset.mem_singleton] at hc hc'
    subst hc; subst hc'
    simp [p4NatLA, mulMat, h0]
  · intro i hi i' hi'
    simp only [Finset.mem_singleton] at hi hi'
    subst hi; subst hi'
    simp [p4NatLA, mulMat, h0]

end Alg

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

theorem p4_nativeLineData :
    ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (1 + 1)) (Fin (1 + 1)) LambdaField),
      constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧ constantCoeff (jtSeries * U) ≠ 0 ∧
      NativeLineData (p := 4) p4Src 1 W U I T (slotHead .a 0 1 {0, 1} {0, 1} 0 0)
        (slotHead .a 0 1 {0, 1} {0, 1} 1 1) := by
  set a : LambdaField := PowerSeries.coeff 1 jtSeries with ha_def
  have ha : a ≠ 0 := coeff_one_jt_ne_zero
  have c0 : PowerSeries.coeff 0 jtSeries = (1 : LambdaField) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  have hU0 : constantCoeff (p4NatU a) = 1 := by simp [p4NatU]
  refine ⟨p4NatW a, p4NatU a, projOpOf (p4NatLA : Matrix (Fin 2) (Fin 2) LambdaField) jtSeries (p4NatU a),
    projOpOf (p4NatL1 a) jtSeries (p4NatU a), by simp [p4NatW], by rw [hU0]; exact one_ne_zero,
    by rw [map_mul, constantCoeff_jtSeries, hU0]; simp, ?_⟩
  intro L₀ L₁ h₀ h₁
  -- the cuts of the free square of the head `1`
  obtain ⟨-, hspD, -⟩ := p4FlipChart_data
  have hFC := freeHeadCuts_chart_source (r := 10) (P₁ := p4Mate) (P₂ := p4Src) p4Schur.symm
    p4FlipChart_properLegal.1 p4FlipChart_isChartOf p4Mark'_period p4Mark'_width hspD
    ⟨8, 13, p4Src_comp, by norm_num⟩ p4Flip_hIH p4Mark'_legal p4Mark'_period p4Mark'_span_E
    p4Flip_hKwin 1 (by norm_num) (by
      rintro ⟨a', l, hl, h1, h2⟩
      exact (p4Src_free_heads 1 le_rfl (by norm_num)).2 rfl ⟨a', l, hl, h1, h2⟩)
  have hcuts1 : IsCut (Prof.properPaddedInverse p4Src) (1 * 4) := hFC.1
  have hcuts2 : IsCut (Prof.properPaddedInverse p4Src) (1 * 4 + (1 + 1)) := hFC.2
  obtain ⟨-, hI, hT, hX⟩ := p4Flip_native
  obtain ⟨h01, h00, h11, h10⟩ :=
    capTable_HH (s := 0) (t := 1) (R := {0, 1}) (C := {0, 1}) (by decide) (by decide)
  have f0c : (Finset.univ.filter fun c : Fin (1 + 1) =>
      (c : ℕ) ∈ (slotHead .a 0 1 {0, 1} {0, 1} 0 0).2) = ({0} : Finset (Fin 2)) := by
    rw [h00]; decide
  have f0r : (Finset.univ.filter fun c : Fin (1 + 1) =>
      (c : ℕ) ∈ (slotHead .a 0 1 {0, 1} {0, 1} 0 0).1) = ({1} : Finset (Fin 2)) := by
    rw [h00]; decide
  have f1c : (Finset.univ.filter fun c : Fin (1 + 1) =>
      (c : ℕ) ∈ (slotHead .a 0 1 {0, 1} {0, 1} 1 1).2) = ({0, 1} : Finset (Fin 2)) := by
    rw [h11]; decide
  have f1r : (Finset.univ.filter fun c : Fin (1 + 1) =>
      (c : ℕ) ∈ (slotHead .a 0 1 {0, 1} {0, 1} 1 1).1) = ({0, 1} : Finset (Fin 2)) := by
    rw [h11]; decide
  rw [f0c, f0r] at h₀
  rw [f1c, f1r] at h₁
  have e0 : L₀ = p4NatL0 a := h₀.unique (p4NatL0_padded rfl ha)
  have e1 : L₁ = p4NatL1 a := h₁.unique (p4NatL1_padded c0 rfl)
  subst e0; subst e1
  have hUeq : unitU 1 (p4NatLA : Matrix (Fin 2) (Fin 2) LambdaField) jtSeries = p4NatU a := by
    ext n
    unfold unitU p4NatU
    rcases n with _ | _ | n
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p4NatLA]
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p4NatLA,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ← ha_def]
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, p4NatLA,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hA := p4NatLA_padded (H := jtSeries) (a := a) c0
  have hL0 := p4NatL0_padded (H := jtSeries) (a := a) rfl ha
  have hL1 := p4NatL1_padded (H := jtSeries) (a := a) c0 rfl
  have hcap0 := initialCap_of_include hA hL0 (by decide) (by decide) (by decide)
  have hcap1 := initialCap_of_include hA hL1 (by decide) (by decide) (by decide)
  rw [hUeq] at hcap0 hcap1
  have hdiff := native_diff_p4 (H := jtSeries) (a := a) c0 rfl ha
  have hLm := Prof.isPaddedInverse_properPaddedInverse (P := p4Src)
  have hws : 1 * 4 + (1 + 1) ≤ Prof.span p4Src + 1 := by rw [p4Src_span]; norm_num
  have hblk := isPaddedInverse_blk hLm hws hcuts1 hcuts2
  have hrows := winSel_rows_map p4Src hws (by rw [p4Src_span]; norm_num)
  have hcols := winSel_cols_map p4Src hws (by norm_num)
  rw [hX] at hrows hcols
  rw [h11] at hrows hcols
  have fr := eq_filter_of_map hrows
  have fc := eq_filter_of_map hcols
  have fr' : winSel (1 * 4) 1 hws (Finset.univ.image (Prof.properRow p4Src)) =
      ({0, 1} : Finset (Fin 2)) := by rw [fr]; decide
  have fc' : winSel (1 * 4) 1 hws (Finset.univ.image (Prof.properCol p4Src)) =
      ({0, 1} : Finset (Fin 2)) := by rw [fc]; decide
  have hblk' : IsPaddedInverse (mulMat 1 jtSeries)
      (Operators.blk (Prof.properPaddedInverse p4Src) (1 * 4) (1 * 4) (1 + 1))
      ({0, 1} : Finset (Fin 2)) {0, 1} := by
    have := hblk
    unfold winSel at fr' fc'
    rw [fr', fc'] at this
    exact this
  have ehead : Operators.blk (Prof.properPaddedInverse p4Src) (1 * 4) (1 * 4) (1 + 1) = p4NatL1 a :=
    hblk'.unique hL1
  refine ⟨hcap0, hcap1, ?_, fun x _ => rfl, ⟨-1 / a, ?_⟩⟩
  · intro x hx
    have h := congrArg (fun M => M *ᵥ x) hdiff
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, E0_mulVec_of_ker (W := p4NatW a) hx,
      smul_zero] at h
    exact sub_eq_zero.1 h
  · rw [ehead]; exact hdiff

/-- **The assembly at the flipped `p = 4` pair.** -/
theorem p4_head_neutral :
    headLists (wordX p4Src.cells) (wordY p4Src.cells) 4 1 1 = slotHead .a 0 1 {0, 1} {0, 1} 0 0 ∨
      headLists (wordX p4Src.cells) (wordY p4Src.cells) 4 1 1 = slotHead .a 0 1 {0, 1} {0, 1} 1 1 := by
  obtain ⟨hb, -, -, -⟩ := p4Flip_native
  obtain ⟨W, U, I, T, hW, hU, hHU, hd⟩ := p4_nativeLineData
  obtain ⟨-, hspD, -⟩ := p4FlipChart_data
  have hFC := freeHeadCuts_chart_source (r := 10) (P₁ := p4Mate) (P₂ := p4Src) p4Schur.symm
    p4FlipChart_properLegal.1 p4FlipChart_isChartOf p4Mark'_period p4Mark'_width hspD
    ⟨8, 13, p4Src_comp, by norm_num⟩ p4Flip_hIH p4Mark'_legal p4Mark'_period p4Mark'_span_E
    p4Flip_hKwin 1 (by norm_num) (by
      rintro ⟨a', l, hl, h1, h2⟩
      exact (p4Src_free_heads 1 le_rfl (by norm_num)).2 rfl ⟨a', l, hl, h1, h2⟩)
  obtain ⟨h01, -, -, -⟩ :=
    capTable_HH (s := 0) (t := 1) (R := {0, 1}) (C := {0, 1}) (by decide) (by decide)
  refine headNeutral_of_inputs (M := 4) p4Src (by norm_num) le_rfl (by norm_num)
    (by rw [p4Src_span]) (by rw [p4Src_span]; norm_num) hFC.1 hFC.2 hb (by decide) (by decide)
    (by norm_num) (by norm_num) ?_ ?_ hW hU hHU hd
  · rw [h01]; decide
  · have e : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
    rw [h01, e]
    intro x
    unfold prefixCount
    rcases Nat.lt_or_ge x 2 with hx | hx
    · interval_cases x <;> decide
    · have e1 : Finset.filter (fun r => r ≤ x) (({1}, {0, 1}) : Finset ℕ × Finset ℕ).1 =
          (({1}, {0, 1}) : Finset ℕ × Finset ℕ).1 :=
        Finset.filter_true_of_mem (by intro y hy; simp at hy; omega)
      have e2 : Finset.filter (fun r => r ≤ x) (({1}, {0, 1}) : Finset ℕ × Finset ℕ).2 =
          (({1}, {0, 1}) : Finset ℕ × Finset ℕ).2 :=
        Finset.filter_true_of_mem (by intro y hy; simp at hy; omega)
      rw [e1, e2]; decide

end SkewRestorationClock.Grid
