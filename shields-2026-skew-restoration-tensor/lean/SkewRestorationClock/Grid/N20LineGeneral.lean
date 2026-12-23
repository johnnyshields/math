/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/N20LineGeneral.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.TerminalCap
import SkewRestorationClock.Grid.N20LineData
import SkewRestorationClock.Operators.HeadsInitBlock

/-!
# `NativeLineData` at the `N = 20` head `1` from the general theorem

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (a free head is one of the two neutral
choices) at the window `[3, 5]` of the `N = 20` mate, through `nativeLineData_of_inclusions`: the gauges are those of the
two initial windows (`U = unitU 2 (n20LA)`, `U' = unitU 2 (n20LJ)`, `LJ` the initial board of the turned read, columns
and rows `{2}`), `W = H U U'` and `T = (P_{LJ, U'})^*`; the four nestings are by `decide`; the line condition is
`native_diff_n20`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Compensation SkewRestorationClock.Cell
  PowerSeries Matrix

/-- The initial head board of the turned read: columns `{2}`, rows `{2}`. -/
noncomputable def n20LJ : Matrix (Fin 3) (Fin 3) LambdaField :=
  Matrix.of fun i j => if i = 2 ∧ j = 2 then 1 else 0

theorem n20LJ_padded {H : LambdaField⟦X⟧} (h0 : coeff 0 H = 1) :
    IsPaddedInverse (mulMat 2 H) n20LJ ({2} : Finset (Fin 3)) {2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    fin_cases c <;> simp_all [n20LJ]
  · intro c i hi
    fin_cases i <;> simp_all [n20LJ]
  · intro c hc c' hc'
    simp only [Finset.mem_singleton] at hc hc'
    subst hc; subst hc'
    simp [n20LJ, mulMat, h0]
  · intro i hi i' hi'
    simp only [Finset.mem_singleton] at hi hi'
    subst hi; subst hi'
    simp [n20LJ, mulMat, h0]

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

/-- **(L5) at the `N = 20` head `1`**, in the form of the hypothesis of `nativeLineData_of_inclusions`, with the
actual initial boards `n20LA` and `n20LJ`. -/
theorem n20_hline (L₀ L₁ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat 2 jtSeries) L₀
      (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).2)
      (Finset.univ.filter fun r : Fin (2 + 1) => (r : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).1))
    (h₁ : IsPaddedInverse (mulMat 2 jtSeries) L₁
      (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 1 1).2)
      (Finset.univ.filter fun r : Fin (2 + 1) => (r : ℕ) ∈ (slotHead .b 1 0 {2} {0} 1 1).1)) :
    ∃ e : LambdaField, projOpOf
      (Operators.blk (Prof.properPaddedInverse pairMate) (1 * 3) (1 * 3) (2 + 1)) jtSeries
      (unitU 2 (n20LA (PowerSeries.coeff 1 jtSeries)) jtSeries) -
        projOpOf L₀ jtSeries (unitU 2 (n20LA (PowerSeries.coeff 1 jtSeries)) jtSeries) =
        e • E0 2 (jtSeries * unitU 2 (n20LA (PowerSeries.coeff 1 jtSeries)) jtSeries *
          unitU 2 n20LJ jtSeries) := by
  set a : LambdaField := PowerSeries.coeff 1 jtSeries with ha_def
  set b : LambdaField := PowerSeries.coeff 2 jtSeries with hb_def
  have ha : a ≠ 0 := coeff_one_jt_ne_zero
  have hb : b ≠ 0 := coeff_two_jt_ne_zero
  have c0 : PowerSeries.coeff 0 jtSeries = (1 : LambdaField) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  obtain ⟨-, -, -, -, -, -, -, hcuts1, hcuts2, -, -⟩ := n20_line_structural
  obtain ⟨-, hI, hT, hX⟩ := n20_native
  obtain ⟨h01, h00, h11, h10⟩ :=
    capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  have hA := n20LA_padded (H := jtSeries) c0 (a := a) (b := b) rfl rfl ha
  have hJ := n20LJ_padded (H := jtSeries) c0
  have hL0 := n20L0_padded (H := jtSeries) c0 (a := a) (b := b) rfl rfl ha
  have hL1 := n20L1_padded (H := jtSeries) c0 (a := a) (b := b) rfl rfl hb
  -- the gauges
  have hUeq : unitU 2 (n20LA a) jtSeries = n20U a b := by
    ext n
    unfold unitU n20U
    rcases n with _ | _ | _ | n
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LA]
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LA, c0, ← hb_def,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      field_simp
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LA,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LA,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hUj : ∀ n, coeff n (unitU 2 n20LJ jtSeries) =
      if n = 0 then 1 else if n = 2 then -b else 0 := by
    intro n
    unfold unitU
    rcases n with _ | _ | _ | n
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LJ]
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LJ]
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LJ, ← hb_def]
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LJ]
  -- W agrees with `n20W` through degree 2
  have hHU : ∀ n, coeff n (jtSeries * n20U a b) = if n = 0 then 1 else if n = 1 then a - b / a
      else if n = 2 then 0 else coeff n jtSeries - b / a * coeff (n - 1) jtSeries := by
    intro n
    unfold n20U
    rw [mul_sub, mul_one, map_sub]
    rcases n with _ | n
    · simp [c0]
    · rw [show (jtSeries : LambdaField⟦X⟧) * (PowerSeries.C (b / a) * PowerSeries.X) =
        PowerSeries.C (b / a) * (jtSeries * PowerSeries.X) by ring, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X]
      rcases n with _ | n
      · simp [c0, ← ha_def]
      · rcases n with _ | n
        · simp [← ha_def, ← hb_def]; field_simp; ring
        · simp
  have hUjs : unitU 2 n20LJ jtSeries = 1 - PowerSeries.C b * PowerSeries.X ^ 2 + 0 := by
    ext n
    rw [hUj n]
    rcases n with _ | _ | _ | n <;> simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have hWco : ∀ n ≤ 2, coeff n (jtSeries * unitU 2 (n20LA a) jtSeries * unitU 2 n20LJ jtSeries) =
      coeff n (n20W a b) := by
    intro n hn
    rw [hUeq, hUjs, add_zero, mul_sub, mul_one, map_sub]
    rw [show jtSeries * n20U a b * (PowerSeries.C b * PowerSeries.X ^ 2) =
      PowerSeries.C b * (jtSeries * n20U a b * PowerSeries.X ^ 2) by ring, PowerSeries.coeff_C_mul]
    unfold n20W
    rw [PowerSeries.coeff_mk]
    rcases n with _ | _ | _ | n
    · simp [hHU]
    · simp [hHU, PowerSeries.coeff_mul_X_pow']
    · rw [PowerSeries.coeff_mul_X_pow']
      simp [hHU]
    · omega
  have hdiff := native_diff_n20 (H := jtSeries) (a := a) (b := b) c0 rfl rfl ha hb
  -- the head is the first neutral
  have hLm := Prof.isPaddedInverse_properPaddedInverse (P := pairMate)
  have hws : 1 * 3 + (2 + 1) ≤ Prof.span pairMate + 1 := by rw [pairMate_span]; norm_num
  have hblk := isPaddedInverse_blk hLm hws hcuts1 hcuts2
  have hrows := winSel_rows_map pairMate hws (by rw [pairMate_span]; norm_num)
  have hcols := winSel_cols_map pairMate hws (by norm_num)
  rw [hX] at hrows hcols
  rw [h11] at hrows hcols
  have fr := eq_filter_of_map hrows
  have fc := eq_filter_of_map hcols
  have fr' : winSel (1 * 3) 2 hws (Finset.univ.image (Prof.properRow pairMate)) = ({2} : Finset (Fin 3)) := by
    rw [fr]; decide
  have fc' : winSel (1 * 3) 2 hws (Finset.univ.image (Prof.properCol pairMate)) = ({0} : Finset (Fin 3)) := by
    rw [fc]; decide
  have hblk' : IsPaddedInverse (mulMat 2 jtSeries)
      (Operators.blk (Prof.properPaddedInverse pairMate) (1 * 3) (1 * 3) (2 + 1))
      ({0} : Finset (Fin 3)) {2} := by
    have := hblk
    unfold winSel at fr' fc'
    rw [fr', fc'] at this
    exact this
  have ehead : Operators.blk (Prof.properPaddedInverse pairMate) (1 * 3) (1 * 3) (2 + 1) = n20L1 b :=
    hblk'.unique hL1
  have f0c : (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).2) =
      ({0, 1} : Finset (Fin 3)) := by rw [h00]; decide
  have f0r : (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).1) =
      ({0, 2} : Finset (Fin 3)) := by rw [h00]; decide
  have f1c : (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 1 1).2) =
      ({0} : Finset (Fin 3)) := by rw [h11]; decide
  have f1r : (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 1 1).1) =
      ({2} : Finset (Fin 3)) := by rw [h11]; decide
  rw [f0c, f0r] at h₀
  rw [f1c, f1r] at h₁
  have e0 : L₀ = n20L0 a b := h₀.unique hL0
  subst e0
  refine ⟨1 / b, ?_⟩
  rw [ehead, E0_congr hWco, hUeq]
  exact hdiff

theorem n20_nativeLineData_general :
    ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField),
      constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧ constantCoeff (jtSeries * U) ≠ 0 ∧
      NativeLineData (p := 3) pairMate 1 W U I T (slotHead .b 1 0 {2} {0} 0 0)
        (slotHead .b 1 0 {2} {0} 1 1) := by
  set a : LambdaField := PowerSeries.coeff 1 jtSeries with ha_def
  have c0 : PowerSeries.coeff 0 jtSeries = (1 : LambdaField) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  have ha : a ≠ 0 := coeff_one_jt_ne_zero
  set b : LambdaField := PowerSeries.coeff 2 jtSeries with hb_def
  obtain ⟨h01, h00, h11, h10⟩ :=
    capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  have hA := n20LA_padded (H := jtSeries) c0 (a := a) (b := b) rfl rfl ha
  have hJ := n20LJ_padded (H := jtSeries) c0
  have f0c : (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).2) =
      ({0, 1} : Finset (Fin 3)) := by rw [h00]; decide
  have f0r : (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 0 0).1) =
      ({0, 2} : Finset (Fin 3)) := by rw [h00]; decide
  have f1c : (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 1 1).2) =
      ({0} : Finset (Fin 3)) := by rw [h11]; decide
  have f1r : (Finset.univ.filter fun c : Fin (2 + 1) => (c : ℕ) ∈ (slotHead .b 1 0 {2} {0} 1 1).1) =
      ({2} : Finset (Fin 3)) := by rw [h11]; decide
  refine nativeLineData_of_inclusions pairMate hA hJ (by decide) (by decide) _ _ ?_ ?_
    (fun L₀ L₁ h₀ h₁ => n20_hline L₀ L₁ h₀ h₁)
  · rw [f0c, f0r]; refine ⟨⟨by decide, by decide⟩, by decide, by decide⟩
  · rw [f1c, f1r]; refine ⟨⟨by decide, by decide⟩, by decide, by decide⟩

end SkewRestorationClock.Grid
