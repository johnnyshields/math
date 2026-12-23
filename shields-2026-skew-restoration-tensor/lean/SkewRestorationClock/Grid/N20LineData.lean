/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/N20LineData.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.N20NativeAlgebra
import SkewRestorationClock.Grid.FreeActionDriver

/-!
# `NativeLineData` at the free head `1` of the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (a free head is one of the two
neutral choices) at the window `[3, 5]` of the `N = 20` mate.

`n20_nativeLineData`: the data `NativeLineData` of `headNeutral_of_inputs` exists for the head `1` of `pairMate`:
the gauge `U = 1 - (h_2 / h_1) z` of the initial window (`unitU 2` of its padded inverse), `W` the low part of the
paired heat, `I` the initial head, and `T` the head of the first neutral.  The two `InitialCap`s are
`initialCap_of_include`; the difference of the two neutral projections is `(1 / h_2) E_0` (`native_diff_n20`), which
gives the terminal agreement of the second neutral and the output of `lem:free-action` for the head (the head is
the first neutral: its flags are those of `Z_1`, `pair_window_flags`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Compensation SkewRestorationClock.Cell
  PowerSeries Matrix

theorem eq_filter_of_map {n : ℕ} {S : Finset (Fin n)} {T : Finset ℕ}
    (h : S.map Fin.valEmbedding = T) : S = Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ T := by
  ext x
  rw [← h]
  simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rwa [Fin.ext hyx] at hy

theorem E0_mulVec_of_ker {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {x : Fin (w + 1) → K}
    (hx : rhoRow w W ⬝ᵥ x = 0) : E0 w W *ᵥ x = 0 := by
  funext i
  simp only [E0, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
  have : ∑ j, e0 w i * rhoRow w W j * x j = e0 w i * (rhoRow w W ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  rw [this, hx, mul_zero]

theorem coeff_two_jt_ne_zero : (PowerSeries.coeff 2 jtSeries : LambdaField) ≠ 0 := by
  rw [coeff_jtSeries_eq_letter]
  intro h
  have h2 : SkewGluing.hPos 2 = 0 :=
    (IsFractionRing.injective SkewGluing.Lambda LambdaField) (h.trans (map_zero _).symm)
  have h3 : SkewGluing.hPos ((2 : ℕ+) : ℕ) = MvPolynomial.X 2 := SkewGluing.hPos_pnat 2
  exact MvPolynomial.X_ne_zero _ (h3.symm.trans h2)

theorem coeff_one_jt_ne_zero : (PowerSeries.coeff 1 jtSeries : LambdaField) ≠ 0 := by
  rw [coeff_jtSeries_eq_letter]; exact letter_one_ne_zero

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

theorem n20_nativeLineData :
    ∃ (W U : LambdaField⟦X⟧) (I T : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField),
      constantCoeff W ≠ 0 ∧ constantCoeff U ≠ 0 ∧ constantCoeff (jtSeries * U) ≠ 0 ∧
      NativeLineData (p := 3) pairMate 1 W U I T (slotHead .b 1 0 {2} {0} 0 0)
        (slotHead .b 1 0 {2} {0} 1 1) := by
  set a : LambdaField := PowerSeries.coeff 1 jtSeries with ha_def
  set b : LambdaField := PowerSeries.coeff 2 jtSeries with hb_def
  have ha : a ≠ 0 := coeff_one_jt_ne_zero
  have hb : b ≠ 0 := coeff_two_jt_ne_zero
  have c0 : PowerSeries.coeff 0 jtSeries = (1 : LambdaField) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_jtSeries
  have hU0 : constantCoeff (n20U a b) = 1 := by simp [n20U]
  refine ⟨n20W a b, n20U a b, projOpOf (n20LA a) jtSeries (n20U a b),
    projOpOf (n20L1 b) jtSeries (n20U a b), ?_, by rw [hU0]; exact one_ne_zero,
    by rw [map_mul, constantCoeff_jtSeries, hU0]; simp, ?_⟩
  · simp [n20W]
  intro L₀ L₁ h₀ h₁
  obtain ⟨-, -, -, -, -, -, -, hcuts1, hcuts2, -, -⟩ := n20_line_structural
  obtain ⟨-, hI, hT, hX⟩ := n20_native
  obtain ⟨h01, h00, h11, h10⟩ :=
    capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  -- the explicit neutral boards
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
  have e0 : L₀ = n20L0 a b := h₀.unique (n20L0_padded c0 rfl rfl ha)
  have e1 : L₁ = n20L1 b := h₁.unique (n20L1_padded c0 rfl rfl hb)
  subst e0; subst e1
  -- the initial gauge
  have hUeq : unitU 2 (n20LA a) jtSeries = n20U a b := by
    ext n
    unfold unitU n20U
    rcases n with _ | _ | _ | n
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LA]
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LA, c0, ← ha_def,
        ← hb_def, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      field_simp
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LA,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    · simp [ofVec, coeffVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, n20LA,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hA := n20LA_padded (H := jtSeries) c0 rfl rfl ha
  have hL0 := n20L0_padded (H := jtSeries) c0 (a := a) (b := b) rfl rfl ha
  have hL1 := n20L1_padded (H := jtSeries) c0 (a := a) (b := b) rfl rfl hb
  have hcap0 := initialCap_of_include hA hL0 (by decide) (by decide) (by decide)
  have hcap1 := initialCap_of_include hA hL1 (by decide) (by decide) (by decide)
  rw [hUeq] at hcap0 hcap1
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
  refine ⟨hcap0, hcap1, ?_, fun x _ => rfl, ⟨1 / b, ?_⟩⟩
  · intro x hx
    have h := congrArg (fun M => M *ᵥ x) hdiff
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, E0_mulVec_of_ker (W := n20W a b) hx,
      smul_zero] at h
    exact sub_eq_zero.1 h
  · rw [ehead]; exact hdiff

/-- **The assembly at the `N = 20` mate**: `headNeutral_of_inputs` with the structural data and `n20_nativeLineData`
gives that the head `1` is one of the two neutral lists. -/
theorem n20_head_neutral :
    headLists (wordX pairMate.cells) (wordY pairMate.cells) 3 2 1 = slotHead .b 1 0 {2} {0} 0 0 ∨
      headLists (wordX pairMate.cells) (wordY pairMate.cells) 3 2 1 = slotHead .b 1 0 {2} {0} 1 1 := by
  obtain ⟨hb, -, -, hs, ht, hR, hC, c1, c2, hcI, hfI⟩ := n20_line_structural
  obtain ⟨W, U, I, T, hW, hU, hHU, hd⟩ := n20_nativeLineData
  exact headNeutral_of_inputs (M := 6) pairMate (by norm_num) le_rfl (by norm_num)
    (by rw [pairMate_span]) (by rw [pairMate_span]; norm_num) c1 c2 hb hR hC hs ht hcI hfI hW hU hHU hd

end SkewRestorationClock.Grid
