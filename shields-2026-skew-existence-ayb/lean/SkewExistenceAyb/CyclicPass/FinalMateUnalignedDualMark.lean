/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateUnalignedRowMark
import SkewGluing.Lines.ColumnMates

/-! The unaligned column mark has a full, rather than empty, physical initial mask.
Its grade-zero contrast already contradicts the measured leading period. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Shifted
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

/-- The genuine nonempty column mark, including a translated mark. The
`X` tests are at every free site and read the complemented outer `Y`
at phase zero; the `Y` inputs read the complemented outer `X` at the width.
Antitransposition is used only on diagrams and their letters. -/
theorem final_unaligned_column_mark_letters {A : Diagram} {χ : Chart} {f : ℕ}
    (pitch : PitchStatement) (hA : IsConnectedSkew A) (chart : χ.IsProperLegal)
    (real : χ.IsChartOf A) (hf : χ.period = f) (column : IsColumnDiagram χ.ω.E)
    (marked : χ.ω.W.Nonempty) (c0 : 0 < χ.ω.width) :
    ∀ t ≤ span χ.D, ∀ a < f, t * f + a ≤ span A →
      wordX A (t * f + a) = (if a = 0 then 1 - wordY χ.D t else 1) ∧
      wordY A (t * f + a) = (if a = χ.ω.width then 1 - wordX χ.D t else 1) := by
  have hanti := chart.2.2.2.anti_of_column marked column
  have hac : 2 ≤ (antitranspose χ.ω.E).card := by rw [card_antitranspose]; exact chart.2.2.1
  obtain ⟨v, hv⟩ := exists_translate_rowCells_of_isRow
    (isConnectedSkew_antitranspose chart.2.2.2.1.1) (isRowDiagram_antitranspose column)
  obtain ⟨R, hR⟩ := hanti.exists_isRowMark (u := v) hv hac
  let ψ : Chart := ⟨χ.D, rowMark R⟩
  have lc : ψ.IsProperLegal := by
    refine ⟨chart.1, chart.2.1, ?_, rowMark_isLegal R⟩
    rw [← MarkedInner.anti_E, hR.1, card_translate] at hac
    exact hac
  have rf : ψ.period = f := by
    change (rowMark R).period = (f : ℤ)
    rw [rowMark_period, ← hR.period, MarkedInner.period_anti]
    exact hf
  have wc : ψ.ω.width = χ.ω.width := by
    change (rowMark R).width = χ.ω.width
    rw [rowMark_width, ← hR.width, MarkedInner.width_anti]
  have ra : ψ.IsChartOf (antitranspose A) := by
    obtain ⟨x, hx⟩ := real
    change A = translate x (χ.ω.compose χ.D) at hx
    refine ⟨atVec x + v, ?_⟩
    change antitranspose A = translate (atVec x + v) ((rowMark R).compose χ.D)
    rw [hx, antitranspose_translate,
      MarkedInner.antitranspose_compose_of_isLegal chart.2.2.2 chart.1,
      hR.compose chart.1.2.1, translate_translate]
  intro t tJ a af fit
  have q := final_unaligned_row_mark_letters pitch (isConnectedSkew_antitranspose hA) lc ra rf R
    rfl (wc.symm ▸ c0) t tJ a af (by rwa [span_antitranspose])
  rw [wordY_antitranspose hA fit, wordX_antitranspose hA fit, wc] at q
  change 1 - wordX A (t * f + a) = _ ∧ 1 - wordY A (t * f + a) = _ at q
  constructor
  · by_cases ha : a = 0 <;> simp only [ha, ite_true, ite_false] at q ⊢ <;> linarith [q.1]
  · by_cases ha : a = χ.ω.width <;> simp only [ha, ite_true, ite_false] at q ⊢ <;> linarith [q.2]

/-- Both actual cap readings have all input and test sites strictly
inside the first pitch. On the reflected cap one must read the actual
terminal ports: the origin of its last head is full, not a hole. -/
theorem final_unaligned_column_mark_cap_prefix {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ)
    (column : IsColumnDiagram χ.ω.E) (marked : χ.ω.W.Nonempty) :
    ∀ b, 0 < b → b < f →
      (wordX P b = 1 ∧ wordY P b = 1) ∧ (wordX Zs b = 1 ∧ wordY Zs b = 1) := by
  let c := χ.ω.width
  let J := span χ.D
  let H := (cap_input C).1
  have ds : D = J * f + c := data.capSpan
  have j2 : 2 ≤ J := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have Jf := Nat.mul_le_mul_right f j2
  have pp := data.privateRoom
  have gr := data.growth
  have hc := data.headRoom
  have c0 : 0 < c := by omega
  have cf : c < f := by omega
  have hf' : χ'.period = f := by
    change χ'.ω.period = (f : ℤ)
    rw [data.sameInner]
    exact data.pitch
  have wc : χ'.ω.width = c := congrArg MarkedInner.width data.sameInner
  have J' : span χ'.D = J := data.outerSpan
  have col := final_unaligned_column_mark_letters pitch C.left data.legalLeft data.leftChart
    data.pitch column marked c0
  have hZ := isConnectedSkew_rotate C.right
  have col' := final_unaligned_column_mark_letters pitch hZ data.legalRight data.rightChart hf'
    (show IsColumnDiagram χ'.ω.E by rwa [data.sameInner]) (show χ'.ω.W.Nonempty by rwa [data.sameInner])
    (show 0 < χ'.ω.width by rwa [wc])
  intro b b0 bf
  have l := col 0 (Nat.zero_le _) b bf (by rw [zero_mul, zero_add, H.span_left]; omega)
  rw [zero_mul, zero_add, ite_eq_right b0.ne', wordX_zero, sub_zero, ite_self] at l
  refine ⟨l, ?_⟩
  have xb := wordX_rotate hZ (show b ≤ span (rotate Zs) by rw [H.span_right]; omega)
  have yb := wordY_rotate hZ (show b ≤ span (rotate Zs) by rw [H.span_right]; omega)
  rw [rotate_rotate, H.span_right] at xb yb
  rw [xb, yb]
  by_cases bc : b ≤ c
  · have eq : J * f + (c - b) = D - b := by omega
    have m := col' J (by rw [J']) (c - b) (by omega) (by rw [eq, H.span_right]; omega)
    rw [eq, wc, ite_eq_right (by omega : c - b ≠ c), J'.symm, wordY_span data.legalRight.1,
      sub_zero, ite_self] at m
    exact ⟨m.2, m.1⟩
  · have eq : (J - 1) * f + (f + c - b) = D - b := by
      rw [Nat.sub_mul, Nat.one_mul]
      omega
    have m := col' (J - 1) (by rw [J']; omega) (f + c - b) (by omega)
      (by rw [eq, H.span_right]; omega)
    rw [eq, wc, ite_eq_right (by omega : f + c - b ≠ 0),
      ite_eq_right (by omega : f + c - b ≠ c)] at m
    exact ⟨m.2, m.1⟩

private theorem full_prefix_diagonal {A : Diagram} {N b : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (b0 : 0 < b) (bN : b < N)
    (full : ∀ k, 0 < k → k ≤ b → wordX A k = 1 ∧ wordY A k = 1) :
    kernelEntry hA hN b b = -1 := by
  have hh (k : ℕ) (kb : k ≤ b) : heightB A k = 1 := by
    induction k with
    | zero => simp [heightB, wordHeight, wordX_zero, wordY_zero]
    | succ k ih =>
      obtain ⟨x, y⟩ := full (k + 1) (by omega) kb
      rw [heightB_succ, ih (by omega), x, y, sub_self, add_zero]
  have cut : IsCut A (b - 1) := ⟨by omega, hh _ (by omega)⟩
  let i : Fin (N + 1) := ⟨b, by omega⟩
  have inv0 (h : IsConnectedSkew A) : coeff 0 (uS h)⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS,
      PowerSeries.constantCoeff_mk, uA_zero, inv_one]
  have v0 : coeff 0 (rightUnit hA)⁻¹ = 1 := by
    rw [rightUnit, coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS,
      PowerSeries.constantCoeff_mk, uA_zero, inv_one]
  have tx : i.val ∈ boundaryX A := by
    simp [i, boundaryX, hN, show b < N + 1 by omega, (full b b0 le_rfl).1]
  have applyRow (V : PowerSeries HField) :
      (toep N V *ᵥ colSol hA hN b) i = coeff 0 V * colSol hA hN b i := by
    change (∑ j, toep N V i j * colSol hA hN b j) = _
    rw [sum_eq_single i]
    · simp [toep]
    · intro j _ ne
      by_cases le : j ≤ i
      · have small : j.val ≤ b - 1 := by
          have jj : j.val < i.val := Fin.lt_def.mp (lt_of_le_of_ne le ne)
          change j.val < b at jj
          omega
        rw [colSol_eq_zero_of_cut hA hN cut (by omega) j small, mul_zero]
      · simp [toep, le]
    · simp
  have heat0 : coeff 0 hS = 1 := by rw [hS, PowerSeries.coeff_mk]; simp [hK, hPos]
  have one := colSol_test hA hN b i tx (by dsimp [i]; omega)
  rw [applyRow, heat0, one_mul] at one
  change colSol hA hN b i = coeff b ((rightUnit hA)⁻¹ * PowerSeries.X ^ b) at one
  rw [PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, v0] at one
  rw [kernelEntry_eq hA hN bN.le bN.le]
  change -((toep N (uS hA)⁻¹ *ᵥ colSol hA hN b) i) = -1
  rw [applyRow, inv0, one, mul_one]

/-- The opposite ambient readings use the actual two initial caps. At
strictly positive phases below `f`, both diagonals have the same normalized
value `−1`, even though the inverse tests are present on both sides. -/
theorem final_unaligned_column_mark_ambient_diagonal {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ)
    (column : IsColumnDiagram χ.ω.E) (marked : χ.ω.W.Nonempty) :
    ∀ b, 0 < b → b < f → ent C.pair.turn.xM b (N - b) = 0 := by
  let h := C.pair.turn
  have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have Jf := Nat.mul_le_mul_right f j2
  have ds := data.capSpan
  have room := C.room
  have full := final_unaligned_column_mark_cap_prefix C pitch data column marked
  intro b b0 bf
  have bN : b < N := by omega
  have lf := full_prefix_diagonal h.left h.span_left b0 bN (fun k k0 kb => by
    obtain ⟨x,y⟩ := C.capF.agree k (by omega)
    rw [← x, ← y]
    exact (full k k0 (by omega)).1)
  have rg := full_prefix_diagonal h.right h.span_right b0 bN (fun k k0 kb => by
    obtain ⟨x,y⟩ := C.capGs.agree k (by omega)
    rw [← x, ← y]
    exact (full k k0 (by omega)).2)
  have bi : b < N + 1 := by omega
  have bj : N - b < N + 1 := by omega
  unfold kernelEntry at lf rg
  rw [ent_of_lt _ bi bj] at lf rg
  change ent h.xM b (N - b) = 0
  rw [ent_of_lt _ bi bj, Coequal.xM, Matrix.sub_apply, lf, rg, sub_self]

/-- This kills the entire attached column-mark branch already at the
measured leading grade. The raw read is used only for `0 < b < f`;
phase zero uses the actual completion's zero, not an ambient endpoint
hypothesis. The nontrivial leading period is the one forced by the
existing growth-source condition at `q=1`. -/
theorem final_unaligned_column_mark_exit {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ)
    (column : IsColumnDiagram χ.ω.E) (marked : χ.ω.W.Nonempty)
    (leadingNontrivial : 1 < listPeriod (W 0)) (zero : W 0 0 = 0)
    (read : ∀ b, 0 < b → b < f → ent C.pair.turn.xM b (N - b) = -W 0 b) : False := by
  have f0 : 0 < f := by have := (chart_numbers data.legalLeft data.leftChart data.pitch).2.2.1; omega
  have dg := final_unaligned_column_mark_ambient_diagonal C pitch data column marked
  have small (b : ℕ) (bf : b < f) : W 0 b = 0 := by
    rcases Nat.eq_zero_or_pos b with rfl | b0
    · exact zero
    · have eq := read b b0 bf
      rw [dg b b0 bf] at eq
      exact neg_eq_zero.mp eq.symm
  have per : ∀ b, W 0 (b + f) = W 0 b := by
    obtain ⟨k, hk⟩ := data.leadPitch
    intro b
    rw [hk, Nat.mul_comm]
    exact periodic_mul (listPeriod_periodic (W 0)) k b
  have all (b : ℕ) : W 0 b = 0 := by
    have eq := periodic_mul per (b / f) (b % f)
    rw [Nat.mul_comm (b / f) f, Nat.mod_add_div, small _ (Nat.mod_lt _ f0)] at eq
    exact eq
  exact (Nat.not_dvd_of_pos_of_lt (by decide) leadingNontrivial)
    (listPeriod_dvd (W 0) (s := 1) fun b => by rw [all, all])

/-- The exact fitted completion supplies all the inputs of the
column-mark obstruction. Grade zero needs neither the higher-order
flat angle nor any new minimum, cost owner, or wrap equation. -/
theorem final_unaligned_column_mark_exit_from_measured {F G P Zs : Diagram}
    {N D p n u r z s f τ : ℕ} (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (data : UnalignedStationaryFit C χ χ'
      (fittedCompletion (substXY φ (ent C.pair.turn.xM)) N p F₀) n u r z s f τ)
    (column : IsColumnDiagram χ.ω.E) (Dp : D ≤ p)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (sourceOne : ¬ listPeriod (fittedCompletion (substXY φ (ent C.pair.turn.xM)) N p F₀ 0) ∣ 1)
    (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 b) : False := by
  let Y := substXY φ (ent C.pair.turn.xM)
  let W := fittedCompletion Y N p F₀
  have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have f2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.2.1
  have Jf := Nat.mul_le_mul_right f j2
  have ds := data.capSpan
  have gr := data.growth
  have hc := data.headRoom
  have room := C.room
  have hp : 0 < p := by omega
  have marked : χ.ω.W.Nonempty := by
    by_contra e
    have we := not_nonempty_iff_eq_empty.mp e
    have wc : χ.ω.width = 0 := by simp [MarkedInner.width, we, span, contents]
    omega
  have lead : 1 < listPeriod (W 0) := by
    have pos := listPeriod_pos (W 0) hp (fittedCompletion_periodic Y N p F₀ 0)
    by_contra e
    exact sourceOne (show listPeriod (W 0) ∣ 1 by rw [show listPeriod (W 0) = 1 by omega])
  apply final_unaligned_column_mark_exit C pitch data column marked lead
  · simp [fittedCompletion, hzero]
  · intro b b0 bf
    have bp : b < p := by omega
    change ent C.pair.turn.xM b (N - b) = -F₀ (b % p)
    rw [Nat.mod_eq_of_lt bp, base b bp (Nat.not_dvd_of_pos_of_lt b0 bp), oppositeList, Nat.add_zero,
      History.substXY_eq_of_flat φ0 φ1 (T := 1) (by omega) below (by omega)]
    exact C.pair.turn.ent_skew _ _

end SkewExistenceAyb.CyclicPass
