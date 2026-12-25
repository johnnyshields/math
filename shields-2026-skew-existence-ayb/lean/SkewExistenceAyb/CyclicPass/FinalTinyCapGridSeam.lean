/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalTinyCapPhysicalExit
import SkewExistenceAyb.ForceInputs.Incoming
import SkewExistenceAyb.Placements.CellSimultaneous

/-! The actual pitch sites of the aligned tiny leading seam. The two
phase-zero seats are read from the outer words, and the first cap lag
identifies the strict-interior comparison with a same-cap turn read. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Induction.CapRead SkewExistenceAyb.Layers
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Grids SkewExistenceAyb.LastColumn
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.Placements
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

/-- The physical test at phase zero, allowing the empty vertical reading. -/
def phaseZeroTest (flip : Bool) (A : Diagram) (j : ℕ) : ℤ :=
  if flip then 1 - wordY A j else wordX A j

/-- The physical input at phase zero, allowing the empty vertical reading. -/
def phaseZeroInput (flip : Bool) (A : Diagram) (j : ℕ) : ℤ :=
  if flip then 1 - wordX A j else wordY A j

private abbrev gridSignal (A : Diagram) := SkewRestorationClock.Words.support (wordX A) (wordY A)

/-- Both actual phase-zero slots of an aligned chart. A common chart
uses the same orientation on both outers. No bit is assigned by
periodicity or by completing an ambient endpoint. -/
theorem final_tiny_aligned_grid_port_bits {P Z : Diagram} {χ χ' : Chart} {f : ℕ}
    (pitch : PitchStatement) (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf Z)
    (hf : χ.period = f) (outer : span χ'.D = span χ.D) (width : χ.ω.width = 0) :
    ∃ flip : Bool, ∀ j ≤ span χ.D,
      (wordX P (j * f) = phaseZeroTest flip χ.D j ∧
        wordY P (j * f) = phaseZeroInput flip χ.D j) ∧
      (wordX Z (j * f) = phaseZeroTest flip χ'.D j ∧
        wordY Z (j * f) = phaseZeroInput flip χ'.D j) := by
  obtain ⟨w, pY, pX, _, _, _, _, wc, Fr, _, _⟩ := exists_frame pitch hχ chP hf
  have w0 : w = 0 := wc.symm.trans width
  have y0 : pY.2 = 0 := by have := Fr.leY; omega
  have x0 : pX.2 = 0 := by have := Fr.leX; omega
  have labels : pY.1 ≠ pX.1 := fun e => Fr.ne (Prod.ext e (y0.trans x0.symm))
  have atGrid {A : Diagram} (E : Diagram) (hE : IsConnectedSkew E) (es : span E = span χ.D)
      (ch : IsTranslate (χ.ω.compose E) A) (j : ℕ) (jJ : j ≤ span χ.D) :
      gridSignal A pY.1 (j * f) = gridSignal E .Y j ∧ gridSignal A pX.1 (j * f) = gridSignal E .X j := by
    obtain ⟨s, hc, hp, _⟩ := Fr.comp E hE es
    obtain ⟨x, y⟩ := words_of_isTranslate hc ch (show j * f ≤ span (χ.ω.compose E) by
      rw [s, w0, add_zero]; exact Nat.mul_le_mul_right f jJ)
    have h (l : Label) : gridSignal A l (j * f) = gridSignal (χ.ω.compose E) l (j * f) := by
      cases l <;> simp [gridSignal, SkewRestorationClock.Words.support, x, y]
    have ports := hp j jJ
    change gridSignal (χ.ω.compose E) pY.1 (j * f + pY.2) = gridSignal E .Y j ∧
      gridSignal (χ.ω.compose E) pX.1 (j * f + pX.2) = gridSignal E .X j at ports
    rw [x0, y0] at ports
    exact ⟨(h _).trans ports.1, (h _).trans ports.2⟩
  have chZ' : IsTranslate (χ.ω.compose χ'.D) Z := by rw [← mark]; exact chZ
  refine ⟨decide (pY.1 = .X), ?_⟩
  intro j jJ
  have p := atGrid χ.D hχ.1 rfl chP j jJ
  have q := atGrid χ'.D hχ'.1 outer chZ' j jJ
  cases ey : pY.1 <;> cases ex : pX.1
  · exact (labels (ey.trans ex.symm)).elim
  · simp only [ey, ex, gridSignal, SkewRestorationClock.Words.support] at p q
    simp [phaseZeroTest, phaseZeroInput]
    exact ⟨⟨by linarith [p.1], p.2⟩, ⟨by linarith [q.1], q.2⟩⟩
  · simp only [ey, ex, gridSignal, SkewRestorationClock.Words.support] at p q
    simp [phaseZeroTest, phaseZeroInput]
    exact ⟨⟨by linarith [p.2], p.1⟩, ⟨by linarith [q.2], q.1⟩⟩
  · exact (labels (ey.trans ex.symm)).elim

/-- With true cuts on the two sides of a phase-zero singleton, its
normalized diagonal is minus its actual test bit. If the test is not
selected, height balance also removes the input at that site. -/
theorem final_tiny_grid_diagonal_of_real_bracket {A : Diagram} {N b : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (b0 : 0 < b) (bN : b < N)
    (before : IsCut A (b - 1)) (after : IsCut A b) :
    kernelEntry hA hN b b = -(wordX A b : HField) := by
  let i : Fin (N + 1) := ⟨b, by omega⟩
  have h0 : coeff 0 hS = 1 := by rw [hS, PowerSeries.coeff_mk]; simp [hK, hPos]
  have inv0 {E : Diagram} (h : IsConnectedSkew E) : coeff 0 (uS h)⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
  have read (V : PowerSeries HField) :
      (toep N V *ᵥ colSol hA hN b) i = coeff 0 V * colSol hA hN b i := by
    change (∑ j, toep N V i j * colSol hA hN b j) = _
    rw [sum_eq_single i]
    · simp [toep]
    · intro j _ ne
      by_cases ji : j ≤ i
      · have lt : j.val < b := Fin.lt_def.mp (lt_of_le_of_ne ji ne)
        rw [colSol_eq_zero_of_cut hA hN before (by omega) j (by omega), mul_zero]
      · simp [toep, ji]
    · simp
  rw [kernelEntry_eq hA hN bN.le bN.le]
  change -((toep N (uS hA)⁻¹ *ᵥ colSol hA hN b) i) = _
  rw [read, inv0, one_mul]
  rcases ((closedWord_wordX_wordY hA).binary_le (hN.symm ▸ bN.le)).1 with x | x
  · have hh := heightB_succ A (b - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b), before.2, after.2, x] at hh
    have y : wordY A b = 0 := by omega
    have ny : i.val ∉ boundaryY A := by simp [i, boundaryY, y]
    rw [colSol_support hA hN b i ny, x, Int.cast_zero, neg_zero]
  · have tx : i.val ∈ boundaryX A := by simp [i, boundaryX, x, hN, bN.le]
    have e := colSol_test hA hN b i tx (by dsimp [i]; omega)
    rw [read, h0, one_mul] at e
    change colSol hA hN b i = coeff b ((rightUnit hA)⁻¹ * PowerSeries.X ^ b) at e
    rw [PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, rightUnit, inv0] at e
    rw [e, x, Int.cast_one]

private theorem tiny_cap_diagonal_read {F G P Zs : Diagram} {N d b : ℕ}
    (C : CapData F G P Zs N d 0) (bd : b < d)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0) :
    let T := capPair C
    ent C.pair.turn.xM b (N - b) =
      kernelEntry T.right T.span_right b b - kernelEntry T.left T.span_left b b := by
  dsimp only
  have const : ∀ j < 1, coeff j (wS C.left) = coeff j (wS C.pair.left) := by
    intro j j1
    rw [show j = 0 by omega, coeff_wS, coeff_wS]
    simp [pairedW, uA_zero]
  rw [← final_large_lag_opposite_entry C (s := 1) bd bd.le (by omega) below const]
  exact SkewExistenceAyb.Layers.ent_xM (capPair C) bd.le (by omega)

private theorem tiny_cap_diagonal_turn_read {F G P Zs : Diagram} {N d b : ℕ}
    (C : CapData F G P Zs N d 0) (bd : b ≤ d) :
    let T := capPair C
    let A := (cap_input C).1
    kernelEntry T.right T.span_right b b = kernelEntry A.right A.span_right (d - b) (d - b) := by
  dsimp only
  let T := capPair C
  let A := (cap_input C).1
  have e := cM_rotate_ent T.right T.span_right A.right A.span_right (d - b) b
  unfold kernelEntry
  simp only [Nat.add_zero, Nat.sub_sub_self bd]
  exact e.symm

private theorem tiny_cap_odd_read {F G P Zs : Diagram} {N d n : ℕ}
    (C : CapData F G P Zs N d 0) {B : ℕ → HField}
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ b, 0 < b → b ≤ d + n → ent C.pair.turn.xM b (N - b) = -B b)
    {b : ℕ} (b0 : 0 < b) (bd : b < d) : B b = -B (d - b) := by
  have const : ∀ j < 1, coeff j (wS C.left) = coeff j (wS C.pair.left) := by
    intro j j1
    rw [show j = 0 by omega, coeff_wS, coeff_wS]
    simp [pairedW, uA_zero]
  have one := final_large_lag_opposite_entry C (s := 1) (i := b) (v := b)
    bd bd.le (by omega) below const
  have two := final_large_lag_opposite_entry C (s := 1) (i := d - b) (v := d - b)
    (by omega) (by omega) (by omega) below const
  rw [read b b0 (by omega)] at one
  rw [read (d - b) (by omega) (by omega), Nat.sub_sub_self bd.le] at two
  have v := (capPair C).ent_skew b (d - b)
  rw [one, two, neg_neg] at v
  linear_combination -v

/-- At a strict seam site, the direct lag removes the second cap from
the normalized diagonal comparison. The exact residual is the sum at
the two original terminal addresses minus the sum at their two earlier
addresses, all on `P` itself. This does not require singleton cuts. -/
theorem final_tiny_grid_strict_same_cap_defect {F G P Zs : Diagram} {N d n i : ℕ}
    (C : CapData F G P Zs N d 0) (i0 : 0 < i) (in' : i < n) (nd : n < d)
    (lag : IsLag C.left (isConnectedSkew_rotate C.right) n)
    {B : ℕ → HField} (period : ∀ b, B (b + d) = B b)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ b, 0 < b → b ≤ d + n → ent C.pair.turn.xM b (N - b) = -B b) :
    let diag (b : ℕ) := kernelEntry C.left (capPair C).span_left b b
    ent C.pair.turn.xM (d + i) (N - (d + i)) -
      ent C.pair.turn.xM (d - n + i) (N - (d - n + i)) =
      diag (d - i) + diag (d - n + i) - (diag i + diag (n - i)) := by
  dsimp only
  let A := (cap_input C).1
  let T := capPair C
  let b := d - n + i
  have id' : i < d := in'.trans nd
  have bd : b < d := by dsimp [b]; omega
  have z (a : ℕ) (an : a < n) : ent A.xM a (d - a) = 0 :=
    rows_below_lag A (by omega : 0 < n) (fun j hj => (lag.agree j hj).symm) an
      (an.trans nd).le _ (by omega)
  have eqP (a : ℕ) (ad : a ≤ d) (zero : ent A.xM a (d - a) = 0) :
      kernelEntry A.right A.span_right a a = kernelEntry T.left T.span_left a a :=
    sub_eq_zero.mp ((SkewExistenceAyb.Layers.ent_xM A ad (by omega)).symm.trans zero)
  have s : ent A.xM (d - i) i = 0 := by
    rw [A.ent_skew, z i in', neg_zero]
  have Z₁ : kernelEntry A.right A.span_right (d - i) (d - i) =
      kernelEntry T.left T.span_left (d - i) (d - i) :=
    eqP _ (by omega) (by rwa [Nat.sub_sub_self id'.le])
  have Z₂ := eqP (n - i) (by omega) (z _ (by omega))
  have E₁ := tiny_cap_diagonal_read C id' below
  have E₂ := tiny_cap_diagonal_read C bd below
  dsimp only at E₁ E₂
  rw [tiny_cap_diagonal_turn_read C id'.le, Z₁] at E₁
  rw [tiny_cap_diagonal_turn_read C bd.le, show d - b = n - i by dsimp [b]; omega, Z₂] at E₂
  have copy : ent C.pair.turn.xM (d + i) (N - (d + i)) = ent C.pair.turn.xM i (N - i) := by
    rw [read _ (by omega) (by omega), read _ (by omega) (by omega), add_comm d i, period]
  change ent C.pair.turn.xM (d + i) (N - (d + i)) - ent C.pair.turn.xM b (N - b) = _
  rw [copy, E₁, E₂]
  ring

/-- Both endpoints of the aligned raw seam are the same measured defect.
With a true bracket on each opposite cap at `n`, that defect is exactly
one phase-zero test of the first outer minus one reflected phase-zero
input of the second outer. Earlier agreement of the direct cap stops
strictly before `n` and does not equate these two bits. -/
theorem final_tiny_grid_endpoint_port_defect {F G P Zs : Diagram} {N d n f t : ℕ}
    (C : CapData F G P Zs N d 0) (pitch : PitchStatement) {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (mark : χ'.ω = χ.ω)
    (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs)) (hf : χ.period = f)
    (outer : span χ'.D = span χ.D) (aligned : span χ.D * f = d) (nf : n = t * f)
    (n0 : 0 < n) (nd : n < d)
    (preP : IsCut P (n - 1)) (atP : IsCut P n) (preZ : IsCut Zs (n - 1)) (atZ : IsCut Zs n)
    {B : ℕ → HField} (zero : B 0 = 0) (period : ∀ b, B (b + d) = B b)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ b, 0 < b → b ≤ d + n → ent C.pair.turn.xM b (N - b) = -B b) :
    ∃ flip : Bool,
      let δ := (phaseZeroTest flip χ.D t : HField) -
        (phaseZeroInput flip χ'.D (span χ.D - t) : HField)
      ent C.pair.turn.xM d (N - d) - ent C.pair.turn.xM (d - n) (N - (d - n)) = δ ∧
      ent C.pair.turn.xM (d + n) (N - (d + n)) - ent C.pair.turn.xM d (N - d) = δ := by
  let A := (cap_input C).1
  let T := capPair C
  have width := (chart_numbers hχ chP hf).1
  rw [A.span_left, aligned] at width
  have w0 : χ.ω.width = 0 := by omega
  have f0 : 0 < f := by have := (chart_numbers hχ chP hf).2.2.1; omega
  have tj : t ≤ span χ.D := by
    by_contra e
    have le := Nat.mul_le_mul_right f (show span χ.D ≤ t by omega)
    omega
  have eq : (span χ.D - t) * f = d - n := by rw [Nat.sub_mul, aligned, ← nf]
  obtain ⟨flip, ports⟩ := final_tiny_aligned_grid_port_bits pitch hχ hχ' mark chP chZ hf outer w0
  have le := (ports t tj).1.1
  rw [← nf] at le
  have opp := (ports (span χ.D - t) (Nat.sub_le _ _)).2.2
  rw [eq] at opp
  have rz := wordX_rotate A.right (show n ≤ span (rotate Zs) by rw [A.span_right]; omega)
  rw [rotate_rotate, A.span_right, Nat.add_zero, opp] at rz
  have r := tiny_cap_diagonal_read C nd below
  dsimp only at r
  rw [final_tiny_grid_diagonal_of_real_bracket T.left T.span_left n0 nd preP atP,
    final_tiny_grid_diagonal_of_real_bracket T.right T.span_right n0 nd preZ atZ, le, rz, neg_sub_neg] at r
  have atD : ent C.pair.turn.xM d (N - d) = 0 := by
    have e := period 0
    rw [zero_add, zero] at e
    rw [read d (by omega) (by omega), e, neg_zero]
  have after : ent C.pair.turn.xM (d + n) (N - (d+n)) = ent C.pair.turn.xM n (N - n) := by
    rw [read _ (by omega) (by omega), read _ n0 (by omega), add_comm d n, period]
  have before : ent C.pair.turn.xM (d - n) (N - (d - n)) = -ent C.pair.turn.xM n (N - n) := by
    rw [read _ (by omega) (by omega), read _ n0 (by omega), neg_neg,
      ← tiny_cap_odd_read C below read n0 nd]
  exact ⟨flip, by rw [atD, before, zero_sub, neg_neg, r], by rw [after, atD, sub_zero, r]⟩

/-- On a genuinely bracketed post site the measured continued words
give the same two port bits as on their attached initial caps. Unlike
a period argument, this is a read of the post inverse on both ambient
headings. A prior continuation theorem supplies the word copies; the
two brackets must still be checked at this particular site. -/
theorem final_tiny_grid_post_port_read {F G P Zs : Diagram} {N d i : ℕ}
    (C : CapData F G P Zs N d 0) (i0 : 0 < i) (id' : i < d)
    (postF : wordX F (d + i) = wordX F i ∧ wordY F (d + i) = wordY F i)
    (postZ : wordX (rotate G) (d + i) = wordX (rotate G) i ∧
      wordY (rotate G) (d + i) = wordY (rotate G) i)
    (fPre : IsCut F (d + i - 1)) (fAt : IsCut F (d + i))
    (zPre : IsCut (rotate G) (d + i - 1)) (zAt : IsCut (rotate G) (d + i)) :
    ent C.pair.turn.xM (d + i) (N - (d + i)) = (wordX P i : HField) - (wordX Zs i : HField) := by
  let T := C.pair.turn
  have bN : d + i < N := T.span_left ▸ fAt.1
  have e := SkewExistenceAyb.Layers.ent_xM T bN.le (Nat.sub_le N (d + i))
  change _ = kernelEntry T.right T.span_right (d+i) (d+i) -
    kernelEntry T.left T.span_left (d+i) (d+i) at e
  rw [final_tiny_grid_diagonal_of_real_bracket T.right T.span_right (by omega) bN zPre zAt,
    final_tiny_grid_diagonal_of_real_bracket T.left T.span_left (by omega) bN fPre fAt,
    postF.1, postZ.1, ← (C.capF.agree i id').1, ← (C.capGs.agree i id').1, neg_sub_neg] at e
  exact e

/-- Two real grid classes are paid when the cap ends a half cost off the
cost grid, and a quarter of that cost is a pitch multiple. Each endpoint
of these two seam comparisons reflects to an earlier already fitted
representative of itself. The zero is obtained from that reflection,
not by adding an endpoint to the completed profile. -/
theorem final_tiny_grid_quarter_seam {F G P Zs : Diagram} {N d n a q : ℕ}
    (C : CapData F G P Zs N d 0) (a0 : 0 < a) (na : n = 4 * a)
    (dq : d = q * n + 2 * a) (nd : n < d)
    {B : ℕ → HField} (period : ∀ b, B (b + d) = B b)
    (interior : ∀ j, 0 < j → j + n < d → B (j + n) = B j)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ b, 0 < b → b ≤ d + n → ent C.pair.turn.xM b (N - b) = -B b) :
    ∀ i, (i = a ∨ i = 3 * a) →
      ent C.pair.turn.xM (d + i) (N - (d + i)) =
        ent C.pair.turn.xM (d - n + i) (N - (d - n + i)) := by
  have q0 : 1 ≤ q := by
    by_contra e
    have qz : q = 0 := by omega
    rw [qz, zero_mul, zero_add] at dq
    omega
  have step (j k : ℕ) (j0 : 0 < j) (fit : j + k * n < d) : B (j + k * n) = B j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc] at fit ⊢
      rw [interior _ (by omega) fit, ih (by omega)]
  have x : d - a = a + q * n := by omega
  have y : d - 3 * a = 3 * a + (q - 1) * n := by
    rw [Nat.sub_mul, Nat.one_mul]
    have k := Nat.mul_le_mul_right n q0
    rw [Nat.one_mul] at k
    omega
  have e₁ := tiny_cap_odd_read C below read a0 (show a < d by omega)
  have e₂ := tiny_cap_odd_read C below read (show 0 < 3 * a by omega) (show 3 * a < d by omega)
  rw [x, step a q a0 (by omega)] at e₁
  rw [y, step (3 * a) (q - 1) (by omega) (by omega)] at e₂
  have z₁ : B a = 0 := by linear_combination e₁ / 2
  have z₂ : B (3 * a) = 0 := by linear_combination e₂ / 2
  intro i loc
  rcases loc with e | e <;> subst i
  · rw [read _ (by omega) (by omega), read _ (by omega) (by omega), add_comm d a, period, z₁,
      show d - n + a = d - 3 * a by omega, y, step _ _ (by omega) (by omega), z₂]
  · rw [read _ (by omega) (by omega), read _ (by omega) (by omega), add_comm d (3 * a), period, z₂,
      show d - n + 3 * a = d - a by omega, x, step _ _ a0 (by omega), z₁]

/-- The actual residual seam sites are on the pitch grid. In the
half-cost residue subcase the two quarter-cost sites are additionally
removed. This assertion neither sets the other grid values nor supplies
a normalized kernel beyond the fitted ambient window. -/
theorem final_tiny_aligned_grid_seam_remaining {F G P Zs : Diagram} {N d n f : ℕ}
    (C : CapData F G P Zs N d 0) (pitch : PitchStatement) {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (mark : χ'.ω = χ.ω)
    (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs)) (hf : χ.period = f)
    (outer : span χ'.D = span χ.D) (aligned : span χ.D * f = d) (fn : f ∣ n)
    (hn : 0 < n) (nd : n < d)
    {B : ℕ → HField} (least : listPeriod B = d)
    (interior : ∀ j, 0 < j → j + n < d → B (j + n) = B j)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ b, 0 < b → b ≤ d + n → ent C.pair.turn.xM b (N - b) = -B b) :
    ∃ i ≤ n, f ∣ i ∧
      ent C.pair.turn.xM (d + i) (N - (d + i)) ≠
        ent C.pair.turn.xM (d - n + i) (N - (d - n + i)) ∧
      ∀ a q, 0 < a → n = 4 * a → d = q * n + 2 * a → i ≠ a ∧ i ≠ 3 * a := by
  obtain ⟨i, il, defect⟩ := final_tiny_physical_seam_defect C.pair hn nd least interior read
  have on : f ∣ i := by
    by_contra off
    exact defect (final_tiny_aligned_seam_off_pitch C pitch hχ hχ' mark chP chZ hf outer aligned fn nd
      least below read i il off)
  refine ⟨i, il, on, defect, ?_⟩
  intro a q a0 na dq
  have e := final_tiny_grid_quarter_seam C a0 na dq nd (least ▸ listPeriod_periodic B) interior below read i
  exact ⟨fun ai => defect (e (Or.inl ai)), fun ai => defect (e (Or.inr ai))⟩

/-- On an aligned chart the heights on the two sides of a grid site
are the actual outer heights at `j-1` and `j`. This identifies exactly
when the one-site normalized read is licensed; it does not assert
that every outer site has both cuts. -/
theorem final_tiny_aligned_grid_bracket_iff {A : Diagram} {χ : Chart} {f j : ℕ}
    (legal : χ.IsProperLegal) (real : χ.IsChartOf A) (pitch : χ.period = f)
    (w0 : χ.ω.width = 0) (j0 : 0 < j) (jJ : j < span χ.D) :
    (IsCut A (j * f - 1) ∧ IsCut A (j * f)) ↔
      (IsCut χ.D (j - 1) ∧ IsCut χ.D j) := by
  obtain ⟨sp, _, f2, _⟩ := chart_numbers legal real pitch
  have jA : j * f < span A := by
    have le := Nat.mul_le_mul_right f (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, Nat.one_mul] at le
    omega
  obtain ⟨u, ht⟩ := real
  change A = translate u (χ.ω.compose χ.D) at ht
  have hc := legal.2.2.2.isConnectedSkew_compose legal.1
  have cspan := span_compose_nat legal.2.2.2 pitch legal.1
  have hcj : j * f < span (χ.ω.compose χ.D) := by omega
  have post := heightB_compose_head legal.2.2.2 pitch f2 legal.1 jJ
  rw [w0, add_zero] at post
  have pre := heightB_compose_private legal.2.2.2 pitch f2 legal.1 (j := j - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at pre
  have ht₀ : heightB A (j * f - 1) = heightB χ.D (j - 1) := by
    rw [ht, heightB_translate hc u (by omega), pre]
  have ht₁ : heightB A (j * f) = heightB χ.D j := by
    rw [ht, heightB_translate hc u hcj.le, post]
  constructor
  · exact fun ⟨x, y⟩ => ⟨⟨by omega, ht₀.symm.trans x.2⟩, ⟨jJ, ht₁.symm.trans y.2⟩⟩
  · exact fun ⟨x, y⟩ => ⟨⟨by omega, ht₀.trans x.2⟩, ⟨jA, ht₁.trans y.2⟩⟩

/-- At strict pitch sites with actual singleton brackets, the exact
remaining condition is a four-port balance in the first outer.
The direct lag has paid all dependence on the second outer at these
strict addresses; it does not equate the near and far ends of the
first outer. -/
theorem final_tiny_grid_strict_outer_ports {F G P Zs : Diagram} {N d n f k τ : ℕ}
    (C : CapData F G P Zs N d 0) (pitch : PitchStatement) {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (mark : χ'.ω = χ.ω)
    (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs)) (hf : χ.period = f)
    (outer : span χ'.D = span χ.D) (aligned : span χ.D * f = d)
    (cost : n = τ * f) (nd : n < d) (k0 : 0 < k) (kt : k < τ)
    (lag : IsLag C.left (isConnectedSkew_rotate C.right) n)
    (bracket : ∀ j, (j = k ∨ j = τ - k ∨ j = span χ.D - k ∨ j = span χ.D - τ + k) →
      IsCut χ.D (j - 1) ∧ IsCut χ.D j)
    {B : ℕ → HField} (period : ∀ b, B (b + d) = B b)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ b, 0 < b → b ≤ d + n → ent C.pair.turn.xM b (N - b) = -B b) :
    ∃ flip : Bool,
      let X (j : ℕ) : HField := (phaseZeroTest flip χ.D j : HField)
      ent C.pair.turn.xM (d + k * f) (N - (d + k * f)) -
        ent C.pair.turn.xM (d - n + k * f) (N - (d - n + k * f)) =
      X k + X (τ - k) - (X (span χ.D - k) + X (span χ.D - τ + k)) := by
  let T : Coequal P Zs d := capPair C
  let J := span χ.D
  obtain ⟨sp, _, f2, _⟩ := chart_numbers hχ chP hf
  rw [T.span_left, aligned] at sp
  have w0 : χ.ω.width = 0 := by omega
  have tj : τ < J := by
    by_contra e
    have le := Nat.mul_le_mul_right f (show J ≤ τ by omega)
    change J * f = d at aligned
    omega
  have off : k * f < n := by rw [cost]; exact Nat.mul_lt_mul_of_pos_right kt (by omega)
  have pos : 0 < k * f := Nat.mul_pos k0 (by omega)
  obtain ⟨flip, letters⟩ := final_tiny_aligned_grid_port_bits pitch hχ hχ' mark chP chZ hf outer w0
  have one (j : ℕ) (loc : j = k ∨ j = τ - k ∨ j = J - k ∨ j = J - τ + k) :
      kernelEntry T.left T.span_left (j * f) (j * f) = -(phaseZeroTest flip χ.D j : HField) := by
    have j0 : 0 < j := by rcases loc with e | e | e | e <;> omega
    have jJ : j < J := by rcases loc with e | e | e | e <;> omega
    obtain ⟨pre, post⟩ := (final_tiny_aligned_grid_bracket_iff hχ chP hf w0 j0 jJ).mpr (bracket j loc)
    have jd : j * f < d := aligned ▸ Nat.mul_lt_mul_of_pos_right jJ (by omega)
    rw [final_tiny_grid_diagonal_of_real_bracket T.left T.span_left (Nat.mul_pos j0 (by omega)) jd pre post,
      (letters j jJ.le).1.1]
  have e := final_tiny_grid_strict_same_cap_defect C pos off nd lag period below read
  have e₁ : d - k * f = (J - k) * f := by rw [Nat.sub_mul, aligned]
  have e₂ : d - n + k * f = (J - τ + k) * f := by rw [Nat.add_mul, Nat.sub_mul, aligned, cost]
  have e₃ : n - k * f = (τ - k) * f := by rw [Nat.sub_mul, cost]
  refine ⟨flip, ?_⟩
  dsimp only at e ⊢
  have h₁ := one (J - k) (Or.inr (Or.inr (Or.inl rfl)))
  have h₂ := one (J - τ + k) (Or.inr (Or.inr (Or.inr rfl)))
  have h₃ := one (τ - k) (Or.inr (Or.inl rfl))
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  rw [← e₃] at h₃
  rw [e, h₁, h₂, h₃, one k (Or.inl rfl)]
  ring

/-- A fitted short coarse subcase closes: at two or four pitches of cost,
with a half-cost terminal residue, equality of the two actual tests at
the bracketed endpoint pays the entire seam. For four pitches the two
quarter sites are paid by reflection and the middle site follows from
the same endpoint. The endpoint seat condition is not inferred from
the smaller coequal cap. -/
theorem final_tiny_aligned_two_or_four_pitch_seam_exit {F G P Zs : Diagram} {N d n f q m : ℕ}
    (C : CapData F G P Zs N d 0) (pitch : PitchStatement) {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (mark : χ'.ω = χ.ω)
    (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs)) (hf : χ.period = f)
    (outer : span χ'.D = span χ.D) (aligned : span χ.D * f = d) (fn : f ∣ n)
    (hn : 0 < n) (nd : n < d) (nm : n = 2 * m) (dq : d = q * n + m)
    (size : n = 2 * f ∨ n = 4 * f)
    (preP : IsCut P (n - 1)) (atP : IsCut P n) (preZ : IsCut Zs (n - 1)) (atZ : IsCut Zs n)
    (seat : wordX P n = wordX Zs n)
    {B : ℕ → HField} (least : listPeriod B = d) (zero : B 0 = 0)
    (interior : ∀ j, 0 < j → j + n < d → B (j + n) = B j)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ b, 0 < b → b ≤ d + n → ent C.pair.turn.xM b (N - b) = -B b) : False := by
  let E (a : ℕ) := ent C.pair.turn.xM a (N - a)
  let T := capPair C
  have per : ∀ b, B (b + d) = B b := least ▸ listPeriod_periodic B
  have tip : E n = 0 := by
    have e := tiny_cap_diagonal_read C nd below
    dsimp only at e
    change ent C.pair.turn.xM n (N - n) = 0
    rw [e, final_tiny_grid_diagonal_of_real_bracket T.left T.span_left hn nd preP atP,
      final_tiny_grid_diagonal_of_real_bracket T.right T.span_right hn nd preZ atZ, seat, sub_self]
  have bn : B n = 0 := by
    have e := read n hn (by omega)
    change E n = _ at e
    rw [tip] at e
    exact neg_eq_zero.mp e.symm
  have m0 : 0 < m := by omega
  have qm : 1 ≤ q := by
    by_contra e
    rw [show q = 0 by omega, zero_mul, zero_add] at dq
    omega
  have bdq : B (q * n) = 0 := by
    have r (k : ℕ) (fit : (k + 1) * n < d) : B ((k + 1) * n) = B n := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul] at fit ⊢
        rw [interior _ (Nat.mul_pos (by omega) hn) fit, ih (by omega)]
    have e := r (q - 1) (by rw [Nat.sub_add_cancel qm]; omega)
    rwa [Nat.sub_add_cancel qm, bn] at e
  have rm : B (d - m) = 0 := by rw [show d - m = q * n by omega]; exact bdq
  have mid : B m = 0 := by rw [tiny_cap_odd_read C below read m0 (by omega), rm, neg_zero]
  have d0 : B d = 0 := by simpa only [zero_add, zero] using per 0
  have end0 : B (d - n) = 0 := by
    have r := tiny_cap_odd_read C below read hn nd
    rwa [bn, eq_comm, neg_eq_zero] at r
  have paid0 : E (d + 0) = E (d - n + 0) := by
    dsimp [E]
    rw [read _ (by omega) (by omega), read _ (by omega) (by omega), d0, end0]
  have paidn : E (d + n) = E (d - n + n) := by
    dsimp [E]
    rw [Nat.sub_add_cancel nd.le, read _ (by omega) (by omega), read _ (by omega) (by omega),
      add_comm d n, per, bn, d0]
  have paidm : E (d + m) = E (d - n + m) := by
    dsimp [E]
    rw [show d - n + m = d - m by omega, read _ (by omega) (by omega), read _ (by omega) (by omega),
      add_comm d m, per, mid, rm]
  obtain ⟨i, il, on, ne, quarter⟩ := final_tiny_aligned_grid_seam_remaining C pitch hχ hχ' mark chP chZ hf
    outer aligned fn hn nd least interior below read
  change E (d + i) ≠ E (d - n + i) at ne
  obtain ⟨j, ej⟩ := on
  have ji : j * f = i := (Nat.mul_comm j f).trans ej.symm
  have f0 : 0 < f := by have := (chart_numbers hχ chP hf).2.2.1; omega
  rcases size with two | four
  · have jm : j ≤ 2 := Nat.le_of_mul_le_mul_right (by rwa [ji, ← two]) f0
    have mEq : m = f := by omega
    have sites : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases sites with rfl | rfl | rfl
    · exact ne (by simpa [ej] using paid0)
    · exact ne (by simpa [ej, mEq] using paidm)
    · have ei : i = n := ji.symm.trans two.symm
      rw [ei] at ne
      exact ne paidn
  · have jm : j ≤ 4 := Nat.le_of_mul_le_mul_right (by rwa [ji, ← four]) f0
    have mEq : m = 2 * f := by omega
    have off := quarter f q f0 four (by rwa [← mEq])
    have sites : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases sites with rfl | rfl | rfl | rfl | rfl
    · exact ne (by simpa [ej] using paid0)
    · exact off.1 (by simpa using ej)
    · have ei : i = m := ji.symm.trans mEq.symm
      rw [ei] at ne
      exact ne paidm
    · exact off.2 (ej.trans (Nat.mul_comm f 3))
    · have ei : i = n := ji.symm.trans four.symm
      rw [ei] at ne
      exact ne paidn

end SkewExistenceAyb.CyclicPass
