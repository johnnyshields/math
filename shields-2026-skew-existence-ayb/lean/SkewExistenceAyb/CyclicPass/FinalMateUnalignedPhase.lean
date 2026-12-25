/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateUnalignedEntrance
import SkewExistenceAyb.Boxes.CutIdem

/-! The true exponent-`N` input in the unaligned phase comparison. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Shifted SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Forces SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Clocks.StripRows
  SkewExistenceAyb.History SkewExistenceAyb.Boxes
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

/-- The genuine Euler-weighted heat column. Column `a` here has actual
exponent `N-a` in the raw matrix. It is not a raw array with a zero
substituted for that exponent. -/
noncomputable def phaseHeatColumn {F G : Diagram} {N : ℕ} (h : Coequal F G N)
    (x a : Fin (N + 1)) : HField := (h.xM * h.compensator) x a

private theorem phaseHeatColumn_sum {F G : Diagram} {N a z : ℕ} (h : Coequal F G N)
    (fit : a + z ≤ N) (low : ∀ x y, x + y < N → ent h.xM x y = 0) :
    phaseHeatColumn h ⟨a + z, by omega⟩ ⟨a, by omega⟩ =
      ∑ v ∈ range (z + 1), ent h.xM (a + z) (N - (a + z - v)) * compW h (z - v) := by
  let i : Fin (N + 1) := ⟨a + z, by omega⟩
  have row : phaseHeatColumn h i ⟨a, by omega⟩ =
      ∑ b ∈ range (N - a + 1), ent h.xM (a + z) b * compW h (N - b - a) := by
    unfold phaseHeatColumn
    rw [mul_apply]
    let g (b : ℕ) := if b ≤ N - a then ent h.xM (a + z) b * compW h (N - b - a) else 0
    have eq (b : Fin (N + 1)) : h.xM i b * h.compensator b ⟨a, by omega⟩ = g b.val := by
      rw [compensator_apply]
      change h.xM i b * (if b.val + a ≤ N then _ else 0) = _
      have same : ent h.xM (a + z) b.val = h.xM i b := ent_of_lt _ i.isLt b.isLt
      by_cases le : b.val ≤ N - a
      · dsimp only [g]
        rw [ite_eq_left (by omega : b.val + a ≤ N), ite_eq_left le, same]
      · dsimp only [g]
        rw [ite_eq_right (by omega : ¬ b.val + a ≤ N), ite_eq_right le, mul_zero]
    rw [sum_congr rfl fun b _ => eq b, Fin.sum_univ_eq_sum_range g]
    rw [← sum_subset (range_mono (by omega : N - a + 1 ≤ N + 1)) (fun b _ hb => ?_)]
    · exact sum_congr rfl fun b hb => ite_eq_left (by have := mem_range.mp hb; omega)
    · apply ite_eq_right
      have := not_lt.mp (fun h => hb (mem_range.mpr h))
      omega
  rw [row, show N - a + 1 = (N - (a + z)) + (z + 1) by omega, sum_range_add]
  have before : (∑ b ∈ range (N - (a + z)), ent h.xM (a + z) b * compW h (N - b - a)) = 0 :=
    sum_eq_zero fun b hb => by rw [low _ _ (by have := mem_range.mp hb; omega), zero_mul]
  rw [before, zero_add]
  exact sum_congr rfl fun v hv => by
    have vl := mem_range.mp hv
    rw [show N - (a + z) + v = N - (a + z - v) by omega,
      show N - (N - (a + z - v)) - a = z - v by omega]

/-- The first phase defect is exactly the Euler-weighted heat residual at
the positive column `c`. The actual exponent `N` is paid by the zeroth
Euler column, not assigned a value of zero. The lower-grade summands
cancel between the two rows at the same weights. -/
theorem final_unaligned_phase_euler_defect {F G : Diagram} {N c z : ℕ} (h : Coequal F G N)
    (fit : c + z ≤ N) (low : ∀ x y, x + y < N → ent h.xM x y = 0)
    (older : ∀ v < z, ent h.xM (c + z) (N - (c + z - v)) =
      ent h.xM z (N - (z - v))) :
    ent h.xM (c + z) (N - c) - ent h.xM z N =
      phaseHeatColumn h ⟨c + z, by omega⟩ ⟨c, by omega⟩ := by
  have csum := phaseHeatColumn_sum h fit low
  have zsum := phaseHeatColumn_sum (a := 0) (z := z) h (by omega) low
  have hc0 : phaseHeatColumn h ⟨z, by omega⟩ ⟨0, by omega⟩ = 0 := column_zero h _
  simp only [zero_add] at zsum
  rw [hc0] at zsum
  rw [csum]
  rw [sum_range_succ] at zsum ⊢
  have eq : (∑ v ∈ range z, ent h.xM (c + z) (N - (c + z - v)) * compW h (z - v)) =
      ∑ v ∈ range z, ent h.xM z (N - (z - v)) * compW h (z - v) :=
    sum_congr rfl fun v hv => by rw [older v (mem_range.mp hv)]
  rw [eq, Nat.add_sub_cancel, Nat.sub_self, compW_zero, mul_one]
  rw [Nat.sub_self, Nat.sub_zero, compW_zero, mul_one] at zsum
  linear_combination zsum

private theorem phase_log_read {F G : Diagram} {N i a : ℕ} (h : Coequal F G N)
    (i0 : 0 < i) (iN : i ≤ N) (a0 : 0 < a) (aN : a ≤ N) :
    dh a.toPNat' (logRow h.left h.right i) =
      ∑ b ∈ range (N - a + 1), ent h.xM i b * coeff (N - a - b) (wS h.left) := by
  have av : (a.toPNat' : ℕ) = a := by rw [Nat.toPNat'_coe, ite_eq_left a0]
  have logc : coeff i (zlog h.right) - coeff i (zlog h.left) = i * logRow h.left h.right i := by
    unfold logRow
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr i0.ne')]
  simpa only [av] using dh_row h a.toPNat' (by rwa [av]) iN i0 logc

private theorem positive_column_log {F G : Diagram} {N i : ℕ} (h : Coequal F G N)
    (i0 : 0 < i) (iN : i ≤ N) (a : Fin (N + 1)) (a0 : 0 < a.val) :
    h.dQ ⟨i, by omega⟩ a = dh a.val.toPNat' (logRow h.left h.right i) := by
  let ℓ : ℕ+ := a.val.toPNat'
  have av : (ℓ : ℕ) = a.val := by dsimp only [ℓ]; rw [Nat.toPNat'_coe, ite_eq_left a0]
  have vec : eVec N ℓ = Pi.single a 1 := by
    rw [show (ℓ : ℕ) = a.val from av, eVec_eq_single a]
  have read (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = N) :
      qM hA hN ⟨i, by omega⟩ a = coeff i (qS hA ℓ) := by
    have e := congrFun (qM_mulVec_eVec hA hN ℓ) (⟨i, by omega⟩ : Fin (N + 1))
    rw [vec, mulVec_single_one] at e
    exact e
  unfold Coequal.dQ
  rw [Matrix.sub_apply, read _ h.right h.span_right, read _ h.left h.span_left]
  rw [dh_logRow h.left h.right ℓ i0]

/-- The first unpaid weighted comparison is the positive column `c` of
`Q° T_H`, not a derivative at `h_0`. Here it is written as the exact
finite sum of positive log tests at inputs `c, …, c+z`. -/
theorem final_unaligned_phase_positive_log_sum {F G : Diagram} {N c z : ℕ} (h : Coequal F G N)
    (c0 : 0 < c) (fit : c + z ≤ N) (low : ∀ x y, x + y < N → ent h.xM x y = 0) :
    phaseHeatColumn h ⟨c + z, by omega⟩ ⟨c, by omega⟩ =
      ∑ v ∈ range (z + 1), dh (c + v).toPNat' (logRow h.left h.right (c + z)) * coeff v hS := by
  let i := c + z
  have e : h.xM * h.compensator = h.dQ * toep N hS := by
    rw [Coequal.compensator, ← Matrix.mul_assoc, h.xM_mul_hankelW]
  unfold phaseHeatColumn
  rw [e, mul_apply]
  let g (a : ℕ) := if c ≤ a ∧ a ≤ i then dh a.toPNat' (logRow h.left h.right i) * coeff (a-c) hS else 0
  have sites (a : Fin (N + 1)) : h.dQ ⟨i, by omega⟩ a * toep N hS a ⟨c, by omega⟩ = g a.val := by
    by_cases ca : c ≤ a.val
    · rw [toep, of_apply, ite_eq_left (Fin.le_def.mpr ca), positive_column_log h (by omega) fit a (by omega)]
      by_cases ai : a.val ≤ i
      · exact (ite_eq_left ⟨ca, ai⟩).symm
      · have zero : dh a.val.toPNat' (logRow h.left h.right i) = 0 := by
          rw [phase_log_read h (by omega) fit (by omega) (Nat.le_of_lt_succ a.isLt)]
          exact sum_eq_zero fun b hb => by
            rw [low _ _ (by have := mem_range.mp hb; omega), zero_mul]
        rw [zero, zero_mul, show g a.val = 0 from ite_eq_right fun h => ai h.2]
    · rw [toep, of_apply, ite_eq_right (fun h => ca (Fin.le_def.mp h)), mul_zero,
        show g a.val = 0 from ite_eq_right fun h => ca h.1]
  change (∑ a, h.dQ ⟨i, by omega⟩ a * toep N hS a ⟨c, by omega⟩) = _
  rw [sum_congr rfl fun a _ => sites a, Fin.sum_univ_eq_sum_range g]
  have subset : Icc c i ⊆ range (N + 1) := fun a ha => mem_range.mpr (by have := (mem_Icc.mp ha).2; omega)
  rw [← sum_subset subset (fun a _ ha => show g a = 0 from ite_eq_right fun p => ha (mem_Icc.mpr p))]
  rw [show Icc c i = Ico c (c + (z + 1)) by ext a; simp [mem_Icc, i]; omega, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  refine sum_congr rfl fun v hv => ?_
  have vl := mem_range.mp hv
  rw [show g (c + v) = _ from ite_eq_left (show c ≤ c + v ∧ c + v ≤ i by dsimp [i]; omega),
    Nat.add_sub_cancel_left]

/-- Compare the two actual raw values with their original cap values and
pay the older terms of the Euler weight using the measured width period.
Both cap reads are genuine: their complementary inputs are `0` and `c`.
Only the second has a positive derivative test at that input. -/
theorem final_unaligned_phase_same_cap {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ)
    (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (older : ∀ v < z, ∀ a, 0 < a → a + v < D →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a) :
    let c := χ.ω.width
    let H : Coequal P Zs D := Induction.CapRead.capPair C
    let x : Fin (D + 1) := ⟨c + z, by
      have sp := data.capSpan
      have pp := data.privateRoom
      have gr := data.growth
      have fp := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
      have b := Nat.mul_le_mul_right f fp
      omega⟩
    let y : Fin (D + 1) := ⟨c, by have := data.capSpan; omega⟩
    (ent C.pair.turn.xM z N = ent H.xM z D) ∧
    (ent C.pair.turn.xM (c + z) (N - c) = ent H.xM (c + z) (D - c)) ∧
    ent C.pair.turn.xM (c + z) (N - c) - ent C.pair.turn.xM z N = phaseHeatColumn H x y := by
  dsimp only
  let c := χ.ω.width
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have fp := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have big := Nat.mul_le_mul_right f fp
  have fit : c + z < D := by omega
  have zf : z < f := by omega
  have DN : D ≤ N := by have := C.room; omega
  have zs : z < s := by
    have uLarge := Nat.le_of_dvd u0 data.pitchCost
    rw [data.firstCost]
    omega
  have read (a v : ℕ) (fit : a + v < D) (vs : v < s) :
      ent H.xM (a + v) (D - a) = ent C.pair.turn.xM (a + v) (N - a) :=
    final_large_lag_opposite_entry C fit (by omega) (by omega) below units
  have at0 := read 0 z (by omega) zs
  rw [zero_add, Nat.sub_zero, Nat.sub_zero] at at0
  have atc := read c z fit zs
  refine ⟨at0.symm, atc.symm, ?_⟩
  have low (a b : ℕ) (ab : a + b < D) : ent H.xM a b = 0 := by
    change ent (Induction.CapRead.capPair C).xM a b = 0
    rw [show b = D - (D - b) by omega,
      final_large_lag_opposite_entry C (s := s) (by omega) (Nat.sub_le _ _) (by omega) below units]
    exact below _ _ (by omega)
  have old (v : ℕ) (vz : v < z) :
      ent H.xM (c + z) (D - (c + z - v)) = ent H.xM z (D - (z - v)) := by
    have a := read (c + z - v) v (by omega) (by omega)
    have b := read (z - v) v (by omega) (by omega)
    rw [show c + z - v + v = c + z by omega] at a
    rw [show z - v + v = z by omega] at b
    have lc := older v vz (c + z - v) (by omega) (by omega)
    have l0 := older v vz (z - v) (by omega) (by omega)
    rw [show c + z - v + v = c + z by omega] at lc
    rw [show z - v + v = z by omega] at l0
    rw [a, b, lc, l0]
    have dvd : listPeriod (W v) ∣ c :=
      (period_dvd_periodLCM (fun k => listPeriod (W k)) vz).trans data.earlierWidth
    have e := periodic_of_dvd (listPeriod_periodic (W v)) dvd (z - v)
    rwa [show c + z - v = z - v + c by omega, neg_inj]
  rw [← atc, ← at0]
  exact final_unaligned_phase_euler_defect H fit.le low old

/-- The first actual phase-width equation is exactly one weighted
positive-input log test. Its coefficients are the ordinary heat
coefficients on the genuine range `c, ..., c+z`; no `h_0` derivative
or first-row/last-column identification is used. -/
theorem final_unaligned_phase_test_iff {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ)
    (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (older : ∀ v < z, ∀ a, 0 < a → a + v < D →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a) :
    let c := χ.ω.width
    (ent C.pair.turn.xM z N = ent C.pair.turn.xM (c + z) (N - c)) ↔
      (∑ v ∈ range (z + 1), dh (c + v).toPNat' (logRow C.left C.right (c + z)) * coeff v hS) = 0 := by
  dsimp only
  let c := χ.ω.width
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have fp := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have big := Nat.mul_le_mul_right f fp
  have fit : c + z < D := by omega
  have low (a b : ℕ) (ab : a + b < D) : ent H.xM a b = 0 := by
    change ent (Induction.CapRead.capPair C).xM a b = 0
    rw [show b = D - (D - b) by omega,
      final_large_lag_opposite_entry C (s := s) (by omega) (Nat.sub_le _ _) (by omega) below units]
    exact below _ _ (by have := C.room; omega)
  have paid := (final_unaligned_phase_same_cap C data z0 u0 below units older).2.2
  have c0 : 0 < c := by have := data.headRoom; omega
  rw [final_unaligned_phase_positive_log_sum H c0 fit.le low] at paid
  change _ ↔ (∑ v ∈ range (z + 1), dh (c + v).toPNat' (logRow H.left H.right (c + z)) * coeff v hS) = 0
  rw [← paid, sub_eq_zero, eq_comm]

/-- A physical `c`-step on the first pitch interval is exactly the fitted
phase compatibility needed by the wrap reduction. It is not enough to
pay only the literal zero phase. -/
theorem final_unaligned_phase_steps_iff {B : ℕ → HField} {D f c z : ℕ}
    (f0 : 0 < f) (two : 2 * f ≤ D) (room : c + z < f)
    (steps : ∀ b, b + f + z ≤ D → B (b + f) = B b) :
    (∀ b < f, B (b + c) = B b) ↔ (∀ b < f, B ((b + c) % f) = B b) := by
  have e (b : ℕ) (bf : b < f) : B (b + c) = B ((b + c) % f) :=
    final_unaligned_entrance_fitted_reduce f0 steps (by omega)
  exact ⟨fun h b bf => (e b bf).symm.trans (h b bf), fun h b bf => (e b bf).trans (h b bf)⟩

/-- The cut-to-cut load after a head. `a` is the actual head end.
The preceding solve is a last-test column of the head, not a first
inverse-row weight. -/
noncomputable def phaseHeadLoad {w m : ℕ} (M : WeakMask w) (U : PowerSeries HField) :
    Fin (m + 1) → HField := fun k =>
  coeff (k.val + 1) (U * hS) -
    ∑ x : Fin (w + 1), coeff (k.val + (w + 1 - x.val)) hS * M.inverse x (Fin.last w)

/-- The normalized row produced by the real head column and its following
cut block. This is an individual Euler response, before taking the
difference of the two opposed readings. -/
noncomputable def phaseHeadResponse {w m : ℕ} (M : WeakMask w) (B : WeakMask m)
    (U : PowerSeries HField) (k : Fin (m + 1)) : HField :=
  0 - (∑ x : Fin (w + 1), coeff (k.val + (w + 1 - x.val)) U⁻¹ * M.inverse x (Fin.last w)) -
    (toep m U⁻¹ *ᵥ (B.inverse *ᵥ phaseHeadLoad M U)) k

/-- A column entering the true end of a cut block carries its actual
last-test inverse response into the next cut block. The test at
the end is retained whether or not its value happens to vanish. -/
theorem final_unaligned_phase_head_response {A : Diagram} {N a w m : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (before : IsCut A (a - 1)) (head : IsCut A (a + w))
    (stop : IsCut A (a + w + 1 + m)) (fit : a + w + 1 + m < N) (k : Fin (m + 1)) :
    let M := gapMask hA a0 before head
    let B := gapMask hA (s := a + w + 1) (by omega) (by simpa using head) stop
    (qM hA hN * toep N hS) ⟨a + w + 1 + k.val, by have := k.isLt; omega⟩ ⟨a + w, by omega⟩ =
      phaseHeadResponse M B (uS hA) k := by
  dsimp only
  let c := a + w
  let M := gapMask hA a0 before head
  let B := gapMask hA (s := c + 1) (show 0 < c + 1 by omega) (by simpa using head) stop
  let y : Fin (N + 1) := ⟨c, by omega⟩
  let g (r : Fin (N + 1)) := toep N (uS hA * hS) r y
  let x := lM hA hN *ᵥ g
  have kl := k.isLt
  have h0 : coeff 0 (uS hA * hS) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_uS_one]
    simp [← coeff_zero_eq_constantCoeff_apply, hS, hK, hPos]
  have x0 (r : Fin (N + 1)) (hr : r.val < a) : x r = 0 := by
    change (∑ q, lM hA hN r q * g q) = 0
    refine sum_eq_zero fun q _ => ?_
    by_cases lo : q.val < a
    · change lM hA hN r q * toep N (uS hA * hS) q y = 0
      rw [toep, of_apply, ite_eq_right (show ¬ y ≤ q by change ¬ c ≤ q.val; dsimp [c]; omega), mul_zero]
    · rw [lM_eq_zero_of_cut hA hN before (show r.val ≤ a - 1 by omega)
        (show a - 1 < q.val by omega), zero_mul]
  let pos (j : Fin (w + 1)) : Fin (N + 1) := ⟨a + j.val, by have := j.isLt; omega⟩
  have xv (j : Fin (w + 1)) : x (pos j) = M.inverse j (Fin.last w) := by
    have jl := j.isLt
    have q : (pos j).val ≤ c := by change a + j.val ≤ a + w; omega
    have e : x (pos j) = lM hA hN (pos j) y := by
      change (∑ r, lM hA hN (pos j) r * g r) = _
      rw [sum_eq_single y]
      · simp only [g, toep, of_apply, le_refl, ite_true, Nat.sub_self, h0, mul_one]
      · intro r _ ne
        rcases lt_or_gt_of_ne ne with low | high
        · change lM hA hN (pos j) r * toep N (uS hA * hS) r y = 0
          rw [toep, of_apply, ite_eq_right (not_le.mpr low), mul_zero]
        · rw [lM_eq_zero_of_cut hA hN head q (show c < r.val from Fin.lt_def.mp high), zero_mul]
      · simp
    rw [e, show M.inverse j (Fin.last w) = _ from gapMask_inverse hA hN a0
      before head (by omega) j (Fin.last w)]
    rfl
  have past (F : Fin (N + 1) → HField) :
      (∑ r ∈ univ.filter (fun r : Fin (N + 1) => r.val < c + 1), F r * x r) =
        ∑ q : Fin (w + 1), F (pos q) * M.inverse q (Fin.last w) := by
    symm
    refine sum_of_injOn pos (fun p _ q _ e => ?_)
      (fun q _ => ?_) (fun r hr no => ?_) (fun q _ => ?_)
    · have e' := congrArg Fin.val e
      change a + p.val = a + q.val at e'
      exact Fin.ext (by omega)
    · exact mem_filter.mpr ⟨mem_univ _, by change a + q.val < c + 1; have := q.isLt; dsimp [c]; omega⟩
    · have rfit := (mem_filter.mp hr).2
      have r0 : r.val < a := by
        by_contra off
        apply no
        refine ⟨⟨r.val - a, by dsimp [c] at *; omega⟩, mem_univ _, Fin.ext ?_⟩
        change a + (r.val - a) = r.val
        omega
      rw [x0 r r0, mul_zero]
    · rw [xv]
  let post (q : Fin (m + 1)) : Fin (N + 1) := ⟨c + 1 + q.val, by have := q.isLt; omega⟩
  have read (q : Fin (m + 1)) : x (post q) = (B.inverse *ᵥ phaseHeadLoad M (uS hA)) q := by
    have e := gap_solve hA hN (s := c + 1) (n := m) (by omega) (by simpa using head) stop fit g q
    have load : gapLoad hA hN (c + 1) m fit g = phaseHeadLoad M (uS hA) := by
      funext b
      have := b.isLt
      unfold gapLoad phaseHeadLoad
      change g (post b) - (∑ r ∈ univ.filter (fun r : Fin (N + 1) => r.val < c + 1),
        toep N hS (post b) r * x r) = _
      rw [past]
      have direct : g (post b) = coeff (b.val + 1) (uS hA * hS) := by
        change toep N (uS hA * hS) (post b) y = _
        rw [toep, of_apply, ite_eq_left (show y ≤ post b by change c ≤ c + 1 + b.val; omega)]
        rw [show (post b).val - y.val = b.val + 1 by change c + 1 + b.val - c = _; omega]
      rw [direct]
      congr 1
      refine sum_congr rfl fun q _ => ?_
      have ql := q.isLt
      have hle : pos q ≤ post b := by change a + q.val ≤ c + 1 + b.val; dsimp [c]; omega
      rw [toep, of_apply, ite_eq_left hle,
        show (post b).val - (pos q).val = b.val + (w + 1 - q.val) by
          change c + 1 + b.val - (a + q.val) = _
          dsimp [c]
          omega]
    rw [load] at e
    exact e
  have split : (toep N (uS hA)⁻¹ *ᵥ x) (post k) =
      (∑ q : Fin (w + 1), coeff (k.val + (w + 1 - q.val)) (uS hA)⁻¹ * M.inverse q (Fin.last w)) +
        (toep m (uS hA)⁻¹ *ᵥ (B.inverse *ᵥ phaseHeadLoad M (uS hA))) k := by
    unfold mulVec dotProduct
    rw [← sum_filter_add_sum_filter_not univ (fun x : Fin (N + 1) => x.val < c + 1), past]
    congr 1
    · refine sum_congr rfl fun q _ => ?_
      have ql := q.isLt
      rw [toep, of_apply, ite_eq_left (show pos q ≤ post k by change a + q.val ≤ c + 1 + k.val; dsimp [c]; omega),
        show (post k).val - (pos q).val = k.val + (w + 1 - q.val) by
          change c + 1 + k.val - (a + q.val) = _
          dsimp [c]
          omega]
    · change _ = ∑ q : Fin (m + 1), toep m (uS hA)⁻¹ k q * (B.inverse *ᵥ phaseHeadLoad M (uS hA)) q
      symm
      refine sum_of_injOn post (fun a _ b _ h => ?_)
        (fun q _ => mem_filter.mpr ⟨mem_univ _, by change ¬ c + 1 + q.val < c + 1; omega⟩)
        (fun q hq no => ?_) (fun q _ => ?_)
      · have e := congrArg Fin.val h
        change c + 1 + a.val = c + 1 + b.val at e
        exact Fin.ext (by omega)
      · have low := (mem_filter.mp hq).2
        have hi : post k < q := by
          by_contra hf
          have qf := Fin.le_def.mp (not_lt.mp hf)
          change q.val ≤ c + 1 + k.val at qf
          apply no
          refine ⟨⟨q.val - (c + 1), by omega⟩, mem_univ _, Fin.ext ?_⟩
          change c + 1 + (q.val - (c + 1)) = q.val
          omega
        change toep N (uS hA)⁻¹ (post k) q * x q = 0
        rw [toep, of_apply, ite_eq_right (not_le.mpr hi), zero_mul]
      · rw [← read]
        congr 1
        simp only [toep, of_apply, Fin.le_def]
        change (if q.val ≤ k.val then coeff (k.val - q.val) (uS hA)⁻¹ else 0) =
          (if c + 1 + q.val ≤ c + 1 + k.val then coeff (c + 1 + k.val - (c + 1 + q.val)) (uS hA)⁻¹ else 0)
        exact if_congr (by omega) (by rw [Nat.add_sub_add_left]) rfl
  have factor : qM hA hN * toep N hS =
      -(toep N (uS hA)⁻¹ * (lM hA hN * toep N (uS hA * hS))) := by
    unfold qM
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, toep_mul]
  rw [factor, Matrix.neg_apply]
  change -(toep N (uS hA)⁻¹ *ᵥ x) (post k) = _
  rw [split]
  unfold phaseHeadResponse
  ring

private theorem phaseHeatColumn_opposed {F G : Diagram} {N : ℕ} (h : Coequal F G N)
    (x y : Fin (N + 1)) :
    phaseHeatColumn h x y =
      (qM h.right h.span_right * toep N hS) x y - (qM h.left h.span_left * toep N hS) x y := by
  rw [phaseHeatColumn, Coequal.compensator, ← Matrix.mul_assoc, h.xM_mul_hankelW,
    Coequal.dQ, Matrix.sub_mul, Matrix.sub_apply]

private theorem initial_chart_cuts {A : Diagram} {χ : Chart} {f : ℕ}
    (chart : χ.IsProperLegal) (real : χ.IsChartOf A) (hf : χ.period = f) :
    IsCut A 0 ∧ IsCut A χ.ω.width ∧ IsCut A (f - 1) := by
  obtain ⟨sp, J2, f2, wf⟩ := chart_numbers chart real hf
  let legal := chart.2.2.2
  let hC := legal.isConnectedSkew_compose chart.1
  have sc := span_compose_nat legal hf chart.1
  have jf := Nat.mul_le_mul_right f J2
  have move (j : ℕ) (fit : j < span A) (e : heightB (χ.ω.compose χ.D) j = 1) : IsCut A j := by
    refine ⟨fit, ?_⟩
    unfold heightB wordHeight at e ⊢
    rw [← e]
    exact sum_congr rfl fun k hk => by
      have kk := mem_range.mp hk
      have a : k ≤ span (χ.ω.compose χ.D) := by omega
      obtain ⟨x, y⟩ := words_of_isTranslate hC real a
      rw [x, y]
  refine ⟨⟨by omega, heightB_zero _⟩, move _ (by omega) ?_, move _ (by omega) ?_⟩
  · simpa only [Nat.zero_mul, zero_add, heightB_zero] using
      heightB_compose_head legal hf f2 chart.1 (j := 0) (by omega)
  · simpa only [zero_add, one_mul, heightB_zero] using
      heightB_compose_private legal hf f2 chart.1 (j := 0) (by omega)

/-- First missing equation on the genuine two heads. The weighted log
test is the opposed difference of two explicit last-test-driven head
responses at the measured row `z-1` of their actual following private
cells. The two post inverses have not been equated. -/
theorem final_unaligned_phase_actual_responses {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ)
    (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (older : ∀ v < z, ∀ a, 0 < a → a + v < D →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a) :
    let c := χ.ω.width
    let w := c - 1
    let m := f - c - 2
    ∃ (M M' : WeakMask w) (B B' : WeakMask m) (k : Fin (m + 1)),
      k.val = z - 1 ∧
      M.S = gapS P 1 w ∧ M.P = gapP P 1 w ∧ M'.S = gapS Zs 1 w ∧ M'.P = gapP Zs 1 w ∧
      B.S = gapS P (c + 1) m ∧ B.P = gapP P (c + 1) m ∧
      B'.S = gapS Zs (c + 1) m ∧ B'.P = gapP Zs (c + 1) m ∧
      ent C.pair.turn.xM (c + z) (N - c) - ent C.pair.turn.xM z N =
        phaseHeadResponse M' B' (uS C.right) k - phaseHeadResponse M B (uS C.left) k := by
  dsimp only
  let c := χ.ω.width
  let w := c - 1
  let m := f - c - 2
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have fp := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have big := Nat.mul_le_mul_right f fp
  have c0 : 0 < c := by have := data.headRoom; omega
  have cw : 1 + w = c := by dsimp [w]; omega
  have cm : 1 + w + 1 + m = f - 1 := by dsimp [w, m]; omega
  have fs : 1 + w + 1 + m < D := by rw [cm]; omega
  let k : Fin (m + 1) := ⟨z - 1, by dsimp [m]; omega⟩
  have row : 1 + w + 1 + k.val = c + z := by dsimp [k, w]; omega
  obtain ⟨P0, Pc, Pf⟩ := initial_chart_cuts data.legalLeft data.leftChart data.pitch
  let ψ := χ'.rotate
  have hψ : ψ.IsProperLegal := data.legalRight.rotate
  have ψreal : ψ.IsChartOf Zs := by
    simpa only [rotate_rotate] using TwoRoots.chart_rotate data.legalRight data.rightChart
  have ψf : ψ.period = f := by
    change χ'.ω.rotate.period = (f : ℤ)
    rw [MarkedInner.period_rotate, data.sameInner]
    exact data.pitch
  have ψc : ψ.ω.width = c := by
    change χ'.ω.rotate.width = χ.ω.width
    rw [MarkedInner.width_rotate, data.sameInner]
  obtain ⟨Z0, Zc, Zf⟩ := initial_chart_cuts hψ ψreal ψf
  rw [ψc] at Zc
  have hpHead : IsCut P (1 + w) := cw.symm ▸ Pc
  have hzHead : IsCut Zs (1 + w) := cw.symm ▸ Zc
  have hpAfter : IsCut P (1 + w + 1 + m) := cm.symm ▸ Pf
  have hzAfter : IsCut Zs (1 + w + 1 + m) := cm.symm ▸ Zf
  let M := gapMask C.left (s := 1) (by decide) (by simpa using P0) hpHead
  let M' := gapMask C.right (s := 1) (by decide) (by simpa using Z0) hzHead
  let B := gapMask C.left (show 0 < 1 + w + 1 by omega) (by simpa using hpHead) hpAfter
  let B' := gapMask C.right (show 0 < 1 + w + 1 by omega) (by simpa using hzHead) hzAfter
  have hP := final_unaligned_phase_head_response C.left H.span_left (by decide : 0 < 1)
    (by simpa using P0) hpHead hpAfter fs k
  have hZ := final_unaligned_phase_head_response C.right H.span_right (by decide : 0 < 1)
    (by simpa using Z0) hzHead hzAfter fs k
  have er : (⟨1 + w + 1 + k.val, by omega⟩ : Fin (D + 1)) = ⟨c + z, by omega⟩ := Fin.ext row
  have ec : (⟨1 + w, by omega⟩ : Fin (D + 1)) = ⟨c, by omega⟩ := Fin.ext cw
  have hp : (qM C.left H.span_left * toep D hS) ⟨c + z, by omega⟩ ⟨c, by omega⟩ =
      phaseHeadResponse M B (uS C.left) k := by simpa only [er, ec] using hP
  have hz : (qM C.right H.span_right * toep D hS) ⟨c + z, by omega⟩ ⟨c, by omega⟩ =
      phaseHeadResponse M' B' (uS C.right) k := by simpa only [er, ec] using hZ
  refine ⟨M, M', B, B', k, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change gapS P (1 + w + 1) m = gapS P (c + 1) m
    rw [cw]
  · change gapP P (1 + w + 1) m = gapP P (c + 1) m
    rw [cw]
  · change gapS Zs (1 + w + 1) m = gapS Zs (c + 1) m
    rw [cw]
  · change gapP Zs (1 + w + 1) m = gapP Zs (c + 1) m
    rw [cw]
  · have eq := (final_unaligned_phase_same_cap C data z0 u0 below units older).2.2
    rw [eq, phaseHeatColumn_opposed H, hp, hz]

/-- The Euler column of a scalar cut is annihilated through a post block
that really copies an initial block. This uses the actual masks, with
the scalar amplitude retained until normalization. -/
theorem final_unaligned_phase_literal_scalar_zero {A : Diagram} {N a m : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (before : IsCut A (a - 1)) (center : IsCut A a)
    (stop : IsCut A (a + 1 + m)) (fit : a + 1 + m < N)
    (initS : gapS A (a + 1) m = gapS A 1 m) (initP : gapP A (a + 1) m = gapP A 1 m)
    (k : Fin (m + 1)) :
    (qM hA hN * toep N hS) ⟨a + 1 + k.val, by have := k.isLt; omega⟩ ⟨a, by omega⟩ = 0 := by
  let M := gapMask hA (n := 0) a0 before (by simpa using center)
  let B := gapMask hA (show 0 < a + 1 by omega) (by simpa using center) stop
  let g (q : Fin (m + 1)) := coeff (q.val + 1) (uS hA * hS)
  let t := M.inverse 0 0
  have e := final_unaligned_phase_head_response hA hN (w := 0) a0 before
    (by simpa using center) (by simpa using stop) (by simpa using fit) k
  have e' : (qM hA hN * toep N hS) ⟨a + 1 + k.val, by have := k.isLt; omega⟩ ⟨a, by omega⟩ =
      phaseHeadResponse M B (uS hA) k := by simpa only [add_zero] using e
  have zero : B.inverse *ᵥ g = 0 := by
    funext q
    change (∑ j, B.inverse q j * g j) = 0
    refine sum_eq_zero fun j _ => ?_
    by_cases h : j ∈ B.P
    · change j ∈ gapP A (a + 1) m at h
      rw [initP] at h
      have h' : j.val + 1 ∈ boundaryX A := by simpa [Nat.add_comm 1] using (mem_filter.mp h).2
      have z : g j = 0 := by
        unfold g
        rw [mul_comm, coeff_hS_mul_uS]
        exact vA_test hA h' (by have := j.isLt; omega)
      rw [z, mul_zero]
    · have off : B.inverse q j = 0 := by by_contra no; exact h (B.isPaddedInverse.support _ _ no).2
      rw [off, zero_mul]
  have oneSum (v : Fin (0 + 1) → HField) : ∑ q, v q = v 0 := by
    rw [sum_eq_single 0]
    · intro q _ q0
      exact (q0 (Fin.ext (show q.val = 0 by have := q.isLt; omega))).elim
    · simp
  have load : phaseHeadLoad M (uS hA) = g - t • gradeThreeScalarHeat m := by
    funext q
    simp only [phaseHeadLoad, oneSum, Fin.val_zero, Fin.last_zero, Nat.sub_zero,
      gradeThreeScalarHeat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g, t, Nat.zero_add]
    ring
  have scalar := final_aligned_collar_scalar_prefix hA B (by rw [hN]; omega) initS initP k
  rw [e']
  unfold phaseHeadResponse
  rw [load, mulVec_sub, mulVec_smul, zero, mulVec_sub, mulVec_smul, mulVec_zero,
    Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, scalar]
  simp only [oneSum, Fin.val_zero, Fin.last_zero, Nat.zero_add, Nat.sub_zero, t]
  ring

private theorem actual_phase_head_fit {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    {C : CapData F G P Zs N D 0} {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) : D + z < N := by
  have hr := data.headRoom
  have gz := data.growth
  have h := C.pair.span_left ▸ data.postHeadCut.1
  omega

/-- The literal following head on the selected witness pays the Euler
column at the real scalar `D`. This is only the *zero phase* in the
current `D`-cycle. The weighted read at phase `c` is not transported
by this zero. -/
theorem final_unaligned_phase_actual_zero_phase {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (z0 : 0 < z) :
    (qM C.pair.left C.pair.span_left * toep N hS)
      ⟨D + z, Nat.lt_succ_of_lt (actual_phase_head_fit data)⟩ ⟨D, by have := C.room; omega⟩ = 0 := by
  let c := χ.ω.width
  have cz : z < c := by have := data.headRoom; have := data.growth; omega
  let m := c - 1
  have df : D < span F := by simpa using C.capF.span_F
  have before : IsCut F (D - 1) := ⟨by omega, C.capF.cut_before⟩
  have center : IsCut F D := ⟨df, by simpa using C.capF.cut_after⟩
  have sc : D + 1 + m = D + c := by dsimp [m]; omega
  have stop : IsCut F (D + 1 + m) := sc.symm ▸ data.postHeadCut
  have fit : D + 1 + m < N := C.pair.span_left ▸ stop.1
  let k : Fin (m + 1) := ⟨z - 1, by dsimp [m]; omega⟩
  have e := final_unaligned_phase_literal_scalar_zero C.pair.left C.pair.span_left C.capF.pos before center
    stop fit data.postHeadInputs data.postHeadTests k
  have row : (⟨D + 1 + k.val, by have := k.isLt; omega⟩ : Fin (N + 1)) = ⟨D + z, by omega⟩ :=
    Fin.ext (by change D + 1 + (z - 1) = D + z; omega)
  rwa [row] at e

/-- On the whole actual opposite pair, the column at `D` is paid at the
current grade as well: this uses the real current period and the
earlier measured profiles, not a period at the width. -/
theorem final_unaligned_phase_actual_pair_zero_phase {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (z0 : 0 < z) (zn : z ≤ n)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ v ≤ z, ∀ a, a + v ≤ N → (v = 0 → 0 < a) →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a) :
    phaseHeatColumn C.pair.turn ⟨D + z, Nat.lt_succ_of_lt (actual_phase_head_fit data)⟩
      ⟨D, by have := C.room; omega⟩ = 0 := by
  have fit := actual_phase_head_fit data
  have ld : periodLCM (fun k => listPeriod (W k)) z ∣ D := by
    rw [data.lagLCM]
    exact periodLCM_mono _ zn
  have period (v : ℕ) (vz : v ≤ z) : ∀ a, W v (a + D) = W v a := by
    rcases vz.lt_or_eq with lt | rfl
    · exact periodic_of_dvd (listPeriod_periodic (W v)) ((period_dvd_periodLCM _ lt).trans ld)
    · rw [← data.current]
      exact listPeriod_periodic _
  have old (v : ℕ) (vz : v < z) :
      ent C.pair.turn.xM (D + z) (N - (D + z - v)) =
        ent C.pair.turn.xM z (N - (z - v)) := by
    have l := read v vz.le (D + z - v) (by omega) (fun _ => by omega)
    have r := read v vz.le (z - v) (by omega) (fun _ => by omega)
    rw [show D + z - v + v = D + z by omega] at l
    rw [show z - v + v = z by omega] at r
    rw [l, r, show D + z - v = z - v + D by omega, period _ vz.le]
  have a := read z le_rfl D fit.le (fun hz => (z0.ne' hz).elim)
  have b := read z le_rfl 0 (by omega) (fun hz => (z0.ne' hz).elim)
  rw [zero_add, Nat.sub_zero] at b
  rw [← final_unaligned_phase_euler_defect C.pair.turn fit.le below old, a, b]
  have e := period z le_rfl 0
  rw [zero_add] at e
  rw [e, sub_self]

/-- Each required phase test can be posed as a raw physical `c`-step
in the first fitted interval. There is no further fitting loss in this
step; what is missing is the `c`-step itself. -/
theorem final_unaligned_phase_physical_steps_iff {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ)
    (raw : ∀ a, a + z ≤ D → ent C.pair.turn.xM (a + z) (N - a) = -W z a) :
    let c := χ.ω.width
    (∀ a < f, ent C.pair.turn.xM (a + z) (N - a) =
      ent C.pair.turn.xM (a + c + z) (N - (a + c))) ↔
      ∀ a < f, W z ((a + c) % f) = W z a := by
  dsimp only
  let c := χ.ω.width
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have fp := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have big : 2 * f ≤ D := (Nat.mul_le_mul_right f fp).trans (by omega)
  have room : c + z < f := by omega
  rw [← final_unaligned_phase_steps_iff (by omega) big room data.fittedStep]
  constructor
  · intro h a af
    have e := h a af
    rw [raw a (by omega), raw (a + c) (by omega), neg_inj] at e
    exact e.symm
  · intro h a af
    rw [raw a (by omega), raw (a + c) (by omega), h a af]

/-- Obtain the weighted phase comparison directly from the original
normalizer and bounded physical reads. The compensator is read from the
same supplied cap, and the only endpoint at exponent `N` is the one
accounted for by the Euler column. -/
theorem final_unaligned_phase_from_measured_box {F G P Zs : Diagram} {N D p n u r s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {φ : PowerSeries HField}
    (F₀ : ℕ → HField)
    (data : UnalignedStationaryFit C χ χ'
      (fittedCompletion (substXY φ (ent C.pair.turn.xM)) N p F₀) n u r (n - u) s f τ)
    (hp : 0 < p) (u0 : 0 < u) (un : u < n) (sD : s ≤ D)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ D → coeff k φ = 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (rawLast : ∀ b < N - D, ent C.pair.xM D b = 0)
    (fitPeriod : ∀ v b, 0 < v → v ≤ n → v + (b + p) ≤ N →
      oppositeList (substXY φ (ent C.pair.turn.xM)) N v (b + p) =
        oppositeList (substXY φ (ent C.pair.turn.xM)) N v b)
    (base : ∀ b < p, ¬ p ∣ b →
      F₀ b = oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 (b + p) =
        oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 b)
    (Dp : D ≤ p) :
    let c := χ.ω.width
    let z := n - u
    (ent C.pair.turn.xM z N = ent C.pair.turn.xM (c + z) (N - c)) ↔
      (∑ v ∈ range (z + 1), dh (c + v).toPNat' (logRow C.left C.right (c + z)) * coeff v hS) = 0 := by
  obtain ⟨_, _, _, _, _, _, amp⟩ := cap_input C
  have units := final_large_lag_units C sD (amp (by simpa using rawLast)).1 data.earlierCostZero
  apply final_unaligned_phase_test_iff C data (by omega) u0 below units
  intro v vz a a0 fit
  have DN : D ≤ N := by have := C.room; omega
  exact final_aligned_entrance_raw_read C.pair F₀ hp φ0 φ1 flat (by omega) (by omega)
    below fitPeriod base step (by omega)
    (fun _ => Nat.not_dvd_of_pos_of_lt a0 (by omega))

/-- All earlier weighted rows at the phase-width column really vanish.
The row at age zero uses the true zero row, while its positive private
companion uses the completed leading profile. The first possible unpaid
weighted coefficient is precisely the one at `c+z,c`. -/
theorem final_unaligned_phase_old_weighted_zero {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (zero : W 0 0 = 0)
    (read : ∀ v < z, ∀ a, a + v ≤ D → (v = 0 → 0 < a) →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a)
    {v : ℕ} (vz : v < z) :
    phaseHeatColumn C.pair.turn ⟨χ.ω.width + v, by
      have sp := data.capSpan
      have pp := data.privateRoom
      have gr := data.growth
      have fp := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
      have b := Nat.mul_le_mul_right f fp
      have := C.room
      omega⟩ ⟨χ.ω.width, by have := data.capSpan; have := C.room; omega⟩ = 0 := by
  let c := χ.ω.width
  let h := C.pair.turn
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have fp := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have b := Nat.mul_le_mul_right f fp
  have DN : D ≤ N := by have := C.room; omega
  have cfit : c + v ≤ D := by omega
  have c0 : 0 < c := by have := data.headRoom; omega
  have per (k : ℕ) (kz : k < z) (a : ℕ) : W k (a + c) = W k a :=
    periodic_of_dvd (listPeriod_periodic (W k)) ((period_dvd_periodLCM _ kz).trans data.earlierWidth) a
  have old (j : ℕ) (jv : j < v) :
      ent h.xM (c + v) (N - (c + v - j)) = ent h.xM v (N - (v - j)) := by
    have l := read j (jv.trans vz) (c + v - j) (by omega) (by omega)
    have r := read j (jv.trans vz) (v - j) (by omega) (by omega)
    rw [show c + v - j + j = c + v by omega] at l
    rw [show v - j + j = v by omega] at r
    rw [l, r, show c + v - j = v - j + c by omega, per _ (jv.trans vz)]
  have at0 : ent h.xM v N = -W v 0 := by
    by_cases v0 : v = 0
    · subst v
      rw [zero, neg_zero, h.ent_skew,
        LagMarker.ent_column_zero h N, neg_zero]
    · simpa only [zero_add, Nat.sub_zero] using read v vz 0 (by omega) (fun e => (v0 e).elim)
  have atc := read v vz c cfit (fun _ => c0)
  rw [← final_unaligned_phase_euler_defect h (cfit.trans DN) below old, at0, atc]
  have eq := per v vz 0
  rw [zero_add] at eq
  rw [eq, sub_self]

/-- Away from phase zero the same calculation compares *two* weighted
Euler columns. The column zero identity is specific to the literal
origin, not to arbitrary positive phases. -/
theorem final_unaligned_phase_weighted_step {F G : Diagram} {N a c z : ℕ} (h : Coequal F G N)
    (fit : a + c + z ≤ N) (low : ∀ x y, x + y < N → ent h.xM x y = 0)
    (older : ∀ v < z, ent h.xM (a + c + z) (N - (a + c + z - v)) =
      ent h.xM (a + z) (N - (a + z - v))) :
    ent h.xM (a + c + z) (N - (a + c)) - ent h.xM (a + z) (N - a) =
      phaseHeatColumn h ⟨a + c + z, by omega⟩ ⟨a + c, by omega⟩ -
        phaseHeatColumn h ⟨a + z, by omega⟩ ⟨a, by omega⟩ := by
  rw [phaseHeatColumn_sum h fit low, phaseHeatColumn_sum h (show a + z ≤ N by omega) low,
    sum_range_succ, sum_range_succ]
  have same : (∑ v ∈ range z, ent h.xM (a + c + z) (N - (a + c + z - v)) * compW h (z - v)) =
      ∑ v ∈ range z, ent h.xM (a + z) (N - (a + z - v)) * compW h (z - v) :=
    sum_congr rfl fun v hv => by rw [older v (mem_range.mp hv)]
  rw [same, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.sub_self, compW_zero, mul_one, mul_one]
  ring

/-- The full missing phase interval consists exactly of physical weighted
comparisons. All its raw addresses fit before the terminal seam, so this
statement has no strict collar hypothesis. -/
theorem final_unaligned_phase_weighted_window {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (z0 : 0 < z)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (read : ∀ v ≤ z, ∀ a, a + v ≤ D → (v = 0 → 0 < a) →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a) :
    let c := χ.ω.width
    let dN : D ≤ N := by have := C.room; omega
    let bound : f + c + z ≤ D := by
      have sp := data.capSpan
      have pp := data.privateRoom
      have g := data.growth
      have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
      have h := Nat.mul_le_mul_right f j2
      omega
    (∀ a, ∀ af : a < f,
      phaseHeatColumn C.pair.turn ⟨a + c + z, by omega⟩ ⟨a + c, by omega⟩ =
        phaseHeatColumn C.pair.turn ⟨a + z, by omega⟩ ⟨a, by omega⟩) ↔
    ∀ a < f, W z ((a + c) % f) = W z a := by
  dsimp only
  let h := C.pair.turn
  let c := χ.ω.width
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have t := Nat.mul_le_mul_right f j2
  have two : 2 * f ≤ D := by omega
  have room : c + z < f := by omega
  have DN : D ≤ N := by have := C.room; omega
  rw [← final_unaligned_phase_steps_iff (by omega) two room data.fittedStep]
  have localEq (a : ℕ) (af : a < f) :
      phaseHeatColumn h ⟨a + c + z, by omega⟩ ⟨a + c, by omega⟩ -
        phaseHeatColumn h ⟨a + z, by omega⟩ ⟨a, by omega⟩ =
          -(W z (a + c)) - -(W z a) := by
    have older (v : ℕ) (vz : v < z) :
        ent h.xM (a + c + z) (N - (a + c + z - v)) =
          ent h.xM (a + z) (N - (a + z - v)) := by
      have l := read v vz.le (a + c + z - v) (by omega) (by omega)
      have r := read v vz.le (a + z - v) (by omega) (by omega)
      rw [show a + c + z - v + v = a + c + z by omega] at l
      rw [show a + z - v + v = a + z by omega] at r
      have per := periodic_of_dvd (listPeriod_periodic (W v))
        ((period_dvd_periodLCM _ vz).trans data.earlierWidth) (a + z - v)
      rw [l, r, show a + c + z - v = a + z - v + c by omega, per]
    rw [← final_unaligned_phase_weighted_step h (by omega) below older,
      read z le_rfl (a + c) (by omega) (fun e => (z0.ne' e).elim),
      read z le_rfl a (by omega) (fun e => (z0.ne' e).elim)]
  constructor
  · intro paid a af
    have e := localEq a af
    rw [paid a af, sub_self, eq_comm, sub_eq_zero, neg_inj] at e
    exact e
  · intro paid a af
    have e := localEq a af
    rw [paid a af, sub_self] at e
    exact sub_eq_zero.mp e

end SkewExistenceAyb.CyclicPass
