/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateUnalignedHeadLoads

/-! A forward test for the first private solve when neither attached head
has a last test. At a measured test, only earlier off-test loads and
the new inter-unit coefficient can contribute. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.LastColumn SkewExistenceAyb.Coefficient
  SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.ForceInputs SkewExistenceAyb.Forces
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

private theorem no_test_tape {w : ℕ} (M : WeakMask w)
    (head : Fin.last w ∉ M.P) (j : Fin (w + 1)) : M.inverse j (Fin.last w) = 0 := by
  by_contra h
  exact head (M.isPaddedInverse.support _ _ h).2

private noncomputable def jumpLoad (m : ℕ) (U : PowerSeries HField) : Fin (m + 1) → HField :=
  fun q => coeff (q.val + 1) (U * hS)

private theorem load_eq_jump {w m : ℕ} (M : WeakMask w) (U : PowerSeries HField)
    (head : Fin.last w ∉ M.P) : phaseHeadLoad M U = jumpLoad m U := by
  funext q
  simp [phaseHeadLoad, jumpLoad, no_test_tape M head]

private theorem no_test_defect {w m : ℕ} (M M' : WeakMask w) (B B' : WeakMask m)
    {U U' : PowerSeries HField} (u0' : constantCoeff U' = 1) (k : Fin (m + 1))
    (head : Fin.last w ∉ M.P) (head' : Fin.last w ∉ M'.P)
    (older : ∀ q < k, phaseHeadResponse M' B' U' q = phaseHeadResponse M B U q) :
    phaseHeadResponse M' B' U' k - phaseHeadResponse M B U k =
      (toep m (U' * U⁻¹) *ᵥ (B.inverse *ᵥ jumpLoad m U)) k -
        (B'.inverse *ᵥ jumpLoad m U') k := by
  have e := final_unaligned_head_first_unmatched M M' B B' u0' k older
  dsimp only at e
  simpa only [no_test_tape M head, no_test_tape M' head', mul_zero, sum_const_zero,
    sub_self, Matrix.mulVec_zero, Pi.zero_apply, zero_add, load_eq_jump _ _ head,
    load_eq_jump _ _ head'] using e

private theorem actual_test {m : ℕ} (B : WeakMask m) (g : Fin (m + 1) → HField)
    {k : Fin (m + 1)} (hk : k ∈ B.P) : (toep m hS *ᵥ (B.inverse *ᵥ g)) k = g k := by
  rw [mulVec_mulVec, ← heatSquare_eq_toep]
  change (∑ j, (heatSquare m * B.inverse) k j * g j) = _
  rw [sum_eq_single k]
  · rw [B.isPaddedInverse.right k hk k hk, ite_eq_left rfl, one_mul]
  · intro j _ ne
    by_cases hj : j ∈ B.P
    · rw [B.isPaddedInverse.right k hk j hj, ite_eq_right ne.symm, zero_mul]
    · have h : (heatSquare m * B.inverse) k j = 0 := by
        rw [mul_apply]
        exact sum_eq_zero fun i _ => by
          have h0 : B.inverse i j = 0 := by by_contra h; exact hj (B.isPaddedInverse.support _ _ h).2
          rw [h0, mul_zero]
      rw [h, zero_mul]
  · simp

private theorem jump_transport {m : ℕ} {U U' : PowerSeries HField}
    (u0 : constantCoeff U = 1) (k : Fin (m + 1)) :
    jumpLoad m U' k = (toep m (U' * U⁻¹) *ᵥ jumpLoad m U) k + coeff (k.val + 1) (U' * U⁻¹) := by
  let G := PowerSeries.mk (fun a => coeff (a + 1) (U * hS))
  have j : jumpLoad m U = vec m G := by
    funext q
    rw [jumpLoad, vec, PowerSeries.coeff_mk]
  have h0 : constantCoeff hS = 1 := by rw [hS, PowerSeries.constantCoeff_mk]; simp [hK, hPos]
  have e : 1 + PowerSeries.X * G = U * hS := by
    ext a
    cases a with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, u0, h0]
    | succ a => simp [G, PowerSeries.coeff_succ_X_mul]
  have r : (U' * U⁻¹) * (1 + PowerSeries.X * G) = U' * hS := by
    rw [e, ← mul_assoc, mul_assoc U', PowerSeries.inv_mul_cancel _ (u0 ▸ one_ne_zero), mul_one]
  have c := congrArg (coeff (k.val + 1)) r
  rw [mul_add, mul_one, show U' * U⁻¹ * (PowerSeries.X * G) =
    PowerSeries.X * (U' * U⁻¹ * G) by ac_rfl, map_add, PowerSeries.coeff_succ_X_mul] at c
  rw [jumpLoad, ← c, j, toep_mulVec_vec, vec, add_comm]

/-- If the first unmatched row is an actual test on the opposed
private piece, one can test forward instead of comparing turned inverse
rows. The load error is supported only on missed tests of the original
private piece. The extra degree `k+1` of the unit ratio comes from the
constant `1` of the unshifted heat load. -/
theorem final_unaligned_no_test_forward {w m : ℕ} (M M' : WeakMask w) (B B' : WeakMask m)
    {U U' : PowerSeries HField} (u0 : constantCoeff U = 1) (u0' : constantCoeff U' = 1)
    (k : Fin (m + 1)) (head : Fin.last w ∉ M.P) (head' : Fin.last w ∉ M'.P)
    (older : ∀ q < k, phaseHeadResponse M' B' U' q = phaseHeadResponse M B U q)
    (test : k ∈ B'.P) :
    let g : Fin (m + 1) → HField := fun q => coeff (q.val + 1) (U * hS)
    let x := B.inverse *ᵥ g
    let R := U' * U⁻¹
    phaseHeadResponse M' B' U' k - phaseHeadResponse M B U k =
      (∑ q ∈ univ.filter (fun q : Fin (m + 1) => q ≤ k ∧ q ∉ B.P),
        coeff (k.val - q.val) R * ((toep m hS *ᵥ x) q - g q)) - coeff (k.val + 1) R := by
  classical
  dsimp only
  let g := jumpLoad m U
  let g' := jumpLoad m U'
  let x := B.inverse *ᵥ g
  let y := B'.inverse *ᵥ g'
  let R := U' * U⁻¹
  let δ := (toep m R *ᵥ x) - y
  have δeq (q : Fin (m + 1)) (qk : q ≤ k) :
      phaseHeadResponse M' B' U' q - phaseHeadResponse M B U q = δ q :=
    no_test_defect M M' B B' u0' q head head' (fun j jq => older j (jq.trans_le qk))
  have heat0 : coeff 0 hS = 1 := by rw [hS, PowerSeries.coeff_mk]; simp [hK, hPos]
  have heatδ : (toep m hS *ᵥ δ) k = δ k := by
    change (∑ q, toep m hS k q * δ q) = _
    rw [sum_eq_single k]
    · simp [toep, heat0]
    · intro q _ ne
      rcases lt_or_gt_of_ne ne with lo | hi
      · rw [← δeq q lo.le, older q lo, sub_self, mul_zero]
      · rw [toep, of_apply, ite_eq_right (not_le.mpr hi), zero_mul]
    · simp
  have commute : toep m hS *ᵥ (toep m R *ᵥ x) = toep m R *ᵥ (toep m hS *ᵥ x) := by
    rw [mulVec_mulVec, toep_mul, mul_comm hS R, ← toep_mul]
    exact (mulVec_mulVec _ _ _).symm
  have rest : (toep m R *ᵥ ((toep m hS *ᵥ x) - g)) k =
      ∑ q ∈ univ.filter (fun q : Fin (m + 1) => q ≤ k ∧ q ∉ B.P),
        coeff (k.val - q.val) R * ((toep m hS *ᵥ x) q - g q) := by
    change (∑ q, toep m R k q * ((toep m hS *ᵥ x) q - g q)) = _
    have drop : ∑ q ∈ univ.filter (fun q : Fin (m + 1) => ¬(q ≤ k ∧ q ∉ B.P)),
        toep m R k q * ((toep m hS *ᵥ x) q - g q) = 0 := by
      apply sum_eq_zero
      intro q h
      have off := (mem_filter.mp h).2
      by_cases qk : q ≤ k
      · have pq : q ∈ B.P := by by_contra hp; exact off ⟨qk, hp⟩
        rw [show (toep m hS *ᵥ x) q = g q from actual_test B g pq, sub_self, mul_zero]
      · rw [toep, of_apply, ite_eq_right qk, zero_mul]
    rw [← sum_filter_add_sum_filter_not univ (fun q : Fin (m + 1) => q ≤ k ∧ q ∉ B.P), drop, add_zero]
    exact sum_congr rfl fun q h => by rw [toep, of_apply, ite_eq_left (mem_filter.mp h).2.1]
  change _ = (∑ q ∈ univ.filter (fun q : Fin (m + 1) => q ≤ k ∧ q ∉ B.P),
    coeff (k.val - q.val) R * ((toep m hS *ᵥ x) q - g q)) - coeff (k.val + 1) R
  rw [δeq k le_rfl, ← heatδ, ← rest]
  change (toep m hS *ᵥ ((toep m R *ᵥ x) - y)) k = _
  rw [mulVec_sub, commute, mulVec_sub, Pi.sub_apply, Pi.sub_apply,
    show (toep m hS *ᵥ y) k = g' k from actual_test B' g' test,
    show g' k = (toep m R *ᵥ g) k + coeff (k.val + 1) R from jump_transport u0 k]
  ring

private theorem no_test_full_prefix {w m : ℕ} (M M' : WeakMask w) (B B' : WeakMask m)
    {U U' : PowerSeries HField} (u0 : constantCoeff U = 1) (u0' : constantCoeff U' = 1)
    (k : Fin (m + 1)) (head : Fin.last w ∉ M.P) (head' : Fin.last w ∉ M'.P)
    (older : ∀ q < k, phaseHeadResponse M' B' U' q = phaseHeadResponse M B U q)
    (seat : ∀ q ≤ k, q ∈ B.P ∧ q ∈ B'.P) :
    ∀ q ≤ k, phaseHeadResponse M' B' U' q - phaseHeadResponse M B U q =
      -coeff (q.val + 1) (U' * U⁻¹) := by
  classical
  intro q qk
  have e := final_unaligned_no_test_forward M M' B B' u0 u0' q head head'
    (fun j h => older j (h.trans_le qk)) (seat q qk).2
  dsimp only at e
  have empty : (univ.filter (fun j : Fin (m + 1) => j ≤ q ∧ j ∉ B.P)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j h
    obtain ⟨le, off⟩ := (mem_filter.mp h).2
    exact off (seat j (le.trans qk)).1
  rwa [empty, sum_empty, zero_sub] at e

set_option maxHeartbeats 500000 in
/-- The exact next comparison in the genuine no-head-test branch.
The first formula uses the reflected original *row* for the opposed
solve. If the opposed output is a test, the second formula instead
compares the weighted original off-test heat residual with the new
ratio coefficient. Only the two attached private words are used. -/
theorem final_unaligned_no_test_actual_comparison {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (zero : W 0 0 = 0)
    (older : ∀ v < z, ∀ a, a + v < D → (v = 0 → 0 < a) →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a)
    (head : wordX P χ.ω.width ≠ 1) (head' : wordX Zs χ.ω.width ≠ 1) :
    let c := χ.ω.width
    let m := f - c - 2
    let U := uS C.left
    let U' := uS C.right
    let R := U' * U⁻¹
    let Δ := ent C.pair.turn.xM (c + z) (N - c) - ent C.pair.turn.xM z N
    ∃ (B : WeakMask m) (k : Fin (m + 1)),
      k.val = z - 1 ∧ B.S = gapS P (c + 1) m ∧ B.P = gapP P (c + 1) m ∧
      let g : Fin (m + 1) → HField := fun q => coeff (q.val + 1) (U * hS)
      let x := B.inverse *ᵥ g
      (Δ = (toep m R *ᵥ x) k -
        ∑ q : Fin (m + 1), B.inverse q.rev k.rev * coeff (q.val + 1) (U' * hS)) ∧
      (wordY P (f - z) = 1 → Δ =
        (∑ q ∈ univ.filter (fun q : Fin (m + 1) => q ≤ k ∧ q ∉ B.P),
          coeff (k.val - q.val) R * ((toep m hS *ᵥ x) q - g q)) - coeff z R) ∧
      ((∀ a < z, wordX P (c + 1 + a) = 1 ∧ wordY P (f - 1 - a) = 1) →
        Δ = -coeff z R ∧ ∀ j, 0 < j → j < z → coeff j R = 0) := by
  classical
  dsimp only
  let c := χ.ω.width
  let w := c - 1
  let m := f - c - 2
  let U := uS C.left
  let U' := uS C.right
  let R := U' * U⁻¹
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  have sp := data.capSpan
  have gr := data.growth
  have pp := data.privateRoom
  have hc := data.headRoom
  have jf := Nat.mul_le_mul_right f (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have cw : 1 + w = c := by dsimp [w]; omega
  obtain ⟨M, M', B, B', k, kv, _, MP, _, MQ, BS, BP, QS, QP, old, response⟩ :=
    final_unaligned_head_actual_rows C data z0 u0 below units zero older
  have no : Fin.last w ∉ M.P := by rw [MP]; simp [gapP, boundaryX, cw, c, head]
  have no' : Fin.last w ∉ M'.P := by rw [MQ]; simp [gapP, boundaryX, cw, c, head']
  obtain ⟨_, _, _, _, _, _, _, turn, _, _, _⟩ :=
    final_unaligned_head_inverse_ports C pitch data z0 M M' B B' MP MQ BS BP QS QP
  obtain ⟨_, _, _, _, _, _, priv, _, _, _⟩ := final_unaligned_head_actual_ports C pitch data
  have testP (q : Fin (m + 1)) : q ∈ B.P ↔ wordX P (c + 1 + q.val) = 1 := by
    have qf := q.isLt
    have h : χ.ω.width + 1 + q.val ≤ span P := by rw [H.span_left]; dsimp [m] at qf; omega
    rw [BP]
    simp [gapP, boundaryX, h, c]
  have testZ (q : Fin (m + 1)) : q ∈ B'.P ↔ wordY P (f - 1 - q.val) = 1 := by
    have qf := q.isLt
    have qc : c + 1 + q.val < f := by dsimp [m] at qf; omega
    have h : χ.ω.width + 1 + q.val ≤ span Zs := by rw [H.span_right]; omega
    have e := (priv (c + 1 + q.val) (by omega) qc).1
    rw [show f + c - (c + 1 + q.val) = f - 1 - q.val by omega] at e
    change wordX Zs (χ.ω.width + 1 + q.val) = _ at e
    rw [QP]
    simp [gapP, boundaryX, h, e]
  refine ⟨B, k, kv, BS, BP, ?_, ?_, ?_⟩
  · rw [response, no_test_defect M M' B B' (constantCoeff_uS_one C.right) k no no' old]
    congr 1
    change (∑ q : Fin (m + 1), B'.inverse k q * coeff (q.val + 1) (U' * hS)) = _
    exact sum_congr rfl fun q _ => by rw [turn]
  · intro t
    have kp : k ∈ B'.P := (testZ k).mpr (by rw [kv, show f - 1 - (z - 1) = f - z by omega]; exact t)
    have e := final_unaligned_no_test_forward M M' B B' (constantCoeff_uS_one C.left)
      (constantCoeff_uS_one C.right) k no no' old kp
    rw [response]
    have kz : k.val + 1 = z := by omega
    dsimp only at e
    rwa [kz] at e
  · intro sat
    have se (q : Fin (m + 1)) (le : q ≤ k) : q ∈ B.P ∧ q ∈ B'.P := by
      have qz : q.val < z := by have := Fin.le_def.mp le; omega
      exact ⟨(testP q).mpr (sat _ qz).1, (testZ q).mpr (sat _ qz).2⟩
    have e := no_test_full_prefix M M' B B' (constantCoeff_uS_one C.left)
      (constantCoeff_uS_one C.right) k no no' old se
    refine ⟨?_, ?_⟩
    · rw [response, e _ le_rfl, show k.val + 1 = z by omega]
    · intro j j0 jz
      let q : Fin (m + 1) := ⟨j - 1, by have := k.isLt; omega⟩
      have l : q < k := Fin.lt_def.mpr (by dsimp [q]; omega)
      have ej := e q l.le
      rw [old q l, sub_self, show q.val + 1 = j by dsimp [q]; omega] at ej
      exact neg_eq_zero.mp ej.symm

/-- The selected first cap cost supplies a genuine inter-grade constraint:
the opposed left unit agrees with the turn of the *same* first cap through
all degrees below `s`. This does not identify the two same-direction units. -/
theorem final_unaligned_no_test_cost_turn_unit {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (u0 : 0 < u) :
    ∀ j < s, uA C.right j = uA (isConnectedSkew_rotate C.left) j := by
  let H := (cap_input C).1
  have s0 : 0 < s := by rwa [data.firstCost]
  have uf := Nat.le_of_dvd u0 data.pitchCost
  have ds := data.capSpan
  have hh := data.coarseHalf
  have js := Nat.mul_le_mul_right f (show τ + 1 ≤ span χ.D by omega)
  rw [Nat.add_mul, Nat.one_mul, ← data.coarseCost] at js
  have f2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.2.1
  have sD : s < D := by omega
  obtain ⟨lag, _, _⟩ := final_cap_input_lag_of_quotient C.left
    (isConnectedSkew_rotate C.right) H.span_left H.span_right s0 sD data.earlierCostZero data.nonzeroCost
  have rt := lag.rotate H.left H.right H.schur
  intro j js
  have e := rt.agree j js
  simpa only [rotate_rotate] using e

private theorem input_agree_of_cost_zero {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    {z : ℕ} (old : ∀ j, 0 < j → j < z → coeff j (uS hA' * (uS hA)⁻¹) = 0) :
    ∀ j < z, uA hA' j = uA hA j := by
  let R := uS hA' * (uS hA)⁻¹
  have R0 : constantCoeff R = 1 := by
    rw [show R = _ from rfl, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_uS_one,
      constantCoeff_uS_one, inv_one, mul_one]
  have dv : PowerSeries.X ^ z ∣ R - 1 := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j jz
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · simp [coeff_zero_eq_constantCoeff_apply, R0]
    · rw [map_sub, PowerSeries.coeff_one, ite_eq_right j0.ne', sub_zero]
      exact old j j0 jz
  have e : (R - 1) * uS hA = uS hA' - uS hA := by
    rw [sub_mul, one_mul, show R = _ from rfl, mul_assoc,
      PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA), mul_one]
  intro j jz
  have h := PowerSeries.X_pow_dvd_iff.mp (dv.mul_right (uS hA)) j jz
  rw [e, map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero] at h
  exact h

private theorem input_equal_at_two_tests {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    {z : ℕ} (za : z < span A) (za' : z < span A')
    (old : ∀ j < z, uA hA' j = uA hA j) (t : wordX A z = 1) (t' : wordX A' z = 1) :
    uA hA' z = uA hA z := by
  let E := uS hA' - uS hA
  have zero (j : ℕ) (jz : j < z) : coeff j E = 0 := by
    simp only [E, map_sub, uS, PowerSeries.coeff_mk, old j jz, sub_self]
  have h0 (j : ℕ) (j1 : j < 1) : coeff j (hS - 1) = 0 := by
    rw [show j = 0 by omega, map_sub, PowerSeries.coeff_zero_one, hS, PowerSeries.coeff_mk]
    simp [hK, hPos]
  have d := coeff_mul_eq_zero_below h0 zero z (by omega)
  have sa : z ∈ boundaryX A := by simp [boundaryX, t, za.le]
  have sa' : z ∈ boundaryX A' := by simp [boundaryX, t', za'.le]
  change coeff z ((hS - 1) * (uS hA' - uS hA)) = 0 at d
  rw [sub_mul, one_mul, map_sub, mul_sub hS, map_sub, coeff_hS_mul_uS, coeff_hS_mul_uS,
    vA_test hA sa za.ne, vA_test hA' sa' za'.ne, sub_self, zero_sub, neg_eq_zero, map_sub,
    uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero] at d
  exact d

/-- In the tested-private-prefix subcase, the true first phase defect is
the same-cap *turn* input difference at `z`, not the cap cost at `s`.
It vanishes when the two head sites at grade `z` are both tests or both
unsupported inputs. Only the first `z` private tests are required, and
there is no equality hypothesis on either private mask. -/
theorem final_unaligned_no_test_tested_phase {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (zero : W 0 0 = 0)
    (older : ∀ v < z, ∀ a, a + v < D → (v = 0 → 0 < a) →
      ent C.pair.turn.xM (a + v) (N - a) = -W v a)
    (head : wordX P χ.ω.width ≠ 1) (head' : wordX Zs χ.ω.width ≠ 1)
    (tested : ∀ a < z, wordX P (χ.ω.width + 1 + a) = 1 ∧ wordY P (f - 1 - a) = 1) :
    let c := χ.ω.width
    let Δ := ent C.pair.turn.xM (c + z) (N - c) - ent C.pair.turn.xM z N
    Δ = uA C.left z - uA (isConnectedSkew_rotate C.left) z ∧
      ((wordX P z = 1 ∧ wordX (rotate P) z = 1) ∨
        (wordY P z ≠ 1 ∧ wordY (rotate P) z ≠ 1) → Δ = 0) := by
  dsimp only
  let hT := isConnectedSkew_rotate C.left
  let H := (cap_input C).1
  obtain ⟨_, _, _, _, _, _, _, result⟩ :=
    final_unaligned_no_test_actual_comparison C pitch data z0 u0 below units zero older head head'
  obtain ⟨defect, prev⟩ := result tested
  have earlier := input_agree_of_cost_zero C.left C.right prev
  have uf := Nat.le_of_dvd u0 data.pitchCost
  have pp := data.privateRoom
  have gr := data.growth
  have ff := data.firstCost
  have z_s : z < s := by omega
  have opposite := final_unaligned_no_test_cost_turn_unit C data u0
  have eo := opposite z z_s
  have old (j : ℕ) (jz : j < z) : uA hT j = uA C.left j :=
    (opposite j (jz.trans z_s)).symm.trans (earlier j jz)
  have read := coeff_ratio_first C.left C.right z0 earlier
  rw [read, eo, neg_sub] at defect
  refine ⟨defect, ?_⟩
  intro seats
  rw [defect, sub_eq_zero]
  symm
  have sp := data.capSpan
  have j2 := (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have Jf := Nat.mul_le_mul_right f j2
  have zp : z < span P := by rw [H.span_left]; omega
  have zt : z < span (rotate P) := by rwa [span_rotate]
  rcases seats with ⟨x, x'⟩ | ⟨y, y'⟩
  · exact input_equal_at_two_tests C.left hT zp zt old x x'
  · have a : uA C.left z = 0 := by
      apply (isInput_uA C.left).support
      simp [boundaryY, y]
    have b : uA hT z = 0 := by
      apply (isInput_uA hT).support
      simp [boundaryY, y']
    rw [a, b]

private theorem diagonal_at_test_after_cut {A : Diagram} {N b : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (b0 : 0 < b) (bN : b < N) (cut : IsCut A (b - 1))
    (test : wordX A b = 1) : kernelEntry hA hN b b = -1 := by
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
        rw [colSol_eq_zero_of_cut hA hN cut (by omega) j (by omega), mul_zero]
      · simp [toep, ji]
    · simp
  have t : i.val ∈ boundaryX A := by simp [i, boundaryX, test, hN, bN.le]
  have e := colSol_test hA hN b i t (by dsimp [i]; omega)
  rw [read, h0, one_mul] at e
  change colSol hA hN b i = coeff b ((rightUnit hA)⁻¹ * PowerSeries.X ^ b) at e
  rw [PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, rightUnit, inv0] at e
  rw [kernelEntry_eq hA hN bN.le bN.le]
  change -((toep N (uS hA)⁻¹ *ᵥ colSol hA hN b) i) = -1
  rw [read, inv0, e, mul_one]

private theorem cuts_along_tests {A : Diagram} {c z : ℕ} (hA : IsConnectedSkew A)
    (cut : IsCut A c) (fit : c + z < span A)
    (tests : ∀ a < z, wordX A (c + 1 + a) = 1) : ∀ a ≤ z, IsCut A (c + a) := by
  intro a az
  induction a with
  | zero => simpa using cut
  | succ a ih =>
    have bef := ih (by omega)
    have t := tests a (by omega)
    rw [show c + 1 + a = c + a + 1 by omega] at t
    have ba : c + a + 1 < span A := by omega
    have p := (closedWord_wordX_wordY hA).height_pos (c + a + 1) ba
    change 0 < heightB A (c + a + 1) at p
    rw [heightB_succ, bef.2, t] at p
    have h := ((closedWord_wordX_wordY hA).binary_le ba.le).2
    have one : wordY A (c + a + 1) = 1 := by rcases h with h | h <;> omega
    refine ⟨ba, ?_⟩
    rw [← Nat.add_assoc, heightB_succ, bef.2, one, t, sub_self, add_zero]

private theorem chart_head_cut {A : Diagram} {χ : Chart} {f : ℕ}
    (chart : χ.IsProperLegal) (real : χ.IsChartOf A) (pitch : χ.period = f) :
    IsCut A χ.ω.width := by
  obtain ⟨spanA, j2, f2, cf⟩ := chart_numbers chart real pitch
  have jf := Nat.mul_le_mul_right f j2
  refine ⟨by omega, ?_⟩
  obtain ⟨t, ht⟩ := real
  change A = translate t (χ.ω.compose χ.D) at ht
  have hcom := chart.2.2.2.isConnectedSkew_compose chart.1
  have hs := span_compose_nat chart.2.2.2 pitch chart.1
  have hw : χ.ω.width ≤ span (χ.ω.compose χ.D) := by omega
  rw [ht, heightB_translate hcom t hw]
  simpa only [Nat.zero_mul, zero_add, heightB_zero] using
    heightB_compose_head chart.2.2.2 pitch f2 chart.1 (j := 0) (by omega)

/-- Independent constraint on the tested positive-grade subcase: its
consecutive private tests give a genuine zero interval in the earlier
leading profile. Its actual reflected interval on the same cap gives
the second zero interval, so the least period exceeds `2*z+1`. -/
theorem final_unaligned_no_test_tested_leading_bound {F G P Zs : Diagram} {N D n u r z s f τ : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) {χ χ' : Chart} {W : ℕ → ℕ → HField}
    (data : UnalignedStationaryFit C χ χ' W n u r z s f τ) (z0 : 0 < z) (u0 : 0 < u)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (zero : W 0 0 = 0) (lead : 1 < listPeriod (W 0))
    (age : ∀ b, 0 < b → b < D → ent C.pair.turn.xM b (N - b) = -W 0 b)
    (tested : ∀ a < z, wordX P (χ.ω.width + 1 + a) = 1 ∧ wordY P (f - 1 - a) = 1) :
    let d := listPeriod (W 0)
    (∀ j ≤ z, W 0 j = 0) ∧ 2 * z + 1 < d := by
  dsimp only
  let c := χ.ω.width
  let H : Coequal P Zs D := Induction.CapRead.capPair C
  have sp := data.capSpan
  have pp := data.privateRoom
  have gr := data.growth
  have hc := data.headRoom
  have fU := Nat.le_of_dvd u0 data.pitchCost
  have z_s : z < s := by rw [data.firstCost]; omega
  have jf := Nat.mul_le_mul_right f (chart_numbers data.legalLeft data.leftChart data.pitch).2.1
  have cutP := chart_head_cut data.legalLeft data.leftChart data.pitch
  let ψ := χ'.rotate
  have legal : ψ.IsProperLegal := data.legalRight.rotate
  have real : ψ.IsChartOf Zs := by
    simpa only [rotate_rotate] using TwoRoots.chart_rotate data.legalRight data.rightChart
  have ψf : ψ.period = f := by
    change χ'.ω.rotate.period = (f : ℤ)
    rw [MarkedInner.period_rotate, data.sameInner]
    exact data.pitch
  have ψw : ψ.ω.width = c := by
    change χ'.ω.rotate.width = χ.ω.width
    rw [MarkedInner.width_rotate, data.sameInner]
  have cutZ := chart_head_cut legal real ψf
  rw [ψw] at cutZ
  obtain ⟨_, _, _, _, _, _, priv, _, _, _⟩ := final_unaligned_head_actual_ports C pitch data
  have zp (a : ℕ) (az : a < z) : wordX Zs (c + 1 + a) = 1 := by
    have e := (priv (c + 1 + a) (by omega) (by omega)).1
    rw [show f + c - (c + 1 + a) = f - 1 - a by omega] at e
    exact e.trans (tested a az).2
  have pc := cuts_along_tests C.left cutP (show c + z < span P by rw [H.span_left]; omega)
    (fun a az => (tested a az).1)
  have zc := cuts_along_tests C.right cutZ (show c + z < span Zs by rw [H.span_right]; omega) zp
  let d := listPeriod (W 0)
  have dwidth : d ∣ c := (period_dvd_periodLCM _ z0).trans data.earlierWidth
  have dD : d ∣ D := sp ▸ dvd_add (dvd_mul_of_dvd_right data.leadPitch _) dwidth
  have capAge (b : ℕ) (b0 : 0 < b) (bD : b < D) : ent H.xM b (D - b) = -W 0 b := by
    have eq := final_large_lag_opposite_entry C (s := s) (i := b) (v := b)
      bD bD.le (by omega) below units
    exact eq.trans (age b b0 bD)
  have small (j : ℕ) (jz : j ≤ z) : W 0 j = 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · exact zero
    · let b := c + j
      have b0 : 0 < b := by dsimp [b]; omega
      have bD : b < D := by dsimp [b]; omega
      have e : c + 1 + (j - 1) = b := by dsimp [b]; omega
      have ce : c + (j - 1) = b - 1 := by dsimp [b]; omega
      have a := diagonal_at_test_after_cut C.left H.span_left b0 bD
        (ce ▸ pc (j - 1) (by omega)) (e ▸ (tested (j - 1) (by omega)).1)
      have b' := diagonal_at_test_after_cut C.right H.span_right b0 bD
        (ce ▸ zc (j - 1) (by omega)) (e ▸ zp (j - 1) (by omega))
      have DC : ent H.xM b (D - b) = 0 := by
        unfold kernelEntry at a b'
        have bi : b < D + 1 := by omega
        have bj : D - b < D + 1 := by omega
        rw [ent_of_lt _ bi bj] at a b'
        rw [ent_of_lt _ bi bj, Coequal.xM, Matrix.sub_apply, a, b', sub_self]
      have eq := capAge b b0 bD
      rw [DC] at eq
      rw [← periodic_of_dvd (listPeriod_periodic (W 0)) dwidth j, add_comm j c]
      exact neg_eq_zero.mp eq.symm
  have reflected (j : ℕ) (j0 : 0 < j) (jd : j < d) : W 0 j = -W 0 (d - j) := by
    have dc : d ≤ c := Nat.le_of_dvd (by omega) dwidth
    have jD : j < D := by omega
    have cj := capAge j j0 jD
    have cr := capAge (D - j) (by omega) (by omega)
    rw [show D - (D - j) = j by omega] at cr
    have e := H.ent_skew j (D - j)
    rw [cj, cr, neg_neg] at e
    have per := periodic_of_dvd (listPeriod_periodic (W 0)) (Nat.dvd_sub dD (dvd_refl d)) (d - j)
    rw [show d - j + (D - d) = D - j by omega] at per
    rw [per] at e
    linear_combination -e
  have impossible (vanish : ∀ j < d, W 0 j = 0) : False := by
    have all (b : ℕ) : W 0 b = 0 := by
      have md := Nat.mod_lt b (show 0 < d by exact Nat.zero_lt_of_lt lead)
      have e := periodic_mul (listPeriod_periodic (W 0)) (b / d) (b % d)
      change W 0 (b % d + b / d * d) = W 0 (b % d) at e
      rw [Nat.mul_comm (b / d) d, Nat.mod_add_div, vanish _ md] at e
      exact e
    exact (Nat.not_dvd_of_pos_of_lt (by decide) lead)
      (listPeriod_dvd (W 0) (s := 1) fun b => by rw [all, all])
  refine ⟨small, ?_⟩
  change 2 * z + 1 < d
  by_contra ne
  apply impossible
  intro j jd
  by_cases jz : j ≤ z
  · exact small j jz
  · rw [reflected j (by omega) jd, small (d - j) (by omega), neg_zero]

end SkewExistenceAyb.CyclicPass
