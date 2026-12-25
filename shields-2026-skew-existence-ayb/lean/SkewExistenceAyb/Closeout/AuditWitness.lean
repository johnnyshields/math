/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Instance
import SkewExistenceAyb.Layers.StoppedWitness
import SkewExistenceAyb.Slab.ShortSlab
import SkewExistenceAyb.Closeout.StoppedLemma
import SkewExistenceAyb.Prefix.Witness
import SkewExistenceAyb.Grids.TrueStrip

/-!
# Instances of hypothesis sets

One instance each for the hypotheses of `lem:stopped-power` as composed, of the step
`eq:homogeneous-average`, and of `lem:short-slab`.  They show that the hypotheses are
consistent; in each the conclusion is weak on the instance, as its docstring says.
-/

open private x2 from SkewExistenceAyb.FullDiagonal.Instance

namespace SkewExistenceAyb.Closeout

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Layers
open PowerSeries (coeff)

/-! ### `lem:stopped-power` -/

private theorem input_of {A : Diagram} (hA : IsConnectedSkew A) (n : ℕ) (X' Y' : Finset ℕ)
    (hs : span A = n) (hX : boundaryX A = X') (hY : boundaryY A = Y') (q : ℕ → HField)
    (head : q 0 = 1) (supp : ∀ k, k ∉ Y' → q k = 0)
    (test : ∀ k ∈ X', k ≠ n → heat q k = 0) : uA hA = q :=
  (eq_uA hA ⟨hY ▸ supp, head, hX ▸ hs ▸ test⟩).symm

/-- The hypotheses of `stopped_power_lemma` hold together, at `D = a = 1`, `w = s = e = 0`, for
the vertical tromino and the tromino with two cells in its second row.  Here `s = 0`, so the
range of vanishing rows is empty. -/
theorem stopped_power_instance :
    ∃ (F G : Diagram) (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (D a w s e : ℕ)
      (ℓ : ℕ+) (B : HField) (T : PowerSeries HField),
      (ℓ : ℕ) = a + w ∧ B ≠ 0 ∧ coeff 0 T = 1 ∧ s < D ∧ (∀ k < D, uA hG k = uA hF k) ∧
      (∀ k < a, coeff k (qS hF ℓ) = 0) ∧ (∀ k < a, coeff k (qS hG ℓ - qS hF ℓ) = 0) ∧
      (∀ i ≤ s, coeff (a + i) (qS hG ℓ - qS hF ℓ) = B * coeff i T) ∧ s ≤ e ∧ w ≤ e ∧
      e < D + w ∧ a + e < span F ∧ a + e < span G ∧ heightB F (a - 1) = 1 ∧
      heightB F (a + e) = 1 ∧ ∑ i ∈ range (w + 1), gain F G (a + i) = 1 ∧
      (∀ i, w < i → i ≤ e → (a + i ∈ boundaryY F ↔ a + i ∈ boundaryY G) ∧
        (a + i ∈ boundaryX F ↔ a + i ∈ boundaryX G)) := by
  have hF := StoppedWitness.conn_col3
  have hG := StoppedWitness.conn_hook
  have hK0 : hK 0 = 1 := by simp [hK]
  have uF : uA hF = fun k => if k = 0 then 1 else if k = 1 then -hK 1
      else if k = 2 then hK 1 * hK 1 - hK 2 else 0 := by
    refine input_of hF 3 {1, 2, 3} {0, 1, 2} (by decide) (by decide) (by decide) _ rfl
      (fun k hk => ?_) (fun k hk h3 => ?_)
    · simp only [mem_insert, mem_singleton, not_or] at hk
      simp [hk.1, hk.2.1, hk.2.2]
    · simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · simp [heat, sum_range_succ, hK0]
      · simp [heat, sum_range_succ, hK0]
        ring
      · exact absurd rfl h3
  have uG : uA hG = fun k => if k = 0 then 1 else if k = 2 then -hK 2 else 0 := by
    refine input_of hG 3 {2, 3} {0, 2} (by decide) (by decide) (by decide) _ rfl
      (fun k hk => ?_) (fun k hk h3 => ?_)
    · simp only [mem_insert, mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
    · simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [heat, sum_range_succ, hK0]
      · exact absurd rfl h3
  have c0 : ∀ {A : Diagram} (hA : IsConnectedSkew A),
      PowerSeries.constantCoeff (uS hA)⁻¹ = 1 := fun hA => by
    rw [PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS,
      PowerSeries.coeff_mk, uA_zero, inv_one]
  have d0 : ∀ {A : Diagram} (hA : IsConnectedSkew A), coeff 0 (dS 1 (uS hA)) = 0 := fun hA => by
    simp only [dS, uS, PowerSeries.coeff_mk, uA_zero, dh_one]
  have q0 : ∀ {A : Diagram} (hA : IsConnectedSkew A), coeff 0 (qS hA 1) = 0 := fun hA => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, qS, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (dS 1 (uS hA)), d0, zero_mul]
  have q1 : ∀ {A : Diagram} (hA : IsConnectedSkew A), coeff 1 (qS hA 1) = dh 1 (uA hA 1) :=
    fun hA => by
      have d1 : coeff 1 (dS 1 (uS hA)) = dh 1 (uA hA 1) := by
        simp only [dS, uS, PowerSeries.coeff_mk]
      rw [qS, PowerSeries.coeff_mul, show antidiagonal 1 = {((0 : ℕ), 1), (1, 0)} by decide,
        sum_pair (by decide), d0, zero_mul, zero_add, d1,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, c0, mul_one]
  have lead : coeff 1 (qS hG 1 - qS hF 1) = 1 := by
    rw [map_sub, q1, q1, uF, uG]
    simp [dh_neg, dh_zero, dh_hK]
  refine ⟨_, _, hF, hG, 1, 1, 0, 0, 0, 1, 1, 1, rfl, one_ne_zero, by simp, by omega,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun i hi => ?_, le_rfl, le_rfl, by omega,
    by decide, by decide, ?_, ?_, by decide, fun i h1 h2 => by omega⟩
  · obtain rfl : k = 0 := by omega
    rw [uA_zero, uA_zero]
  · obtain rfl : k = 0 := by omega
    exact q0 hF
  · obtain rfl : k = 0 := by omega
    rw [map_sub, q0, q0, sub_zero]
  · obtain rfl : i = 0 := by omega
    rw [add_zero, lead, one_mul, PowerSeries.coeff_one, ite_eq_left rfl]
  · unfold heightB wordHeight
    decide
  · unfold heightB wordHeight
    decide

/-! ### `eq:homogeneous-average` -/

/-- The hypotheses of `Top.TopLists.measured_period` hold together, on the list instance of
`FullDiagonal/Instance.lean` with `p = q = 6`, `E = 3`, `u = 3`, `v = 1`, `a = 9`, `j = 1`.  The
list `y 1` of the instance is zero, so the conclusion is `0 = 0` there. -/
theorem measured_period_instance :
    ∃ (N p d H q : ℤ) (G : ℤ → ℚ) (x y : ℕ → ℤ → ℚ) (E : ℤ) (u v : ℕ) (a j : ℤ),
      Top.TopLists N p d H q G x y ∧ q = p ∧ 0 < E ∧ d ∣ E ∧ E ∣ p ∧ E < p ∧
      (∀ e ∈ Top.countedExponents x N p q, E ∣ e) ∧ 0 < v ∧ (v : ℤ) < E ∧ (u : ℤ) + v < p ∧
      x u a ≠ 0 ∧ E ∣ a ∧ H < a ∧ a < N - p ∧ a + p ≤ N + H - (u + v) ∧ ¬E ∣ j ∧
      ¬E ∣ H - v - j ∧ 0 ≤ j ∧ j + (a + u) ≤ N + H - v := by
  have T := FullDiagonal.topLists_instance_principal
  have x39 : ∀ (u : ℕ) (i : ℤ), 0 < u → (u : ℤ) < 6 → x2 u i ≠ 0 →
      u = 3 ∧ (i = 9 ∨ i = 30) := by
    intro u i u0 _ h
    unfold x2 at h
    rw [ite_eq_right (by omega)] at h
    split_ifs at h with h1 h2 h3
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h3⟩
    all_goals exact absurd rfl h
  refine ⟨_, _, _, _, _, _, _, _, 3, 3, 1, 9, 1, T, rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rintro e ⟨u, i, u0, u6, hx, -, he⟩
    obtain ⟨rfl, h⟩ := x39 u i u0 u6 hx
    rcases h with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
  · norm_num [x2]

/-! ### `lem:short-slab` -/

/-- The hypotheses of `Slab.short_slab` hold together for two equal windows, with `b = d = 1`
and no corner.  The conclusion is trivial on this instance. -/
theorem short_slab_instance :
    ∃ (N n b d c e φ : ℕ) (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = N)
      (_ : NeZero b) (Q : ℕ → ZMod b → HField) (w : Slab.Window hA hN 0 n),
      Slab.SlabLists b d c e Q ∧ Slab.CommonUnits hA hA n ∧ Slab.CornersOnly w w c d φ ∧
      (∀ x : Slab.Corner n c d φ, 0 < φ + x.1.val ∧ φ + x.1.val < b) ∧
      Slab.SlabStep b d c e Q b ∧
      (∀ D D', Slab.SlabStep b d c e Q D → Slab.IsSucc c e Q D D' →
        Slab.RowEquations (ι := {x : Slab.Corner n c d φ // D ∣ φ + x.1.val}) c e D D' Q
          (fun x => φ + x.1.1.val) (fun x => Slab.cornerResp w w c x.1.1.val)) := by
  have hF := StoppedWitness.conn_col3
  have no : Slab.Corner 3 3 1 0 → False := fun x => by have := x.2.2; omega
  refine ⟨3, 3, 1, 1, 3, 0, 0, _, hF, (by decide : span StoppedWitness.col3 = 3), ⟨one_ne_zero⟩,
    fun _ _ => 0, ⟨le_rfl, Slab.sep_zero _ _, fun y x _ hx => by have := x.isLt; omega⟩,
    ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_, fun x => (no x).elim, .base, fun D D' _ _ => ?_⟩
  · refine ⟨one_pos, dvd_rfl, one_pos, fun _ => by simp, fun _ _ _ _ _ => by simp, fun _ => rfl,
      fun _ _ => one_dvd _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro i j _ h
    exact absurd (by rw [sub_self]; rfl) h
  · exact ⟨fun x => (no x.1).elim, fun x => (no x.1).elim, fun x => (no x.1).elim⟩

/-! ### `eq:proper-block`, `eq:proper-period` -/

/-- A coequal pair with `[X]` lower triangular and a matched item of width `5`: the hypotheses of
`Matched.proper_block` and `Matched.proper_period`, with `i = j = 1`, `v = 0`. -/
theorem proper_block_instance :
    ∃ (N a l : ℕ) (F G D D' : Diagram) (h : Coequal F G N)
      (_ : Matched (D := D) (D' := D') h a l), h.Lower ∧ 1 < l := by
  have r := AlignmentWitness.leadingCycle.reach
  obtain ⟨D', M, -⟩ := AlignmentWitness.coequal.reach_match_item r AlignmentWitness.itemOf
    AlignmentWitness.positive (by omega)
  exact ⟨11, 4, 5, _, _, _, D', _, M, fun i j hij hj => r.entry (by omega) hj, by omega⟩

/-! ### `lem:primitive-graph` -/

/-- A turned arrow of divisor one: the hypotheses of `PrimitiveGraphStatement N` on the pair hold
for the tromino with two cells in its second row, at every `N ≥ 6`.  `OrientedBelow N`, the
induction hypothesis of the statement, is not part of this instance. -/
theorem primitive_arrow_instance :
    ∃ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      cellSchur A = cellSchur B ∧ ¬IsTranslate A B ∧ Grids.gridDivisor hA hB = 1 ∧
        2 * span A = 6 := by
  have hA := StoppedWitness.conn_hook
  have hB := isConnectedSkew_rotate hA
  have hK0 : hK 0 = 1 := by simp [hK]
  have uF : uA hA = fun k => if k = 0 then 1 else if k = 2 then -hK 2 else 0 := by
    refine input_of hA 3 {2, 3} {0, 2} (by decide) (by decide) (by decide) _ rfl
      (fun k hk => ?_) (fun k hk h3 => ?_)
    · simp only [mem_insert, mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
    · simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [heat, sum_range_succ, hK0]
      · exact absurd rfl h3
  have uG : uA hB = fun k => if k = 0 then 1 else if k = 1 then -hK 1 else 0 := by
    refine input_of hB 3 {1, 3} {0, 1} (by decide) (by decide) (by decide) _ rfl
      (fun k hk => ?_) (fun k hk h3 => ?_)
    · simp only [mem_insert, mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
    · simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [heat, sum_range_succ, hK0]
      · exact absurd rfl h3
  have ne : hK 1 ≠ 0 := fun h => by
    have : dh 1 (hK 1) = 1 := by rw [dh_hK]; norm_num
    rw [h, dh_zero] at this
    exact zero_ne_one this
  have first : coeff 1 (Grids.ratio hA hB) = -hK 1 := by
    have c0 : PowerSeries.constantCoeff (PowerSeries.mk (uA hA))⁻¹ = 1 := by
      rw [PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_mk, uA_zero, inv_one]
    have inv1 : coeff 1 (PowerSeries.mk (uA hA))⁻¹ = 0 := by
      have h := congrArg (coeff 1) (PowerSeries.mul_inv_cancel (PowerSeries.mk (uA hA))
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, uA_zero]
            exact one_ne_zero))
      rw [PowerSeries.coeff_mul, show antidiagonal 1 = {((0 : ℕ), 1), (1, 0)} by decide,
        sum_pair (by decide), PowerSeries.coeff_mk, PowerSeries.coeff_mk, uA_zero, one_mul,
        show uA hA 1 = 0 by rw [uF]; simp, zero_mul, add_zero, PowerSeries.coeff_one] at h
      simpa using h
    rw [Grids.ratio, PowerSeries.coeff_mul, show antidiagonal 1 = {((0 : ℕ), 1), (1, 0)} by decide,
      sum_pair (by decide), PowerSeries.coeff_mk, PowerSeries.coeff_mk, inv1, mul_zero,
      zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, c0, mul_one, uG]
    simp
  have sp : span StoppedWitness.hook = 3 := by decide
  refine ⟨_, _, hA, hB, (cellSchur_rotate _).symm, fun h => ?_, ?_, by rw [sp]⟩
  · have := congrFun (Grids.uA_of_isTranslate hA hB h) 1
    rw [uF, uG] at this
    exact ne (by simpa using this)
  · unfold Grids.gridDivisor
    refine Nat.dvd_one.1 (gcd_dvd (mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, ?_⟩))
    rw [first]
    exact neg_ne_zero.2 ne

end SkewExistenceAyb.Closeout
