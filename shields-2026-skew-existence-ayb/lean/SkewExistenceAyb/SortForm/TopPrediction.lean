/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.SortOperator
import SkewExistenceAyb.SortForm.DirectedSort

/-!
# The two deformed top predictions, and `eq:inverse-sort`

`subsec:reverse-sort`.  `D`, `E` are the sorted words of a coequal pair `A → B`.  The deformed
source `x` solves the proper equations of `D` with the generic heat, except that at a position
emptied by the sort it is `ε` times its value at the partner position.

* `top_prediction`: for any such `x`, the top value `(H x)[N]` is `V_{D^*}[N]` plus the pairing of
  the values of `x` outside the support of `D` with the second signal of the turned word.
* `deformed_transport`: the deformed source is carried to a solution of the perturbed equations of
  `E` with the same top value.
* `inverse_sort`: `eq:inverse-sort`.

**Differs from the paper's route.**  The two top predictions are compared before differentiating:
they are equal as elements of `ℚ(h_1, h_2, …)`, each of the form `V_{D^*}[N] + ε Σ`, so the factor
`ε` is cancelled and the value at `ε = 0` taken.  No derivation is used.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

theorem uA_span_le {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : span A ≤ k) :
    uA hA k = 0 := by
  refine (isInput_uA hA).support k fun m => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp m
  have le := mem_range.mp h1
  have e : k = span A := by omega
  rw [e, wordY_span hA] at h2
  exact zero_ne_one h2

/-- **The top prediction.**  Let `x` have head one, vanish from the span on and satisfy the proper
tests of `D` for the generic heat.  Then `(H x)[N]` is `V_{D^*}[N]` plus the sum of
`x[k] V_{D^*}[N - k]` over the positions `0 < k < N` outside the support of `D`. -/
theorem top_prediction {D : Diagram} (hD : IsConnectedSkew D) {N : ℕ} (sD : span D = N)
    {x : ℕ → HField} (head : x 0 = 1) (top : ∀ k, N ≤ k → x k = 0)
    (test : ∀ k < N, bit D .X k = 0 → coeff k (heatSeries * mk x) = 0) :
    coeff N (heatSeries * mk x) = signal (isConnectedSkew_rotate hD) .X N
      + ∑ k ∈ range N, if 0 < k ∧ bit D .Y k = 0 then
          x k * signal (isConnectedSkew_rotate hD) .X (N - k) else 0 := by
  have hD' := isConnectedSkew_rotate hD
  have sD' : span (rotate D) = N := span_rotate.trans sD
  have N0 : 0 < N := sD ▸ (closedWord_wordX_wordY hD).pos
  set U' : HField⟦X⟧ := mk (signal hD' .Y) with hU'
  set V' : HField⟦X⟧ := mk (signal hD' .X) with hV'
  have VU : V' = heatSeries * U' := mk_vA_eq hD'
  have swap : coeff N (mk x * V') = coeff N ((heatSeries * mk x) * U') := by
    rw [VU]
    congr 1
    ring
  have pair : ∀ F G : HField⟦X⟧,
      coeff N (F * G) = ∑ k ∈ range (N + 1), coeff k F * coeff (N - k) G := fun F G => by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have rY : ∀ k ≤ N, bit (rotate D) .Y (N - k) = 1 - bit D .X k := fun k hk => by
    rw [bit_rotate hD (by omega), sD, Nat.sub_sub_self hk]
    rfl
  have rX : ∀ k ≤ N, bit (rotate D) .X (N - k) = 1 - bit D .Y k := fun k hk => by
    rw [bit_rotate hD (by omega), sD, Nat.sub_sub_self hk]
    rfl
  -- the right side has one term, at `N`
  have right : coeff N ((heatSeries * mk x) * U') = coeff N (heatSeries * mk x) := by
    rw [pair, sum_range_succ, sum_eq_zero, zero_add, Nat.sub_self]
    · rw [hU', coeff_mk, signal_zero, mul_one]
    intro k hk
    rw [mem_range] at hk
    rcases bit_binary hD .X (k := k) (by omega) with h | h
    · rw [test k hk h, zero_mul]
    · have z : bit (rotate D) .Y (N - k) = 0 := by rw [rY k hk.le, h, sub_self]
      have k0 : 0 < N - k := by omega
      have : signal hD' .Y (N - k) = 0 := by
        rcases (show N - k < N ∨ k = 0 by omega) with h1 | h1
        · exact signal_eq_zero_of_bit hD' (sD'.symm ▸ h1) z
        · subst h1
          exact uA_span_le hD' (sD'.trans_le (by omega))
      rw [hU', coeff_mk, this, mul_zero]
  have left : coeff N (mk x * V') = signal hD' .X N
      + ∑ k ∈ range N, if 0 < k ∧ bit D .Y k = 0 then x k * signal hD' .X (N - k) else 0 := by
    rw [pair, sum_range_succ, coeff_mk, top N le_rfl, zero_mul, add_zero]
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero N0.ne'
    rw [sum_range_succ', sum_range_succ', add_comm]
    congr 1
    · rw [coeff_mk, head, one_mul, Nat.sub_zero, hV', coeff_mk]
    rw [ite_eq_right (show ¬(0 < 0 ∧ bit D .Y 0 = 0) by omega), add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [coeff_mk, hV', coeff_mk]
    rcases bit_binary hD .Y (k := k + 1) (by omega) with h | h
    · rw [ite_eq_left ⟨Nat.succ_pos k, h⟩]
    · rw [ite_eq_right (show ¬(0 < k + 1 ∧ bit D .Y (k + 1) = 0) by omega)]
      have z : bit (rotate D) .X (M + 1 - (k + 1)) = 0 := by
        rw [rX (k + 1) (by omega), h, sub_self]
      rw [signal_eq_zero_of_bit hD' (by omega) z, mul_zero]
  rw [← left, swap, right]

/-- An input bit at or beyond the right cap is zero. -/
theorem bitY_of_span_le {A : Diagram} {k : ℕ} (pos : 0 < span A) (hk : span A ≤ k) :
    bit A .Y k = 0 := by
  change wordY A k = 0
  simp [wordY, show k ≠ 0 by omega, not_lt_of_ge hk]

/-- The deformation preserves the top value also when an unmatched target receiver is zero.
The substitution still multiplies that (zero) signal by the parameter; no donor is read there. -/
theorem deformed_transport_on_horizons {A B D E : Diagram}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hE : IsConnectedSkew E) (co : cellSchur A = cellSchur B)
    {N p r₁ r₂ e : ℕ} (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (paired : ∀ t, p * (t + e) + r₂ < N → p * t + r₁ < N)
    (zeroB : ∀ k < N, k % p = r₁ → N ≤ (k / p + e) * p + r₂ → bit B .Y k = 0)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
      else bit B .Y k)
    {ε : HField} (ε0 : ε ≠ 0)
    (zind : ∃ z : Fin (N - 1) ⊕ Unit → HField, AlgebraicIndependent ℚ z ∧
      (∀ i : Fin (N - 1), z (.inl i) = hK (i.1 + 1)) ∧ z (.inr ()) = ε)
    {x : ℕ → HField} (x0 : x 0 = 1) (xtop : ∀ k, N ≤ k → x k = 0)
    (xsup : ∀ k, 0 < k → k < N → bit D .Y k = 0 →
      x k = if k % p = r₁ ∧ bit A .Y k = 1 ∧ bit A .Y ((k / p + e) * p + r₂) = 0 then
        ε * x ((k / p + e) * p + r₂) else 0)
    (xtest : ∀ k < N, bit D .X k = 0 → coeff k (heatSeries * mk x) = 0) :
    ∃ x' : ℕ → HField, IsDeformed hK E
        (fun k => if k % p = r₁ ∧ bit B .Y k = 1 ∧ bit B .Y ((k / p + e) * p + r₂) = 0 then
          ε else 0)
        (fun _ => 0) (fun k => (k / p + e) * p + r₂) (fun _ => 0) x' ∧
      coeff N (heatSeries * mk x') = coeff N (heatSeries * mk x) := by
  classical
  have p0 : 0 < p := by omega
  have N0 : 0 < N := sA ▸ (closedWord_wordX_wordY hA).pos
  have sB : span B = N := (coequal_invariants hA hB co).1.symm.trans sA
  -- the two partner positions
  set I : ℕ → ℕ := fun k => (k / p - e) * p + r₁ with hI
  set J : ℕ → ℕ := fun k => (k / p + e) * p + r₂ with hJ
  have res : ∀ m r, r < p → (m * p + r) % p = r ∧ (m * p + r) / p = m := by
    intro m r hr
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ p0, Nat.div_eq_of_lt hr, Nat.zero_add]
  have back : ∀ k r, k % p = r → k / p * p + r = k := fun k r h => h ▸ Nat.div_add_mod' k p
  have Ilt : ∀ k, k < N → k % p = r₂ → e ≤ k / p → I k < N := by
    intro k hk hr he
    have h1 := paired (k / p - e)
      (by rw [Nat.sub_add_cancel he, Nat.mul_comm, back k r₂ hr]; exact hk)
    rwa [Nat.mul_comm] at h1
  have IJ : ∀ k, k % p = r₁ → I (J k) = k := fun k hr => by
    simp only [hI, hJ, (res (k / p + e) r₂ r₂p).2, Nat.add_sub_cancel]
    exact back k r₁ hr
  have JI : ∀ k, e ≤ k / p → k % p = r₂ → J (I k) = k := fun k he hr => by
    simp only [hI, hJ, (res (k / p - e) r₁ r₁p).2, Nat.sub_add_cancel he]
    exact back k r₂ hr
  have tJ : ∀ k, J k % p = r₂ ∧ e ≤ J k / p := fun k => by
    refine ⟨(res (k / p + e) r₂ r₂p).1, ?_⟩
    have h := (res (k / p + e) r₂ r₂p).2
    exact le_of_le_of_eq (Nat.le_add_left _ _) h.symm
  have sI : ∀ k, I k % p = r₁ := fun k => (res (k / p - e) r₁ r₁p).1
  -- the deformed source and its second signal
  set s : Label → ℕ → HField := fun l k =>
    match l with
    | .Y => x k
    | .X => if k < N then coeff k (heatSeries * mk x) else 0 with hs
  have sY : ∀ k, s .Y k = x k := fun _ => rfl
  have sX : ∀ k, s .X k = if k < N then coeff k (heatSeries * mk x) else 0 := fun _ => rfl
  set a : Label → ℕ → HField := fun l k =>
    if k < N ∧ l = .Y ∧ k % p = r₁ then s .Y k / ε
    else if k < N ∧ l = .Y ∧ k % p = r₂ ∧ e ≤ k / p then s .Y k - s .Y (I k) / ε
    else s l k with ha
  have aX : ∀ k, a .X k = s .X k := fun k => by simp [ha]
  have a1 : ∀ k < N, k % p = r₁ → a .Y k = s .Y k / ε := fun k hk hr => by
    simp only [ha, hk, hr, and_self, ↓reduceIte]
  have a2 : ∀ k < N, k % p = r₂ ∧ e ≤ k / p → a .Y k = s .Y k - s .Y (I k) / ε := fun k hk hr => by
    have : ¬k % p = r₁ := fun h => ne (h.symm.trans hr.1)
    simp only [ha]
    rw [ite_eq_right fun h => this h.2.2, ite_eq_left ⟨hk, trivial, hr⟩]
  have ao : ∀ l k, ¬(l = .Y ∧ (k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p)) → a l k = s l k :=
    fun l k h => by
    simp only [ha]
    rw [ite_eq_right fun h1 => h ⟨h1.2.1, .inl h1.2.2⟩,
      ite_eq_right fun h2 => h ⟨h2.2.1, .inr h2.2.2⟩]
  have stop : ∀ l k, N ≤ k → s l k = 0 := fun l k hk => by
    cases l
    · rw [sX, ite_eq_right (show ¬k < N by omega)]
    · exact xtop k hk
  have s1 : ∀ k < N, k % p = r₁ → s .Y k = ε * a .Y k := fun k hk hr => by
    rw [a1 k hk hr, mul_div_cancel₀ _ ε0]
  have s2 : ∀ k < N, k % p = r₂ ∧ e ≤ k / p → s .Y k = a .Y k + a .Y (I k) := fun k hk hr => by
    rw [a2 k hk hr, a1 (I k) (Ilt k hk hr.1 hr.2) (sI k), sub_add_cancel]
  have zres : ¬(0 % p = r₁ ∨ 0 % p = r₂ ∧ e ≤ 0 / p) := by
    rw [Nat.zero_mod]
    omega
  have heat0 : coeff 0 (heatSeries * mk x) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_mk, x0, mul_one, heatSeries,
      constantCoeff_mk]
    simp [hK, hPos]
  have ahead : ∀ l, a l 0 = 1 := fun l => by
    rw [ao l 0 fun h => zres h.2]
    cases l
    · rw [sX, ite_eq_left N0, heat0]
    · exact x0
  have atop : ∀ l k, N ≤ k → a l k = 0 := fun l k hk => by
    have n1 : ¬k < N := by omega
    simp only [ha, n1, false_and, ↓reduceIte]
    exact stop l k hk
  -- a position empty in `D` and not emptied by the sort carries nothing
  have xzero : ∀ k, 0 < k → k < N → bit D .Y k = 0 →
      ¬(k % p = r₁ ∧ bit A .Y k = 1 ∧ bit A .Y (J k) = 0) → x k = 0 := fun k k0 hk h n => by
    rw [xsup k k0 hk h, ite_eq_right n]
  have asup : ∀ l, ∀ k < N, bit A l k = 0 → a l k = 0 := by
    intro l k hk h
    have k0 : 0 < k := by
      refine Nat.pos_of_ne_zero fun c => ?_
      rw [c, bit_zero] at h
      exact one_ne_zero h
    cases l
    · rw [aX, sX, ite_eq_left hk]
      exact xtest k hk ((DX k hk.le).trans h)
    by_cases hr1 : k % p = r₁
    · have : bit D .Y k = 0 := by
        rw [DY k hk.le, ite_eq_left ⟨hk, hr1⟩, h]
        change min 0 (bit A .Y (J k)) = 0
        by_cases hj : J k < N
        · have := bit_binary hA .Y (sA.symm ▸ hj.le)
          omega
        · rw [bitY_of_span_le (sA.symm ▸ N0) (sA.symm ▸ Nat.le_of_not_gt hj), min_self]
      rw [a1 k hk hr1, sY, xzero k k0 hk this fun c => zero_ne_one (h.symm.trans c.2.1),
        zero_div]
    by_cases hr2 : k % p = r₂ ∧ e ≤ k / p
    · have Ik := Ilt k hk hr2.1 hr2.2
      have Ir : I k % p = r₁ := sI k
      have JIk := JI k hr2.2 hr2.1
      have Ik0 : 0 < I k := by
        refine Nat.pos_of_ne_zero fun c => ?_
        rw [c, Nat.zero_mod] at Ir
        omega
      have DI : bit D .Y (I k) = 0 := by
        rw [DY _ Ik.le, ite_eq_left ⟨Ik, Ir⟩]
        change min (bit A .Y (I k)) (bit A .Y (J (I k))) = 0
        rw [JIk, h]
        have := bit_binary hA .Y (k := I k) (by omega)
        omega
      rcases bit_binary hA .Y (k := I k) (by omega) with y | y
      · have z : x (I k) = 0 :=
          xzero _ Ik0 Ik DI fun c => zero_ne_one (y.symm.trans c.2.1)
        have Dk : bit D .Y k = 0 := by
          rw [DY k hk.le, ite_eq_right fun c => hr1 c.2, ite_eq_left ⟨hk, hr2⟩]
          change max (bit A .Y (I k)) (bit A .Y k) = 0
          rw [y, h, max_self]
        rw [a2 k hk hr2, sY, sY, z, zero_div, sub_zero,
          xzero k k0 hk Dk fun c => hr1 c.1]
      · have z : x (I k) = ε * x k := by
          have := xsup _ Ik0 Ik DI
          rw [ite_eq_left ⟨Ir, y, by change bit A .Y (J (I k)) = 0; rw [JIk, h]⟩] at this
          change x (I k) = ε * x (J (I k)) at this
          rwa [JIk] at this
        rw [a2 k hk hr2, sY, sY, z, mul_div_cancel_left₀ _ ε0, sub_self]
    · have Dk : bit D .Y k = 0 := by
        rw [DY k hk.le, ite_eq_right fun c => hr1 c.2, ite_eq_right fun c => hr2 c.2, h]
      rw [ao .Y k fun c => c.2.elim hr1 hr2, sY, xzero k k0 hk Dk fun c => hr1 c.1]
  -- the data are independent
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos A => a .Y j.1) (fun j : outPos A => a .X j.1)) := by
    set y : (inPos A ⊕ outPos A) ⊕ Unit → HField :=
      Sum.elim (Sum.elim (fun j : inPos A => a .Y j.1) (fun j : outPos A => a .X j.1))
        (fun _ => ε) with hy
    set R0 := Algebra.adjoin ℚ (Set.range y) with hR0
    have εR : ε ∈ R0 := Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩
    have aR : ∀ l k, a l k ∈ R0 := by
      intro l k
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · rw [ahead]
        exact one_mem _
      by_cases hk : k < N
      swap
      · rw [atop l k (by omega)]
        exact zero_mem _
      rcases bit_binary hA l (k := k) (by omega) with h | h
      · rw [asup l k hk h]
        exact zero_mem _
      cases l
      · have mem : k ∈ outPos A := by
          refine mem_sdiff.2 ⟨mem_Ioo.2 ⟨k0, by omega⟩, fun m => ?_⟩
          have := (mem_filter.1 m).2
          simp only [bit, SkewRestorationClock.Words.support] at h
          omega
        exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr ⟨k, mem⟩), rfl⟩
      · have mem : k ∈ inPos A := by
          refine mem_erase.2 ⟨k0.ne', mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩⟩
          simpa [bit, SkewRestorationClock.Words.support] using h
        exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl ⟨k, mem⟩), rfl⟩
    have sR : ∀ l, ∀ k < N, s l k ∈ R0 := by
      intro l k hk
      by_cases hY : l = .Y ∧ (k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p)
      · obtain ⟨rfl, hr | hr⟩ := hY
        · rw [s1 k hk hr]
          exact mul_mem εR (aR _ _)
        · rw [s2 k hk hr]
          exact add_mem (aR _ _) (aR _ _)
      · rw [← ao l k hY]
        exact aR _ _
    have letter : ∀ k < N, hK k ∈ R0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases Nat.eq_zero_or_pos k with rfl | k0
        · rw [show hK 0 = 1 by simp [hK, hPos]]
          exact one_mem _
        have eq : s .X k = hK k + ∑ j ∈ range k, hK (k - (j + 1)) * x (j + 1) := by
          rw [sX, ite_eq_left hk, mul_comm, coeff_mul,
            Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', add_comm]
          simp only [coeff_mk, heatSeries, Nat.sub_zero]
          rw [x0, one_mul]
          congr 1
          exact sum_congr rfl fun j _ => mul_comm _ _
        rw [show hK k = s .X k - ∑ j ∈ range k, hK (k - (j + 1)) * x (j + 1) by rw [eq]; ring]
        refine sub_mem (sR .X k hk) (sum_mem fun j hj => ?_)
        rw [mem_range] at hj
        exact mul_mem (ih _ (by omega) (by omega)) (sR .Y (j + 1) (by omega))
    obtain ⟨z, zi, zl, ze⟩ := zind
    have zmem : ∀ i, z i ∈ R0 := by
      rintro (i | ⟨⟩)
      · rw [zl]
        exact letter _ (by omega)
      · rw [ze]
        exact εR
    have card : Fintype.card ((inPos A ⊕ outPos A) ⊕ Unit)
        ≤ Fintype.card (Fin (N - 1) ⊕ Unit) := by
      simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
        card_inPos_add_outPos hA, sA, le_refl]
    exact (algebraicIndependent_of_mem_adjoin y _ zi zmem card).comp Sum.inl Sum.inl_injective
  -- the ratio of `A → B` specialized at the data
  obtain ⟨R, R00, zeros, carry⟩ := exists_specialized_ratio hA hB co a ahead
    (fun l k hk => atop l k (sA ▸ hk)) (fun l k hk h => asup l k (sA ▸ hk) h) ind
  set w : Label → ℕ → HField := fun l k => coeff k (R * mk (a l)) with hw
  have wz : ∀ l k, k ≤ N → bit B l k = 0 → w l k = 0 := fun l k hk h =>
    carry l k (sA.symm ▸ hk) h
  have Rgrid : ∀ m ≤ N, ¬p ∣ m → coeff m R = 0 := fun m hm h =>
    (zeros m (sA.symm ▸ hm)).2 (grid m hm h)
  -- the ratio commutes with the substitution
  set v : ℕ → HField := fun k => coeff k (R * mk (s .Y)) with hv
  have conv : ∀ (g : ℕ → HField) k,
      coeff k (R * mk g) = ∑ x ∈ antidiagonal k, coeff x.1 R * g x.2 := fun g k => by
    rw [coeff_mul]
    simp only [coeff_mk]
  -- a shift by a multiple of `p` keeps the residue
  have shift : ∀ k m, m ≤ k → p ∣ m → (k - m) % p = k % p ∧ (k - m) / p * p + m = k / p * p := by
    intro k m hm ⟨u, hu⟩
    have e : k - m + p * u = k := by omega
    have h1 : (k - m) % p = k % p := by
      conv_rhs => rw [← e, Nat.add_mul_mod_self_left]
    have h2 : k / p = (k - m) / p + u := by
      conv_lhs => rw [← e, Nat.add_mul_div_left _ _ p0]
    refine ⟨h1, ?_⟩
    rw [h2, add_mul, hu, Nat.mul_comm p u]
  have v1 : ∀ k < N, k % p = r₁ → v k = ε * w .Y k := by
    intro k hk hr
    simp only [hv, hw, conv, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hd : p ∣ x.1
    swap
    · rw [Rgrid _ (by omega) hd]
      ring
    have e : x.2 = k - x.1 := by omega
    have := (shift k x.1 (by omega) hd).1
    rw [s1 x.2 (by omega) (by rw [e, this, hr])]
    ring
  have v2 : ∀ k < N, k % p = r₂ ∧ e ≤ k / p → v k = w .Y k + w .Y (I k) := by
    intro k hk hr
    have Ik := Ilt k hk hr.1 hr.2
    have split : v k = w .Y k + ∑ x ∈ antidiagonal k,
        coeff x.1 R * (if x.2 % p = r₂ ∧ e ≤ x.2 / p then a .Y (I x.2) else 0) := by
      simp only [hv, hw, conv, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      split_ifs with t
      · rw [s2 x.2 (by omega) t, mul_add]
      · by_cases hd : p ∣ x.1
        swap
        · rw [Rgrid _ (by omega) hd]
          ring
        have e' : x.2 = k - x.1 := by omega
        have := (shift k x.1 (by omega) hd).1
        have n1 : ¬x.2 % p = r₁ := fun h => ne (h.symm.trans (by rw [e', this, hr.1]))
        rw [mul_zero, add_zero, ao .Y x.2 fun h' => h'.2.elim n1 t]
    rw [split]
    congr 1
    simp only [hw, conv]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    -- the multiples of `p` up to `k` with a partner are those up to `I k`
    have range_iff : ∀ m, p ∣ m →
        (m ≤ k ∧ ((k - m) % p = r₂ ∧ e ≤ (k - m) / p) ↔ m ≤ I k) := by
      intro m ⟨u, hu⟩
      have key : ∀ A r, r < p → (p * u ≤ A * p + r ↔ u ≤ A) := by
        intro A r hr'
        constructor
        · intro h
          by_contra hc'
          have : p * (A + 1) ≤ p * u := Nat.mul_le_mul_left p (by omega)
          rw [mul_add, mul_one, Nat.mul_comm p A] at this
          omega
        · intro h
          have : p * u ≤ p * A := Nat.mul_le_mul_left p h
          rw [Nat.mul_comm p A] at this
          omega
      have h2 := key (k / p) r₂ r₂p
      rw [back k r₂ hr.1] at h2
      have h3 := key (k / p - e) r₁ r₁p
      rw [show m ≤ I k ↔ u ≤ k / p - e by rw [hu]; exact h3, hu, h2]
      have he := hr.2
      constructor
      · rintro ⟨h1, -, h4⟩
        have h5 := (shift k (p * u) (h2.2 h1) (dvd_mul_right p u)).2
        have h6 : (k - p * u) / p + u = k / p := by
          refine Nat.eq_of_mul_eq_mul_right p0 ?_
          rw [add_mul, Nat.mul_comm u]
          exact h5
        omega
      · intro h1
        have uk : u ≤ k / p := by omega
        have h5 := shift k (p * u) (h2.2 uk) (dvd_mul_right p u)
        have h6 : (k - p * u) / p + u = k / p := by
          refine Nat.eq_of_mul_eq_mul_right p0 ?_
          rw [add_mul, Nat.mul_comm u]
          exact h5.2
        exact ⟨uk, h5.1.trans hr.1, by omega⟩
    have left : ∑ m ∈ range (k + 1), coeff m R
          * (if (k - m) % p = r₂ ∧ e ≤ (k - m) / p then a .Y (I (k - m)) else 0)
        = ∑ m ∈ (range (k + 1)).filter (fun m => p ∣ m ∧ m ≤ I k), coeff m R * a .Y (I k - m) := by
      rw [sum_filter]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      by_cases hd : p ∣ m
      swap
      · rw [Rgrid m (by omega) hd, zero_mul,
          ite_eq_right (show ¬(p ∣ m ∧ m ≤ I k) from fun h => hd h.1)]
      have iff := range_iff m hd
      by_cases hm' : m ≤ I k
      swap
      · rw [ite_eq_right (show ¬(p ∣ m ∧ m ≤ I k) from fun h => hm' h.2),
          ite_eq_right fun h => hm' (iff.1 ⟨by omega, h⟩), mul_zero]
      have t := iff.2 hm'
      rw [ite_eq_left t.2, ite_eq_left (show p ∣ m ∧ m ≤ I k from ⟨hd, hm'⟩)]
      congr 2
      have h1 := (shift k m t.1 hd).2
      have h2 : (k - m) / p * p + m = k / p * p := h1
      have h3 : e * p ≤ (k - m) / p * p := Nat.mul_le_mul_right p t.2.2
      have h4 : e * p ≤ k / p * p := Nat.mul_le_mul_right p hr.2
      simp only [hI, Nat.sub_mul]
      omega
    have right : ∑ m ∈ range (I k + 1), coeff m R * a .Y (I k - m)
        = ∑ m ∈ (range (k + 1)).filter (fun m => p ∣ m ∧ m ≤ I k), coeff m R * a .Y (I k - m) := by
      rw [show (range (k + 1)).filter (fun m => p ∣ m ∧ m ≤ I k)
          = (range (I k + 1)).filter (p ∣ ·) by
        ext m
        simp only [mem_filter, mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨-, h1, h2⟩
          exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨((range_iff m h2).2 h1).1, h2, h1⟩]
      rw [sum_filter_of_ne]
      intro m hm h
      rw [mem_range] at hm
      by_contra hd
      exact h (by rw [Rgrid m (by omega) hd, zero_mul])
    rw [left, right]
  have vo : ∀ k ≤ N, ¬(k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p) → v k = w .Y k := by
    intro k hk h
    simp only [hv, hw, conv]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hd : p ∣ x.1
    swap
    · rw [Rgrid _ (by omega) hd]
      ring
    have e' : x.2 = k - x.1 := by omega
    have := shift k x.1 (by omega) hd
    rw [ao .Y x.2 fun h' => h ?_]
    rcases h'.2 with h1 | h1
    · exact .inl (by rw [← this.1, ← e']; exact h1)
    · refine .inr ⟨by rw [← this.1, ← e']; exact h1.1, h1.2.trans ?_⟩
      rw [e']
      exact Nat.div_le_div_right (Nat.sub_le _ _)
  have vN : v N = 0 := by
    rw [vo N le_rfl (by omega)]
    refine wz .Y N le_rfl ?_
    rw [← sB]
    exact bit_span hB .Y
  have v0 : v 0 = 1 := by
    have : s .Y 0 = 1 := by
      rw [← ao .Y 0 fun h => zres h.2]
      exact ahead .Y
    rw [hv]
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, R00, one_mul, constantCoeff_mk, this]
  have xw : ∀ k, coeff k (R * mk (s .X)) = w .X k := fun k => by
    simp only [hw, show a .X = s .X from funext aX]
  set w' : ℕ → HField := fun k => if k < N then v k else 0 with hw'
  have vw' : ∀ j ≤ N, w' j = v j := fun j hj => by
    rcases hj.lt_or_eq with h | rfl
    · simp only [hw', ite_eq_left h]
    · simp only [hw', lt_irrefl, ↓reduceIte, vN]
  have prod : ∀ k ≤ N, coeff k (heatSeries * mk w') = coeff k (R * (heatSeries * mk (s .Y))) := by
    intro k hk
    rw [mul_left_comm]
    refine coeff_mul_congr _ fun j hj => ?_
    rw [coeff_mk, vw' j (by omega)]
  have near : ∀ k < N, coeff k (R * (heatSeries * mk (s .Y))) = coeff k (R * mk (s .X)) := by
    intro k hk
    refine coeff_mul_congr _ fun j hj => ?_
    rw [coeff_mk, sX, ite_eq_left (by omega)]
  refine ⟨w', ?_, ?_⟩
  swap
  · have low : ∀ m < N, coeff m (heatSeries * mk x - mk (s .X)) = 0 := fun m hm => by
      rw [map_sub, coeff_mk, sX, ite_eq_left hm, sub_self]
    have h1 := coeff_mul_of_vanishing (G := R) low
    rw [mul_sub, map_sub, R00, one_mul, map_sub, coeff_mk, sX, ite_eq_right (lt_irrefl N),
      sub_zero, xw] at h1
    have z : w .X N = 0 := by
      refine wz .X N le_rfl ?_
      rw [← sB]
      exact bit_span hB .X
    rw [z, sub_zero] at h1
    rw [prod N le_rfl, ← h1]
  refine ⟨by simp only [hw', N0, ↓reduceIte, v0], fun k hk => ?_, fun k k0 hk hm => ?_,
    fun k hk hkN => ?_⟩
  · simp only [hw', ite_eq_right (show ¬k < N by omega)]
  · rw [sE] at hk
    have hb : bit E .Y k = 0 := by
      refine (bit_binary hE .Y (k := k) (by omega)).resolve_right fun h1 => hm ?_
      refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
      simpa [bit, SkewRestorationClock.Words.support] using h1
    change w' k = (if k % p = r₁ ∧ bit B .Y k = 1 ∧ bit B .Y (J k) = 0 then ε else 0) * w' (J k)
    simp only [hw', hk, ↓reduceIte]
    by_cases hr1 : k % p = r₁
    · by_cases Jk : J k < N
      swap
      · have z := zeroB k hk hr1 (Nat.le_of_not_gt Jk)
        rw [v1 k hk hr1, wz .Y k hk.le z, ite_eq_right (fun h => zero_ne_one (z.symm.trans h.2.1)),
          mul_zero, zero_mul]
      have Jr : J k % p = r₂ ∧ e ≤ J k / p := tJ k
      have bk := bit_binary hB .Y (k := k) (by omega)
      have bJ := bit_binary hB .Y (k := J k) (by omega)
      rw [EY k hk.le, ite_eq_left ⟨hk, hr1⟩] at hb
      change min (bit B .Y k) (bit B .Y (J k)) = 0 at hb
      rw [v1 k hk hr1]
      split_ifs with hl
      · have z : w .Y (J k) = 0 := wz .Y _ Jk.le hl.2.2
        rw [v2 _ Jk Jr, IJ k hr1, z, zero_add]
      · have : bit B .Y k = 0 := by
          rcases bk with h1 | h1
          · exact h1
          rcases bJ with h2 | h2
          · exact absurd ⟨hr1, h1, h2⟩ hl
          omega
        rw [wz .Y k hk.le this, mul_zero, zero_mul]
    rw [ite_eq_right fun h' => hr1 h'.1, zero_mul]
    by_cases hr2 : k % p = r₂ ∧ e ≤ k / p
    · have Ik := Ilt k hk hr2.1 hr2.2
      have bk := bit_binary hB .Y (k := k) (by omega)
      have bI := bit_binary hB .Y (k := I k) (by omega)
      rw [EY k hk.le, ite_eq_right fun h' => hr1 h'.2, ite_eq_left ⟨hk, hr2⟩] at hb
      change max (bit B .Y (I k)) (bit B .Y k) = 0 at hb
      rw [v2 k hk hr2, wz .Y k hk.le (by omega), wz .Y _ Ik.le (by omega), add_zero]
    · have no : ¬(k % p = r₁ ∨ k % p = r₂ ∧ e ≤ k / p) := fun h' => h'.elim hr1 hr2
      rw [vo k hk.le no]
      refine wz .Y k hk.le ?_
      rwa [EY k hk.le, ite_eq_right fun h' => hr1 h'.2, ite_eq_right fun h' => hr2 h'.2] at hb
  · rw [sE] at hkN
    have kN : k < N := by
      have := mem_range.1 (mem_filter.1 hk).1
      omega
    have bE : bit E .X k = 0 := by
      have := (mem_filter.1 hk).2
      simp only [bit, SkewRestorationClock.Words.support]
      omega
    rw [zero_mul]
    have eq : ∑ j ∈ range (k + 1), hK (k - j) * w' j = coeff k (heatSeries * mk w') := by
      rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun j _ => ?_
      rw [coeff_mk, heatSeries, coeff_mk, mul_comm]
    rw [eq, prod k kN.le, near k kN, xw]
    exact wz .X k kN.le (by rw [← EX k kN.le]; exact bE)

/-- The deformed source is carried to the deformed target on fully paired horizons. -/
theorem deformed_transport {A B D E : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hE : IsConnectedSkew E) (co : cellSchur A = cellSchur B)
    {N p r₁ r₂ e : ℕ} (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * t + r₁ < N ↔ p * (t + e) + r₂ < N)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit A .Y ((k / p - e) * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y ((k / p + e) * p + r₂))
      else if k < N ∧ k % p = r₂ ∧ e ≤ k / p then
        max (bit B .Y ((k / p - e) * p + r₁)) (bit B .Y k)
      else bit B .Y k)
    {ε : HField} (ε0 : ε ≠ 0)
    (zind : ∃ z : Fin (N - 1) ⊕ Unit → HField, AlgebraicIndependent ℚ z ∧
      (∀ i : Fin (N - 1), z (.inl i) = hK (i.1 + 1)) ∧ z (.inr ()) = ε)
    {x : ℕ → HField} (x0 : x 0 = 1) (xtop : ∀ k, N ≤ k → x k = 0)
    (xsup : ∀ k, 0 < k → k < N → bit D .Y k = 0 →
      x k = if k % p = r₁ ∧ bit A .Y k = 1 ∧ bit A .Y ((k / p + e) * p + r₂) = 0 then
        ε * x ((k / p + e) * p + r₂) else 0)
    (xtest : ∀ k < N, bit D .X k = 0 → coeff k (heatSeries * mk x) = 0) :
    ∃ x' : ℕ → HField, IsDeformed hK E
        (fun k => if k % p = r₁ ∧ bit B .Y k = 1 ∧ bit B .Y ((k / p + e) * p + r₂) = 0 then
          ε else 0)
        (fun _ => 0) (fun k => (k / p + e) * p + r₂) (fun _ => 0) x' ∧
      coeff N (heatSeries * mk x') = coeff N (heatSeries * mk x) := by
  refine deformed_transport_on_horizons hA hB hE co sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂
    (fun t => (same t).mpr) (fun k hk kr no => ?_) grid DX EX DY EY ε0 zind x0 xtop xsup xtest
  have back : k / p * p + r₁ = k := kr ▸ Nat.div_add_mod' k p
  have fit := (same (k / p)).mp (by rwa [mul_comm, back])
  rw [mul_comm] at fit
  exact (not_le_of_gt fit no).elim

/-- The letters below the span and the parameter `h_{N+1}` are independent. -/
theorem letters_parameter_independent {N : ℕ} (N0 : 0 < N) :
    ∃ z : Fin (N - 1) ⊕ Unit → HField, AlgebraicIndependent ℚ z ∧
      (∀ i : Fin (N - 1), z (.inl i) = hK (i.1 + 1)) ∧ z (.inr ()) = hK (N + 1) := by
  let pos : Fin (N - 1) ⊕ Unit → ℕ+ := Sum.elim (fun i => (i.1 + 1).toPNat')
    (fun _ => (N + 1).toPNat')
  have val : ∀ n : ℕ, ((n + 1).toPNat' : ℕ) = n + 1 := fun n => by simp
  have posinj : Function.Injective pos := by
    rintro (i | i) (j | j) h <;> have h' := congrArg (fun q : ℕ+ => (q : ℕ)) h <;>
      simp only [pos, Sum.elim_inl, Sum.elim_inr, val] at h'
    · rw [Fin.ext (by omega : i.1 = j.1)]
    · omega
    · omega
    · rfl
  have letter : ∀ k, 0 < k →
      algebraMap Lambda HField (MvPolynomial.X k.toPNat') = hK k := fun k k0 => by
    rw [hK, hPos, dite_eq_left k0]
    congr 2
    apply PNat.eq
    simp [k0]
  exact ⟨fun i => algebraMap Lambda HField (MvPolynomial.X (pos i)),
    ((MvPolynomial.algebraicIndependent_X ℕ+ ℚ).comp pos posinj).map'
      (f := IsScalarTower.toAlgHom ℚ Lambda HField) (IsFractionRing.injective Lambda HField),
    fun i => letter _ (Nat.succ_pos _), letter _ (Nat.succ_pos _)⟩

end SkewExistenceAyb.PhaseCoords.SortForm
