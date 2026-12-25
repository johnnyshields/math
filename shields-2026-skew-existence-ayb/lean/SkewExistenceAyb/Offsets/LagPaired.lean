/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagMeasured

/-!
# `eq:paired-lag-error`: replacing lists by cycles at `H = t`

At `H = t` a list differs from its cycle at `k` by `eq:paired-lag-error`, with
`x = n - t - k - a - v` the mirrored active position.  The differences cancel in the equation at
`2n + a + t + s`: one at a time where all three positions are nonzero, and in pairs, by the
involution `(α, v) ↦ (a + v, α - a)`, where one position is the literal zero.

* `PairedError`: `eq:paired-lag-error` and the identities of `Y'` that the argument uses.
* `cyclic_of_paired`: the equation holds with the cycles.
-/

namespace SkewExistenceAyb.Offsets

open Finset

variable {K : Type*} [Field K]

/-- The inputs at `H = t`.  `lead` is the old leading list `a_x`, `c` the lag coefficient `C_t`,
and `Y (n - i) (i + t + α)` is `T^α_i`. -/
structure PairedError (b n t s : ℕ) (a : ℤ) (c : K) (lead : ℤ → K) (Y : ℤ → ℤ → K)
    (W F : ℕ → ℤ → K) : Prop where
  /-- The old leading list is odd about `(n - t) / 2`. -/
  lead_odd : ∀ x, lead (n - t - x) = -lead x
  /-- Its active positions are on `b`, beyond the costs. -/
  active : ∀ x, lead x ≠ 0 → (b : ℤ) ∣ x ∧ (s : ℤ) < x
  /-- The literal zero is taken as the value of the cycle. -/
  at_zero : ∀ v ≤ s, W v 0 = F v 0
  grade_zero : ∀ z, Admitted b n a z → W 0 z = F 0 z
  nonpositive : ∀ v ≤ s, a + v ≤ 0 → ∀ z, Admitted b n a z → W v z = F v z
  /-- `eq:paired-lag-error`, at the reflected position. -/
  error : ∀ v ≤ s, 0 < v → 0 < a + v → ∀ z, Admitted b n a z → z ≠ 0 →
    W v z - F v z = lead (n - t - z - a - v)
      * Y (n - (n - t - z - a - v)) (n - t - z - a - v + t + (a + v).toNat) / c
  /-- The test at `(x, n - p, n - q)`: two nonzero positions. -/
  pair : ∀ α ≤ s, ∀ x, lead x ≠ 0 → ∀ p q, Admitted b n a p → Admitted b n a q → p ≠ 0 →
    q ≠ 0 → p + q = x - α → Y (n - p) (p + t + α) + Y (n - q) (q + t + α) = 0
  /-- One position zero, `α ≤ a`. -/
  low : ∀ α ≤ s, (α : ℤ) ≤ a → ∀ x, lead x ≠ 0 → Admitted b n a (x - α) → x - α ≠ 0 →
    Y (n - 0) (0 + t + α) + Y (n - (x - α)) (x - α + t + α) = 0
  /-- One position zero, `a < α`: the permitted cap. -/
  high : ∀ α ≤ s, a < (α : ℤ) → ∀ x, lead x ≠ 0 → Admitted b n a (x - α) → x - α ≠ 0 →
    Y (n - 0) (0 + t + α) = 0 ∧
      Y (n - (x - α)) (x - α + t + α) = -Y (n - (n - t - x)) (n - t - x + t + α)

namespace PairedError

variable {b n t s : ℕ} {a : ℤ} {c : K} {lead : ℤ → K} {Y : ℤ → ℤ → K} {W F : ℕ → ℤ → K}

/-- A difference at an admitted position comes with an active mirrored position. -/
theorem source (h : PairedError b n t s a c lead Y W F) {α : ℕ} (αs : α ≤ s) {z : ℤ}
    (az : Admitted b n a z) (ne : W (s - α) z - F (s - α) z ≠ 0) :
    z ≠ 0 ∧ α < s ∧ (α : ℤ) < s + a ∧ lead (n - t - z - a - s + α) ≠ 0 ∧
      W (s - α) z - F (s - α) z = lead (n - t - z - a - s + α)
        * Y (n - (n - t - z - a - s + α))
            (n - t - z - a - s + α + t + (a + s - α).toNat) / c := by
  have cast : ((s - α : ℕ) : ℤ) = s - α := Nat.cast_sub αs
  have z0 : z ≠ 0 := fun e => ne (by rw [e, h.at_zero _ (Nat.sub_le _ _), sub_self])
  have αlt : α < s := lt_of_le_of_ne αs fun e => ne (by
    rw [e, Nat.sub_self, h.grade_zero z az, sub_self])
  have pos : 0 < a + ((s - α : ℕ) : ℤ) := by
    by_contra c'
    exact ne (by rw [h.nonpositive _ (Nat.sub_le _ _) (by omega) z az, sub_self])
  have e := h.error (s - α) (Nat.sub_le _ _) (by omega) pos z az z0
  rw [show (n : ℤ) - t - z - a - ((s - α : ℕ) : ℤ) = n - t - z - a - s + α by
    rw [cast]; ring, show a + ((s - α : ℕ) : ℤ) = a + s - α by rw [cast]; ring] at e
  refine ⟨z0, αlt, by omega, fun c' => ne ?_, e⟩
  rw [e, c', zero_mul, zero_div]

/-- The differences of a triple with one position zero cancel. -/
theorem zero_case (h : PairedError b n t s a c lead Y W F) {j k : ℤ}
    (aj : Admitted b n a j) (ak : Admitted b n a k) (j0 : j ≠ 0) (k0 : k ≠ 0)
    (sum : j + k = (n : ℤ) - a - t - s) :
    ∑ α ∈ range (s + 1),
      ((Y (n - 0) (0 + t + α) + Y (n - j) (j + t + α)) * (W (s - α) k - F (s - α) k)
        + (Y (n - k) (k + t + α) + Y (n - 0) (0 + t + α)) * (W (s - α) j - F (s - α) j))
      = 0 := by
  set T : ℕ → ℤ → K := fun α i => Y (n - i) (i + t + α) with hT
  set e : ℕ → ℤ → K := fun α z => W (s - α) z - F (s - α) z with he
  change ∑ α ∈ range (s + 1),
    ((T α 0 + T α j) * e α k + (T α k + T α 0) * e α j) = 0
  set S := (range (s + 1)).filter fun α : ℕ =>
    0 < α ∧ a < (α : ℤ) ∧ α < s ∧ (α : ℤ) < s + a with hS
  -- the term of the cost `α`
  have term : ∀ α ∈ range (s + 1),
      (T α 0 + T α j) * e α k + (T α k + T α 0) * e α j
        = if α ∈ S then T α j * e α k + T α k * e α j else 0 := by
    intro α hα
    have αs : α ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hα)
    -- a nonzero difference at one of the two positions
    have one : ∀ u w : ℤ, Admitted b n a u → Admitted b n a w → w ≠ 0 →
        u + w = (n : ℤ) - a - t - s → e α u ≠ 0 →
        (T α 0 + T α w) * e α u = (if a < (α : ℤ) then T α w * e α u else 0) ∧
          (a < (α : ℤ) → α ∈ S ∧ T α 0 = 0) := by
      intro u w au aw w0 uw ne
      obtain ⟨u0, αlt, αsa, ln, -⟩ := h.source αs au ne
      have wx : (n : ℤ) - t - u - a - s + α - α = w := by omega
      by_cases low : (α : ℤ) ≤ a
      · have z := h.low α αs low _ ln (by rw [wx]; exact aw) (by rw [wx]; exact w0)
        rw [wx] at z
        refine ⟨?_, fun c' => absurd c' (by omega)⟩
        rw [ite_eq_right (by omega)]
        rw [show T α 0 + T α w = 0 from z, zero_mul]
      · have z := (h.high α αs (by omega) _ ln (by rw [wx]; exact aw) (by rw [wx]; exact w0)).1
        have T0 : T α 0 = 0 := z
        refine ⟨by rw [ite_eq_left (by omega), T0, zero_add], fun _ => ⟨?_, T0⟩⟩
        have α0 : 0 < α := Nat.pos_of_ne_zero fun c' => by
          have b1 := (h.active _ ln).1
          rw [show (n : ℤ) - t - u - a - s + α = w by subst c'; push_cast at wx ⊢; omega] at b1
          rcases aw.2.2 with off | zero
          · exact off b1
          · exact w0 zero
        exact mem_filter.2 ⟨hα, α0, by omega, αlt, αsa⟩
    have A := fun ne => one k j ak aj j0 (by omega) ne
    have B := fun ne => one j k aj ak k0 sum ne
    by_cases αS : α ∈ S
    · rw [ite_eq_left αS]
      have aα : a < (α : ℤ) := (mem_filter.1 αS).2.2.1
      have E1 : (T α 0 + T α j) * e α k = T α j * e α k := by
        by_cases z : e α k = 0
        · rw [z, mul_zero, mul_zero]
        rw [(A z).1, ite_eq_left aα]
      have E2 : (T α 0 + T α k) * e α j = T α k * e α j := by
        by_cases z : e α j = 0
        · rw [z, mul_zero, mul_zero]
        rw [(B z).1, ite_eq_left aα]
      rw [add_comm (T α k), E1, E2]
    · rw [ite_eq_right αS]
      have E1 : (T α 0 + T α j) * e α k = 0 := by
        by_cases z : e α k = 0
        · rw [z, mul_zero]
        rw [(A z).1, ite_eq_right fun c' => αS ((A z).2 c').1]
      have E2 : (T α 0 + T α k) * e α j = 0 := by
        by_cases z : e α j = 0
        · rw [z, mul_zero]
        rw [(B z).1, ite_eq_right fun c' => αS ((B z).2 c').1]
      rw [add_comm (T α k), E1, E2, add_zero]
  rw [sum_congr rfl term, sum_ite_mem, inter_eq_right.2 (filter_subset _ _), sum_add_distrib]
  -- the involution `(α, v) ↦ (a + v, α - a)`
  have mem : ∀ α ∈ S, (s + a - α).toNat ∈ S ∧ (((s + a - α).toNat : ℕ) : ℤ) = s + a - α := by
    intro α hα
    obtain ⟨-, α0, aα, αlt, αsa⟩ := mem_filter.1 hα
    have cast : (((s + a - α).toNat : ℕ) : ℤ) = s + a - α := Int.toNat_of_nonneg (by omega)
    exact ⟨mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega, by omega, by omega⟩, cast⟩
  have twice : ∀ α ∈ S, (s + a - ((s + a - α).toNat : ℕ) : ℤ).toNat = α := by
    intro α hα
    rw [(mem α hα).2]
    omega
  have swap : ∑ α ∈ S, T α j * e α k
      = ∑ α ∈ S, T (s + a - α).toNat j * e (s + a - α).toNat k :=
    sum_nbij' (fun α : ℕ => (s + a - α).toNat) (fun α : ℕ => (s + a - α).toNat)
      (fun α hα => (mem α hα).1) (fun α hα => (mem α hα).1) twice twice
      (fun α hα => by rw [twice α hα])
  rw [swap, ← sum_add_distrib]
  refine sum_eq_zero fun α hα => ?_
  obtain ⟨-, α0, aα, αlt, αsa⟩ := mem_filter.1 hα
  obtain ⟨mem', cast⟩ := mem α hα
  set β := (s + a - α).toNat with hβ
  have βs : β ≤ s := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 mem').1)
  set x : ℤ := n - t - j - a - s + α with hx
  have x1 : (n : ℤ) - t - k - a - s + β = n - t - x := by omega
  have xk : x - α = k := by omega
  have xj : (n : ℤ) - t - x - β = j := by omega
  by_cases ln : lead x = 0
  · have z1 : e α j = 0 := by
      by_contra ne
      exact (h.source αlt.le aj ne).2.2.2.1 ln
    have z2 : e β k = 0 := by
      by_contra ne
      refine (h.source βs ak ne).2.2.2.1 ?_
      rw [x1, h.lead_odd, ln, neg_zero]
    rw [z1, z2, mul_zero, mul_zero, add_zero]
  have ln' : lead (n - t - x) ≠ 0 := by rw [h.lead_odd]; exact neg_ne_zero.2 ln
  -- the two differences
  have V1 : e α j = lead x * T β x / c := by
    by_cases z : e α j = 0
    swap
    · have := (h.source αlt.le aj z).2.2.2.2
      rw [show (a + s - α).toNat = β by omega] at this
      exact this
    have := h.error (s - α) (Nat.sub_le _ _) (by omega) (by omega) j aj j0
    rw [show (n : ℤ) - t - j - a - ((s - α : ℕ) : ℤ) = x by omega,
      show (a + ((s - α : ℕ) : ℤ)).toNat = β by omega] at this
    exact this
  have V2 : e β k = lead (n - t - x) * T α (n - t - x) / c := by
    have := h.error (s - β) (Nat.sub_le _ _) (by omega) (by omega) k ak k0
    rw [show (n : ℤ) - t - k - a - ((s - β : ℕ) : ℤ) = n - t - x by omega,
      show (a + ((s - β : ℕ) : ℤ)).toNat = α by omega] at this
    exact this
  -- the two caps
  have H1 := (h.high α αlt.le aα x ln (by rw [xk]; exact ak) (by rw [xk]; exact k0)).2
  have H2 := (h.high β βs (by omega) _ ln' (by rw [xj]; exact aj) (by rw [xj]; exact j0)).2
  rw [xk] at H1
  rw [xj, show (n : ℤ) - t - (n - t - x) = x by ring] at H2
  have H1' : T α k = -T α (n - t - x) := H1
  have H2' : T β j = -T β x := H2
  rw [V1, V2, H1', H2', h.lead_odd]
  ring

end PairedError

/-- **Replacement by cycles at `H = t`** (`eq:paired-lag-error`). -/
theorem cyclic_of_paired {b n t s : ℕ} {a : ℤ} {c : K} {lead : ℤ → K} {Y : ℤ → ℤ → K}
    {W F : ℕ → ℤ → K} (h : PairedError b n t s a c lead Y W F) {i j k : ℤ}
    (hi : Admitted b n a i) (hj : Admitted b n a j) (hk : Admitted b n a k)
    (sum : i + j + k = (n : ℤ) - a - t - s)
    (eq : cyclicSum Y W n t s i j k = 0) : cyclicSum Y F n t s i j k = 0 := by
  set T : ℕ → ℤ → K := fun α i => Y (n - i) (i + t + α) with hT
  set e : ℕ → ℤ → K := fun α z => W (s - α) z - F (s - α) z with he
  have diff : cyclicSum Y W n t s i j k - cyclicSum Y F n t s i j k
      = ∑ α ∈ range (s + 1), ((T α i + T α j) * e α k + (T α j + T α k) * e α i
          + (T α k + T α i) * e α j) := by
    unfold cyclicSum
    simp only [← sum_add_distrib, ← sum_sub_distrib, hT, he]
    exact sum_congr rfl fun α _ => by ring
  have zero : ∑ α ∈ range (s + 1), ((T α i + T α j) * e α k + (T α j + T α k) * e α i
      + (T α k + T α i) * e α j) = 0 := by
    -- no difference at zero
    have e0 : ∀ α, e α 0 = 0 := fun α => by
      simp only [he, h.at_zero _ (Nat.sub_le _ _), sub_self]
    -- two zeros leave no difference at the third position
    have two : ∀ z : ℤ, Admitted b n a z → z = (n : ℤ) - a - t - s → ∀ α ≤ s, e α z = 0 := by
      intro z az ez α αs
      by_contra ne
      have ln := (h.source αs az ne).2.2.2.1
      have := (h.active _ ln).2
      omega
    have one : ∀ u w : ℤ, Admitted b n a u → Admitted b n a w →
        u + w = (n : ℤ) - a - t - s →
        ∑ α ∈ range (s + 1), ((T α 0 + T α u) * e α w + (T α u + T α w) * e α 0
          + (T α w + T α 0) * e α u) = 0 := by
      intro u w au aw uw
      simp only [e0, mul_zero, add_zero]
      by_cases u0 : u = 0
      · refine sum_eq_zero fun α hα => ?_
        have := two w aw (by omega) α (Nat.lt_succ_iff.1 (mem_range.1 hα))
        rw [this, u0, e0, mul_zero, mul_zero, add_zero]
      by_cases w0 : w = 0
      · refine sum_eq_zero fun α hα => ?_
        have := two u au (by omega) α (Nat.lt_succ_iff.1 (mem_range.1 hα))
        rw [this, w0, e0, mul_zero, mul_zero, add_zero]
      exact h.zero_case au aw u0 w0 uw
    by_cases i0 : i = 0
    · rw [i0]
      exact one j k hj hk (by omega)
    by_cases j0 : j = 0
    · rw [j0, ← one k i hk hi (by omega)]
      exact sum_congr rfl fun α _ => by ring
    by_cases k0 : k = 0
    · rw [k0, ← one i j hi hj (by omega)]
      exact sum_congr rfl fun α _ => by ring
    have all : ∀ α ≤ s, ∀ p q r : ℤ, Admitted b n a p → Admitted b n a q →
        Admitted b n a r → p ≠ 0 → q ≠ 0 → p + q + r = (n : ℤ) - a - t - s →
        (T α p + T α q) * e α r = 0 := by
      intro α αs p q r ap aq ar p0 q0 pqr
      by_cases z : e α r = 0
      · rw [z, mul_zero]
      have ln := (h.source αs ar z).2.2.2.1
      have v := h.pair α αs _ ln p q ap aq p0 q0 (by omega)
      rw [show T α p + T α q = 0 from v, zero_mul]
    refine sum_eq_zero fun α hα => ?_
    have αs : α ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hα)
    rw [all α αs i j k hi hj hk i0 j0 sum, all α αs j k i hj hk hi j0 k0 (by omega),
      all α αs k i j hk hi hj k0 i0 (by omega), add_zero, add_zero]
  rw [eq, zero_sub, zero, neg_eq_zero] at diff
  exact diff

/-! ## An instance with a nonzero difference -/

private def wg (i : ℤ) : ℚ :=
  if i = 8 then 1 else if i = 16 then 1 else if i = 14 then -1 else if i = 6 then -1 else 0

private def wlead (x : ℤ) : ℚ := if x = 8 then 1 else if x = 16 then -1 else 0

private def wY (x y : ℤ) : ℚ := if x + y = 58 then wg (40 - x) else 0

private def wW (v : ℕ) (z : ℤ) : ℚ := if v = 1 ∧ z ≠ 0 then wlead (22 - z) * wg (22 - z) else 0

private theorem wT (α : ℕ) (i : ℤ) :
    wY (((40 : ℕ) : ℤ) - i) (i + ((16 : ℕ) : ℤ) + α) = if α = 2 then wg i else 0 := by
  unfold wY
  by_cases c : α = 2
  · rw [ite_eq_left c, ite_eq_left (by omega), show (40 : ℤ) - (((40 : ℕ) : ℤ) - i) = i by
      push_cast; ring]
  · rw [ite_eq_right c, ite_eq_right (by omega)]

private theorem wlead_supp {x : ℤ} (c : wlead x ≠ 0) : x = 8 ∨ x = 16 := by
  unfold wlead at c
  split_ifs at c with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl c

/-- **Non-vacuity of `PairedError`**: `b = 8`, `n = 40`, `t = 16`, `s = 3`, `a = 1`, with a list
differing from its cycle at position `14`. -/
theorem pairedError_witness :
    ∃ (lead : ℤ → ℚ) (Y : ℤ → ℤ → ℚ) (W F : ℕ → ℤ → ℚ),
      PairedError 8 40 16 3 1 1 lead Y W F ∧ Admitted 8 40 1 14 ∧ W 1 14 ≠ F 1 14 := by
  refine ⟨wlead, wY, wW, fun _ _ => 0, ?_,
    ⟨Or.inl (by norm_num), by norm_num, Or.inl (by norm_num)⟩, by norm_num [wW, wlead, wg]⟩
  refine ⟨fun x => ?_, fun x c => ?_, fun v _ => by simp [wW], fun z _ => by simp [wW],
    fun v _ c => by omega, fun v _ v0 _ z _ z0 => ?_, fun α _ x ln p q ap aq p0 q0 e => ?_,
    fun α _ low x _ _ _ => ?_, fun α _ high x ln _ _ => ?_⟩
  · unfold wlead
    push_cast
    split_ifs <;> first | omega | norm_num
  · rcases wlead_supp c with rfl | rfl <;> norm_num
  · rw [wT]
    unfold wW
    by_cases c : v = 1
    · subst c
      have e : ((40 : ℕ) : ℤ) - ((16 : ℕ) : ℤ) - z - 1 - ((1 : ℕ) : ℤ) = 22 - z := by
        push_cast; ring
      rw [e, ite_eq_left ⟨rfl, z0⟩, ite_eq_left (by norm_num), sub_zero, div_one]
    · rw [ite_eq_right fun g => c g.1, ite_eq_right (by omega), mul_zero, zero_div, sub_zero]
  · rw [wT, wT]
    split_ifs with c
    swap
    · rw [add_zero]
    have hx := wlead_supp ln
    have p1 : 0 < p := by
      rcases ap.1 with h | h
      · simp only [max_eq_left (show (0 : ℤ) ≤ 1 by norm_num)] at h; omega
      · exact absurd h p0
    have q1 : 0 < q := by
      rcases aq.1 with h | h
      · simp only [max_eq_left (show (0 : ℤ) ≤ 1 by norm_num)] at h; omega
      · exact absurd h q0
    have pb : p ≠ 8 := fun e => by
      rcases ap.2.2 with h | h
      · exact h (by rw [e]; norm_num)
      · exact p0 h
    have qb : q ≠ 8 := fun e => by
      rcases aq.2.2 with h | h
      · exact h (by rw [e]; norm_num)
      · exact q0 h
    have zero : ∀ i : ℤ, i ≠ 8 → i ≠ 16 → i ≠ 14 → i ≠ 6 → wg i = 0 := by
      intro i h1 h2 h3 h4
      simp only [wg, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    by_cases p6 : p = 6
    · omega
    by_cases q6 : q = 6
    · omega
    rw [zero p pb (by omega) (by omega) p6, zero q qb (by omega) (by omega) q6, add_zero]
  · rw [wT, wT, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · rw [wT, wT, wT]
    by_cases c : α = 2
    swap
    · simp [ite_eq_right c]
    subst c
    rcases wlead_supp ln with rfl | rfl <;> norm_num [wg]

end SkewExistenceAyb.Offsets
