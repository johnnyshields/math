/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Remaining
import SkewExistenceAyb.Grids.Doubling

/-!
# The two windows of the increment assertion

The bound `2 k ≤ q` on the common length of the two windows, and the diagonal-weight identity of an
arrow and its turn from which the proof of `lem:primitive-graph` continues.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

/-- **The window bound.**  A list with period `q` on `[0, m-1]` which is `a` on the first `k`
positions and another value on the last `k` has `2 k ≤ q`. -/
theorem two_mul_window_le {w : ℕ → ℤ} {m k q : ℕ} {a b : ℤ} (ab : a ≠ b) (k0 : 0 < k)
    (km : k ≤ m) (q0 : 0 < q) (per : ∀ i, i + q < m → w (i + q) = w i)
    (first : ∀ i < k, w i = a) (last : ∀ i < k, w (m - k + i) = b) : 2 * k ≤ q := by
  have red : ∀ i < m, w i = w (i % q) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases lt_or_ge i q with h | h
      · rw [Nat.mod_eq_of_lt h]
      have h1 := per (i - q) (by omega)
      rw [Nat.sub_add_cancel h] at h1
      rw [h1, ih (i - q) (by omega) (by omega), Nat.mod_eq_sub_mod h]
  have kq : k < q := by
    by_contra c
    refine ab ?_
    have h1 := last 0 k0
    rw [add_zero] at h1
    have lt : (m - k) % q < k := lt_of_lt_of_le (Nat.mod_lt _ q0) (not_lt.1 c)
    rw [← h1, red _ (by omega), first _ lt]
  by_contra c
  obtain ⟨t, tk, ht⟩ : ∃ t < k, (m - k + t) % q < k := by
    have rq := Nat.mod_lt (m - k) q0
    rcases lt_or_ge ((m - k) % q) k with h | h
    · exact ⟨0, k0, by rwa [add_zero]⟩
    refine ⟨q - (m - k) % q, by omega, ?_⟩
    have e : (m - k + (q - (m - k) % q)) % q = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show q - (m - k) % q < q by omega),
        show (m - k) % q + (q - (m - k) % q) = q by omega, Nat.mod_self]
    omega
  refine ab ?_
  rw [← last t tk, red _ (by omega), first _ ht]

/-- **No run exceeds the window** (`lem:primitive-graph`, the increment assertion).  With zeros on
the first `m - s` positions, ones on the last `m - s`, every supported step below `s` a period and
the step graph connected, every zero is followed by a one within `m - s`.  In particular the first
one is at `m - s`. -/
theorem exists_one_within {w : ℕ → ℤ} {m s : ℕ} {S : Finset ℕ} (sm : s < m)
    (bin : ∀ i < m, w i = 0 ∨ w i = 1) (con : StepConnected m S)
    (win : ∀ i, i + s < m → w i = 0 ∧ w (i + s) = 1)
    (below : ∀ t ∈ S, t < s → ∀ i, i + t < m → w (i + t) = w i) :
    (∀ x < m, w x = 0 → ∃ d, 0 < d ∧ d ≤ m - s ∧ x + d < m ∧ w (x + d) = 1) ∧
      w (m - s) = 1 := by
  classical
  have last : ∀ x < m, s ≤ x → w x = 1 := by
    intro x hx h
    have := (win (x - s) (by omega)).2
    rwa [Nat.sub_add_cancel h] at this
  have ex : ∀ x < m, w x = 0 → ∃ d, x + d < m ∧ w (x + d) = 1 := by
    intro x hx h
    have xs : x < s := by
      refine not_le.1 fun c => ?_
      rw [last x hx c] at h
      exact one_ne_zero h
    refine ⟨s - x, by omega, ?_⟩
    rw [Nat.add_sub_cancel' xs.le]
    exact last s sm le_rfl
  -- the distance to the next one
  set dist : ℕ → ℕ := fun x => if h : ∃ d, x + d < m ∧ w (x + d) = 1 then Nat.find h else 0
    with hdist
  have spec : ∀ x < m, w x = 0 → 0 < dist x ∧ x + dist x < m ∧ w (x + dist x) = 1 ∧
      ∀ d < dist x, w (x + d) = 0 := by
    intro x hx h
    have e := ex x hx h
    have de : dist x = Nat.find e := by simp only [hdist, dite_eq_left e]
    have h1 := Nat.find_spec e
    rw [de]
    refine ⟨Nat.pos_of_ne_zero fun c => ?_, h1.1, h1.2, fun d hd => ?_⟩
    · rw [c, add_zero, h] at h1
      exact zero_ne_one h1.2
    have lt : x + d < m := by omega
    rcases bin _ lt with c | c
    · exact c
    exact absurd ⟨lt, c⟩ (Nat.find_min e hd)
  have le_of : ∀ x < m, w x = 0 → ∀ d, x + d < m → w (x + d) = 1 → dist x ≤ d := by
    intro x hx h d h1 h2
    refine not_lt.1 fun c => ?_
    rw [(spec x hx h).2.2.2 d c] at h2
    exact zero_ne_one h2
  -- a good edge between zeros keeps the distance
  have good : ∀ t ∈ S, t < s → ∀ x, x + t < m → w x = 0 → dist x = dist (x + t) := by
    intro t ht ts x hxt h
    have hy : w (x + t) = 0 := (below t ht ts x hxt).trans h
    obtain ⟨-, d1, d2, -⟩ := spec (x + t) hxt hy
    have a1 : dist x ≤ dist (x + t) := by
      refine le_of x (by omega) h _ (by omega) ?_
      have := below t ht ts (x + dist (x + t)) (by omega)
      rw [show x + dist (x + t) + t = x + t + dist (x + t) by omega, d2] at this
      exact this.symm
    have a2 : dist (x + t) ≤ dist x := by
      obtain ⟨-, e1, e2, -⟩ := spec x (by omega) h
      refine le_of (x + t) hxt hy _ (by omega) ?_
      have := below t ht ts (x + dist x) (by omega)
      rw [show x + dist x + t = x + t + dist x by omega, e2] at this
      exact this
    omega
  -- every zero has the distance of a zero in the first window
  have meets : ∀ x < m, w x = 0 → ∃ j, j + s < m ∧ dist x = dist j := by
    intro x hx
    have path := con x hx 0 (by omega)
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => ⟨0, by omega, rfl⟩
    | head st _ ih =>
      rename_i u v _
      intro hu0
      obtain ⟨hu, hv, t, ht, e⟩ := st
      by_cases ts : t < s
      · rcases e with e | e
        · subst e
          have h0 : w (u + t) = 0 := (below t ht ts u hv).trans hu0
          obtain ⟨j, hj, hd⟩ := ih hv h0
          exact ⟨j, hj, (good t ht ts u hv hu0).trans hd⟩
        · subst e
          have h0 : w v = 0 := (below t ht ts v hu).symm.trans hu0
          obtain ⟨j, hj, hd⟩ := ih hv h0
          exact ⟨j, hj, (good t ht ts v hu h0).symm.trans hd⟩
      · rcases e with e | e
        · exact ⟨u, by omega, rfl⟩
        · rw [last u hu (by omega)] at hu0
          exact absurd hu0 one_ne_zero
  have z0 : w 0 = 0 := (win 0 (by omega)).1
  obtain ⟨L0, Lm, L1, Lz⟩ := spec 0 (by omega) z0
  rw [zero_add] at Lm L1
  set L := dist 0 with hL
  have kL : m - s ≤ L := by
    refine not_lt.1 fun c => ?_
    rw [(win L (by omega)).1] at L1
    exact zero_ne_one L1
  have window : ∀ j, j + s < m → dist j = L - j := by
    intro j hj
    have h0 := (win j hj).1
    have jL : j < L := by omega
    obtain ⟨d0, d1, d2, -⟩ := spec j (by omega) h0
    have a1 : dist j ≤ L - j :=
      le_of j (by omega) h0 _ (by omega) (by rwa [Nat.add_sub_cancel' jL.le])
    have a2 : L ≤ j + dist j := by
      refine not_lt.1 fun c => ?_
      have := Lz _ c
      rw [zero_add, d2] at this
      exact one_ne_zero this
    omega
  have Lk : L = m - s := by
    have zl : w (L - 1) = 0 := by
      have := Lz (L - 1) (by omega)
      rwa [zero_add] at this
    have d1 : dist (L - 1) ≤ 1 :=
      le_of _ (by omega) zl 1 (by omega) (by rwa [Nat.sub_add_cancel L0])
    have d0 := (spec (L - 1) (by omega) zl).1
    obtain ⟨j, hj, hd⟩ := meets (L - 1) (by omega) zl
    rw [window j hj] at hd
    omega
  refine ⟨fun x hx h => ?_, Lk ▸ L1⟩
  obtain ⟨d0, d1, d2, -⟩ := spec x hx h
  obtain ⟨j, hj, hd⟩ := meets x hx h
  rw [window j hj] at hd
  exact ⟨dist x, d0, by omega, d1, d2⟩

/-- The hypotheses of `exists_one_within` are satisfiable: the list `01` with the single step
`1`. -/
theorem exists_one_within_witness : (fun i : ℕ => if i = 0 then (0 : ℤ) else 1) (2 - 1) = 1 := by
  refine (exists_one_within (w := fun i => if i = 0 then 0 else 1) (m := 2) (s := 1) (S := {1})
    one_lt_two (fun i _ => by split_ifs <;> simp) ?_ (fun i hi => ?_) (fun t ht lt => ?_)).2
  · have e : StepAdj 2 {1} 0 1 := ⟨by omega, by omega, 1, mem_singleton_self 1, Or.inl rfl⟩
    intro i hi j hj
    interval_cases i <;> interval_cases j
    exacts [.refl, .single e, .single e.symm, .refl]
  · have : i = 0 := by omega
    subst this
    simp
  · rw [mem_singleton] at ht
    omega

variable {F : Diagram}

/-- The signals of a diagram and of its turn have complementary supports: a diagonal weight leaves
only the two end terms in their product at the span. -/
theorem sum_weight_turn (hF : IsConnectedSkew F) (l : Label) (f : ℕ → HField) :
    ∑ j ∈ range (span F + 1),
        f j * sig hF l j * sig (isConnectedSkew_rotate hF) l.swap (span F - j)
      = f 0 * sig (isConnectedSkew_rotate hF) l.swap (span F)
        + f (span F) * sig hF l (span F) := by
  have m0 : 0 < span F := span_pos hF
  have sig0 : ∀ (C : Diagram) (hC : IsConnectedSkew C) (lab : Label), sig hC lab 0 = 1 := by
    intro C hC lab
    cases lab
    exacts [vA_zero hC, uA_zero hC]
  have zero : ∀ (C : Diagram) (hC : IsConnectedSkew C) (lab : Label) (n : ℕ), n < span C →
      bit C lab n = 0 → sig hC lab n = 0 := by
    intro C hC lab n hn h
    cases lab <;> simp only [bit, SkewRestorationClock.Words.support] at h
    · refine vA_test hC (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩) hn.ne
    · refine (isInput_uA hC).support n fun c => ?_
      have := (mem_filter.1 c).2
      omega
  have mid : ∀ j, 0 < j → j < span F →
      f j * sig hF l j * sig (isConnectedSkew_rotate hF) l.swap (span F - j) = 0 := by
    intro j j0 jm
    have bin : bit F l j = 0 ∨ bit F l j = 1 := by
      have := (closedWord_wordX_wordY hF).binary_le (k := j) jm.le
      cases l <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega
    rcases bin with h | h
    · rw [zero F hF l j jm h, mul_zero, zero_mul]
    have e : bit (rotate F) l.swap (span F - j) = 0 := by
      rw [bit_rotate hF (Nat.sub_le _ _), Nat.sub_sub_self jm.le]
      have : l.swap.swap = l := by cases l <;> rfl
      rw [this, h, sub_self]
    rw [zero (rotate F) (isConnectedSkew_rotate hF) l.swap _ (by rw [span_rotate]; omega) e,
      mul_zero]
  rw [sum_range_succ, Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot m0,
    sum_eq_zero fun j hj => mid j (by
      have := (mem_Ico.1 hj).1
      omega) (mem_Ico.1 hj).2]
  simp only [add_zero, Nat.sub_zero, Nat.sub_self, sig0, mul_one]

/-- **The diagonal-weight identity** of an arrow `A → B` and its turn: the difference of the two
weighted products at the span is carried by the two end weights. -/
theorem diagonal_identity {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hs : span B = span A) (l : Label) (f : ℕ → HField) :
    (∑ j ∈ range (span A + 1),
          f j * sig hB l j * sig (isConnectedSkew_rotate hB) l.swap (span A - j))
        - ∑ j ∈ range (span A + 1),
          f j * sig hA l j * sig (isConnectedSkew_rotate hA) l.swap (span A - j)
      = f 0 * (sig (isConnectedSkew_rotate hB) l.swap (span A)
          - sig (isConnectedSkew_rotate hA) l.swap (span A))
        + f (span A) * (sig hB l (span A) - sig hA l (span A)) := by
  have h1 := sum_weight_turn hA l f
  have h2 := sum_weight_turn hB l f
  rw [hs] at h2
  rw [h1, h2]
  ring

/-- **The increment assertion** with the window bound in its unproved case: it suffices that there
is no anti-symmetric two-window list whose windows have length `k` with `2 k ≤ q`, `q` the first
supported step. -/
def IncrementWindowStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
    cellSchur A = cellSchur B → ¬IsTranslate A B → gridDivisor hA hB = 1 → 2 * span A ≤ N →
    ∀ w : ℕ → ℤ, (∀ i < span A, w i = 0 ∨ w i = 1) →
      (∀ s ∈ gridSteps hA hB, ConstIncrement w (span A) s) →
      ∀ s ∈ gridSteps hA hB, s < span A → ∀ a : ℤ, a = 0 ∨ a = 1 →
        (∀ i, i + s < span A → w i = a ∧ w (i + s) = 1 - a) →
        (∀ t ∈ gridSteps hA hB, t < s → ∀ i, i + t < span A → w (i + t) = w i) →
        (∀ i < span A, w (span A - 1 - i) = 1 - w i) →
        ∀ q ∈ gridSteps hA hB, (∀ t ∈ gridSteps hA hB, q ≤ t) → q < s → 2 * q < span A →
          2 * (span A - s) ≤ q → False

theorem incrementRemaining_of_window {N : ℕ} (h : IncrementWindowStatement N) :
    IncrementRemainingStatement N := by
  intro hN A B hA hB co hne prim hsp w bin inc s sS sm a ha win below anti
  set m := span A with hm
  obtain ⟨q, q0, qm, hq, hu, hlt⟩ := exists_first_coeff_ratio hA hB co hne
  rw [← hm] at qm
  have q2 : 2 * q < m := eq_half hA hB co hne q0 (fun i hi => (hlt i hi).symm) hu.symm
  have qS : q ∈ gridSteps hA hB := by
    simp only [gridSteps, mem_filter, mem_Icc, ← hm]
    exact ⟨⟨by omega, qm.le⟩, hq⟩
  have qmin : ∀ t ∈ gridSteps hA hB, q ≤ t := by
    intro t ht
    simp only [gridSteps, mem_filter, mem_Icc] at ht
    refine not_lt.1 fun c => ht.2 ?_
    have h1 : (PowerSeries.X : PowerSeries HField) ^ q ∣ (ratio hA hB - 1) * mk (uA hA) := by
      refine X_pow_dvd_iff.2 fun i hi => ?_
      rw [sub_mul, ratio_mul, one_mul, map_sub, coeff_mk, coeff_mk, hlt i hi, sub_self]
    have h2 : mk (uA hA) * (mk (uA hA))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
    have h3 := h1.mul_right (mk (uA hA))⁻¹
    rw [mul_assoc, h2, mul_one] at h3
    have := X_pow_dvd_iff.1 h3 t c
    rwa [map_sub, coeff_one, ite_eq_right (by omega : t ≠ 0), sub_zero] at this
  have per := period_of_two_fit bin (inc q qS) q2
  have qs : q < s := by
    refine lt_of_le_of_ne (qmin s sS) fun c => ?_
    have h0 := win 0 (by omega)
    have h1 := per 0 (by omega)
    rw [zero_add, c, h0.1] at h1
    rw [zero_add, h1] at h0
    omega
  have k2 : 2 * (m - s) ≤ q := by
    refine two_mul_window_le (w := w) (m := m) (a := a) (b := 1 - a) (by omega) (by omega)
      (by omega) q0 per (fun i hi => (win i (by omega)).1) (fun i hi => ?_)
    have := (win i (by omega)).2
    rwa [show m - (m - s) + i = i + s by omega]
  exact h hN A B hA hB co hne prim hsp w bin inc s sS sm a ha win below anti q qS qmin qs q2 k2

end SkewExistenceAyb.Grids
