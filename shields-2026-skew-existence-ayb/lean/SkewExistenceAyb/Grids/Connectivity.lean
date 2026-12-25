/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Insertion
import SkewExistenceAyb.Grids.Restoration

/-!
# Connectivity of the step graphs on a proper horizon

`lem:primitive-graph`, connectivity, for turns as well as for nonrotation pairs, from the three
cited statements.

**Differs from the paper's route.**  The orientation of the retimed pair is read from the lag of a
common template rather than from the oriented pitch, and primitivity of the outer pair is read from
the port quotient, so no template of the outer pair is used.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset Relation

variable {D E : Diagram}

/-- Inputs agreeing below `n` give a ratio with no term of positive degree below `n`. -/
private theorem coeff_ratio_of_agree (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {n : ℕ}
    (h : ∀ i < n, uA hE i = uA hD i) {j : ℕ} (j0 : 0 < j) (hj : j < n) :
    coeff j (ratio hD hE) = 0 := by
  have h1 : (X : PowerSeries HField) ^ n ∣ (ratio hD hE - 1) * mk (uA hD) := by
    refine X_pow_dvd_iff.2 fun i hi => ?_
    rw [sub_mul, ratio_mul, one_mul, map_sub, coeff_mk, coeff_mk, h i hi, sub_self]
  have h2 : mk (uA hD) * (mk (uA hD))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
  have h3 := h1.mul_right (mk (uA hD))⁻¹
  rw [mul_assoc, h2, mul_one] at h3
  have := X_pow_dvd_iff.1 h3 j hj
  rwa [map_sub, coeff_one, ite_eq_right j0.ne', sub_zero] at this

/-- A function periodic on `[0, m)` and reflected about `m - 1` differs from its reflection first
below the period, if it differs at all. -/
private theorem first_lt_period {g : ℕ → ℕ} {m q : ℕ} (q0 : 0 < q)
    (per : ∀ i, i + q < m → g (i + q) = g i) (P : ℕ → ℕ → Prop)
    (h : ∃ i < m, P (g i) (g (m - 1 - i))) :
    ∃ j < q, j < m ∧ P (g j) (g (m - 1 - j)) := by
  classical
  obtain ⟨hj, hP⟩ := Nat.find_spec h
  refine ⟨Nat.find h, not_le.1 fun c => ?_, hj, hP⟩
  refine Nat.find_min h (show Nat.find h - q < Nat.find h by omega) ⟨by omega, ?_⟩
  have h1 := per (Nat.find h - q) (by omega)
  rw [Nat.sub_add_cancel c] at h1
  have h2 := per (m - 1 - Nat.find h) (by omega)
  have e : m - 1 - Nat.find h + q = m - 1 - (Nat.find h - q) := by omega
  rw [e] at h2
  rwa [← h1, h2]

private theorem clock_reflect (g : ℕ → ℕ) {m j : ℕ} (hj : j ≤ m) :
    clock g (m - j) + ∑ i ∈ range j, g (m - 1 - i) = clock g m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have e : m - j = m - (j + 1) + 1 := by omega
    have e' : m - 1 - j = m - (j + 1) := by omega
    rw [e, clock_succ] at h1
    rw [sum_range_succ, e']
    omega

/-- **The opposite mismatch.**  Colors for the gaps of `exists_gaps` for which the retimed word
of `D` differs from the turn of the retimed word of `E` no later than the retimed lag `q`. -/
private theorem exists_mismatch (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (sE : span E = span D) {g : ℕ → ℕ} {q : ℕ} (q0 : 0 < q) (qm : q < span D)
    (per : ∀ i, i + q < span D → g (i + q) = g i) (long : span D < clock g (span D))
    (cases_ : ((∀ i, g i = 1 ∨ g i = 2) ∧ ∃ i < span D, g i ≠ g (span D - 1 - i)) ∨
      ((∀ i, g i = 1 ∨ g i = 3) ∧ ∀ i < span D, g (span D - 1 - i) = g i)) :
    ∃ ν : ℕ → ℤ, (∀ r, ν r = 0 ∨ ν r = 1) ∧ ∃ k ≤ clock g q,
      ∀ A B : Diagram,
        (∀ k ≤ clock g (span D), wordX A k = retimedWord g (span D) ν (wordX D) k ∧
          wordY A k = retimedWord g (span D) ν (wordY D) k) →
        (∀ k ≤ clock g (span D), wordX B k = retimedWord g (span D) ν (wordX E) k ∧
          wordY B k = retimedWord g (span D) ν (wordY E) k) →
        bit A .Y k ≠ 1 - bit B .X (clock g (span D) - k) := by
  classical
  set m := span D with hm
  set T := clock g m with hT
  have gpos : ∀ i, 1 ≤ g i := fun i => by
    rcases cases_ with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases h i with h | h <;> omega
  have mono := clock_strictMono gpos
  have binD : ∀ (C : Diagram) (hC : IsConnectedSkew C) (i : ℕ), i ≤ span C →
      (bit C .X i = 0 ∨ bit C .X i = 1) ∧ (bit C .Y i = 0 ∨ bit C .Y i = 1) := by
    intro C hC i hi
    have := (closedWord_wordX_wordY hC).binary_le hi
    simp only [bit, SkewRestorationClock.Words.support]
    omega
  -- the values of the retimed words
  have ret : ∀ (C C' : Diagram) (ν : ℕ → ℤ), (∀ k ≤ T, wordX C' k = retimedWord g m ν (wordX C) k ∧
      wordY C' k = retimedWord g m ν (wordY C) k) → ∀ j ≤ m,
      ∀ l, bit C' l (clock g j) = bit C l j := by
    intro C C' ν w j hj l
    have h := w _ (mono.monotone hj)
    rw [retimedWord_clock gpos ν _ hj, retimedWord_clock gpos ν _ hj] at h
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, h.1, h.2]
  have gap : ∀ (C C' : Diagram) (ν : ℕ → ℤ), (∀ k ≤ T, wordX C' k = retimedWord g m ν (wordX C) k ∧
      wordY C' k = retimedWord g m ν (wordY C) k) → ∀ j < m, ∀ r, 0 < r → r < g j →
      bit C' .X (clock g j + r) = 1 - ν r ∧ bit C' .Y (clock g j + r) = ν r := by
    intro C C' ν w j hj r r0 hr
    have le : clock g j + r ≤ T := by
      have := mono.monotone (show j + 1 ≤ m by omega)
      rw [clock_succ] at this
      omega
    have h := w _ le
    rw [retimedWord_gap gpos ν _ hj r0 hr, retimedWord_gap gpos ν _ hj r0 hr] at h
    simp only [bit, SkewRestorationClock.Words.support, h.1, h.2, and_self]
  have le_q : ∀ j < q, ∀ t ≤ 1, clock g j + t ≤ clock g q := by
    intro j hj t ht
    have h1 := mono.monotone (show j + 1 ≤ q by omega)
    have := gpos j
    rw [clock_succ] at h1
    omega
  have agree : ∀ j ≤ m, (∀ i < j, g (m - 1 - i) = g i) → clock g (m - j) + clock g j = T := by
    intro j hj h
    have := clock_reflect g hj
    rwa [sum_congr rfl fun i hi => h i (mem_range.1 hi)] at this
  have last : ∀ j < m, clock g (m - j) = clock g (m - 1 - j) + g (m - 1 - j) := by
    intro j hj
    rw [show m - j = m - 1 - j + 1 by omega, clock_succ]
  rcases cases_ with ⟨two, hne⟩ | ⟨three, pal⟩
  · have hex : ∃ i < m, g i ≠ g (m - 1 - i) := hne
    set j := Nat.find hex with hj
    obtain ⟨jm, jne⟩ := Nat.find_spec hex
    rw [← hj] at jm jne
    have jq : j < q := by
      obtain ⟨j', hj', hm', hP⟩ := first_lt_period q0 per (fun a b => a ≠ b) hex
      exact (Nat.find_min' hex ⟨hm', hP⟩).trans_lt hj'
    have before : ∀ i < j, g (m - 1 - i) = g i := by
      intro i hi
      by_contra c
      exact Nat.find_min hex hi ⟨by omega, fun e => c e.symm⟩
    have rev := agree j jm.le before
    have lm := last j jm
    rcases two j with h1 | h2
    · -- retained on the first word, inserted on the second
      have h2 : g (m - 1 - j) = 2 := by
        rcases two (m - 1 - j) with h | h
        · exact absurd (h1.trans h.symm) jne
        · exact h
      set y := bit D .Y (j + 1) with hy
      have yb : y = 0 ∨ y = 1 := (binD D hD (j + 1) (show j + 1 ≤ m by omega)).2
      refine ⟨fun _ => 1 - y, fun _ => by dsimp only; omega, clock g j + 1, le_q j jq 1 le_rfl,
        fun A B wA wB => ?_⟩
      have e1 : clock g j + 1 = clock g (j + 1) := by rw [clock_succ, h1]
      have e2 : T - (clock g j + 1) = clock g (m - 1 - j) + 1 := by omega
      rw [e2, (gap E B _ wB (m - 1 - j) (by omega) 1 one_pos (by omega)).1, e1,
        ret D A _ wA (j + 1) (by omega), ← hy]
      omega
    · have h1 : g (m - 1 - j) = 1 := by
        rcases two (m - 1 - j) with h | h
        · exact h
        · exact absurd (h2.trans h.symm) jne
      set x := bit E .X (m - 1 - j) with hx
      have xb : x = 0 ∨ x = 1 := (binD E hE (m - 1 - j) (by omega)).1
      refine ⟨fun _ => x, fun _ => xb, clock g j + 1, le_q j jq 1 le_rfl, fun A B wA wB => ?_⟩
      have e2 : T - (clock g j + 1) = clock g (m - 1 - j) := by omega
      rw [e2, ret E B _ wB (m - 1 - j) (by omega), ← hx,
        (gap D A _ wA j jm 1 one_pos (by omega)).2]
      omega
  · have hex : ∃ i < m, g i = 3 := by
      by_contra c
      have : clock g m = m := by
        have h1 : ∀ i ∈ range m, g i = 1 := fun i hi => by
          rcases three i with h | h
          · exact h
          exact absurd ⟨i, mem_range.1 hi, h⟩ c
        rw [clock, sum_congr rfl h1, sum_const, card_range, smul_eq_mul, mul_one]
      omega
    set j := Nat.find hex with hj
    obtain ⟨jm, j3⟩ := Nat.find_spec hex
    rw [← hj] at jm j3
    have jq : j < q := by
      obtain ⟨j', hj', hm', hP⟩ := first_lt_period q0 per (fun a _ => a = 3) hex
      exact (Nat.find_min' hex ⟨hm', hP⟩).trans_lt hj'
    have rev := agree j jm.le fun i hi => pal i (by omega)
    have lm := last j jm
    have j3' : g (m - 1 - j) = 3 := (pal j jm).trans j3
    refine ⟨fun r => if r = 2 then 1 else 0, fun r => by dsimp only; split_ifs <;> simp, clock
      g j + 1,
      le_q j jq 1 le_rfl, fun A B wA wB => ?_⟩
    have e2 : T - (clock g j + 1) = clock g (m - 1 - j) + 2 := by omega
    rw [e2, (gap E B _ wB (m - 1 - j) (by omega) 2 two_pos (by omega)).1,
      (gap D A _ wA j jm 1 one_pos (by omega)).2]
    simp

/-- **The retimed pair of a disconnected graph** is a nonrotation pair with a divisor above one,
of span strictly between `m` and `2 m`. -/
private theorem exists_retimed_pair (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hN : OrientedBelow N)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur D = cellSchur E)
    (hne : ¬IsTranslate D E) (hsp : 2 * span D ≤ N)
    (hn : ¬StepConnected (span D) ((gridSteps hD hE).filter (· < span D))) :
    ∃ (g : ℕ → ℕ) (A B : Diagram) (h : IsNonrotationPair A B),
      (∀ i, 1 ≤ g i) ∧
      span A = clock g (span D) ∧ span D < span A ∧ span A < 2 * span D ∧
      1 < gridDivisor h.left h.right ∧
      (∀ s ∈ gridSteps hD hE, s < span D → ∀ i, i + s < span D → g (i + s) = g i) ∧
      (∀ j ≤ span D, coeff (clock g j) (ratio h.left h.right) = 0 ↔
        coeff j (ratio hD hE) = 0) ∧
      ∀ k ≤ span A, coeff k (ratio h.left h.right) ≠ 0 → ∃ j ≤ span D, k = clock g j := by
  classical
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  have sE : span E = m := (coequal_invariants hD hE co).1.symm
  obtain ⟨q, q0, qm, hq, -, hlt⟩ := exists_first_coeff_ratio hD hE co hne
  rw [← hm] at qm
  have memS : ∀ s, s ∈ (gridSteps hD hE).filter (· < m) ↔
      0 < s ∧ s < m ∧ coeff s (ratio hD hE) ≠ 0 := by
    intro s
    simp only [gridSteps, mem_filter, mem_Icc, ← hm]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h⟩, h2⟩; exact ⟨by omega, h2, h⟩
    · rintro ⟨h1, h2, h⟩; exact ⟨⟨⟨by omega, by omega⟩, h⟩, h2⟩
  obtain ⟨g, gstep, long, short, cases_⟩ := exists_gaps m _
    (fun s hs => ⟨((memS s).1 hs).1, ((memS s).1 hs).2.1⟩) hn
  have gpos : ∀ i, 1 ≤ g i := fun i => by
    rcases cases_ with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases h i with h | h <;> omega
  have mono := clock_strictMono gpos
  obtain ⟨ν, hν, k, hk, mis⟩ := exists_mismatch hD hE sE q0 qm
    (gstep q ((memS q).2 ⟨q0, qm, hq⟩)) long cases_
  obtain ⟨A, hA, sA, wA⟩ := exists_retimed hD gpos ν hν
  obtain ⟨B, hB, sB, wB⟩ := exists_retimed hE gpos ν hν
  rw [sE] at sB wB
  rw [← hm] at sA wA
  obtain ⟨coAB, Rz, Rsup⟩ := retimed_transport hD hE co gpos
    (fun s hs c => by
      rcases Nat.eq_zero_or_pos s with rfl | s0
      · exact fun _ _ => rfl
      exact gstep s ((memS s).2 ⟨s0, hs, c⟩)) ν hA hB sA sB wA wB
  rw [← hm] at Rz Rsup
  set T := clock g m with hT
  have kq : clock g q < T := mono qm
  have kT : k < span A := by rw [sA]; omega
  have mismatch := mis A B wA wB
  -- the retimed lag
  have lagne : coeff (clock g q) (ratio hA hB) ≠ 0 := fun c => hq ((Rz q qm.le).1 c)
  have below : ∀ i, 0 < i → i < clock g q → coeff i (ratio hA hB) = 0 := by
    intro i i0 hi
    by_contra c
    obtain ⟨j, hj, rfl⟩ := Rsup i (by omega) c
    have jq : j < q := mono.lt_iff_lt.1 hi
    have j0 : 0 < j := Nat.pos_of_ne_zero fun z => by
      rw [z, clock_zero] at i0
      omega
    exact c ((Rz j (by omega)).2
      (coeff_ratio_of_agree hD hE (n := q) hlt j0 jq))
  have ne : ¬IsTranslate A B := fun c => lagne (coeff_ratio_of_isTranslate hA hB c
    (by have := mono q0; rwa [clock_zero] at this))
  have turn : ¬IsTranslate (rotate A) B := by
    intro c
    have h1 := bit_eq_of_isTranslate (isConnectedSkew_rotate hA) c .X (k := T - k)
      (by rw [span_rotate, sA]; omega)
    rw [bit_rotate hA (by omega), sA] at h1
    change bit B .X (T - k) = 1 - bit A .Y (T - (T - k)) at h1
    rw [show T - (T - k) = k by omega] at h1
    exact mismatch (by omega)
  have h : IsNonrotationPair A B := ⟨hA, hB, coAB, ne, turn⟩
  -- the two inputs
  have agreeAB : ∀ i < clock g q, uA hB i = uA hA i := by
    intro i hi
    have h1 : (X : PowerSeries HField) ^ clock g q ∣ ratio hA hB - 1 := by
      refine X_pow_dvd_iff.2 fun j hj => ?_
      rw [map_sub, coeff_one]
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · rw [constantCoeff_ratio hA hB, ite_eq_left rfl, sub_self]
      · rw [below j j0 hj, ite_eq_right j0.ne', sub_self]
    have := X_pow_dvd_iff.1 (h1.mul_right (mk (uA hA))) i hi
    rwa [sub_mul, ratio_mul, one_mul, map_sub, coeff_mk, coeff_mk, sub_eq_zero] at this
  have short' : span A < 2 * m := sA ▸ short
  have spN : span A < N := by omega
  -- the divisor
  have div : 1 < gridDivisor hA hB := by
    have pos : 0 < gridDivisor hA hB := by
      refine Nat.pos_of_dvd_of_pos (gridDivisor_dvd (i := clock g q) ?_ ?_ lagne) ?_
      all_goals have := mono q0
      all_goals rw [clock_zero] at this
      · exact this
      · omega
      · exact this
    obtain ⟨T', hT', b, hTB, hb, hbA, ht, hlag⟩ := hN (span A) spN A B h rfl
    rcases hTB with rfl | rfl
    · have hdvd := dvd_gridDivisor_of_commonTemplate hP hfix hfaith hA hB coAB hb hbA ht
      exact lt_of_lt_of_le hb (Nat.le_of_dvd pos hdvd)
    exfalso
    have hB' := isConnectedSkew_rotate hB
    have coR : cellSchur A = cellSchur (rotate B) := coAB.trans (cellSchur_rotate B).symm
    have qb : clock g q < b := by
      obtain ⟨i, hi, hne'⟩ := hlag
      have e : uA (isConnectedSkew_rotate hT') = uA hB := by
        have key : ∀ (C : Diagram) (hC : IsConnectedSkew C), C = B → uA hC = uA hB := by
          rintro C hC rfl
          rfl
        exact key _ _ SkewGluing.rotate_rotate
      rw [e] at hne'
      exact lt_of_le_of_lt (not_lt.1 fun c => hne' (agreeAB i c)) hi
    have neR : ¬IsTranslate A (rotate B) := fun c => by
      have h1 := bit_eq_of_isTranslate hA c .Y (k := k) kT.le
      rw [bit_rotate hB (by omega), sB] at h1
      exact mismatch h1.symm
    obtain ⟨D1, D10, D1m, hD1, -, hlt1⟩ := exists_first_coeff_ratio hA hB' coR neR
    have bD : b ∣ D1 := by
      have hdvd := dvd_gridDivisor_of_commonTemplate hP hfix hfaith hA hB' coR hb hbA ht
      exact hdvd.trans (gridDivisor_dvd D10 D1m.le hD1)
    have D1k : D1 ≤ k := by
      refine not_lt.1 fun c => mismatch ?_
      have e := hlt1 k c
      have r : bit (rotate B) .Y k = 1 - bit B .X (T - k) := by
        rw [bit_rotate hB (by omega), sB]
        rfl
      rw [← r]
      have bin : ∀ (C : Diagram) (hC : IsConnectedSkew C), k < span C →
          (uA hC k ≠ 0 ↔ bit C .Y k = 1) ∧ (bit C .Y k = 0 ∨ bit C .Y k = 1) := by
        intro C hC kC
        have := (closedWord_wordX_wordY hC).binary_le (k := k) kC.le
        rw [uA_ne_zero_iff hC]
        refine ⟨⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_range.2 (by omega), h⟩⟩,
          ?_⟩
        simp only [bit, SkewRestorationClock.Words.support]
        omega
      have sR : span (rotate B) = T := by rw [span_rotate, sB]
      have h1 := bin A hA kT
      have h2 := bin (rotate B) hB' (by omega)
      rw [e] at h2
      rcases h1.2 with x | x <;> rcases h2.2 with y | y
      · rw [x, y]
      · exact absurd (h1.1.1 (h2.1.2 y)) (by omega)
      · exact absurd (h2.1.1 (h1.1.2 x)) (by omega)
      · rw [x, y]
    have := Nat.le_of_dvd D10 bD
    omega
  exact ⟨g, A, B, h, gpos, sA, sA ▸ long, short', div,
    fun s hs sm => by
      have s0 : 0 < s := by
        simp only [gridSteps, mem_filter, mem_Icc] at hs
        omega
      exact gstep s (mem_filter.2 ⟨hs, sm⟩),
    Rz, fun k hk h => Rsup k (sA ▸ hk) h⟩

/-- **`lem:primitive-graph`, connectivity.**  Under `E_{<N}` and the three cited statements, a
nonliteral arrow of span `m` with divisor one and `2 m ≤ N` has connected step graphs on
`[0, m-1]` and on `[0, m]`.  Turns are included. -/
theorem stepConnected (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ}
    (hN : OrientedBelow N) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (hne : ¬IsTranslate D E) (prim : gridDivisor hD hE = 1)
    (hsp : 2 * span D ≤ N) :
    StepConnected (span D) (gridSteps hD hE) ∧
      StepConnected (span D + 1) (gridSteps hD hE) := by
  classical
  induction hm : span D using Nat.strong_induction_on generalizing D E with
  | _ m ih =>
  subst hm
  set m := span D with hm
  have m0 : 0 < m := span_pos hD
  suffices con : StepConnected m ((gridSteps hD hE).filter (· < m)) by
    have con' : StepConnected m (gridSteps hD hE) := fun i hi j hj =>
      ReflTransGen.mono (fun a b (hab : StepAdj m _ a b) => (by
        obtain ⟨h1, h2, s, hs, h⟩ := hab
        exact ⟨h1, h2, s, (mem_filter.1 hs).1, h⟩ : StepAdj m (gridSteps hD hE) a b)) i j
        (con i hi j hj)
    obtain ⟨q, q0, qm, hq, -⟩ := exists_first_coeff_ratio hD hE co hne
    rw [← hm] at qm
    refine ⟨con', con'.succ (s := q) ?_ q0 qm.le⟩
    simp only [gridSteps, mem_filter, mem_Icc, ← hm]
    exact ⟨⟨by omega, qm.le⟩, hq⟩
  by_contra hn
  obtain ⟨g, A, B, h, gpos, sA, long, short, div, gstep, Rz, Rsup⟩ :=
    exists_retimed_pair hP hfix hfaith hN hD hE co hne hsp hn
  rw [← hm] at sA long short gstep Rz Rsup
  set T := clock g m with hT
  have mono := clock_strictMono gpos
  set a := gridDivisor h.left h.right with haa
  have spN : span A < N := by omega
  -- the chart at the divisor and its outers
  have ht : CommonTemplate a A B :=
    smallerGrid hP hfix hfaith N hN A B h spN div
  obtain ⟨L, L0, LT, hL, hLu, hLlt⟩ :=
    exists_first_coeff_ratio h.left h.right h.coequal h.not_same
  have aL : a ∣ L := gridDivisor_dvd L0 LT.le hL
  have h2L : 2 * L < span A :=
    eq_half h.left h.right h.coequal h.not_same L0 (fun i hi => (hLlt i hi).symm) hLu.symm
  have aA : a ≤ span A / 2 := by
    have := Nat.le_of_dvd L0 aL
    omega
  obtain ⟨χ, hχ, hch, hper⟩ := ht.exists_chart h.left (by omega) aA
  obtain ⟨E1, -, -, -, hχ', hch'⟩ :=
    exists_outer hP hfix hfaith h.left h.right h.coequal hχ hch hper ht
  have a0 : a ≠ 0 := by omega
  obtain ⟨co1, S, hS, hSz, -⟩ := outers_quotient hP hfaith (χ' := ⟨E1, χ.ω⟩) h.left h.right hχ
    hχ' rfl hch hch' h.coequal hper a0
  obtain ⟨hspanA, M2, -, wa⟩ := chart_numbers hχ hch hper
  have hD1 := hχ.1
  have hE1 : IsConnectedSkew E1 := hχ'.1
  set M := span χ.D with hMd
  set w := χ.ω.width
  have Mm : M < m := by
    have h1 : M * 2 ≤ M * a := Nat.mul_le_mul_left _ (by omega)
    omega
  -- the ratio below the span in terms of the outers
  have at_mul : ∀ j, j * a < span A → coeff (j * a) (ratio h.left h.right) = coeff j S := by
    intro j hj
    rw [hS _ hj, mul_comm, coeff_expand_mul]
  have off : ∀ i < span A, ¬a ∣ i → coeff i (ratio h.left h.right) = 0 := fun i hi c => by
    rw [hS i hi, coeff_expand_of_not_dvd a a0 S c]
  have zero1 : ∀ j, j * a < span A → coeff j (ratio hD1 hE1) = 0 →
      coeff (j * a) (ratio h.left h.right) = 0 := by
    intro j hj z
    rw [at_mul j hj]
    exact (hSz j).2 z
  have zero2 : ∀ j, j * a < span A → coeff (j * a) (ratio h.left h.right) = 0 →
      coeff j (ratio hD1 hE1) = 0 := fun j hj z => (hSz j).1 (by rw [← at_mul j hj]; exact z)
  have ne1 : ¬IsTranslate χ.D E1 := by
    intro c
    obtain ⟨j, hj⟩ := aL
    have j0 : 0 < j := Nat.pos_of_ne_zero fun z => by rw [hj, z, mul_zero] at L0; omega
    have e : j * a = L := by rw [hj, mul_comm]
    exact hL (e ▸ zero1 j (e ▸ LT) (coeff_ratio_of_isTranslate hD1 hE1 c j0))
  -- the outer arrow is primitive
  set e := gridDivisor hD1 hE1 with hee
  have e1 : e = 1 := by
    obtain ⟨j, j0, jM, hj, -⟩ := exists_first_coeff_ratio hD1 hE1 co1 ne1
    have e0 : 0 < e := Nat.pos_of_dvd_of_pos (gridDivisor_dvd j0 jM.le hj) j0
    have grid : ∀ i < span A, ¬a * e ∣ i → coeff i (ratio h.left h.right) = 0 := by
      intro i hi c
      by_contra z
      have ai : a ∣ i := by
        by_contra c'
        exact z (off i hi c')
      obtain ⟨n, rfl⟩ := ai
      have n0 : 0 < n := Nat.pos_of_ne_zero fun zz => c (by rw [zz, mul_zero]; exact dvd_zero _)
      have nM : n ≤ M := by
        by_contra c'
        have h1 : a * (M + 1) ≤ a * n := Nat.mul_le_mul_left _ (by omega)
        rw [mul_add, mul_one, mul_comm a M] at h1
        omega
      refine c (Nat.mul_dvd_mul_left a (gridDivisor_dvd n0 nM fun zz => z ?_))
      rw [mul_comm]
      exact zero1 n (mul_comm a n ▸ hi) zz
    have ae : a * e ∣ a := by
      rw [haa]
      refine dvd_gridDivisor fun i hi z => ?_
      rw [← haa]
      by_contra c
      rcases hi.lt_or_eq with hi | rfl
      · exact z (grid i hi c)
      · exact z (coeff_ratio_span_eq_zero h.left h.right h.coequal
          (Nat.mul_pos (by omega) e0) c grid)
    have : a * e ∣ a * 1 := by rwa [mul_one]
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left (by omega) this)
  obtain ⟨con1, -⟩ := ih M Mm hD1 hE1 co1 ne1 e1 (by omega) rfl
  -- the retained times are invariant under the outer steps
  set Ret : ℕ → Prop := fun k => gapOffset g m k = 0 with hRet
  have retc : ∀ i ≤ m, Ret (clock g i) := fun i hi => by
    simp only [hRet, gapOffset, gapIndex_clock gpos hi, Nat.sub_self]
  have shift : ∀ s ∈ gridSteps hD hE, s < m → ∀ k, k + clock g s ≤ T →
      (Ret (k + clock g s) ↔ Ret k) := by
    intro s hs sm k hk
    obtain ⟨i, r, rfl, hi, hr, him⟩ := gap_cases (m := m) gpos (show k ≤ clock g m by omega)
    have add := clock_add (gstep s hs sm)
    have is_ : i + s ≤ m := by
      by_contra c
      have h1 := add (m - s) (by omega)
      rw [Nat.sub_add_cancel sm.le] at h1
      have := mono (show m - s < i by omega)
      omega
    have e : clock g i + r + clock g s = clock g (i + s) + r := by
      rw [add i is_]
      omega
    have hr' : r < g (i + s) := by
      rcases is_.lt_or_eq with c | c
      · rwa [gstep s hs sm i c]
      · have : r = 0 := by
          rw [e, c] at hk
          omega
        rw [this]
        exact gpos _
    have him' : i + s = m → r = 0 := fun c => by
      rw [e, c] at hk
      omega
    simp only [hRet, e, gapOffset_add gpos is_ hr' him', gapOffset_add gpos hi hr him]
  -- an outer step is a supported step of the arrow
  have step1 : ∀ n ∈ gridSteps hD1 hE1, n < M →
      ∃ s ∈ gridSteps hD hE, s < m ∧ clock g s = n * a := by
    intro n hn hnM
    have n0 : 0 < n := by
      simp only [gridSteps, mem_filter, mem_Icc] at hn
      omega
    have nz : coeff n (ratio hD1 hE1) ≠ 0 := by
      simp only [gridSteps, mem_filter] at hn
      exact hn.2
    have lt : n * a < span A := by
      have h1 : n * a < M * a := Nat.mul_lt_mul_of_pos_right hnM (by omega)
      omega
    have z : coeff (n * a) (ratio h.left h.right) ≠ 0 := fun c => nz (zero2 n lt c)
    obtain ⟨s, sm, es⟩ := Rsup _ lt.le z
    have s0 : 0 < s := Nat.pos_of_ne_zero fun c => by
      rw [c, clock_zero] at es
      have := Nat.mul_pos n0 (show 0 < a by omega)
      omega
    have slt : s < m := mono.lt_iff_lt.1 (by omega)
    refine ⟨s, ?_, slt, es.symm⟩
    simp only [gridSteps, mem_filter, mem_Icc, ← hm]
    exact ⟨⟨by omega, sm⟩, fun c => z (es ▸ (Rz s sm).2 c)⟩
  have edge : ∀ r < a, ∀ x < M, Ret (r + x * a) ↔ Ret r := by
    intro r hr
    have pos : ∀ x < M, r + x * a ≤ T := by
      intro x hx
      have h1 : (x + 1) * a ≤ M * a := Nat.mul_le_mul_right _ hx
      rw [add_mul, one_mul] at h1
      omega
    have move : ∀ x y, StepAdj M (gridSteps hD1 hE1) x y → (Ret (r + x * a) ↔ Ret (r + y * a)) := by
      have fwd : ∀ x n, n ∈ gridSteps hD1 hE1 → x + n < M →
          (Ret (r + (x + n) * a) ↔ Ret (r + x * a)) := by
        intro x n hn hx
        obtain ⟨s, hs, sm, es⟩ := step1 n hn (by omega)
        have ee : r + (x + n) * a = r + x * a + clock g s := by rw [es, add_mul, add_assoc]
        rw [ee]
        exact shift s hs sm _ (ee ▸ pos _ hx)
      rintro x y ⟨hx, hy, n, hn, rfl | rfl⟩
      · exact (fwd x n hn hy).symm
      · exact fwd y n hn hx
    intro x hx
    have path := con1 0 (by omega) x hx
    have key : ∀ y, ReflTransGen (StepAdj M (gridSteps hD1 hE1)) 0 y →
        (Ret (r + y * a) ↔ Ret r) := by
      intro y hy
      induction hy with
      | refl => rw [zero_mul, add_zero]
      | tail _ st ih' => exact (move _ _ st).symm.trans ih'
    exact key x path
  have periodic : ∀ k ≤ T, (Ret k ↔ Ret (k % a)) := by
    intro k hk
    have ek : k % a + k / a * a = k := by rw [mul_comm]; exact Nat.mod_add_div _ _
    have ra : k % a < a := Nat.mod_lt _ (by omega)
    have le : k / a ≤ M := by
      by_contra c
      have h1 : (M + 1) * a ≤ k / a * a := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at h1
      omega
    rcases le.lt_or_eq with c | c
    · conv_lhs => rw [← ek]
      exact edge _ ra _ c
    obtain ⟨n, n0, nM, hn, -⟩ := exists_first_coeff_ratio hD1 hE1 co1 ne1
    rw [← hMd] at nM
    have mem : n ∈ gridSteps hD1 hE1 := by
      simp only [gridSteps, mem_filter, mem_Icc, ← hMd]
      exact ⟨⟨by omega, nM.le⟩, hn⟩
    obtain ⟨s, hs, sm, es⟩ := step1 n mem nM
    have e2 : k = k % a + (M - n) * a + clock g s := by
      rw [es, add_assoc, ← add_mul, Nat.sub_add_cancel nM.le, ← c]
      exact ek.symm
    have h1 := shift s hs sm (k % a + (M - n) * a) (by omega)
    rw [← e2] at h1
    exact h1.trans (edge _ ra _ (by omega))
  -- the number of retained times in a block divides every supported step
  set u := ((range a).filter Ret).card with hu
  have count : ∀ n, n * a ≤ T → ((range (n * a)).filter Ret).card = n * u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih' =>
      intro hn
      have e : (n + 1) * a = n * a + a := by ring
      rw [e] at hn ⊢
      have block : ((range a).filter fun x => Ret (n * a + x)).card = u := by
        rw [hu]
        refine congrArg card (filter_congr fun x hx => ?_)
        rw [mem_range] at hx
        rw [periodic (n * a + x) (by omega), add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hx]
      rw [range_add, filter_union, card_union_of_disjoint, ih' (by omega), filter_map,
        card_map, add_mul, one_mul]
      · exact congrArg (n * u + ·) block
      · refine disjoint_filter_filter (disjoint_left.2 fun x hx hx' => ?_)
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx'
        rw [mem_range] at hx
        simp only [addLeftEmbedding_apply] at hx
        omega
  have retained : ∀ s ≤ m, (range (clock g s)).filter Ret = (range s).image (clock g) := by
    intro s hs
    ext k
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hk, hr⟩
      have := mono.monotone hs
      obtain ⟨i, r, e, hi, hr', him⟩ := gap_cases (m := m) gpos (show k ≤ clock g m by omega)
      have r0 : r = 0 := by
        simp only [hRet] at hr
        rw [e, gapOffset_add gpos hi hr' him] at hr
        exact hr
      exact ⟨i, mono.lt_iff_lt.1 (by omega), by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨mono hi, retc i (by omega)⟩
  have dvd_u : ∀ s ∈ gridSteps hD hE, u ∣ s := by
    intro s hs
    have h' := hs
    simp only [gridSteps, mem_filter, mem_Icc, ← hm] at h'
    obtain ⟨⟨s1, sm⟩, sz⟩ := h'
    have nz : coeff (clock g s) (ratio h.left h.right) ≠ 0 := fun c => sz ((Rz s sm).1 c)
    have pos : 0 < clock g s := by
      have := mono (show 0 < s by omega)
      rwa [clock_zero] at this
    have le : clock g s ≤ span A := sA.symm ▸ mono.monotone sm
    obtain ⟨n, hn⟩ : a ∣ clock g s := gridDivisor_dvd pos le nz
    have h1 := count n (by rw [mul_comm, ← hn]; exact mono.monotone sm)
    rw [mul_comm n a, ← hn, retained s sm, card_image_of_injective _ mono.injective,
      card_range] at h1
    exact ⟨n, by rw [h1, mul_comm]⟩
  have u1 : u = 1 := by
    have : u ∣ gridDivisor hD hE := Finset.dvd_gcd fun s hs => dvd_u s hs
    rw [prim] at this
    exact Nat.dvd_one.1 this
  -- so the retained times are the multiples of the divisor
  have only : ∀ k ≤ T, (Ret k ↔ a ∣ k) := by
    intro k hk
    have mem0 : 0 ∈ (range a).filter Ret := by
      refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
      simpa [clock_zero] using retc 0 (Nat.zero_le _)
    have single : (range a).filter Ret = {0} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.2 mem0)
        (by rw [← hu, u1, card_singleton])).symm
    rw [periodic k hk, Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h'
      have : k % a ∈ (range a).filter Ret :=
        mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), h'⟩
      rwa [single, mem_singleton] at this
    · intro h'
      rw [h']
      exact (mem_filter.1 mem0).2
  have times : ∀ i ≤ m, clock g i = i * a := by
    intro i
    induction i with
    | zero => simp [clock_zero]
    | succ i ih' =>
      intro hi
      have h0 := ih' (by omega)
      have next := mono (show i < i + 1 by omega)
      have le := mono.monotone hi
      have ad : a ∣ clock g (i + 1) := (only _ le).1 (retc _ hi)
      have lower : (i + 1) * a ≤ clock g (i + 1) := by
        obtain ⟨n, hn⟩ := ad
        have : i < n := by
          by_contra c
          have h1 : a * n ≤ a * i := Nat.mul_le_mul_left _ (by omega)
          rw [mul_comm a i, ← h0, ← hn] at h1
          omega
        rw [hn, mul_comm a n]
        exact Nat.mul_le_mul_right _ this
      have r : Ret ((i + 1) * a) := (only _ (by omega)).2 (dvd_mul_left _ _)
      have mem : (i + 1) * a ∈ (range (clock g (i + 1) + 1)).filter Ret :=
        mem_filter.2 ⟨mem_range.2 (by omega), r⟩
      refine le_antisymm (not_lt.1 fun c => ?_) lower
      have mem' : (i + 1) * a ∈ (range (clock g (i + 1))).filter Ret :=
        mem_filter.2 ⟨mem_range.2 c, r⟩
      rw [retained _ hi, mem_image] at mem'
      obtain ⟨j, hj, ej⟩ := mem'
      rw [mem_range] at hj
      have h1 := mono.monotone (show j ≤ i by omega)
      rw [add_mul, one_mul] at ej
      omega
  have := times m le_rfl
  have h1 : m * 2 ≤ m * a := Nat.mul_le_mul_left _ (by omega)
  omega

/-- `lem:primitive-graph`, connectivity, in the form of `PrimitiveGraphStatement`, from the three
cited statements. -/
theorem primitiveGraph (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (N : ℕ) :
    PrimitiveGraphStatement N := fun hN _ _ hA hB co hne prim hsp =>
  stepConnected hP hfix hfaith hN hA hB co hne prim hsp

end SkewExistenceAyb.Grids
