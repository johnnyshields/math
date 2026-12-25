/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.DomainMoves

/-!
# End placements in the whole word, at any remainder of the span

`shields-2026-skew-existence-ayb.tex`, `subsec:displaced-placements`: the placements of the
whole word, on the four headings `F`, `F*`, `G`, `G*`.  Nothing is asked of the remainder of the
span `N` modulo the step `g`.

* `arc_rotate`: the entries of the turned word are the reflected entries.
* `placement_of_repeats`: every interval of reach at most `g` meeting the word has a placement `g`
  away from both ends, with the same residue of its start and the same entry.
* `repeats_of_signal`: the repetition at the first diagonal `q`, for both words of the pair and
  their turns, from `R[q+s] = 0`, `0 < s < g`.
* `displaced_placements`: the two together.

**Scope.**  `repeats_of_signal` and `displaced_placements` take a lower triangular comparison
(`ActiveFirst`).  The subsection's own setting, an earlier comparison of positive reach, is not
covered: there `placement_of_repeats` applies once the repetition of each word is supplied.  The
matched intervals, the weak heads and the mixed test are not covered either.

**Differs from the paper's route.**  The placements are obtained by translating by the first
diagonal, not by the margins of a matched interval.
-/

namespace SkewExistenceAyb.FullDiagonal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {g N q L T P : ℕ} {A F G : Diagram}

/-- The entries of the turned word are the reflected entries. -/
theorem arc_rotate (hA : IsConnectedSkew A) (hN : span A = N) (T : ℕ) (y : ℤ) :
    Cut.arc (isConnectedSkew_rotate hA) (span_rotate.trans hN) T y
      = Cut.arc hA hN T (N - y - T) := by
  let h : Coequal A A N := ⟨hA, hA, rfl, hN⟩
  have r : ∀ i j, i + j + N < N → SkewExistenceAyb.ent h.xM i j = 0 := fun i j c => by omega
  exact entry_rot (h := h) (hreach := r) T y

/-- **The end placements**: with the repetition near both ends, every interval of reach at most
`g` meeting the word has a placement `g` away from both ends. -/
theorem placement_of_repeats [NeZero g] (hA : IsConnectedSkew A) (hN : span A = N) (q0 : 0 < q)
    (gq : g ∣ q) (room : q + 4 * g ≤ N) (R : Repeats A N q g L) {L' : ℕ}
    (R' : Repeats (rotate A) N q g L') :
    ∀ T y, 1 ≤ T → T ≤ g → Cut.Valid N T y → ∃ z, Cut.Inner g N T z ∧
      (z : ZMod g) = (y : ZMod g) ∧ Cut.arc hA hN T z = Cut.arc hA hN T y := by
  have gq' : g ≤ q := Nat.le_of_dvd q0 gq
  refine Cut.placement_of_shift (c := Cut.arc hA hN) gq room q0
    (fun T y T1 Tg lo hi => Cut.arc_shift hA hN q0 gq' (by omega) R.le R.fit R.cut R.words
      R.at_q R.before_q T1 Tg lo hi) fun T y T1 Tg yN far => ?_
  have e := Cut.arc_shift (isConnectedSkew_rotate hA) (span_rotate.trans hN) q0 gq' (by omega)
    R'.le R'.fit R'.cut R'.words R'.at_q R'.before_q T1 Tg (y := (N : ℤ) - y - T) (by omega)
    (by omega)
  rw [arc_rotate hA hN, arc_rotate hA hN] at e
  rwa [show (N : ℤ) - (N - y - T) - T = y by ring,
    show (N : ℤ) - (N - y - T + q) - T = y - q by ring] at e

/-- **The repetition at the first diagonal**, on the first word and its turn. -/
theorem repeats_of_signal {h : Coequal F G N} (H : ActiveFirst h q) (hPq : P ∣ q)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → P ∣ i) (g0 : 0 < g) (gP : g ≤ P)
    (hR : ∀ s, 0 < s → s < g → coeff (q + s) h.ratio = 0) :
    ∃ L, Repeats F N q g L := by
  obtain ⟨L, gL, LN, cut, words, cq, cq1⟩ := Cut.exists_shift H hPq grid g0 gP hR
  exact ⟨L, gL, LN, cut, words, cq, cq1⟩

/-- The pair read in the other order. -/
theorem swapped (h : Coequal F G N) : ∃ h' : Coequal G F N, h'.xM = -h.xM := by
  refine ⟨⟨h.right, h.left, h.schur.symm, h.span_right⟩, ?_⟩
  change cM h.left h.span_left - cM h.right h.span_right
    = -(cM h.right h.span_right - cM h.left h.span_left)
  rw [neg_sub]

/-- **The first diagonal and the vanishing signal of the pair in the other order.** -/
theorem signal_swapped {h : Coequal F G N} (H : ActiveFirst h q) (g0 : 0 < g) (gq : g ≤ q)
    (hR : ∀ s, 0 < s → s < g → coeff (q + s) h.ratio = 0) :
    ∃ h' : Coequal G F N, ActiveFirst h' q ∧ (∀ i, h'.diagK i = -h.diagK i) ∧
      ∀ s, 0 < s → s < g → coeff (q + s) h'.ratio = 0 := by
  obtain ⟨h', x⟩ := swapped h
  have e : ∀ i j, SkewExistenceAyb.ent h'.xM i j = -SkewExistenceAyb.ent h.xM i j := by
    intro i j
    unfold SkewExistenceAyb.ent
    split_ifs
    · rw [x, Matrix.neg_apply]
    · rw [neg_zero]
  have k : ∀ i, h'.diagK i = -h.diagK i := fun i => e _ _
  have low : h'.Lower := fun i j ij jN => by rw [e, H.lower i j ij jN, neg_zero]
  refine ⟨h', ⟨low, H.pos, fun i hi => by rw [k, H.first i hi, neg_zero],
    by rw [k, neg_ne_zero]; exact H.active⟩, k, fun s s0 sg => ?_⟩
  -- the signal of the other order is the inverse
  have q0 := H.pos
  have one : ∀ {B : Diagram} (hB : IsConnectedSkew B), PowerSeries.constantCoeff (uS hB) = 1 :=
    fun hB => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have inv : h'.ratio * h.ratio = 1 := by
    change uS h'.right * (uS h'.left)⁻¹ * (uS h.right * (uS h.left)⁻¹) = 1
    change uS h.left * (uS h.right)⁻¹ * (uS h.right * (uS h.left)⁻¹) = 1
    rw [mul_assoc, ← mul_assoc (uS h.right)⁻¹,
      PowerSeries.inv_mul_cancel _ (by rw [one]; exact one_ne_zero), one_mul,
      PowerSeries.mul_inv_cancel _ (by rw [one]; exact one_ne_zero)]
  have c0 : ∀ {f : Coequal G F N}, PowerSeries.constantCoeff f.ratio = 1 := fun {f} => by
    rw [Coequal.ratio, map_mul, PowerSeries.constantCoeff_inv, one, one, inv_one, mul_one]
  have r0 : PowerSeries.constantCoeff h.ratio = 1 := by
    rw [Coequal.ratio, map_mul, PowerSeries.constantCoeff_inv, one, one, inv_one, mul_one]
  have below : ∀ n, 0 < n → n < q → coeff n h.ratio = 0 := by
    intro n n0 nq
    have same : ∀ t ≤ n, coeff t (uS h.right) = coeff t (uS h.left) := fun t ht => by
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, H.lag.2.1 t (by omega)]
    have agr : Agree n (uS h.right) (uS h.left) := fun t ht => same t ht
    have q1 : Agree n (uS h.right * (uS h.left)⁻¹) (uS h.left * (uS h.left)⁻¹) :=
      Agree.mul agr (fun _ _ => rfl)
    rw [Coequal.ratio, q1 n le_rfl,
      PowerSeries.mul_inv_cancel _ (by rw [one]; exact one_ne_zero), PowerSeries.coeff_one,
      ite_eq_right n0.ne']
  -- induction on the coefficients of the inverse
  have both : ∀ n, 0 < n → n < q + g → n ≠ q → coeff n h'.ratio = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro n0 nq ne
      have c := congrArg (coeff n) inv
      rw [PowerSeries.coeff_one, ite_eq_right n0.ne', PowerSeries.coeff_mul,
        Finset.sum_eq_single (n, 0)] at c
      · rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, r0, mul_one] at c
      · intro p hp ne'
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have p2 : 0 < p.2 := by
          refine Nat.pos_of_ne_zero fun z => ne' ?_
          exact Prod.ext (by omega) z
        by_cases z1 : p.1 = 0
        · have p2n : p.2 = n := by omega
          rw [p2n]
          rcases lt_or_ge n q with c' | c'
          · rw [below n n0 c', mul_zero]
          · obtain ⟨t, rfl⟩ : ∃ t, n = q + t := ⟨n - q, by omega⟩
            rw [hR t (by omega) (by omega), mul_zero]
        rcases lt_or_ge p.2 q with c' | c'
        · rw [below p.2 p2 c', mul_zero]
        rcases eq_or_lt_of_le c' with c'' | c''
        swap
        · obtain ⟨t, ht⟩ : ∃ t, p.2 = q + t := ⟨p.2 - q, by omega⟩
          rw [ht, hR t (by omega) (by omega), mul_zero]
        rw [ih p.1 (by omega) (by omega) (by omega) (by omega), zero_mul]
      · intro c'
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n)) c'
  exact both (q + s) (by omega) (by omega) (by omega)

/-- **The end placements of the whole word, on the four headings** (`subsec:displaced-placements`),
at any remainder of the span. -/
theorem displaced_placements [NeZero g] {h : Coequal F G N} (H : ActiveFirst h q) (hPq : P ∣ q)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → P ∣ i) (gP : g ≤ P) (gq : g ∣ q) (room : q + 4 * g ≤ N)
    (hR : ∀ s, 0 < s → s < g → coeff (q + s) h.ratio = 0)
    (hRt : ∀ s, 0 < s → s < g → coeff (q + s) h.rot.ratio = 0) :
    ∀ (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = N),
      A = F ∨ A = rotate F ∨ A = G ∨ A = rotate G →
      ∀ T y, 1 ≤ T → T ≤ g → Cut.Valid N T y → ∃ z, Cut.Inner g N T z ∧
        (z : ZMod g) = (y : ZMod g) ∧ Cut.arc hA hN T z = Cut.arc hA hN T y := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have q0 := H.pos
  have gq' : g ≤ q := Nat.le_of_dvd q0 gq
  have gridr : ∀ i ≤ N, h.rot.diagK i ≠ 0 → P ∣ i := fun i hi c =>
    grid i hi (by rwa [h.diagK_rot, neg_ne_zero] at c)
  -- the four repetitions
  obtain ⟨L1, R1⟩ := repeats_of_signal H hPq grid g0 gP hR
  obtain ⟨L2, R2⟩ := repeats_of_signal H.rot hPq gridr g0 gP hRt
  obtain ⟨h', H', k', hR'⟩ := signal_swapped H g0 gq' hR
  obtain ⟨L3, R3⟩ := repeats_of_signal H' hPq
    (fun i hi c => grid i hi (by rwa [k', neg_ne_zero] at c)) g0 gP hR'
  obtain ⟨h'', H'', k'', hR''⟩ := signal_swapped H.rot g0 gq' hRt
  obtain ⟨L4, R4⟩ := repeats_of_signal H'' hPq
    (fun i hi c => gridr i hi (by rwa [k'', neg_ne_zero] at c)) g0 gP hR''
  intro A hA hN which
  have two : ∀ {B : Diagram} (hB : IsConnectedSkew B) (hBN : span B = N) {L L' : ℕ},
      Repeats B N q g L → Repeats (rotate B) N q g L' →
      (∀ T y, 1 ≤ T → T ≤ g → Cut.Valid N T y → ∃ z, Cut.Inner g N T z ∧
        (z : ZMod g) = (y : ZMod g) ∧ Cut.arc hB hBN T z = Cut.arc hB hBN T y) ∧
      (∀ T y, 1 ≤ T → T ≤ g → Cut.Valid N T y → ∃ z, Cut.Inner g N T z ∧
        (z : ZMod g) = (y : ZMod g) ∧
          Cut.arc (isConnectedSkew_rotate hB) (span_rotate.trans hBN) T z
            = Cut.arc (isConnectedSkew_rotate hB) (span_rotate.trans hBN) T y) := by
    intro B hB hBN L L' R R'
    have direct := placement_of_repeats hB hBN q0 gq room R R'
    refine ⟨direct, fun T y T1 Tg v => ?_⟩
    have vy : Cut.Valid N T (N - y - T) := Cut.valid_turn v
    obtain ⟨z, iz, ez, cz⟩ := direct T (N - y - T) T1 Tg vy
    refine ⟨N - z - T, by unfold Cut.Inner at iz ⊢; omega, ?_, ?_⟩
    · push_cast at ez ⊢
      rw [ez]
      ring
    · rw [arc_rotate hB hBN, arc_rotate hB hBN, show (N : ℤ) - (N - z - T) - T = z by ring, cz]
  have pF := two h.left h.span_left R1 R2
  have pG := two h.right h.span_right R3 R4
  rcases which with rfl | rfl | rfl | rfl
  · exact pF.1
  · exact pF.2
  · exact pG.1
  · exact pG.2

end SkewExistenceAyb.FullDiagonal
