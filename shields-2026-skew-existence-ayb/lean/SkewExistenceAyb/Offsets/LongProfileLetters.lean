/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongDomains
import SkewExistenceAyb.CutDomains.LeafSlabs

/-!
# The letters of the long-placement profiles

A coefficient in the first `b` inputs sees only the piece opened there, which has width at
most `b+c`. Together with the bounded raw log row, this gives the letter bound for the high
ordered derivative. It applies anew inside every domain carrying the inherited measurements.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.CutDomains SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G : Diagram} {N b c d : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

private theorem long_uA_letters (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) {n : ℕ+} {i : ℕ} (ib : i < b) (ni : i + (b + c) < n) :
    dh n (uA h.left i) = 0 := by
  by_cases end_ : span F ≤ n
  · exact dh_uA h.left end_ i
  have sp := h.span_left
  by_cases cut : heightB F i = 1
  · obtain ⟨P, hP, Pn, -, agreement⟩ := exists_prefix h.left ⟨by omega, cut⟩
    rw [← agreement i le_rfl]
    exact dh_uA hP (by omega) i
  obtain ⟨a, l, E, I, pos, ai, il⟩ := exists_item_cover h.left (by omega : i < span F) cut
  have fit := h.span_left ▸ I.lt_span
  have width := (long_initial_piece_bound h S growth pos fit (by omega)).1
  obtain ⟨P, hP, Pn, -, agreement⟩ := exists_prefix h.left I.cut_right
  rw [← agreement i (by omega)]
  exact dh_uA hP (by rw [Nat.add_sub_cancel_left] at width; omega) i

/-- No letter of index above `b+c+u` occurs in a measured profile of grade `u`.
At grade zero the exceptional class is, as in `ShorterLists`, not given a physical value. -/
theorem long_profile_letters (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (room : 2 * b + c ≤ N)
    {u : ℕ} (ub : u < b) (z : ZMod b) (off : u = 0 → z ≠ 0)
    (n : ℕ+) (bound : b + c + u < (n : ℕ)) : dh n (Fu u z) = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have cw := S.width
  have step := S.step
  let start := max 1 (u - c + 1)
  let i := start + (z - (start : ZMod b)).val
  have rep : (i : ZMod b) = z := by
    dsimp [i]
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  have lt := (z - (start : ZMod b)).val_lt
  have istart : i < start + b := Nat.add_lt_add_left lt start
  have startle : start ≤ u + 1 := by dsimp [start]; omega
  have ii : i + c ≤ b + c + u := by omega
  have i0 : 0 < i := by dsimp [i, start]; omega
  have ui : u < i + c := by dsimp [i, start]; omega
  have inn : i + c < (n : ℕ) := ii.trans_lt bound
  have iN : i + c < N := by omega
  let R := h.turn
  have reach : R.ReachLE c := fun i j _ _ e => S.reach i j (by omega)
  have R' := shorter_lists_rot h S
  have grows' := offsetGrowth_neg growth
  have weight : ∀ m ≤ u, dh n (coeff m (wS R.left)) = 0 := by
    intro m mu
    unfold wS
    refine dh_coeff_mul_zero n ?_ ?_
    · intro k hk
      simpa only [uS, PowerSeries.coeff_mk] using long_uA_letters h S growth (by omega) (by omega)
    · intro k hk
      simpa only [uS, PowerSeries.coeff_mk] using
        long_uA_letters h.rot R' grows' (i := k) (by omega) (by omega)
  have dzlog : ∀ s : ℕ+, dh s (coeff i (zlog R.right) - coeff i (zlog R.left)) =
      i * (coeff i (qS R.right s) - coeff i (qS R.left s)) := fun s => by
    rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, mul_sub]
  have absent : coeff i (qS R.right n) - coeff i (qS R.left n) = 0 := by
    by_cases fits : (n : ℕ) ≤ N
    · exact R.reach_bound reach n fits (by omega) (by
        rwa [show N - (N - c) = c by omega])
    · have zero : ∀ {A : Diagram} (hA : IsConnectedSkew A), span A = N → qS hA n = 0 := by
        intro A hA sp
        rw [qS, dS_uS_eq_zero hA (by rw [sp]; omega), zero_mul]
      change coeff i (qS R.right n) - coeff i (qS R.left n) = 0
      rw [zero R.right R.span_right, zero R.left R.span_left, sub_self]
  have raw : ∀ s : ℕ+, dh n (coeff i (qS R.right s) - coeff i (qS R.left s)) = 0 := by
    intro s
    have commute := dh_comm n s (coeff i (zlog R.right) - coeff i (zlog R.left))
    have dn : dh n (i : HField) = 0 := by
      have e := dh_algebraMap n (i : Lambda)
      simpa only [map_natCast, Derivation.map_natCast, map_zero] using e
    rw [dzlog, dzlog, absent, mul_zero, dh_zero, dh_mul, dn, zero_mul, zero_add] at commute
    exact (mul_eq_zero.mp commute).resolve_left (Nat.cast_ne_zero.mpr i0.ne')
  have row : ∀ v ≤ u, dh n (R.rx i (i + c - v)) = 0 := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro vu
      let j : ℕ+ := ⟨i + c - v, by omega⟩
      have jc : (j : ℕ) = i + c - v := rfl
      have formula := R.qdiff_eq_sum reach (i := i) (by omega) j (by omega) (n := v + 1) (by omega)
      rw [sum_range_succ'] at formula
      have d := congrArg (dh n) formula
      rw [raw, dh_add, dh_sum, sum_eq_zero, zero_add] at d
      · have w0 : coeff 0 (wS R.left) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
            PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]
        simpa only [add_zero, w0, mul_one, jc] using d.symm
      · intro t ht
        have tv := mem_range.mp ht
        rw [jc, show i + c - v + (t + 1) = i + c - (v - (t + 1)) by omega,
          dh_mul, ih _ (by omega) (by omega), weight _ (by omega), zero_mul, mul_zero, add_zero]
  have value : R.rx i (i + c - u) = Fu u z := by
    unfold Coequal.rx
    rw [show N - (i + c - u) = N + u - (0 + c) - i by omega, ← rep]
    exact S.lists u ub i i0 (by omega) (by omega)
      (fun u0 hi => off u0 (by rw [← rep, (ZMod.natCast_eq_zero_iff _ _).2 hi])) (by omega)
  rw [← value]
  exact row u le_rfl

/-- At a fitted high-reach placement, the ordered derivatives on the root and a long domain
are equal. The common measured value and the letter cutoff are produced, not assumed. -/
theorem long_derivative_in_domain {D D' : Diagram} {a l T t i i' : ℕ}
    (h : Coequal F G N) (S : ShorterLists h 0 b c d Fu)
    (growth : OffsetGrowth Fu 0 d b) (M : Matched (D := D) (D' := D') h.turn a l)
    (bl : 2 * b + c ≤ l) (lc : (l : ZMod b) = c)
    (ν : ∀ k, 0 < k → k < b → coeff k (M.left.nu h.left) = 0)
    (μ : ∀ k, 0 < k → k < b → coeff k (M.left.mu h.left) = 0)
    (Tc : c < T) (Tt : T ≤ t) (tb : t ≤ b)
    (i0 : 0 < i) (i'0 : 0 < i') (same : (i : ZMod b) = i')
    (off : t = T → (i : ZMod b) ≠ 0)
    (fi : t - T ≤ i + c) (fi' : t - T ≤ i' + c)
    (in_ : i + c < N + (t - T)) (in' : i' + c < l + (t - T))
    (iN : i ≤ N) (i'l : i' ≤ l) :
    let child := long_domain_lists h S M bl lc ν μ
    (h.turn.board (0 + c) S.reach).deriv i (N + (t - T) - (0 + c) - i) (N - t) =
      (M.coequal.turn.turn.board (0 + c) child.reach).deriv
        i' (l + (t - T) - (0 + c) - i') (l - t) := by
  let child := long_domain_lists h S M bl lc ν μ
  let v := t - T
  have vb : v < b := by dsimp [v]; omega
  have al := M.lt_top
  have good : v = 0 → (i : ZMod b) ≠ 0 := fun e => off (by dsimp [v] at e; omega)
  have val : ent h.turn.xM i (N + v - (0 + c) - i) = Fu v i := by
    exact S.lists v vb i i0 (by omega) (by omega)
      (fun v0 di => good v0 ((ZMod.natCast_eq_zero_iff _ _).2 di)) iN
  have val' : ent M.coequal.turn.turn.xM i' (l + v - (0 + c) - i') = Fu v i := by
    rw [same]
    exact child.lists v vb i' i'0 (by omega) (by omega)
      (fun v0 di => good v0 (same.trans ((ZMod.natCast_eq_zero_iff _ _).2 di))) i'l
  let L := b + c + v + 1
  have cutoff₁ : L ≤ N := by dsimp [L, v]; omega
  have cutoff₂ : L ≤ l := by dsimp [L, v]; omega
  change (h.turn.board (0 + c) S.reach).deriv i (N + v - (0 + c) - i) (N - t) =
    (M.coequal.turn.turn.board (0 + c) child.reach).deriv i' (l + v - (0 + c) - i') (l - t)
  refine deriv_eq_deriv h.turn M.coequal.turn.turn S.reach child.reach
    (by omega) (by omega) cutoff₁ cutoff₂ (val.trans val'.symm) ?_ ?_
  · intro n hn
    rw [val]
    have np : 0 < n := by dsimp [L] at hn; omega
    apply long_profile_letters h S growth (by omega) vb (i : ZMod b) good n.toPNat'
    rw [Nat.toPNat'_coe, ite_eq_left np]
    dsimp [L] at hn
    omega
  · intro m hm
    exact (coeff_wS_inv_item M.left h.left ν μ m (by dsimp [L, v] at hm; omega)).symm

end SkewExistenceAyb.Offsets
