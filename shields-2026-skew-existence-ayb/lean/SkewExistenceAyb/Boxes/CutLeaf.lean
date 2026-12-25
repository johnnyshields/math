/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutChild
import SkewExistenceAyb.EquationsLate.ProperBlock

/-!
# Leaf gauges and the long entries of the smallest domain

On the lower comparison of `lem:two-cuts`, with the domains of `subsec:full-domains` (the word and
the positive items wider than `b + c`, recursively; `FullDiagonal.domEntry`):

* `item_reach`, `item_leading`: every matched item of the comparison has a comparison of reach
  `0`, and an aligned one of length `c` modulo `b` inherits the leading cycle.  No gauge is used.
* `leaf_nu_eq_one`, `leaf_gauges`: both gauges of a leaf (width `b + c`) are one through order
  `c`; at order `c` with `B 0 ≠ 0` by the relative column zero.
* `canon_large_zero`: **the long entries vanish**: a strict entry of the smallest domain, of reach
  at least `b` with a private endpoint, is zero.
* `kernel_near_end`: at a position strictly inside a child and within `b` of its opening, the entry
  of the parent's kernel is that of the child's, which is the entry of the smallest domain.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function Matrix SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
open SkewExistenceAyb.EquationsLate (brX raw_row proper_period_X)
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-! ## The comparison of a matched item -/

theorem lower_of_reach (reach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) :
    h.Lower := fun i j ij jN => reach i (N - j) (by omega)

/-- The gauges of the two words agree below the width. -/
theorem item_gauges_agree (reach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0)
    (M : Matched (D := D) (D' := D') h a l) :
    (∀ k < l, coeff k (M.left.nu h.left) = coeff k (M.right.nu h.right)) ∧
      ∀ k < l, coeff k (M.left.mu h.left) = coeff k (M.right.mu h.right) :=
  have hμ := lower_mu_agree reach M
  ⟨Lists.nu_agree M hμ, hμ⟩

/-- Below the last row and column the ambient difference is the conjugate of the intrinsic one. -/
theorem item_block (reach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0)
    (M : Matched (D := D) (D' := D') h a l) {x y : ℕ} (hx : x < l) (hy : y < l) :
    SkewExistenceAyb.ent h.xM (a + x) (N - (a + l - y))
      = ∑ p ∈ range (x + 1), ∑ q ∈ range (y + 1),
          coeff (x - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left)
            * SkewExistenceAyb.ent M.coequal.xM p q := by
  obtain ⟨ν, μ⟩ := item_gauges_agree reach M
  rw [xM_local M hx.le hy.le, add_eq_left]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  rw [← ν (x - p) (by omega), ← μ (y - q) (by omega), sub_self, zero_mul]

/-- **The comparison of a matched item has reach `0`.** -/
theorem item_reach (reach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0)
    (M : Matched (D := D) (D' := D') h a l) :
    ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent M.coequal.xM i j = 0 := by
  have hN := M.lt_top
  have c0 := constantCoeff_nu M.left h.left
  have one : coeff 0 (M.left.nu h.left) = 1 ∧ coeff 0 (M.left.mu h.left) = 1 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using c0
  have vanish : ∀ s x y, x + y = s → x + y + 0 < l →
      SkewExistenceAyb.ent M.coequal.xM x y = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro x y e q
      have d := item_block reach M (x := x) (y := y) (by omega) (by omega)
      rw [reach _ _ (by omega), sum_eq_single_of_mem x (self_mem_range_succ _) ?_,
        sum_eq_single_of_mem y (self_mem_range_succ _) ?_, Nat.sub_self, Nat.sub_self, one.1,
        one.2, one_mul, one_mul] at d
      · exact d.symm
      · intro q' hq ne
        rw [mem_range] at hq
        rw [ih (x + q') (by omega) x q' rfl (by omega), mul_zero]
      · intro p hp ne
        rw [mem_range] at hp
        refine sum_eq_zero fun q' hq => ?_
        rw [mem_range] at hq
        rw [ih (p + q') (by omega) p q' rfl (by omega), mul_zero]
  exact fun x y q => vanish _ x y rfl q

/-- **The proper diagonal of a matched item is that of the word**, with no gauge. -/
theorem item_diag (reach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0)
    (M : Matched (D := D) (D' := D') h a l) {i : ℕ} (i0 : 0 < i) (il : i < l) :
    SkewExistenceAyb.ent M.coequal.xM i (l - i)
      = SkewExistenceAyb.ent h.xM (a + i) (N - (a + i)) := by
  have hN := M.lt_top
  have c0 := constantCoeff_nu M.left h.left
  have one : coeff 0 (M.left.nu h.left) = 1 ∧ coeff 0 (M.left.mu h.left) = 1 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using c0
  have vD := item_reach reach M
  have d := item_block reach M (x := i) (y := l - i) il (by omega)
  rw [show N - (a + l - (l - i)) = N - (a + i) by omega,
    sum_eq_single_of_mem i (self_mem_range_succ _) ?_,
    sum_eq_single_of_mem (l - i) (self_mem_range_succ _) ?_, Nat.sub_self, Nat.sub_self, one.1,
    one.2, one_mul, one_mul] at d
  · exact d.symm
  · intro q hq ne
    rw [mem_range] at hq
    rw [vD i q (by omega), mul_zero]
  · intro p hp ne
    rw [mem_range] at hp
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    rw [vD p q (by omega), mul_zero]

/-- **An aligned item of length `c` modulo `b` inherits the leading cycle.** -/
theorem item_leading (L : LowerFacts (h.board 0 hreach) b c B)
    (least : ∀ p, Periodic B p → p = 0) (cb : c < b) (M : Matched (D := D) (D' := D') h a l)
    (ha : b ∣ a) (hl : (l : ZMod b) = c) : LeadingCycle M.coequal 0 b c b B := by
  have b0 : 0 < b := by omega
  have hN := M.lt_top
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  refine
    { reach := fun i j _ _ ij => item_reach hreach M i j (by omega)
      lt_step := b0
      step_dvd := dvd_rfl
      pos := b0
      span_eq := hl
      values := fun i i1 il ex => ?_
      blank := fun k k1 k0 => by omega
      odd := fun x => by rw [Nat.cast_zero, sub_zero]; exact L.odd x
      least := fun t ht => least t ht }
  have il' : i < l := by omega
  change SkewExistenceAyb.ent M.coequal.xM i (l - i) = B i
  rw [item_diag hreach M (by omega) il']
  have d := L.diag (a + i) (by omega) (show a + i < N by omega)
    (fun c0 q => ex ⟨c0, (Nat.dvd_add_right ha).1 q⟩)
  have e := arm_eq_ent (h := h) (hreach := hreach) (u := 0) (i := a + i) (Nat.zero_le _) (by omega)
  rw [Nat.sub_zero, d] at e
  rw [← e, Nat.cast_add, az, zero_add]

theorem ent_xM_zero_row {F G : Diagram} {n : ℕ} (k : Coequal F G n) (q : ℕ) :
    SkewExistenceAyb.ent k.xM 0 q = 0 := by
  by_cases hq : q < n + 1
  · rw [ent_of_lt _ (Nat.succ_pos n) hq]
    exact k.xM_zero_row _
  · exact dite_eq_right fun c => hq c.2

/-! ## The gauges of a leaf -/

/-- **Heat annihilation on the raw rows**: `∑_s [Q_G - Q_F]_{p,s} h_s = 0`. -/
theorem raw_heat (h : Coequal F G N) {p : ℕ} (pN : p < N + 1) :
    ∑ s ∈ range (N + 1), SkewExistenceAyb.ent h.dQ p s * coeff s hS = 0 := by
  have z := column_zero h ⟨p, pN⟩
  rw [Coequal.compensator, ← Matrix.mul_assoc, h.xM_mul_hankelW, mul_apply] at z
  rw [← Fin.sum_univ_eq_sum_range (fun s => SkewExistenceAyb.ent h.dQ p s * coeff s hS)]
  refine (sum_congr rfl fun s _ => ?_).trans z
  rw [ent_of_lt _ pN s.isLt]
  refine congrArg₂ (· * ·) rfl ?_
  rw [toep, of_apply, ite_eq_left (Fin.zero_le s), Fin.val_zero, Nat.sub_zero]

theorem coeff_hS_zero : coeff 0 hS = 1 := by
  rw [hS, PowerSeries.coeff_mk]
  simp [hK, hPos]

/-- **The relative column zero of an item** agrees with that of the word, at proper outputs. -/
theorem raw_column_zero (lower : h.Lower) (M : Matched (D := D) (D' := D') h a l) {p : ℕ}
    (p0 : 0 < p) (pl : p < l) :
    SkewExistenceAyb.ent M.coequal.dQ p 0 = SkewExistenceAyb.ent h.dQ p 0 := by
  have hN := M.lt_top
  have lowD := M.lower_intrinsic lower
  have past : ∀ {E E' : Diagram} {n : ℕ} (k : Coequal E E' n), k.Lower → p ≤ n → ∀ s, p < s →
      s ≤ n → SkewExistenceAyb.ent k.dQ p s = 0 := by
    intro E E' n k low pn s ps sn
    rw [raw_row k low pn sn, Icc_eq_empty (by omega), sum_empty]
  have first : ∀ {E E' : Diagram} {n : ℕ} (k : Coequal E E' n), k.Lower → p < n →
      SkewExistenceAyb.ent k.dQ p 0
        = -∑ s ∈ range p, SkewExistenceAyb.ent k.dQ p (s + 1) * coeff (s + 1) hS := by
    intro E E' n k low pn
    have z := raw_heat k (p := p) (by omega)
    rw [sum_range_succ', coeff_hS_zero, mul_one] at z
    rw [eq_neg_iff_add_eq_zero, add_comm, ← z]
    congr 1
    refine sum_subset (range_mono pn.le) fun s sn sp => ?_
    rw [mem_range] at sn sp
    rw [past k low pn.le (s + 1) (by omega) (by omega), zero_mul]
  rw [first M.coequal lowD pl, first h lower (by omega)]
  refine congrArg _ (sum_congr rfl fun s hs => ?_)
  rw [mem_range] at hs
  rw [M.raw_agree lower p0 pl (by omega : 0 < s + 1) (by omega)]

/-- **The leaf gauge of the row**, through order `c`; at order `c` with `B 0 ≠ 0` given the column
gauge below. -/
theorem leaf_nu_step (L : LowerFacts (h.board 0 hreach) b c B)
    (least : ∀ p, Periodic B p → p = 0) (cb : c < b)
    (M : Matched (D := D) (D' := D') h a l) (ha : b ∣ a) (el : l = b + c) :
    ∀ s, 0 < s → s ≤ c →
      (s = c → B 0 ≠ 0 → ∀ t, 0 < t → t < s → coeff t (M.left.mu h.left) = 0) →
      coeff s (M.left.nu h.left) = 0 := by
  have b0 : 0 < b := by omega
  have : NeZero b := ⟨b0.ne'⟩
  have lower := lower_of_reach hreach
  have hN := M.lt_top
  have a0 : 0 < a := M.left.one_le
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  obtain ⟨k, hk⟩ := ha
  have ak : a = k * b := by rw [hk, mul_comm]
  have lN : (h.board 0 hreach).l = N := rfl
  set ν := M.left.nu h.left with hν
  have c01 := constantCoeff_nu M.left h.left
  have one : coeff 0 ν = 1 ∧ coeff 0 (M.left.mu h.left) = 1 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using c01
  have br : ∀ u i, u ≤ i → i ≤ N → brX h i (i - u) = (h.board 0 hreach).arm u i := by
    intro u i ui iN
    exact (arm_eq_ent (h := h) (hreach := hreach) ui iN).symm
  -- the measured lists translate by `a`
  have period : ∀ u i, u < b → u ≤ i → i + a < N → 0 < i → (u = 0 → c = 0 → ¬b ∣ i) →
      (0 < c → u = b - c → ¬b ∣ i) →
      (h.board 0 hreach).arm u (i + a) = (h.board 0 hreach).arm u i := by
    intro u i ub ui iN i0 ex0 ex
    rcases Nat.eq_zero_or_pos u with u0 | u0
    · have nd : c = 0 → ¬b ∣ i + a := fun c0 q =>
        ex0 u0 c0 ((Nat.dvd_add_left ⟨k, hk⟩).1 q)
      rw [u0, L.diag i i0 (by rw [lN]; omega) (ex0 u0),
        L.diag (i + a) (by omega) (by rw [lN]; omega) nd, Nat.cast_add, az, add_zero]
    rw [ak]
    exact arm_period L u0 ub ui ex k (by rw [lN, ← ak]; omega)
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro s0 sc colμ
  have sZ : (s : ZMod b) ≠ 0 := zmod_ne_zero_of_lt s0 (by omega)
  have sb : s < b := by omega
  -- the period identity at order `s`, with only the top offset left
  have per : ∀ j, 0 < j → j + s < l → (0 < c → s = b - c → ¬b ∣ j + s) →
      coeff s ν * ((h.board 0 hreach).arm 0 (a + j + s) - (h.board 0 hreach).arm 0 j) = 0 := by
    intro j j0 jl ex
    have p := proper_period_X M lower (j := j) (v := s) j0 jl
    rw [← hν, sum_range_succ', sum_eq_single_of_mem (s - 1) (mem_range.2 (by omega))] at p
    swap
    · intro t ht ne
      rw [mem_range] at ht
      rw [ih (t + 1) (by omega) (by omega) (by omega) (fun e => by omega), zero_mul]
    have e1 : brX h (a + j + s) (a + j + (s - 1 + 1)) = (h.board 0 hreach).arm 0 (a + j + s) := by
      rw [show a + j + (s - 1 + 1) = a + j + s - 0 by omega]
      exact br 0 _ (Nat.zero_le _) (by omega)
    have e2 : brX h (j + s - (s - 1 + 1)) j = (h.board 0 hreach).arm 0 j := by
      rw [show j + s - (s - 1 + 1) = j by omega, show brX h j j = brX h j (j - 0) by rw
        [Nat.sub_zero]]
      exact br 0 _ (Nat.zero_le _) (by omega)
    have e3 : brX h (a + j + s) (a + j + 0) = (h.board 0 hreach).arm s (a + j + s) := by
      rw [show a + j + 0 = a + j + s - s by omega]
      exact br s _ (by omega) (by omega)
    have e4 : brX h (j + s - 0) j = (h.board 0 hreach).arm s (j + s) := by
      rw [show brX h (j + s - 0) j = brX h (j + s) (j + s - s) by
        rw [Nat.sub_zero, Nat.add_sub_cancel]]
      exact br s _ (by omega) (by omega)
    have same : (h.board 0 hreach).arm s (a + j + s) = (h.board 0 hreach).arm s (j + s) := by
      rw [show a + j + s = j + s + a by omega]
      exact period s (j + s) sb (by omega) (by omega) (by omega) (by omega) ex
    rw [show s - 1 + 1 = s by omega] at p e1 e2
    rw [e1, e2, e3, e4, same, sub_self, mul_zero, add_zero] at p
    exact p
  -- the diagonal values
  have diag : ∀ i, 0 < i → i < N → (c = 0 → ¬b ∣ i) → (h.board 0 hreach).arm 0 i = B i :=
    fun i i0 iN ex => L.diag i i0 (by rw [lN]; exact iN) ex
  have c0 : 0 < c := by omega
  have moved : ∀ j : ℕ, 0 < j → j + s < l →
      (h.board 0 hreach).arm 0 (a + j + s) - (h.board 0 hreach).arm 0 j
        = B ((j : ZMod b) + s) - B j := by
    intro j j0 jl
    rw [diag (a + j + s) (by omega) (by omega) (fun h0 => absurd h0 c0.ne'),
      diag j j0 (by omega) (fun h0 => absurd h0 c0.ne'), Nat.cast_add, Nat.cast_add, az, zero_add]
  -- it suffices to move one level of the cycle
  have finish : (B 0 ≠ 0 → s = c → coeff s ν = 0) → coeff s ν = 0 := by
    intro col
    by_cases top : s = c ∧ B 0 ≠ 0
    · exact col top.2 top.1
    by_contra nz
    refine sZ (least _ (periodic_of_one_exception B (c : ZMod b) (s : ZMod b)
      (if s = c then 0 else -(s : ZMod b)) L.odd fun z hz hBz => ?_))
    by_cases sc' : s = c
    · -- at order `c`, with a blank diagonal at zero
      have B0 : B 0 = 0 := by
        by_contra q
        exact top ⟨sc', q⟩
      rw [ite_eq_left sc'] at hz
      have zv : 0 < z.val := Nat.pos_of_ne_zero fun e => hz ((ZMod.val_eq_zero z).1 e)
      have zb := ZMod.val_lt z
      have zz : (z.val : ZMod b) = z := ZMod.natCast_zmod_val z
      by_cases ex : c = b - c ∧ b ∣ z.val + c
      · -- then `z = -c`, where the increment is `B 0 - B (-c) = 0`
        have e : z + (s : ZMod b) = 0 := by
          rw [sc', ← zz, ← Nat.cast_add]
          exact (ZMod.natCast_eq_zero_iff _ _).2 ex.2
        have zc : z = c := by
          have cc : (c : ZMod b) + c = 0 := by
            rw [← Nat.cast_add, show c + c = b by omega, self]
          rw [sc'] at e
          linear_combination e - cc
        refine absurd ?_ hBz
        have o := L.odd 0
        rw [sub_zero] at o
        rw [zc, o, B0, neg_zero]
      have p := per z.val zv (by omega) (fun _ q d => ex ⟨by omega, by rwa [sc'] at d⟩)
      rw [moved z.val zv (by omega), zz] at p
      exact sub_eq_zero.1 ((mul_eq_zero.1 p).resolve_left nz)
    · -- below order `c` every residue is available
      rw [ite_eq_right sc'] at hz
      have slt : s < c := lt_of_le_of_ne sc sc'
      obtain ⟨j, j0, jb, jz⟩ : ∃ j : ℕ, 0 < j ∧ j ≤ b ∧ (j : ZMod b) = z := by
        rcases Nat.eq_zero_or_pos z.val with v | v
        · exact ⟨b, b0, le_rfl, by rw [self, (ZMod.val_eq_zero z).1 v]⟩
        · exact ⟨z.val, v, (ZMod.val_lt z).le, ZMod.natCast_zmod_val z⟩
      have ex : ¬b ∣ j + s := fun d => by
        have q := (ZMod.natCast_eq_zero_iff _ _).2 d
        rw [Nat.cast_add, jz] at q
        exact hz (eq_neg_of_add_eq_zero_left q)
      have p := per j j0 (by omega) (fun _ _ => ex)
      rw [moved j j0 (by omega), jz] at p
      exact sub_eq_zero.1 ((mul_eq_zero.1 p).resolve_left nz)
  refine finish fun B0 sc' => ?_
  -- order `c` with `B 0 ≠ 0`: the relative column zero
  subst sc'
  have low : ∀ t, 0 < t → t < s → coeff t ν = 0 := fun t t0 ts =>
    ih t ts t0 (by omega) (fun e => by omega)
  have lowμ := colμ rfl B0
  set μ := M.left.mu h.left with hμ
  have vD := item_reach hreach M
  have cl : s < l := by omega
  have diagD : SkewExistenceAyb.ent M.coequal.xM s (l - s) = B s := by
    rw [item_diag hreach M s0 cl]
    have e := br 0 (a + s) (Nat.zero_le _) (by omega)
    unfold brX at e
    simp only [Nat.sub_zero] at e
    rw [e, diag (a + s) (by omega) (by omega) (fun h0 => absurd h0 c0.ne'), Nat.cast_add, az,
      zero_add]
  -- the entries of the word in the row of the item, columns `a + r`, `0 < r ≤ s`
  have inner : ∀ r, 0 < r → r ≤ s → brX h (a + s) (a + r) = brX M.coequal s r := by
    intro r r0 rs
    have d := item_block hreach M (x := s) (y := l - r) cl (by omega)
    rw [show a + l - (l - r) = a + r by omega] at d
    change SkewExistenceAyb.ent h.xM (a + s) (N - (a + r))
      = SkewExistenceAyb.ent M.coequal.xM s (l - r)
    rw [d, sum_eq_single_of_mem s (self_mem_range_succ _) ?_,
      sum_eq_single_of_mem (l - r) (self_mem_range_succ _) ?_, Nat.sub_self, Nat.sub_self,
      one.1, ← hμ, one.2, one_mul, one_mul]
    · intro q hq ne
      rw [mem_range] at hq
      rcases lt_or_ge (l - r - q) s with t | t
      · rw [← hμ, lowμ _ (by omega) t, mul_zero, zero_mul]
      · rw [vD s q (by omega), mul_zero]
    · intro p hp ne
      rw [mem_range] at hp
      refine sum_eq_zero fun q hq => ?_
      rw [mem_range] at hq
      rcases lt_or_ge (s - p) s with t | t
      · rw [← hν, low _ (by omega) t, zero_mul, zero_mul]
      · rw [vD p q (by omega), mul_zero]
  -- the column `a`
  have opening : brX h (a + s) a = brX M.coequal s 0 + coeff s μ * B s + coeff s ν * B 0 := by
    have d := xM_local M (x := s) (y := l) (by omega) le_rfl
    rw [show a + l - l = a by omega] at d
    obtain ⟨νa, μa⟩ := item_gauges_agree hreach M
    have d0 := xM_local M (x := 0) (y := l) (by omega) le_rfl
    rw [show a + l - l = a by omega, Nat.add_zero, sum_range_one, sum_range_one] at d0
    simp only [Nat.sub_self] at d0
    have nu0 : coeff 0 (M.right.nu h.right) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.right h.right).1]
    set Δ := coeff l (M.right.mu h.right) - coeff l μ with hΔ
    set χ := (chi M.left.connected)⁻¹ with hχ
    -- the second sum keeps only the column `0` of the intrinsic kernel
    have col0 : ∀ p, SkewExistenceAyb.ent (cM M.right.connected M.right.span_eq) p 0 = 0 :=
      fun p => ent_cM_col_zero M.right.connected M.right.span_eq p
    have second : ∀ x ≤ s, ∑ p ∈ range (x + 1), ∑ q ∈ range (l + 1),
        (coeff (x - p) (M.right.nu h.right) * coeff (l - q) (M.right.mu h.right)
            - coeff (x - p) ν * coeff (l - q) μ)
          * (SkewExistenceAyb.ent (cM M.right.connected M.right.span_eq) p q
            - if p = 0 ∧ q = 0 then χ else 0)
        = -(coeff x ν * Δ * χ) := by
      intro x xs
      have only : ∀ p ∈ range (x + 1), ∑ q ∈ range (l + 1),
          (coeff (x - p) (M.right.nu h.right) * coeff (l - q) (M.right.mu h.right)
              - coeff (x - p) ν * coeff (l - q) μ)
            * (SkewExistenceAyb.ent (cM M.right.connected M.right.span_eq) p q
              - if p = 0 ∧ q = 0 then χ else 0)
          = if p = 0 then -(coeff x ν * Δ * χ) else 0 := by
        intro p hp
        rw [mem_range] at hp
        have νe : coeff (x - p) (M.right.nu h.right) = coeff (x - p) ν :=
          (νa (x - p) (by omega)).symm
        rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _))]
        · rw [νe, Nat.sub_zero, col0, zero_sub]
          by_cases p0 : p = 0
          · rw [ite_eq_left ⟨p0, rfl⟩, ite_eq_left p0, p0, Nat.sub_zero, hΔ]
            ring
          · rw [ite_eq_right fun e => p0 e.1, ite_eq_right p0, neg_zero, mul_zero]
        · intro q hq q0
          rw [mem_range] at hq
          rw [νe, show coeff (l - q) (M.right.mu h.right) = coeff (l - q) μ from
            (μa (l - q) (by omega)).symm, sub_self, zero_mul]
      rw [sum_congr rfl only, sum_ite_eq' (range (x + 1)) 0, ite_eq_left (mem_range.2
        (Nat.succ_pos _))]
    have first0 : ∑ q ∈ range (l + 1), coeff 0 ν * coeff (l - q) μ
        * SkewExistenceAyb.ent M.coequal.xM 0 q = 0 :=
      sum_eq_zero fun q _ => by rw [ent_xM_zero_row, mul_zero]
    have B0e : B 0 = -(Δ * χ) := by
      have s2 := second 0 (Nat.zero_le _)
      rw [sum_range_one, one.1, one_mul] at s2
      have v : SkewExistenceAyb.ent h.xM a (N - a) = B 0 := by
        have e := br 0 a (Nat.zero_le _) (by omega)
        unfold brX at e
        rw [Nat.sub_zero] at e
        rw [e, diag a a0 (by omega) (fun h0 => absurd h0 c0.ne'), az]
      rw [v, first0, zero_add, nu0] at d0
      rw [d0, ← s2]
      exact sum_congr rfl fun q _ => by
        rw [nu0, one.1, one_mul, one_mul]
        simp
    have first : ∑ p ∈ range (s + 1), ∑ q ∈ range (l + 1), coeff (s - p) ν * coeff (l - q) μ
        * SkewExistenceAyb.ent M.coequal.xM p q
        = brX M.coequal s 0 + coeff s μ * B s := by
      have other : ∀ p ∈ range (s + 1), p ≠ s →
          ∑ q ∈ range (l + 1), coeff (s - p) ν * coeff (l - q) μ
            * SkewExistenceAyb.ent M.coequal.xM p q = 0 := by
        intro p hp ne
        rw [mem_range] at hp
        refine sum_eq_zero fun q hq => ?_
        rw [mem_range] at hq
        rcases Nat.eq_zero_or_pos p with p0 | p0
        · rw [p0, ent_xM_zero_row, mul_zero]
        rw [low (s - p) (by omega) (by omega), zero_mul, zero_mul]
      rw [sum_eq_single_of_mem s (self_mem_range_succ _) other, Nat.sub_self, one.1,
        sum_eq_add_of_mem l (l - s) (self_mem_range_succ _) (mem_range.2 (by omega))
          (by omega)]
      · rw [Nat.sub_self, one.2, show l - (l - s) = s by omega, diagD]
        unfold brX
        rw [Nat.sub_zero]
        ring
      · rintro q hq ⟨q1, q2⟩
        rw [mem_range] at hq
        rcases lt_or_ge (l - q) s with t | t
        · rw [lowμ _ (by omega) t, mul_zero, zero_mul]
        · rw [vD s q (by omega), mul_zero]
    change SkewExistenceAyb.ent h.xM (a + s) (N - a) = _
    rw [d, first, second s le_rfl, B0e]
    ring
  -- `eq:proper-block` on the raw rows at the column `a`
  have W0 : coeff 0 (wS h.left) = 1 := by
    have := compW_zero h
    rw [compW, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply hS, coeff_hS_zero, mul_one] at this
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have WD : ∀ r ≤ s, coeff r (wS M.coequal.left)
      = coeff r (wS h.left) + if r = s then coeff s ν + coeff s μ else 0 := by
    intro r rs
    have e : wS M.coequal.left = ν * μ * wS h.left := by
      have u : ∀ {A E : Diagram} (hE : ItemOf A a l E) (hA : IsConnectedSkew A),
          uS hE.connected = hE.nu hA * uS hA := by
        intro A E hE hA
        rw [ItemOf.nu, mul_assoc, mul_comm _ (uS hA), uS_mul_inv, mul_one]
      have v : ∀ {A E : Diagram} (hE : ItemOf A a l E) (hA : IsConnectedSkew A),
          uS (isConnectedSkew_rotate hE.connected)
            = hE.mu hA * uS (isConnectedSkew_rotate hA) := by
        intro A E hE hA
        rw [ItemOf.mu, mul_assoc, mul_comm _ (uS (isConnectedSkew_rotate hA)), uS_mul_inv,
          mul_one]
      change uS M.left.connected * uS (isConnectedSkew_rotate M.left.connected) = _
      rw [u M.left h.left, v M.left h.left, wS]
      ring
    -- `ν μ` is one below order `s`
    have prod : ∀ t ≤ s, coeff t (ν * μ)
        = (if t = 0 then 1 else 0) + if t = s then coeff s ν + coeff s μ else 0 := by
      intro t ts
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rcases Nat.eq_zero_or_pos t with t0 | t0
      · rw [t0, sum_range_one, Nat.sub_self, one.1, one.2, ite_eq_left rfl,
          ite_eq_right s0.ne, add_zero, mul_one]
      rw [ite_eq_right t0.ne', zero_add]
      by_cases e : t = s
      · rw [ite_eq_left e, e, sum_eq_add_of_mem 0 s (mem_range.2 (Nat.succ_pos _))
          (self_mem_range_succ _) s0.ne]
        · rw [Nat.sub_zero, Nat.sub_self, one.1, one.2, one_mul, mul_one, add_comm]
        · rintro i hi ⟨i0, is⟩
          rw [mem_range] at hi
          rw [low i (by omega) (by omega), zero_mul]
      · rw [ite_eq_right e]
        refine sum_eq_zero fun i hi => ?_
        rw [mem_range] at hi
        rcases Nat.eq_zero_or_pos i with i0 | i0
        · rw [i0, Nat.sub_zero, lowμ t t0 (by omega), mul_zero]
        · rw [low i i0 (by omega), zero_mul]
    rw [e, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have term : ∀ t ∈ range (r + 1), coeff t (ν * μ) * coeff (r - t) (wS h.left)
        = (if t = 0 then coeff (r - t) (wS h.left) else 0)
          + if t = s then (coeff s ν + coeff s μ) * coeff (r - t) (wS h.left) else 0 := by
      intro t ht
      rw [mem_range] at ht
      rw [prod t (by omega)]
      split_ifs <;> ring
    rw [sum_congr rfl term, sum_add_distrib, sum_ite_eq' (range (r + 1)) 0,
      ite_eq_left (mem_range.2 (Nat.succ_pos _)), Nat.sub_zero,
      sum_ite_eq' (range (r + 1)) s]
    congr 1
    by_cases e : r = s
    · rw [ite_eq_left (mem_range.2 (by omega)), ite_eq_left e, e, Nat.sub_self, W0, mul_one]
    · rw [ite_eq_right (fun q => e (by rw [mem_range] at q; omega)), ite_eq_right e]
  have lowD := M.lower_intrinsic lower
  have rowD := raw_row M.coequal lowD (p := s) (j := 0) (by omega) (Nat.zero_le _)
  have rowa := raw_row h lower (p := a + s) (j := a) (by omega) (by omega)
  have row0 := raw_row h lower (p := s) (j := 0) (by omega) (Nat.zero_le _)
  rw [← Ico_succ_right_eq_Icc, ← range_eq_Ico] at rowD row0
  simp only [Nat.sub_zero] at rowD row0
  have rowa' : SkewExistenceAyb.ent h.dQ (a + s) a
      = ∑ r ∈ range (s + 1), brX h (a + s) (a + r) * coeff r (wS h.left) := by
    rw [rowa, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range,
      show Order.succ (a + s) - a = s + 1 by rw [Order.succ_eq_add_one]; omega]
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.add_sub_cancel_left]
  rw [show Order.succ s = s + 1 from Order.succ_eq_add_one s] at rowD row0
  -- periodicity
  have shift : SkewExistenceAyb.ent h.dQ (a + s) a = SkewExistenceAyb.ent h.dQ s 0 := by
    rw [rowa', row0]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    congr 1
    have e1 := br (s - r) (a + s) (by omega) (by omega)
    have e2 := br (s - r) s (by omega) (by omega)
    rw [show a + s - (s - r) = a + r by omega] at e1
    rw [show s - (s - r) = r by omega] at e2
    rw [e1, e2, show a + s = s + a by omega]
    refine period (s - r) s (by omega) (by omega) (by omega) s0
      (fun _ h0 => absurd h0 c0.ne') (fun _ _ d => ?_)
    have := Nat.eq_zero_of_dvd_of_lt d (show s < b by omega)
    omega
  have column : SkewExistenceAyb.ent M.coequal.dQ s 0 = SkewExistenceAyb.ent h.dQ s 0 :=
    raw_column_zero lower M s0 cl
  have split : SkewExistenceAyb.ent h.dQ (a + s) a
      = SkewExistenceAyb.ent M.coequal.dQ s 0 - coeff s ν * B s + coeff s ν * B 0 := by
    have Dss : brX M.coequal s s = B s := diagD
    have lhs : SkewExistenceAyb.ent h.dQ (a + s) a
        = ∑ r ∈ range (s + 1), brX M.coequal s r * coeff r (wS h.left)
          + coeff s μ * B s + coeff s ν * B 0 := by
      have e : ∑ r ∈ range s, brX h (a + s) (a + (r + 1)) * coeff (r + 1) (wS h.left)
          = ∑ r ∈ range s, brX M.coequal s (r + 1) * coeff (r + 1) (wS h.left) :=
        sum_congr rfl fun r hr => by
          rw [mem_range] at hr
          rw [inner (r + 1) (Nat.succ_pos _) (by omega)]
      rw [rowa', sum_range_succ' _ s, sum_range_succ' _ s, Nat.add_zero, opening, W0]
      linear_combination e
    have rhs : SkewExistenceAyb.ent M.coequal.dQ s 0
        = ∑ r ∈ range (s + 1), brX M.coequal s r * coeff r (wS h.left)
          + B s * (coeff s ν + coeff s μ) := by
      have e : ∀ r ∈ range (s + 1), brX M.coequal s r * coeff r (wS M.coequal.left)
          = brX M.coequal s r * coeff r (wS h.left)
            + if r = s then brX M.coequal s r * (coeff s ν + coeff s μ) else 0 := by
        intro r hr
        rw [mem_range] at hr
        rw [WD r (by omega), mul_add, mul_ite, mul_zero]
      rw [rowD, sum_congr rfl e, sum_add_distrib, sum_ite_eq' (range (s + 1)) s,
        ite_eq_left (self_mem_range_succ _), Dss]
    rw [lhs, rhs]
    ring
  have z : coeff s ν * (B 0 - B s) = 0 := by linear_combination shift - split - column
  have Bs : B (s : ZMod b) = -B 0 := by
    have o := L.odd 0
    rwa [sub_zero] at o
  rw [Bs] at z
  have : coeff s ν * (2 * B 0) = 0 := by linear_combination z
  exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero two_ne_zero B0)

theorem uS_congr_diagram {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (e : A = A') : uS hA = uS hA' := by
  subst e
  rfl

/-- **Both gauges of a leaf are one through order `c`.** -/
theorem leaf_gauges (L : LowerFacts (h.board 0 hreach) b c B)
    (least : ∀ p, Periodic B p → p = 0) (cb : c < b)
    (M : Matched (D := D) (D' := D') h a l) (ha : b ∣ a) (el : l = b + c) (NL : (N : ZMod b) = c) :
    ∀ s, 0 < s → s ≤ c →
      coeff s (M.left.nu h.left) = 0 ∧ coeff s (M.left.mu h.left) = 0 := by
  have b0 : 0 < b := by omega
  have hN := M.lt_top
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  have lz : (l : ZMod b) = c := by rw [el, Nat.cast_add, self, zero_add]
  have ha' : b ∣ N - (a + l) := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub hN.le, Nat.cast_add, NL, az, lz, zero_add, sub_self]
  have L' := L.turned (h := h) (hreach := hreach)
  have least' : ∀ p, Periodic (fun i => -B i) p → p = 0 := fun p hp =>
    least p fun z => neg_injective (hp z)
  -- below `c`, on both headings
  have below : ∀ s, 0 < s → s < c →
      coeff s (M.left.nu h.left) = 0 ∧ coeff s (M.left.mu h.left) = 0 := fun s s0 sc =>
    ⟨leaf_nu_step L least cb M ha el s s0 sc.le (fun e => by omega),
      leaf_nu_step L' least' cb M.turn ha' el s s0 sc.le (fun e => by omega)⟩
  intro s s0 sc
  rcases sc.lt_or_eq with p | p
  · exact below s s0 p
  refine ⟨leaf_nu_step L least cb M ha el s s0 sc fun _ _ t t0 ts => (below t t0 (by omega)).2,
    leaf_nu_step L' least' cb M.turn ha' el s s0 sc fun _ _ t t0 ts => ?_⟩
  have e : M.turn.left.mu h.rot.left = M.left.nu h.left := by
    change uS (isConnectedSkew_rotate M.turn.left.connected)
        * (uS (isConnectedSkew_rotate h.rot.left))⁻¹ = uS M.left.connected * (uS h.left)⁻¹
    rw [uS_congr_diagram (isConnectedSkew_rotate M.turn.left.connected) M.left.connected
        (SkewGluing.rotate_rotate (D := D)),
      uS_congr_diagram (isConnectedSkew_rotate h.rot.left) h.left (SkewGluing.rotate_rotate (D
        := F))]
  rw [e]
  exact (below t t0 (by omega)).1

/-! ## The long entries of the smallest domain -/

/-- A positive item of width at least `b` starts on the grid and has length `c` modulo `b`. -/
theorem wide_alignment (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (hD : ItemOf F a l D)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (bl : b ≤ l) :
    b ∣ a ∧ (l : ZMod b) = c :=
  LeadingCycle.proper_alignment (lower_leading L cb least) hD hpos bl

/-- A nonzero strict entry of reach at least `b` in a leaf is impossible. -/
theorem leaf_kernel_zero (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l) (ha : b ∣ a)
    (el : l = b + c) {x j : ℕ} (xj : x + b ≤ j) (jl : j ≤ l) :
    SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) x (l - j) = 0 := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lz : (l : ZMod b) = c := by rw [el, Nat.cast_add, self, zero_add]
  have H := item_leading L least cb M ha lz
  have hD := M.left.connected
  rcases Nat.eq_zero_or_pos x with x0 | x0
  · rw [x0]
    exact ent_cM_row_zero hD M.left.span_eq _
  rcases jl.lt_or_eq with jl' | jl'
  swap
  · rw [jl', Nat.sub_self]
    exact ent_cM_col_zero hD M.left.span_eq _
  by_contra nz
  obtain ⟨a2, b2, h1, h2, item, b2l⟩ :=
    exists_item_of_cM_ne_zero hD M.left.span_eq (u := x) (v := j) x0 (by omega) jl' nz
  have a21 := item.one_le
  have lt := item.lt
  have e : a2 + (b2 - a2) = b2 := by omega
  rw [M.left.span_eq] at b2l
  obtain ⟨E, hE⟩ := exists_itemWord hD (a := a2) (l := b2 - a2) (by rwa [e])
    (by rw [M.left.span_eq]; omega)
  obtain ⟨-, w⟩ := LeadingCycle.proper_alignment H hE (by rwa [e]) (by omega)
  -- a proper item of the leaf has width below `b`
  have wc : ((b2 - a2 : ℕ) : ZMod b) = c := w
  have big : b ≤ b2 - a2 := by omega
  have r : ((b2 - a2 - b : ℕ) : ZMod b) = c := by
    rw [Nat.cast_sub big, self, sub_zero, wc]
  have := (ZMod.natCast_eq_natCast_iff (b2 - a2 - b) c b).1 r
  have := Nat.ModEq.eq_of_lt_of_lt this (by omega) cb
  omega

/-- **The long entries of the smallest domain vanish** (`LargeZero` as in the paper): a strict
entry of reach at least `b` with a private endpoint is zero. -/
theorem canon_large_zero (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) {x j : ℕ} (xj : x + b ≤ j) (jN : j ≤ N)
    (priv : (x : ZMod b) ≠ 0 ∨ (j : ZMod b) ≠ c) :
    domEntry (b + c) F h.left x j = 0 := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  induction N using Nat.strong_induction_on generalizing F G x j with
  | _ N ih =>
    have spF : span F = N := h.span_left
    by_cases wide : ∃ al : ℕ × ℕ, Wide F (b + c) x j al.1 al.2
    · obtain ⟨⟨a, l⟩, w⟩ := wide
      have spec := itemWord_spec h.left w.1 w.2.1
      have a1 := w.1.one_le
      have alN := w.2.1
      have long := w.2.2.1
      have ax := w.2.2.2.1
      have jal := w.2.2.2.2
      dsimp only at a1 alN long ax jal
      rw [domEntry_item h.left (by omega) w]
      obtain ⟨ha, hl, l2, D', M, reach, L'⟩ :=
        child_facts L cb N2 least spec w.1 long
      have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
      exact ih l (by omega) (h := M.coequal) (hreach := reach) L' (by omega) (x := x - a)
        (j := j - a) (by omega) (by omega) (by
          rwa [Nat.cast_sub ax, Nat.cast_sub (by omega : a ≤ j), az, sub_zero, sub_zero])
    rw [domEntry_root h.left h.span_left fun a l w => wide ⟨(a, l), w⟩]
    rcases Nat.eq_zero_or_pos x with x0 | x0
    · rw [x0]
      exact ent_cM_row_zero h.left h.span_left _
    rcases jN.lt_or_eq with jN' | jN'
    swap
    · rw [jN', Nat.sub_self]
      exact ent_cM_col_zero h.left h.span_left _
    by_contra nz
    obtain ⟨a, q, ax, jq, item, qF⟩ :=
      exists_item_of_cM_ne_zero h.left h.span_left (u := x) (v := j) x0 (by omega) jN' nz
    have a1 := item.one_le
    have qlt := item.lt
    obtain ⟨l, rfl⟩ : ∃ l, q = a + l := ⟨q - a, by omega⟩
    have qN : a + l < N := spF ▸ qF
    obtain ⟨D, hD⟩ := exists_itemWord h.left item (by omega)
    obtain ⟨ha, hl⟩ := wide_alignment L cb least hD item (by omega)
    have short : l ≤ b + c := by
      by_contra n
      exact wide ⟨(a, l), item, by omega, by omega, ax, jq⟩
    have el : l = b + c := by
      have r : ((l - b : ℕ) : ZMod b) = c := by
        rw [Nat.cast_sub (by omega), self, sub_zero, hl]
      have := (ZMod.natCast_eq_natCast_iff (l - b) c b).1 r
      have := Nat.ModEq.eq_of_lt_of_lt this (by omega) cb
      omega
    have rr : h.ReachLE 0 := fun i j _ _ ij => hreach i j (by omega)
    obtain ⟨D', M, -⟩ := h.reach_match_item rr hD item (by omega)
    have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
    have NL : (N : ZMod b) = c := L.span
    have gauges := leaf_gauges L least cb M ha el NL
    have private_ : ¬(x - a = 0 ∧ j - a = l) := by
      rintro ⟨e1, e2⟩
      rcases priv with p | p
      · exact p (by rw [show x = a by omega, az])
      · exact p (by
          rw [show j = a + l by omega, el, Nat.cast_add, Nat.cast_add, az, self, zero_add,
            zero_add])
    have zero := leaf_kernel_zero L cb least M ha el (x := x - a) (j := j - a) (by omega)
      (by omega)
    have block := M.left.local_block h.left h.span_left (x := x - a) (y := a + l - j) (by omega)
      (by omega)
    rw [show a + (x - a) = x by omega, show a + l - (a + l - j) = j by omega] at block
    have ν0 : coeff 0 (M.left.nu h.left) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1]
    have μ0 : coeff 0 (M.left.mu h.left) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).2]
    refine nz (block.trans ?_)
    rw [sum_eq_single_of_mem (x - a) (self_mem_range_succ _),
      sum_eq_single_of_mem (a + l - j) (self_mem_range_succ _), Nat.sub_self, Nat.sub_self, ν0,
      μ0, one_mul, one_mul, ite_eq_right (fun e => private_ ⟨e.1, by omega⟩), sub_zero,
      show a + l - j = l - (j - a) by omega]
    · exact zero
    · intro t ht ne
      rw [mem_range] at ht
      rw [(gauges (a + l - j - t) (by omega) (by omega)).2, mul_zero, zero_mul]
    · intro p hp ne
      rw [mem_range] at hp
      refine sum_eq_zero fun t _ => ?_
      rw [(gauges (x - a - p) (by omega) (by omega)).1, zero_mul, zero_mul]

/-! ## The kernel of a parent near an end of a child -/

/-- **Strictly inside a child and within `b` of its opening, the entry of the parent's kernel is
that of the child's**, at a column below the closing of the child. -/
theorem kernel_near_end (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l)
    (ha : b ∣ a) (hl : (l : ZMod b) = c) (long : 2 * b + c ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) {x j : ℕ} (x0 : 0 < x)
    (xb : x < b) (xj : x < j) (jl : j ≤ l) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j))
      = SkewExistenceAyb.ent (cM M.left.connected M.left.span_eq) x (l - j) := by
  have b0 : 0 < b := by omega
  have hD := M.left.connected
  have reach := item_reach hreach M
  have lower := item_leading L least cb M ha hl
  have L' : LowerFacts (M.coequal.board 0 reach) b c B := by
    obtain ⟨-, V⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
    exact facts_of_listsAt V cb (funext fun z => ite_eq_left rfl) L.odd hl
  have block := M.left.local_block h.left h.span_left (x := x) (y := l - j) (by omega) (by omega)
  rw [show a + l - (l - j) = a + j by omega] at block
  have ν0 : coeff 0 (M.left.nu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1]
  have μ0 : coeff 0 (M.left.mu h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).2]
  rw [block, sum_eq_single_of_mem x (self_mem_range_succ _),
    sum_eq_single_of_mem (l - j) (self_mem_range_succ _), Nat.sub_self, Nat.sub_self, ν0, μ0,
    one_mul, one_mul, ite_eq_right (fun e => x0.ne' e.1), sub_zero]
  · intro t ht ne
    rw [mem_range] at ht
    rcases lt_or_ge (l - j - t) b with s | s
    · rw [μ1 _ (by omega) s, mul_zero, zero_mul]
    rw [ite_eq_right (fun e => x0.ne' e.1), sub_zero]
    -- a long entry of the child from a position near its opening
    have far : SkewExistenceAyb.ent (cM hD M.left.span_eq) x t = 0 := by
      have z := canon_large_zero (h := M.coequal) (hreach := reach) L' cb (by omega) least
        (x := x) (j := l - t) (by omega) (by omega)
        (Or.inl (zmod_ne_zero_of_lt x0 xb))
      rw [domEntry_root M.coequal.left M.coequal.span_left fun a2 l2 w => ?_] at z
      · rwa [show l - (l - t) = t by omega] at z
      have item := w.1
      have a21 := item.one_le
      have lt := w.2.1
      have wl := w.2.2.1
      have ax := w.2.2.2.1
      obtain ⟨E, hE⟩ := exists_itemWord M.coequal.left item lt
      obtain ⟨d, -⟩ := wide_alignment L' cb least hE item (by omega)
      have := Nat.le_of_dvd (by omega) d
      omega
    rw [far, mul_zero]
  · intro p hp ne
    rw [mem_range] at hp
    refine sum_eq_zero fun t _ => ?_
    rw [ν1 (x - p) (by omega) (by omega), zero_mul, zero_mul]

end SkewExistenceAyb.Boxes
