/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutWide
import SkewExistenceAyb.FullDiagonal.Nested

/-!
# The measured lists pass to the child comparisons

`subsec:full-domains` on the lower comparison of `lem:two-cuts`: a positive item of the first word
wider than `b + c` is matched with one of the second word, and the intrinsic comparison of the two
again has reach `0` and satisfies `LowerFacts` with the same cycle (`child_facts`).  It applies
again to the child, so the lists are inherited at every depth.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N a l b c : ℕ} {B : ZMod b → HField}
  {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- The entries of `Y` which the lists do not give: the diagonal at the two ends of the word, and
at `c = 0` on the grid; the grade `b - c` on the grid. -/
def Excluded (N b c u i : ℕ) : Prop :=
  u = 0 ∧ (i = 0 ∨ i = N ∨ c = 0 ∧ b ∣ i) ∨ 0 < c ∧ u = b - c ∧ b ∣ i

/-- The entry of `Y` at grade `u` and position `i` is the value of the list. -/
def ListsAt (h : Coequal F G N) (b c : ℕ) (Φ : ℕ → ZMod b → HField) : Prop :=
  ∀ u < b, ∀ i, u ≤ i → i ≤ N → ¬Excluded N b c u i →
    SkewExistenceAyb.ent h.xM i (N + u - i) = Φ u i

/-- The lists read off a board satisfying `LowerFacts`. -/
theorem listsAt_of_facts (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (N2 : 2 * b ≤ N) : ListsAt h b c (lowerList (h.board 0 hreach) b B) := by
  have b0 : 0 < b := by omega
  have : NeZero b := ⟨b0.ne'⟩
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  intro u ub i ui iN ex
  have arm : SkewExistenceAyb.ent h.xM i (N + u - i) = (h.board 0 hreach).arm u i := by
    rw [arm_eq_ent ui iN, show N - (i - u) = N + u - i by omega]
  rw [arm]
  unfold lowerList
  rcases Nat.eq_zero_or_pos u with u0 | u0
  · rw [ite_eq_left u0, u0]
    have e : i ≠ 0 ∧ i ≠ N := by
      constructor <;> intro q <;> exact ex (Or.inl ⟨u0, by omega⟩)
    exact L.diag i (by omega) (show i < N by omega) fun c0 d =>
      ex (Or.inl ⟨u0, Or.inr (Or.inr ⟨c0, d⟩)⟩)
  rw [ite_eq_right u0.ne']
  set z : ZMod b := (i : ZMod b) with hz
  set r := z.val + b with hr
  have zb : z.val < b := ZMod.val_lt z
  have rz : (r : ZMod b) = z := by
    rw [hr, Nat.cast_add, self, add_zero, ZMod.natCast_zmod_val]
  have exc : ∀ n : ℕ, (n : ZMod b) = z → 0 < c → u = b - c → ¬b ∣ n := by
    intro n nz c0 uc d
    refine ex (Or.inr ⟨c0, uc, (ZMod.natCast_eq_zero_iff i b).1 ?_⟩)
    rw [← hz, ← nz]
    exact (ZMod.natCast_eq_zero_iff n b).2 d
  have lift : ∀ p q : ℕ, (p : ZMod b) = z → (q : ZMod b) = z → u ≤ p → p ≤ q → q ≤ N →
      (h.board 0 hreach).arm u q = (h.board 0 hreach).arm u p := by
    intro p q pz qz up pq qN
    obtain ⟨k, hk⟩ : b ∣ q - p := by
      refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
      rw [Nat.cast_sub pq, pz, qz, sub_self]
    have e : q = p + k * b := by rw [mul_comm]; omega
    rw [e]
    exact arm_period L u0 ub up (exc p pz) k (by rw [← e]; exact qN)
  have rN : r ≤ N := by omega
  rcases le_total i r with le | le
  · exact (lift i r hz.symm rz ui le rN).symm
  · exact lift r i rz hz.symm (by omega) le iN

/-- **The multipliers of the column agree below the width**, on a comparison of reach `0`. -/
theorem lower_mu_agree (reach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0)
    (M : Matched (D := D) (D' := D') h a l) :
    ∀ y < l, coeff y (M.left.mu h.left) = coeff y (M.right.mu h.right) := by
  intro y hy
  have hN := M.lt_top
  have h0 : SkewExistenceAyb.ent h.xM a (N - (a + l - y)) = 0 := reach _ _ (by omega)
  rw [M.lower_row hy.le] at h0
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero (chi_ne_zero _)))

/-- **The intrinsic comparison of an aligned item has reach `0` and the same lists.** -/
theorem child_lists {Φ : ℕ → ZMod b → HField}
    (reach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (V : ListsAt h b c Φ)
    (cb : c < b) (M : Matched (D := D) (D' := D') h a l) (ha : b ∣ a) (gl : 2 * b ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0) :
    (∀ i j, i + j + 0 < l → SkewExistenceAyb.ent M.coequal.xM i j = 0) ∧
      ListsAt M.coequal b c Φ := by
  have b0 : 0 < b := by omega
  have hμ := lower_mu_agree reach M
  have hN := M.lt_top
  have a0 : 0 < a := M.left.one_le
  have block := fun {x y : ℕ} (hx : x ≤ l) (hy : y ≤ l) edge =>
    xM_local_of_gauge (g := b) M hμ ν1 μ1 gl (x := x) (y := y) hx hy edge
  have c0 := constantCoeff_nu M.left h.left
  have one : coeff 0 (M.left.nu h.left) = 1 ∧ coeff 0 (M.left.mu h.left) = 1 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using c0
  have vanish : ∀ s x y, x + y = s → x + y + 0 < l →
      SkewExistenceAyb.ent M.coequal.xM x y = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro x y e q
      have d := block (x := x) (y := y) (by omega) (by omega) (Or.inl (by omega))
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
  have vD : ∀ x y, x + y + 0 < l → SkewExistenceAyb.ent M.coequal.xM x y = 0 := fun x y q =>
    vanish _ x y rfl q
  refine ⟨vD, fun u ub i ui il ex => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y + i = l + u := ⟨l + u - i, by omega⟩
  rw [show l + u - i = y by omega]
  have ends : u = 0 → 0 < i ∧ i < l := by
    intro u0
    constructor
    · refine Nat.pos_of_ne_zero fun e => ex (Or.inl ⟨u0, Or.inl e⟩)
    · exact lt_of_le_of_ne il fun e => ex (Or.inl ⟨u0, Or.inr (Or.inl e)⟩)
  have edge : (i < l ∧ y < l) ∨ (i = l ∧ 0 < y ∧ y < b) ∨ (y = l ∧ 0 < i ∧ i < b) := by
    rcases Nat.eq_zero_or_pos u with u0 | u0
    · have := ends u0
      omega
    · omega
  have yl : y ≤ l := by omega
  have d := block il yl edge
  have shift : b ∣ a + i ↔ b ∣ i := Nat.dvd_add_right ha
  have top : SkewExistenceAyb.ent h.xM (a + i) (N - (a + l - y)) = Φ u i := by
    have az : (a : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
    rw [show N - (a + l - y) = N + u - (a + i) by omega,
      V u ub (a + i) (by omega) (by omega) ?_, Nat.cast_add, az, zero_add]
    rintro (⟨u0, q⟩ | ⟨q0, q1, q2⟩)
    · have := ends u0
      rcases q with q | q | ⟨q, q'⟩
      · omega
      · omega
      · exact ex (Or.inl ⟨u0, Or.inr (Or.inr ⟨q, shift.1 q'⟩)⟩)
    · exact ex (Or.inr ⟨q0, q1, shift.1 q2⟩)
  have low : ∀ p ≤ i, ∀ q ≤ y, (p ≠ i ∨ q ≠ y) →
      coeff (i - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left)
        * SkewExistenceAyb.ent M.coequal.xM p q = 0 := by
    intro p hp q hq ne
    by_cases s : p + q + 0 < l
    · rw [vD p q s, mul_zero]
    by_cases e : p = i
    · rw [μ1 (y - q) (by omega) (by omega), mul_zero, zero_mul]
    · rw [ν1 (i - p) (by omega) (by omega), zero_mul, zero_mul]
  rw [top, sum_eq_single_of_mem i (self_mem_range_succ _) ?_,
    sum_eq_single_of_mem y (self_mem_range_succ _) ?_, Nat.sub_self, Nat.sub_self, one.1,
    one.2, one_mul, one_mul] at d
  · exact d.symm
  · intro q hq ne
    rw [mem_range] at hq
    exact low i le_rfl q (by omega) (Or.inr ne)
  · intro p hp ne
    rw [mem_range] at hp
    refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    exact low p (by omega) q (by omega) (Or.inl ne)

/-- The board of a coequal pair of reach `0` satisfies `LowerFacts` when its lists are those of
the cycle. -/
theorem facts_of_listsAt {Φ : ℕ → ZMod b → HField} (V : ListsAt h b c Φ) (cb : c < b)
    (B0 : Φ 0 = B) (odd : ∀ i, B (c - i) = -B i) (span : (N : ZMod b) = c) :
    LowerFacts (h.board 0 hreach) b c B where
  zero := rfl
  deriv _ _ _ _ _ e := by
    change SkewExistenceAyb.ent h.xM _ _ = SkewExistenceAyb.ent h.xM _ _ at e
    exact congrArg (fun z => ∑ n ∈ Finset.Ico 1 N,
      SkewExistenceAyb.ent (hankelInv N (wS h.left)) n _ * dh n.toPNat' z) e
  span := span
  odd := odd
  diag i i0 iN ex := by
    change i < N at iN
    have e : (h.board 0 hreach).arm 0 i = SkewExistenceAyb.ent h.xM i (N + 0 - i) := by
      rw [arm_eq_ent (Nat.zero_le i) iN.le, Nat.sub_zero, Nat.add_zero]
    rw [e, V 0 (by omega) i (Nat.zero_le i) iN.le, B0]
    rintro (⟨-, q | q | ⟨q, q'⟩⟩ | ⟨q0, q1, -⟩)
    · omega
    · omega
    · exact ex q q'
    · omega
  arms v v0 vb i vi il ex := by
    change i + b ≤ N at il
    have e : ∀ j, v ≤ j → j ≤ N → (0 < c → v = b - c → ¬b ∣ j) →
        (h.board 0 hreach).arm v j = Φ v j := by
      intro j vj jN ej
      rw [arm_eq_ent vj jN, show N - (j - v) = N + v - j by omega]
      refine V v vb j vj jN ?_
      rintro (⟨q, -⟩ | ⟨q0, q1, q2⟩)
      · omega
      · exact ej q0 q1 q2
    have self : ((i + b : ℕ) : ZMod b) = i := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [e (i + b) (by omega) il (fun q0 q1 q2 => ex q0 q1 ((Nat.dvd_add_self_right).1 q2)),
      e i vi (by omega) ex, self]

/-- **The child comparison of a wide item**: a positive item `[a, a + l]` of the first word with
`l > b + c` is matched with one of the second word, is aligned, and the comparison of the two
intrinsic words has reach `0` and satisfies `LowerFacts` with the same cycle. -/
theorem child_facts (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (hD : ItemOf F a l D)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (wide : b + c < l) :
    b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
      ∃ D', ∃ M : Matched (D := D) (D' := D') h a l,
        ∃ reach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent M.coequal.xM i j = 0,
          LowerFacts (M.coequal.board 0 reach) b c B := by
  obtain ⟨ha, hl, long, ν1, μ1⟩ := lower_alignment L cb N2 least hD hpos wide
  have r : h.ReachLE 0 := fun i j _ _ ij => hreach i j (by omega)
  obtain ⟨D', M, -⟩ := h.reach_match_item r hD hpos (by omega)
  obtain ⟨reach, V⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha (by omega) ν1 μ1
  exact ⟨ha, hl, long, D', M, reach,
    facts_of_listsAt V cb (funext fun z => ite_eq_left rfl) L.odd hl⟩

end SkewExistenceAyb.Boxes
