/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Columns.PrivateLevels

/-!
# Two private endpoints on starts with a one-sided move

`eq:positive-center` when the identity is known on a set `dom` of starts and moves are only
available from the starts in `low`.

* `LowData.exceptional`: with `B` of least period `d`, a nonzero difference at a movable start
  occurs only if `d = 2a`, the start has residue `a`, and `B a = -B 0 ≠ 0`.
-/

namespace SkewExistenceAyb.Tests.Short

open SkewExistenceAyb.Columns Finset

variable {d : ℕ} [NeZero d] {K : Type*} [Field K] [CharZero K] {P : Type*}

/-- The idempotence line and the ordered identity on `dom`; moves from `low ⊆ dom` land in
`dom`. -/
structure LowData (B : ZMod d → K) (a k : ZMod d) (π : P → ZMod d) (move : P → ZMod d → P)
    (dom low : P → Prop) (D : P → K) : Prop where
  sub : ∀ x, low x → dom x
  lands : ∀ x q, low x → π (move x q) = π x + q ∧ dom (move x q)
  refl : ∀ i, B (a - i) = -B i
  zero : ∀ x, dom x → π x ≠ 0 → k - π x ≠ 0 → (B (π x) - B (k - π x)) * D x = 0
  ident : ∀ x q, dom x → π x ≠ 0 → k - π x ≠ 0 → π x + q ≠ 0 →
    (B (π x + q) - B q) * D x + (B q - B (k - π x)) * D (move x q) = 0

variable {B : ZMod d → K} {a k : ZMod d} {π : P → ZMod d} {move : P → ZMod d → P}
  {dom low : P → Prop} {D : P → K}

/-- A start with two private endpoints and a nonzero difference. -/
def Active (k : ZMod d) (π : P → ZMod d) (dom : P → Prop) (D : P → K) (x : P) : Prop :=
  dom x ∧ D x ≠ 0 ∧ π x ≠ 0 ∧ k - π x ≠ 0

omit [NeZero d] [CharZero K] in
theorem LowData.second_level (h : LowData B a k π move dom low D) {x : P}
    (hx : Active k π dom D x) : B (k - π x) = B (π x) := by
  rcases mul_eq_zero.1 (h.zero x hx.1 hx.2.2.1 hx.2.2.2) with h0 | h0
  · exact (sub_eq_zero.1 h0).symm
  · exact absurd h0 hx.2.1

omit [NeZero d] [CharZero K] in
theorem LowData.level_step (h : LowData B a k π move dom low D) {x : P}
    (hx : Active k π dom D x) (q : ZMod d) (hq : q = 0 ∨ B q = B (π x)) :
    π x + q = 0 ∨ B (π x + q) = B (π x) := by
  rcases hq with rfl | hq
  · exact Or.inr (by rw [add_zero])
  by_cases h0 : π x + q = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have := h.ident x q hx.1 hx.2.2.1 hx.2.2.2 h0
  rw [h.second_level hx, hq, sub_self, zero_mul, add_zero] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 hx.2.1

omit [NeZero d] [CharZero K] in
theorem LowData.level_nsmul (h : LowData B a k π move dom low D) {x : P}
    (hx : Active k π dom D x) (n : ℕ) (q : ZMod d) (hq : q = 0 ∨ B q = B (π x)) :
    n • π x + q = 0 ∨ B (n • π x + q) = B (π x) := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    rw [succ_nsmul', add_assoc]
    exact h.level_step hx _ ih

omit [CharZero K] in
theorem LowData.level_sub (h : LowData B a k π move dom low D) {x : P}
    (hx : Active k π dom D x) (q : ZMod d) (hq : π x + q = 0 ∨ B (π x + q) = B (π x)) :
    q = 0 ∨ B q = B (π x) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have key : (d - 1) • π x + (π x + q) = q := by
    rw [← add_assoc, ← succ_nsmul, Nat.sub_add_cancel hd]
    simp
  have := h.level_nsmul hx (d - 1) _ hq
  rwa [key] at this

omit [CharZero K] in
/-- A movable active start has the leading value of every active start. -/
theorem LowData.level_eq (h : LowData B a k π move dom low D) {x y : P} (lx : low x)
    (hx : Active k π dom D x) (hy : Active k π dom D y) : B (π x) = B (π y) := by
  by_contra hne
  have sub : ∀ {w : P}, Active k π dom D w → ∀ z,
      z ∈ AddSubgroup.zmultiples (π w) → z = 0 ∨ B z = B (π w) := by
    intro w hw z hz
    obtain ⟨n, rfl⟩ := AddSubmonoid.mem_multiples_iff z (π w) |>.1
      ((isOfFinAddOrder_of_finite (π w)).mem_multiples_iff_mem_zmultiples.2 hz)
    simpa using h.level_nsmul hw n 0 (Or.inl rfl)
  have hco : (addOrderOf (π x)).Coprime (addOrderOf (π y)) := by
    refine coprime_addOrderOf_of_disjoint _ _ fun z h1 h2 => ?_
    by_contra hz
    exact hne ((((sub hx z h1).resolve_left hz).symm).trans ((sub hy z h2).resolve_left hz))
  have hxy : B (π x + π y) ≠ B (π y) := by
    intro he
    have := h.level_sub hy (π x) (by rw [add_comm]; exact Or.inr he)
    exact hne (this.resolve_left hx.2.2.1)
  have hyx : B (π x + π y) ≠ B (π x) := by
    intro he
    have := h.level_sub hx (π y) (Or.inr he)
    exact hne (this.resolve_left hy.2.2.1).symm
  have hz0 : π x + π y ≠ 0 := by
    intro h0
    have hm : π y ∈ AddSubgroup.zmultiples (π x) := by
      rw [eq_neg_of_add_eq_zero_right h0]
      exact neg_mem (AddSubgroup.mem_zmultiples _)
    exact hne ((sub hx _ hm).resolve_left hy.2.2.1).symm
  have hzk : k - (π x + π y) ≠ 0 := by
    intro h0
    have : π y = k - π x := by linear_combination (-1 : ZMod d) * h0
    exact hne (by rw [this, h.second_level hx])
  have hπz : π (move x (π y)) = π x + π y := (h.lands _ _ lx).1
  have hDz : D (move x (π y)) ≠ 0 := by
    intro h0
    have := h.ident x (π y) hx.1 hx.2.2.1 hx.2.2.2 hz0
    rw [h0, mul_zero, add_zero] at this
    exact hx.2.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy))
  have hz : Active k π dom D (move x (π y)) :=
    ⟨(h.lands _ _ lx).2, hDz, by rwa [hπz], by rwa [hπz]⟩
  have hgen : π x ∈ AddSubgroup.zmultiples (π x + π y) := by
    obtain ⟨j, hj⟩ := exists_nsmul_eq_self_of_coprime (x := π x) (n := addOrderOf (π y)) hco.symm
    have e : addOrderOf (π y) • π x = addOrderOf (π y) • (π x + π y) := by
      rw [nsmul_add, addOrderOf_nsmul_eq_zero, add_zero]
    have m : j • addOrderOf (π y) • (π x + π y) ∈ AddSubgroup.zmultiples (π x + π y) :=
      AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _) _
    rwa [← e, hj] at m
  have := sub hz (π x) (by rwa [hπz])
  rw [hπz] at this
  exact hyx (this.resolve_left hx.2.2.1).symm

omit [CharZero K] in
theorem LowData.increment_eq_zero (h : LowData B a k π move dom low D) {x : P} (lx : low x)
    (hx : Active k π dom D x) (q : ZMod d) (hq0 : q ≠ 0) (hqx : q ≠ -π x) :
    B (π x + q) - B q = 0 := by
  have h0 : π x + q ≠ 0 := fun h0 => hqx (eq_neg_of_add_eq_zero_right h0)
  rw [sub_eq_zero]
  by_cases hlev : B q = B (π x)
  · rw [hlev]
    exact (h.level_step hx q (Or.inr hlev)).resolve_left h0
  by_contra hΔ
  have hid := h.ident x q hx.1 hx.2.2.1 hx.2.2.2 h0
  rw [h.second_level hx] at hid
  have hD : D (move x q) ≠ 0 := by
    intro h1
    rw [h1, mul_zero, add_zero] at hid
    exact hx.2.1 ((mul_eq_zero.1 hid).resolve_left (sub_ne_zero.2 hΔ))
  have hk : k - (π x + q) ≠ 0 := by
    intro h1
    have : q = k - π x := by linear_combination (-1 : ZMod d) * h1
    exact hlev (by rw [this, h.second_level hx])
  have hπz : π (move x q) = π x + q := (h.lands _ _ lx).1
  have hz : Active k π dom D (move x q) :=
    ⟨(h.lands _ _ lx).2, hD, by rwa [hπz], by rwa [hπz]⟩
  have hβ := h.level_eq lx hx hz
  rw [hπz] at hβ
  exact hlev ((h.level_sub hx _ (Or.inr hβ.symm)).resolve_left hq0)

/-- **Two private endpoints** (`eq:positive-center`). -/
theorem LowData.exceptional (h : LowData B a k π move dom low D)
    (hper : ∀ p, (∀ i, B (p + i) = B i) → p = 0) {x : P} (lx : low x)
    (hx : Active k π dom D x) :
    π x = a ∧ a + a = 0 ∧ a ≠ 0 ∧ B a = -B 0 ∧ B a ≠ 0 := by
  classical
  set X := π x with hX
  have hX0 : X ≠ 0 := hx.2.2.1
  set Δ : ZMod d → K := fun q => B (X + q) - B q with hΔ
  have two : ∀ q, q ≠ 0 → q ≠ -X → Δ q = 0 := h.increment_eq_zero lx hx
  have partner : ∀ q, Δ (a - X - q) = Δ q := by
    intro q
    have e1 : X + (a - X - q) = a - q := by ring
    have e2 : a - X - q = a - (X + q) := by ring
    simp only [hΔ]
    rw [e1, e2, h.refl, h.refl]
    ring
  have total : ∑ q, Δ q = 0 := by
    rw [hΔ, sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addLeft X) B
  have hsplit : Δ 0 + Δ (-X) = 0 := by
    have hne : (0 : ZMod d) ≠ -X := fun e => hX0 (neg_eq_zero.1 e.symm)
    rw [← total]
    symm
    rw [← sum_subset (subset_univ {0, -X}) (fun q _ hq => ?_), sum_pair hne]
    simp only [mem_insert, mem_singleton, not_or] at hq
    exact two q hq.1 hq.2
  have hex : Δ 0 ≠ 0 := by
    intro h0
    have h1 : Δ (-X) = 0 := by rwa [h0, zero_add] at hsplit
    refine hX0 (hper X fun q => sub_eq_zero.1 ?_)
    change Δ q = 0
    by_cases hq0 : q = 0
    · rwa [hq0]
    by_cases hqX : q = -X
    · rwa [hqX]
    exact two q hq0 hqX
  have hmid : Δ (a - X) = Δ 0 := by simpa using partner 0
  have ha : a = X := by
    by_contra hne
    have h1 : a - X ≠ 0 := fun e => hne (sub_eq_zero.1 e)
    have h2 : a - X ≠ -X := by
      intro e
      have a0 : a = 0 := by linear_combination e
      have hB0 : B 0 = 0 := by
        have := h.refl 0
        rw [a0, sub_zero] at this
        exact self_eq_neg.1 this
      have hBX : B X ≠ 0 := by
        have : Δ 0 = B X := by simp [hΔ, hB0]
        rwa [this] at hex
      have hBneg : B (-X) = -B X := by
        have := h.refl X
        rwa [a0, zero_sub] at this
      have : Δ (-X) = Δ 0 := by
        simp [hΔ, hB0, hBneg]
      rw [this] at hsplit
      exact hex (add_self_eq_zero.1 hsplit)
    exact hex (hmid ▸ two _ h1 h2)
  have hBa : B a = -B 0 := by
    have := h.refl 0
    rwa [sub_zero] at this
  have hd0 : Δ 0 = -B 0 - B 0 := by
    simp only [hΔ, add_zero]
    rw [← ha, hBa]
  have hB0 : B 0 ≠ 0 := fun e => hex (by rw [hd0, e, neg_zero, sub_zero])
  have haa : a + a = 0 := by
    by_contra hne
    have hn : -X ≠ a := fun e => hne (by linear_combination ha - e)
    have h1 : B (-X) = B 0 := by
      have := h.refl (a + a)
      have e1 : a - (a + a) = -X := by rw [← ha]; ring
      rw [e1] at this
      have h2 : B (a + a) = -B 0 := by
        have hq0 : a ≠ 0 := by rwa [ha]
        have hqX : a ≠ -X := fun e => hn e.symm
        have := two a hq0 hqX
        simp only [hΔ] at this
        rw [← ha, sub_eq_zero] at this
        rw [this, hBa]
      rw [this, h2, neg_neg]
    have : Δ (-X) = 0 := by
      simp only [hΔ, add_neg_cancel]
      rw [h1, sub_self]
    rw [this, add_zero] at hsplit
    exact hex hsplit
  exact ⟨ha.symm, haa, ha ▸ hX0, hBa, by rwa [hBa, neg_ne_zero]⟩

end SkewExistenceAyb.Tests.Short
