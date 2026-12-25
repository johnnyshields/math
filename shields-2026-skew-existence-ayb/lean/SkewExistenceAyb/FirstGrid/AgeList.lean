/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.GroupTheory.Archimedean
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The clipped age list (`eq:clipped-tie`)

`A` is the sampled leading profile: odd, of least period `d`, first nonzero at `l`, with
`2 l + 1 ≤ d ∣ p ∣ J` and `3 p ≤ J`, its support generating the cycle of length `p`.  `W` is the
sampled difference list, `W 0 = 0`.  If `A i W i = 0` for `i < R`, and the two-split equation

`(A i + A j) W (i + j) = A i W j + A j W i`

holds for `0 < i, j` with `i + j ≤ R`, at every split whose two parts are off `p ℤ` or whose
parts and sum avoid `J - l`, where `J - l ≤ R < J`, then `W` vanishes through `R`.

* `AgeList`: the hypotheses.
* `AgeList.small`: `W` vanishes through `p`.
* `AgeList.eq_zero`: `W` vanishes through `R`, the last landing included.
* `ageList_witness`: the hypotheses on `A` are satisfiable.
-/

namespace SkewExistenceAyb.FirstGrid

variable {K : Type*} [Field K]

/-- A split of two ages is permitted when both parts are off `p ℤ`, or when neither part nor the
sum is the age `J - l`. -/
def Permitted (p J l i j : ℕ) : Prop :=
  (¬p ∣ i ∧ ¬p ∣ j) ∨ (i + l ≠ J ∧ j + l ≠ J ∧ i + j + l ≠ J)

/-- The data of `eq:clipped-tie`. -/
structure AgeList (A : ℤ → K) (W : ℕ → K) (d p J R l : ℕ) : Prop where
  l_pos : 0 < l
  wide : 2 * l + 1 ≤ d
  d_p : d ∣ p
  p_J : p ∣ J
  long : 3 * p ≤ J
  low : J ≤ R + l
  high : R < J
  odd : ∀ x, A (-x) = -A x
  periodic : ∀ x, A (x + d) = A x
  least : ∀ q : ℤ, (∀ x, A (x + q) = A x) → (d : ℤ) ∣ q
  first : A l ≠ 0
  /-- The actual support, with `p`, has no common divisor. -/
  support : ∀ c : ℤ, c ∣ (p : ℤ) → (∀ x, A x ≠ 0 → c ∣ x) → c ∣ 1
  zero : W 0 = 0
  diagonal : ∀ i < R, A i * W i = 0
  split : ∀ i j : ℕ, 0 < i → 0 < j → i < R → j < R → i + j ≤ R → Permitted p J l i j →
    (A i + A j) * W (i + j) = A i * W j + A j * W i

namespace AgeList

variable {A : ℤ → K} {W : ℕ → K} {d p J R l : ℕ}

private theorem bounds (h : AgeList A W d p J R l) :
    0 < p ∧ 2 * l + 1 ≤ p ∧ 2 * p + l ≤ R := by
  have := h.wide
  have := h.long
  have := h.low
  have p0 : 0 < p := by
    refine Nat.pos_of_ne_zero fun c => ?_
    have := h.high
    have := Nat.eq_zero_of_zero_dvd (c ▸ h.p_J)
    omega
  have := Nat.le_of_dvd p0 h.d_p
  omega

private theorem periodic_mul (h : AgeList A W d p J R l) (x k : ℤ) (q : ℕ) (dq : d ∣ q) :
    A (x + k * q) = A x := by
  obtain ⟨c, rfl⟩ := dq
  have per : Function.Periodic A (d : ℤ) := h.periodic
  have := per.int_mul (k * c) x
  rwa [show x + k * ((d * c : ℕ) : ℤ) = x + k * c * d by push_cast; ring]

private theorem shift (h : AgeList A W d p J R l) (k : ℕ) : A ((k + p : ℕ) : ℤ) = A k := by
  have := h.periodic_mul k 1 p h.d_p
  rwa [one_mul, ← Nat.cast_add] at this

private theorem A_zero [NeZero (2 : K)] (h : AgeList A W d p J R l) : A 0 = 0 := by
  have e := h.odd 0
  rw [neg_zero] at e
  have two : (2 : K) * A 0 = 0 := by linear_combination e
  exact (mul_eq_zero.1 two).resolve_left two_ne_zero

/-- A split with one inactive and one active part carries the value across. -/
private theorem carry (h : AgeList A W d p J R l) {i j : ℕ} (i0 : 0 < i) (j0 : 0 < j)
    (iR : i < R) (jR : j < R) (s : i + j ≤ R) (ok : Permitted p J l i j) (off : A i = 0)
    (act : A j ≠ 0) : W (i + j) = W i := by
  have e := h.split i j i0 j0 iR jR s ok
  have wj : W j = 0 := (mul_eq_zero.1 (h.diagonal j jR)).resolve_left act
  rw [off, wj, zero_add, mul_zero, zero_add] at e
  exact mul_left_cancel₀ act e

private theorem vanish (h : AgeList A W d p J R l) {i : ℕ} (iR : i < R) (act : A i ≠ 0) :
    W i = 0 :=
  (mul_eq_zero.1 (h.diagonal i iR)).resolve_left act

/-- The small ages repeat with period `p`. -/
private theorem repeats (h : AgeList A W d p J R l) {k : ℕ} (k0 : 0 < k) (kp : k < p) :
    W (k + p) = W k := by
  have := h.bounds
  have := h.l_pos
  have := h.long
  have := h.low
  have al : A ((l + p : ℕ) : ℤ) ≠ 0 := by rw [h.shift]; exact h.first
  by_cases act : A k = 0
  · have a := h.carry (i := k + p) (j := l) (by omega) h.l_pos (by omega) (by omega) (by omega)
      (Or.inr ⟨by omega, by omega, by omega⟩) (by rw [h.shift]; exact act) h.first
    have b := h.carry (i := k) (j := l + p) k0 (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by omega, by omega, by omega⟩) act al
    rw [← a, ← b]
    congr 1
    omega
  · rw [h.vanish (by omega) act, h.vanish (by omega) (by rw [h.shift]; exact act)]

private theorem reduce (h : AgeList A W d p J R l) (x : ℕ) : A ((x % p : ℕ) : ℤ) = A x := by
  have := h.periodic_mul ((x % p : ℕ) : ℤ) ((x / p : ℕ) : ℤ) p h.d_p
  rw [← this]
  congr 1
  exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.mod_add_div x p : x % p + x / p * p = x)

private theorem reduce_int (h : AgeList A W d p J R l) (x : ℤ) : A (x % p) = A x := by
  have := h.periodic_mul (x % p) (x / p) p h.d_p
  rw [← this]
  congr 1
  have := Int.emod_add_mul_ediv x p
  linear_combination this

/-- The active residues generate the cycle. -/
private theorem generate (h : AgeList A W d p J R l) [NeZero p] :
    AddSubgroup.closure {r : ZMod p | A (r.val : ℤ) ≠ 0} = ⊤ := by
  set H := AddSubgroup.closure {r : ZMod p | A (r.val : ℤ) ≠ 0} with hH
  obtain ⟨c, hc⟩ := Int.subgroup_cyclic (H.comap (Int.castAddHom (ZMod p)))
  have mem : ∀ x : ℤ, (x : ZMod p) ∈ H ↔ c ∣ x := fun x => by
    rw [show ((x : ZMod p) ∈ H) = (x ∈ H.comap (Int.castAddHom (ZMod p))) from rfl, hc,
      AddSubgroup.mem_closure_singleton]
    exact ⟨fun ⟨n, e⟩ => ⟨n, by rw [← e, smul_eq_mul, mul_comm]⟩,
      fun ⟨n, e⟩ => ⟨n, by rw [smul_eq_mul, e, mul_comm]⟩⟩
  have cp : c ∣ (p : ℤ) := (mem p).1 (by
    rw [Int.cast_natCast, ZMod.natCast_self]
    exact H.zero_mem)
  have one : c ∣ 1 := by
    refine h.support c cp fun x act => (mem x).1 (AddSubgroup.subset_closure ?_)
    have v : (((x : ZMod p).val : ℕ) : ℤ) = x % p := ZMod.val_intCast x
    change A (((x : ZMod p).val : ℕ) : ℤ) ≠ 0
    rwa [v, h.reduce_int]
  refine eq_top_iff.2 fun r _ => ?_
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective r
  exact (mem x).2 (one.trans (one_dvd x))

/-- `W` vanishes below `p`. -/
private theorem below [NeZero (2 : K)] (h : AgeList A W d p J R l) {i : ℕ} (i0 : 0 < i)
    (ip : i < p) : W i = 0 := by
  by_contra ne
  have := h.bounds
  have := h.l_pos
  have := h.long
  have := h.low
  have : NeZero p := ⟨by omega⟩
  -- the residues carrying the value of `W i`
  set S : Set (ZMod p) := {r | r ≠ 0 ∧ W r.val = W i} with hS
  have step : ∀ g : ZMod p, A (g.val : ℤ) ≠ 0 → ∀ r ∈ S, r + g ∈ S := by
    rintro g act r ⟨r0, rv⟩
    have rp := ZMod.val_lt r
    have gp := ZMod.val_lt g
    have rpos : 0 < r.val := Nat.pos_of_ne_zero fun c => r0 ((ZMod.val_eq_zero r).1 c)
    have gpos : 0 < g.val := Nat.pos_of_ne_zero fun c => act (by rw [c]; exact h.A_zero)
    have off : A (r.val : ℤ) = 0 := by
      by_contra c
      exact ne (rv ▸ h.vanish (by omega) c)
    have sum : r.val + g.val ≠ p := by
      intro c
      refine act ?_
      have e := h.periodic_mul (-(r.val : ℤ)) 1 p h.d_p
      rw [one_mul, show -(r.val : ℤ) + (p : ℤ) = (g.val : ℤ) by omega] at e
      rw [e, h.odd, off, neg_zero]
    have w := h.carry rpos gpos (by omega) (by omega) (by omega)
      (Or.inr ⟨by omega, by omega, by omega⟩) off act
    have val : (r + g).val = (r.val + g.val) % p := ZMod.val_add r g
    have nz : (r.val + g.val) % p ≠ 0 ∧ W ((r.val + g.val) % p) = W i := by
      rcases Nat.lt_or_ge (r.val + g.val) p with c | c
      · rw [Nat.mod_eq_of_lt c]
        exact ⟨by omega, w.trans rv⟩
      · rw [Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)]
        refine ⟨by omega, ?_⟩
        rw [← h.repeats (by omega) (by omega),
          show r.val + g.val - p + p = r.val + g.val by omega]
        exact w.trans rv
    refine ⟨fun c => nz.1 ?_, by rw [val]; exact nz.2⟩
    rw [← val, c, ZMod.val_zero]
  -- the whole cycle keeps `S`
  let M : AddSubmonoid (ZMod p) :=
    { carrier := {g | ∀ r ∈ S, r + g ∈ S}
      zero_mem' := fun r hr => by rwa [add_zero]
      add_mem' := fun a b r hr => by
        rw [← add_assoc]
        exact b _ (a r hr) }
  have all : ∀ g : ZMod p, g ∈ M := fun g => by
    have le : AddSubmonoid.closure {r : ZMod p | A (r.val : ℤ) ≠ 0} ≤ M :=
      AddSubmonoid.closure_le.2 fun a ha => step a ha
    refine le ?_
    rw [← AddSubgroup.closure_toAddSubmonoid_of_isOfFinAddOrder
      fun _ _ => isOfFinAddOrder_of_finite _, h.generate]
    trivial
  have iv : (i : ZMod p).val = i := ZMod.val_natCast_of_lt ip
  have start : (i : ZMod p) ∈ S := by
    refine ⟨fun c => ?_, by rw [iv]⟩
    rw [c, ZMod.val_zero] at iv
    omega
  exact (all (-(i : ZMod p)) _ start).1 (add_neg_cancel _)

/-- **The small ages and `p` itself.** -/
theorem small [NeZero (2 : K)] (h : AgeList A W d p J R l) {i : ℕ} (ip : i ≤ p) : W i = 0 := by
  have := h.bounds
  have := h.l_pos
  have := h.long
  have := h.low
  rcases Nat.eq_zero_or_pos i with c | c
  · rw [c, h.zero]
  rcases ip.lt_or_eq with q | rfl
  · exact h.below c q
  have wl : W l = 0 := h.below h.l_pos (by omega)
  have ap : A (i : ℤ) = 0 := by
    have := h.shift 0
    rw [Nat.zero_add] at this
    rw [this]
    exact h.A_zero
  have a := h.carry (i := i) (j := l) c h.l_pos (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, by omega, by omega⟩) ap h.first
  rw [← a]
  refine h.vanish (by omega) ?_
  rw [Nat.add_comm, h.shift]
  exact h.first

/-- The relation `A (j - i) = -A i` off the two residues makes `j` a period. -/
private theorem period_of_reflect [NeZero (2 : K)] (h : AgeList A W d p J R l) (j : ℤ)
    (rel : ∀ x : ℤ, ¬(p : ℤ) ∣ x → ¬(p : ℤ) ∣ x + j → A (x + j) = A x) : (d : ℤ) ∣ j := by
  have := h.bounds
  have perp : ∀ x k : ℤ, A (x + k * p) = A x := fun x k => h.periodic_mul x k p h.d_p
  have mul : ∀ x : ℤ, (p : ℤ) ∣ x → ∀ y, A (y + x) = A y := by
    rintro x ⟨k, rfl⟩ y
    rw [mul_comm]
    exact perp y k
  by_cases pj : (p : ℤ) ∣ j
  · exact h.least j fun x => mul j pj x
  have zero : ∀ x : ℤ, (p : ℤ) ∣ x → A x = 0 := fun x px => by
    have := mul x px 0
    rw [zero_add] at this
    rw [this, h.A_zero]
  have : NeZero p := ⟨by omega⟩
  -- the length of the orbit of `0`
  set o := addOrderOf (j : ZMod p) with ho
  have ord : ∀ k : ℕ, (p : ℤ) ∣ k * j ↔ o ∣ k := fun k => by
    rw [ho, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  have o0 : 0 < o := by
    rw [ho]
    exact (isOfFinAddOrder_of_finite _).addOrderOf_pos
  have o2 : 2 ≤ o := by
    by_contra c
    have o1 : o = 1 := by omega
    have := (ord 1).2 (by rw [o1])
    rw [Nat.cast_one, one_mul] at this
    exact pj this
  have orbit : (p : ℤ) ∣ o * j := (ord o).2 dvd_rfl
  -- the increments over the orbit sum to zero
  have telescope : ∑ k ∈ Finset.range o, (A (((k + 1 : ℕ) : ℤ) * j) - A ((k : ℤ) * j)) = 0 := by
    rw [Finset.sum_range_sub fun k : ℕ => A ((k : ℤ) * j), Nat.cast_zero, zero_mul, h.A_zero,
      zero _ orbit, sub_zero]
  have value : ∀ k < o, A (((k + 1 : ℕ) : ℤ) * j) - A ((k : ℤ) * j)
      = if k = 0 ∨ k = o - 1 then A j else 0 := by
    intro k ko
    have at0 : (p : ℤ) ∣ k * j ↔ k = 0 := by
      rw [ord]
      exact ⟨fun c => Nat.eq_zero_of_dvd_of_lt c ko, fun c => by rw [c]; exact dvd_zero _⟩
    have at1 : (p : ℤ) ∣ k * j + j ↔ k = o - 1 := by
      rw [show (k : ℤ) * j + j = ((k + 1 : ℕ) : ℤ) * j by push_cast; ring, ord]
      constructor
      · intro c
        have := Nat.le_of_dvd (by omega) c
        omega
      · intro c
        rw [show k + 1 = o by omega]
    rw [show (((k + 1 : ℕ) : ℤ) * j) = k * j + j by push_cast; ring]
    split_ifs with c
    · rcases c with c | c
      · have c' := at0.2 c
        rw [add_comm, mul _ c', zero _ c', sub_zero]
      · have c' := at1.2 c
        rw [zero _ c', show (k : ℤ) * j = -j + (k * j + j) by ring, mul _ c', h.odd]
        ring
    · rw [not_or] at c
      rw [rel _ (fun d => c.1 (at0.1 d)) (fun d => c.2 (at1.1 d)), sub_self]
  rw [Finset.sum_congr rfl fun k hk => value k (Finset.mem_range.1 hk), Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const] at telescope
  have two : (Finset.range o).filter (fun k => k = 0 ∨ k = o - 1) = {0, o - 1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [two, Finset.card_pair (by omega), two_nsmul, ← two_mul] at telescope
  have Aj : A j = 0 := (mul_eq_zero.1 telescope).resolve_left two_ne_zero
  refine h.least j fun x => ?_
  by_cases c : (p : ℤ) ∣ x
  · rw [add_comm, mul x c, Aj, zero x c]
  by_cases c' : (p : ℤ) ∣ x + j
  · have e : A x = A (-j) := by
      rw [← mul _ c' (-j)]
      congr 1
      ring
    rw [zero _ c', e, h.odd, Aj, neg_zero]
  exact rel x c c'

/-- **`eq:clipped-tie`**: the sampled differences vanish through `R`, the last landing
included. -/
theorem eq_zero [NeZero (2 : K)] (h : AgeList A W d p J R l) {i : ℕ} (iR : i ≤ R) : W i = 0 := by
  have := h.bounds
  have := h.l_pos
  have := h.long
  have := h.low
  have := h.high
  have := h.wide
  induction i using Nat.strong_induction_on with
  | _ j ih =>
  rcases Nat.lt_or_ge p j with pj | pj
  swap
  · exact h.small pj
  by_contra ne
  have dj : (d : ℤ) ∣ (j : ℤ) := by
    refine h.period_of_reflect j fun x px pxj => ?_
    set i := (-x % p).toNat with hi
    have p0 : (p : ℤ) ≠ 0 := by omega
    have icast : (i : ℤ) = -x % p := Int.toNat_of_nonneg (Int.emod_nonneg _ p0)
    have ip : i < p := by
      have := Int.emod_lt_of_pos (-x) (show (0 : ℤ) < p by omega)
      omega
    have ix : (p : ℤ) ∣ (i : ℤ) + x := by
      rw [icast]
      refine ⟨-(-x / p), ?_⟩
      have := Int.emod_add_mul_ediv (-x) p
      linear_combination this
    have i0 : 0 < i := by
      refine Nat.pos_of_ne_zero fun c => px ?_
      rwa [c, Nat.cast_zero, zero_add] at ix
    have npi : ¬p ∣ i := fun c => by
      have := Nat.le_of_dvd i0 c
      omega
    have npji : ¬p ∣ j - i := fun c => by
      have c' : (p : ℤ) ∣ (j : ℤ) - i := by
        rw [← Nat.cast_sub (by omega : i ≤ j)]
        exact Int.natCast_dvd_natCast.2 c
      refine pxj ?_
      have := dvd_add c' ix
      rwa [show (j : ℤ) - i + (i + x) = x + j by ring] at this
    have e := h.split i (j - i) i0 (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨npi, npji⟩)
    rw [ih i (by omega) (by omega), ih (j - i) (by omega) (by omega), mul_zero, mul_zero,
      add_zero, show i + (j - i) = j by omega] at e
    have opp := eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 e).resolve_right ne)
    -- `A (j - i) = -A i`
    obtain ⟨k, hk⟩ := ix
    have a : A (x + j) = A ((j - i : ℕ) : ℤ) := by
      have := h.periodic_mul ((j - i : ℕ) : ℤ) k p h.d_p
      rw [← this]
      congr 1
      rw [Nat.cast_sub (by omega : i ≤ j)]
      linear_combination hk
    have b : A x = -A (i : ℤ) := by
      have := h.periodic_mul (-(i : ℤ)) k p h.d_p
      rw [← h.odd, ← this]
      congr 1
      linear_combination hk
    rw [a, b, opp]
  have dJ : (d : ℤ) ∣ (J : ℤ) := Int.natCast_dvd_natCast.2 (h.d_p.trans h.p_J)
  have gap : j + d ≤ J := by
    have dj' : d ∣ j := Int.natCast_dvd_natCast.1 dj
    have dJ' : d ∣ J := Int.natCast_dvd_natCast.1 dJ
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dJ' dj')
    omega
  have Aj : A (j : ℤ) = 0 := by
    obtain ⟨k, hk⟩ := dj
    have := h.periodic_mul 0 k d dvd_rfl
    rw [zero_add, mul_comm, ← hk] at this
    rw [this, h.A_zero]
  have land : A ((l + j : ℕ) : ℤ) = A l := by
    obtain ⟨k, hk⟩ := dj
    have := h.periodic_mul l k d dvd_rfl
    rw [← this]
    congr 1
    push_cast
    linear_combination hk
  have e := h.split l j h.l_pos (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, by omega, by omega⟩)
  have wl : W l = 0 := h.below h.l_pos (by omega)
  have wlj : W (l + j) = 0 := h.vanish (by omega) (by rw [land]; exact h.first)
  rw [Aj, wl, wlj, mul_zero, mul_zero, add_zero] at e
  exact ne ((mul_eq_zero.1 e.symm).resolve_left h.first)

end AgeList

/-- The profile `0, 1, -1` of period `3`. -/
private def sample (x : ℤ) : ℚ := if x % 3 = 1 then 1 else if x % 3 = 2 then -1 else 0

/-- **The hypotheses on the leading profile are satisfiable**: period `3`, nine ages. -/
theorem ageList_witness : AgeList sample (fun _ => (0 : ℚ)) 3 3 9 8 1 := by
  have per : ∀ x, sample (x + 3) = sample x := fun x => by
    unfold sample
    rw [Int.add_emod_right]
  have one : sample 1 = 1 := by norm_num [sample]
  refine ⟨one_pos, le_rfl, dvd_rfl, by norm_num, le_rfl, le_rfl, by norm_num, fun x => ?_, ?_,
    fun q hq => ?_, by rw [Nat.cast_one, one]; exact one_ne_zero, fun c _ hc => ?_, rfl,
    fun _ _ => mul_zero _, fun _ _ _ _ _ _ _ _ => by ring⟩
  · unfold sample
    rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with c | c | c
    · rw [c, show (-x) % 3 = 0 by omega]
      norm_num
    · rw [c, show (-x) % 3 = 2 by omega]
      norm_num
    · rw [c, show (-x) % 3 = 1 by omega]
      norm_num
  · exact fun x => per x
  · have v := hq 1
    rw [one] at v
    unfold sample at v
    split_ifs at v with a b
    · change (3 : ℤ) ∣ q
      omega
    · norm_num at v
    · norm_num at v
  · exact hc 1 (by rw [one]; exact one_ne_zero)

end SkewExistenceAyb.FirstGrid
