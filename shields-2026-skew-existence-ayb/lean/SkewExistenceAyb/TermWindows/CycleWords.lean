/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.Window
import SkewExistenceAyb.Boxes.Failure
import SkewExistenceAyb.Layers.WholeLayerLag

/-!
# The short leading window, from a first failure of two words

At a first failure at total `n` of the grid of the first reading, the completed component and the
leading cycle live on a cycle `ℤ/h`, `h` the period of the component
(`subsec:component-projection`).  Either the leading cycle vanishes off `hℤ`, or the two satisfy
`EqualCenterCycle` and `eq:short-leading-window` holds for the actual entries.
-/

namespace SkewExistenceAyb.TermWindows

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Boxes

/-- **`eq:short-leading-window` from two words.**  `X'`, `Y'` are the changed differences, `C` is
the leading cycle of period `L`, the grid of `X'` holds through total below `n` and fails at total
`n`.  Then there is a proper divisor `h` of `L` such that either the leading cycle vanishes off
`hℤ`, or the component and the leading cycle form the data of `subsec:projected-start` on `ℤ/h`
and `X'_{n-i,i} = 0` at the multiples `i` of `q₀` in `0 < i < t + q₀`. -/
theorem short_window_words {F B : Diagram} {N m n Q t D q₀ : ℕ} {h : Coequal F B N}
    (pair : ¬IsTranslate F B) (data : Entry h m n Q t D q₀) (mn : m < n)
    {X' Y' : ℕ → ℕ → HField} (c : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    {L : ℕ} [NeZero L] {C : ZMod L → HField} (P : Boxes.Profile N m n X' Y' L C)
    (grid : ∀ u v, u ≤ N → v ≤ N → u + v < n → X' u v ≠ 0 → L ∣ u ∧ L ∣ v)
    (off : ∃ u v, u + v = n ∧ ¬L ∣ u ∧ ¬L ∣ v ∧ X' u v ≠ 0) :
    ∃ q : ℕ, q < L ∧ q ∣ L ∧
      ((∀ y : ZMod L, ¬(q : ZMod L) ∣ y → C y = 0) ∨
        ∃ Bq Cq : ZMod q → HField, EqualCenterCycle q q₀ t Bq Cq ∧
          (∀ i : ℕ, 0 < i → i < q → X' (n - i) i = Bq i) ∧
          ∀ i : ℕ, 0 < i → i < t + q₀ → q₀ ∣ i → X' (n - i) i = 0) := by
  obtain ⟨u, v, uv, Lu, Lv, ne⟩ := off
  have nN := data.nN
  have r1 : 1 ≤ n - m := by omega
  have en : m + (n - m) = n := by omega
  obtain ⟨q, q1, qL, qd, qH, -, -, avg, -, G, pG, G0, odd, full, val, -⟩ :=
    two_box_first_failure pair data mn c P r1 le_rfl (en.symm ▸ grid) (u := u) (v := v)
      (by omega) Lu Lv ne
  refine ⟨q, qL, qd, ?_⟩
  have δ0 : n - m - (n - m) = 0 := by omega
  rw [δ0] at odd full val
  simp only [Nat.cast_zero, add_zero] at odd full
  by_cases van : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y → C y = 0
  · exact Or.inl van
  right
  push Not at van
  have : NeZero q := ⟨by omega⟩
  have Lm := P.dvd_m
  have qn : q ∣ n := by
    have := dvd_add (qd.trans Lm) qH
    rwa [Nat.add_sub_cancel' mn.le] at this
  have q0 : 0 < q := by omega
  have nq : ∀ j : ℕ, ¬q ∣ j → ¬(q : ZMod L) ∣ (j : ZMod L) := fun j qj d => by
    have := map_dvd (ZMod.castHom qd (ZMod q)) d
    rw [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff,
      ZMod.natCast_eq_zero_iff] at this
    exact qj this
  have small : ∀ j : ℕ, 0 < j → j < q → ¬q ∣ j := fun j j0 jq d => by
    have := Nat.eq_zero_of_dvd_of_lt d jq
    omega
  -- off `q ℤ` the leading cycle has period `q`
  have Cper : ∀ (y : ZMod L) (k : ZMod L), ¬(q : ZMod L) ∣ y → C (y + k * q) = C y := by
    intro y k hy
    have hy' : ¬(q : ZMod L) ∣ y + k * q := fun d =>
      hy ((dvd_add_left (dvd_mul_left _ _)).1 d)
    have M0 : ((L / q : ℕ) : HField) ≠ 0 := Nat.cast_ne_zero.2 (by
      have := Nat.div_pos qL.le q0
      omega)
    have sumper : Periodic (fun z => ∑ j ∈ range (L / q), C (z - j * q)) (q : ZMod L) := by
      have eq : (fun z => ∑ j ∈ range (L / q), C (z - j * q))
          = fun z => liftSum q C (z - ((L / q - 1 : ℕ) : ZMod L) * q) := by
        funext z
        rw [← sum_range_reflect]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        congr 1
        rw [Nat.cast_sub (show j ≤ L / q - 1 by omega)]
        ring
      rw [eq]
      intro z
      change liftSum q C (z + q - ((L / q - 1 : ℕ) : ZMod L) * q) = liftSum q C _
      rw [show z + (q : ZMod L) - ((L / q - 1 : ℕ) : ZMod L) * q
        = z - ((L / q - 1 : ℕ) : ZMod L) * q + q by ring]
      exact liftSum_periodic qd C _
    refine mul_left_cancel₀ M0 ?_
    rw [avg y hy, avg _ hy']
    have := sumper.nat_mul k.val y
    rwa [ZMod.natCast_zmod_val] at this
  have Gper : ∀ y k : ZMod L, G (y + k * q) = G y := fun y k => by
    have := pG.nat_mul k.val y
    rwa [ZMod.natCast_zmod_val] at this
  have cn : (n : ZMod L) = ((n / q : ℕ) : ZMod L) * q := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel qn]
  -- the two lists on `ℤ/q`
  set Bq : ZMod q → HField := fun z => G (z.val : ZMod L) with hBq
  set Cq : ZMod q → HField := fun z => if z = 0 then 0 else C (z.val : ZMod L) with hCq
  have decomp : ∀ k : ℤ,
      (k : ZMod L) = (((k : ZMod q).val : ℕ) : ZMod L) + ((k / q : ℤ) : ZMod L) * q := by
    intro k
    have e : k = (((k : ZMod q).val : ℕ) : ℤ) + (k / q) * q := by
      rw [ZMod.val_intCast, Int.emod_add_ediv_mul]
    conv_lhs => rw [e]
    push_cast
    ring
  have Bint : ∀ k : ℤ, Bq (k : ZMod q) = G (k : ZMod L) := fun k => by
    rw [decomp k, Gper]
  have Cint : ∀ k : ℤ, (k : ZMod q) ≠ 0 → Cq (k : ZMod q) = C (k : ZMod L) := by
    intro k k0
    have h1 : ¬q ∣ (k : ZMod q).val := fun d => k0 <| by
      have := Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt _)
      exact (ZMod.val_eq_zero _).1 this
    rw [decomp k, Cper _ _ (nq _ h1)]
    exact ite_eq_right k0
  have surj : ∀ z : ZMod q, ∃ k : ℤ, (k : ZMod q) = z := ZMod.intCast_surjective
  have Bq0 : Bq 0 = 0 := by
    change G (((0 : ZMod q).val : ℕ) : ZMod L) = 0
    rw [ZMod.val_zero, Nat.cast_zero, G0]
  have Cq0 : Cq 0 = 0 := ite_eq_left rfl
  have nqL : ∀ y : ZMod L, ¬(q : ZMod L) ∣ y → C (-y) = -C y := by
    intro y hy
    have h1 : ¬(q : ZMod L) ∣ -y := fun d => hy (dvd_neg.1 d)
    rw [show C (-y) = C ((n : ZMod L) - y) by
      rw [show (n : ZMod L) - y = -y + ((n / q : ℕ) : ZMod L) * q by rw [cn]; ring,
        Cper _ _ h1], P.odd]
  have Bodd : ∀ z : ZMod q, Bq (-z) = -Bq z := by
    intro z
    obtain ⟨k, rfl⟩ := surj z
    rw [← Int.cast_neg, Bint, Bint, Int.cast_neg,
      show G (-(k : ZMod L)) = G ((n : ZMod L) - k) by
        rw [show (n : ZMod L) - k = -(k : ZMod L) + ((n / q : ℕ) : ZMod L) * q by rw [cn]; ring,
          Gper], odd]
  have offk : ∀ k : ℤ, (k : ZMod q) ≠ 0 → ¬(q : ZMod L) ∣ (k : ZMod L) := fun k k0 d => k0 <| by
    have := map_dvd (ZMod.castHom qd (ZMod q)) d
    rwa [map_natCast, map_intCast, ZMod.natCast_self, zero_dvd_iff] at this
  have Codd : ∀ z : ZMod q, Cq (-z) = -Cq z := by
    intro z
    obtain ⟨k, rfl⟩ := surj z
    by_cases k0 : (k : ZMod q) = 0
    · rw [k0, neg_zero, Cq0, neg_zero]
    rw [Cint k k0, ← Int.cast_neg, Cint (-k) (by rwa [Int.cast_neg, neg_ne_zero]),
      Int.cast_neg, nqL _ (offk k k0)]
  -- disjoint supports
  have disjL : ∀ z : ZMod L, G z * C z = 0 := by
    intro z
    have e := full z ((n : ZMod L) - z) 0 (by ring)
    rw [G0, P.odd z, odd] at e
    have : (2 : HField) * (G z * C z) = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have disj : ∀ z : ZMod q, Bq z * Cq z = 0 := by
    intro z
    obtain ⟨k, rfl⟩ := surj z
    by_cases k0 : (k : ZMod q) = 0
    · rw [k0, Cq0, mul_zero]
    rw [Bint, Cint k k0, disjL]
  have pairZero : ∀ y z : ZMod q, y + z = 0 → Bq y * Cq z + Bq z * Cq y = 0 := by
    intro y z s
    rw [eq_neg_of_add_eq_zero_right s, Codd, Bodd]
    linear_combination (-2 : HField) * disj y
  have identity : ∀ x y z : ZMod q, x + y + z = 0 →
      Bq x * (Cq y + Cq z) + Bq y * (Cq z + Cq x) + Bq z * (Cq x + Cq y) = 0 := by
    intro x y z s
    by_cases x0 : x = 0
    · subst x0
      rw [zero_add] at s
      rw [Bq0, Cq0]
      linear_combination pairZero y z s
    by_cases y0 : y = 0
    · subst y0
      rw [add_zero] at s
      rw [Bq0, Cq0]
      linear_combination pairZero x z s
    by_cases z0 : z = 0
    · subst z0
      rw [add_zero] at s
      rw [Bq0, Cq0]
      linear_combination pairZero x y s
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨b, rfl⟩ := surj y
    set k : ℤ := (n : ℤ) - a - b with hk
    have ek : (k : ZMod q) = z := by
      rw [hk]
      push_cast
      rw [(ZMod.natCast_eq_zero_iff n q).2 qn]
      linear_combination -s
    have k0 : (k : ZMod q) ≠ 0 := by rwa [ek]
    have e := full (a : ZMod L) b k (by rw [hk]; push_cast; ring)
    rw [← ek, Bint, Bint, Bint, Cint a x0, Cint b y0, Cint k k0]
    exact e
  -- the leading diagonal
  obtain ⟨-, diagEq⟩ := c.diag_Y n fun i j s => by
    by_cases hi : i ≤ N ∧ j ≤ N
    · rw [ent_of_lt _ (by omega) (by omega)]
      have := data.vY i j hi.1 hi.2 s
      rwa [ent_of_lt _ (by omega) (by omega)] at this
    · omega
  set a : ℕ → HField := diagList (ent h.turn.xM) n with ha
  have aY : ∀ j ≤ n, diagList Y' n j = a j := fun j jn => by
    rw [ha]
    unfold diagList
    rw [ite_eq_left jn, ite_eq_left jn, diagEq _ _ (by omega)]
  have aC : ∀ j : ℕ, 0 < j → j < n → (¬L ∣ n - j ∨ j < L) → a j = C j := fun j j0 jn hj => by
    rw [← aY j jn.le, P.value j j0 jn hj]
  have a0 : a 0 = 0 := h.turn.diagList_zero nN
  have an : a n = 0 := h.turn.diagList_top nN
  have at_t : a t ≠ 0 := by
    rw [ha]
    unfold diagList
    have tn : t ≤ n := by have := data.order; have := data.double; omega
    rw [ite_eq_left tn]
    exact data.activeY
  have t0 : 0 < t := Nat.pos_of_ne_zero fun e => at_t (e ▸ a0)
  have amin : ∀ j < t, a j = 0 := fun j jt => by
    rw [ha]
    unfold diagList
    split_ifs
    · exact data.minY j jt
    · rfl
  have mem : ∀ j : ℕ, a j ≠ 0 → (j : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) := fun j hj => by
    rw [← data.gcdY]
    refine AddSubgroup.subset_closure ?_
    rw [mem_support]
    unfold intList
    rw [ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast]
    exact hj
  have q₀a : ∀ j : ℕ, a j ≠ 0 → q₀ ∣ j := fun j hj =>
    Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 (mem j hj))
  -- the sizes
  have q2 : 2 * q ≤ L := by
    obtain ⟨k, hk⟩ := qd
    have : 2 ≤ k := by
      by_contra c'
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> omega
    rw [hk, mul_comm 2]
    exact Nat.mul_le_mul_left q this
  have qH' : q ≤ n - m := Nat.le_of_dvd (by omega) qH
  have three := P.three
  have Cq_val : ∀ j : ℕ, 0 < j → j < q → Cq (j : ZMod q) = a j := by
    intro j j0 jq
    have h1 : (j : ZMod q) ≠ 0 := fun e => small j j0 jq ((ZMod.natCast_eq_zero_iff j q).1 e)
    have h2 := Cint j (by rwa [Int.cast_natCast])
    rw [Int.cast_natCast, Int.cast_natCast] at h2
    rw [h2, aC j j0 (by omega) (Or.inr (by omega))]
  have Cq_ne : ∀ z : ZMod q, Cq z ≠ 0 → 0 < z.val ∧ a z.val ≠ 0 := by
    intro z hz
    have z0 : z ≠ 0 := fun e => hz (e ▸ Cq0)
    have v0 : 0 < z.val := Nat.pos_of_ne_zero fun e => z0 ((ZMod.val_eq_zero _).1 e)
    refine ⟨v0, ?_⟩
    rwa [← Cq_val _ v0 (ZMod.val_lt z), ZMod.natCast_zmod_val]
  have red : ∀ j : ℕ, ¬q ∣ j → C j = C ((j % q : ℕ) : ZMod L) ∧ 0 < j % q := by
    intro j qj
    have r0 : 0 < j % q := Nat.pos_of_ne_zero fun e => qj (Nat.dvd_of_mod_eq_zero e)
    refine ⟨?_, r0⟩
    conv_lhs => rw [← Nat.mod_add_div' j q]
    rw [Nat.cast_add, Nat.cast_mul, Cper _ _ (nq _ (small _ r0 (Nat.mod_lt j q0)))]
  -- the carrier starts inside the cycle
  have tq : t < q := by
    obtain ⟨y, hy, Cy⟩ := van
    have yq : ¬q ∣ y.val := fun d => hy (by
      have := map_dvd (Nat.castRingHom (ZMod L)) d
      rwa [eq_natCast, eq_natCast, ZMod.natCast_zmod_val] at this)
    obtain ⟨e, r0⟩ := red _ yq
    have rq := Nat.mod_lt y.val q0
    have : a (y.val % q) ≠ 0 := by
      rw [aC _ r0 (by omega) (Or.inr (by omega)), ← e, ZMod.natCast_zmod_val]
      exact Cy
    by_contra c'
    exact this (amin _ (by omega))
  have at_tq : a (t + q) ≠ 0 := by
    have h1 : ¬q ∣ t := small t t0 tq
    have h2 : C ((t + q : ℕ) : ZMod L) = C t := by
      rw [Nat.cast_add]
      have := Cper (t : ZMod L) 1 (nq t h1)
      rwa [one_mul] at this
    rw [aC (t + q) (by omega) (by omega) (Or.inr (by omega)), h2,
      ← aC t t0 (by omega) (Or.inr (by omega))]
    exact at_t
  have q₀q : q₀ ∣ q := (Nat.dvd_add_right (q₀a t at_t)).1 (q₀a _ at_tq)
  have E : EqualCenterCycle q q₀ t Bq Cq := by
    refine
      { qh := q₀q
        t_pos := t0
        t_lt := tq
        B_odd := Bodd
        C_odd := Codd
        identity := identity
        C_grid := fun z hz => q₀a _ (Cq_ne z hz).2
        C_prim := fun g gq hg => ?_
        C_min := fun j jt => ?_
        C_t := by rwa [Cq_val t t0 tq] }
    · have le : AddSubgroup.closure (support (intList a)) ≤ AddSubgroup.zmultiples (g : ℤ) := by
        rw [AddSubgroup.closure_le]
        intro z hz
        rw [mem_support] at hz
        unfold intList at hz
        split_ifs at hz with z0
        swap
        · exact absurd rfl hz
        obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le z0
        rw [Int.toNat_natCast] at hz
        refine Int.mem_zmultiples_iff.2 (Int.natCast_dvd_natCast.2 ?_)
        have jn : j ≤ n := by
          by_contra c'
          exact hz (ite_eq_right c')
        by_cases qj : q ∣ j
        · exact gq.trans qj
        have j0 : 0 < j := Nat.pos_of_ne_zero fun e => hz (e ▸ a0)
        have jn' : j < n := lt_of_le_of_ne jn fun e => hz (e ▸ an)
        have Lj : ¬L ∣ n - j := fun d => qj <| by
          have := Nat.dvd_sub qn (qd.trans d)
          rwa [Nat.sub_sub_self jn] at this
        obtain ⟨e, r0⟩ := red j qj
        have rq := Nat.mod_lt j q0
        have v : Cq ((j % q : ℕ) : ZMod q) = a j := by
          rw [Cq_val _ r0 rq, aC _ r0 (by omega) (Or.inr (by omega)), ← e,
            aC j j0 jn' (Or.inl Lj)]
        have h1 := hg _ (v.symm ▸ hz)
        rw [ZMod.val_natCast_of_lt rq] at h1
        rw [← Nat.mod_add_div j q]
        exact dvd_add h1 (dvd_mul_of_dvd_left gq _)
      have h1 : (q₀ : ℤ) ∈ AddSubgroup.zmultiples (g : ℤ) := by
        refine le ?_
        rw [ha, data.gcdY]
        exact AddSubgroup.mem_zmultiples _
      exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 h1)
    · rcases Nat.eq_zero_or_pos j with rfl | j0
      · rw [Nat.cast_zero, Cq0]
      rw [Cq_val j j0 (by omega), amin j jt]
  have actual : ∀ i : ℕ, 0 < i → i < q → X' (n - i) i = Bq i := by
    intro i i0 iq
    have h1 : (i : ZMod L) ≠ n := fun e => nq i (small i i0 iq) (by
      rw [e, cn]; exact dvd_mul_left _ _)
    have h2 : (i : ZMod L) ≠ ((0 : ℕ) : ZMod L) := fun e => nq i (small i i0 iq) (by
      rw [e, Nat.cast_zero]; exact dvd_zero _)
    have h3 := Bint i
    rw [Int.cast_natCast, Int.cast_natCast] at h3
    rw [h3, val i i0 (by omega) h1 h2, xw, ite_eq_left (by omega : i ≤ n ∧ n - m ≤ i + (n - m)),
      show i + (n - m) - (n - m) = i by omega]
  refine ⟨Bq, Cq, E, actual, fun i i0 it q₀i => ?_⟩
  have q₀t : q₀ ∣ t := q₀a t at_t
  have two : t + q₀ ≤ q := by
    have := Nat.le_of_dvd (by omega : 0 < q - t) (Nat.dvd_sub q₀q q₀t)
    omega
  have iq : i < q := by omega
  have it' : i ≤ t := by
    by_contra c'
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub q₀i q₀t)
    omega
  rw [actual i i0 iq, E.B_grid_zero i0 it' q₀i]

end SkewExistenceAyb.TermWindows
