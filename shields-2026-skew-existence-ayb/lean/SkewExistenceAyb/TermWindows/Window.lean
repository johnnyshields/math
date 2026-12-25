/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.LowestStatement

/-!
# The short leading window

`eq:short-leading-window` of `subsec:projected-start`: at equal centers, with the opposite list the
carrier on the cycle, the actual list `U^0` is the completed profile `f` on `0 < i < t + q`.
-/

namespace SkewExistenceAyb.TermWindows

open Function

variable {K : Type*} [Field K] [CharZero K]

/-- The full component of `subsec:component-projection` at equal centers, in the case of
`subsec:projected-start` where the opposite list is the carrier.  `B` is the averaged list paired
with the averaged carrier `C` on the cycle `ℤ/h`; `q` is the support gcd of the carrier and `t` its
support minimum. -/
structure EqualCenterCycle (h q t : ℕ) (B C : ZMod h → K) : Prop where
  qh : q ∣ h
  t_pos : 0 < t
  t_lt : t < h
  B_odd : ∀ x, B (-x) = -B x
  C_odd : ∀ x, C (-x) = -C x
  identity : ∀ x y z : ZMod h, x + y + z = 0 →
    B x * (C y + C z) + B y * (C z + C x) + B z * (C x + C y) = 0
  C_grid : ∀ x, C x ≠ 0 → q ∣ x.val
  C_prim : ∀ g : ℕ, g ∣ h → (∀ x, C x ≠ 0 → g ∣ x.val) → g ∣ q
  C_min : ∀ u : ℕ, u < t → C u = 0
  C_t : C t ≠ 0

private theorem exists_closure (s : Set ℤ) {x : ℤ} (hx : x ∈ s) (hx0 : x ≠ 0) :
    ∃ p : ℤ, 0 < p ∧ AddSubgroup.closure s = AddSubgroup.zmultiples p := by
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (AddSubgroup.closure s)
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hd
  refine ⟨d.natAbs, Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_), hd⟩
  have h1 : x ∈ AddSubgroup.zmultiples (d.natAbs : ℤ) := hd ▸ AddSubgroup.subset_closure hx
  rw [c, Nat.cast_zero, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at h1
  exact hx0 h1

/-- The list `k ↦ F (q k)` on `0 ≤ k ≤ M`, extended by zero. -/
private def restr {h : ℕ} (q M : ℕ) (F : ZMod h → K) (z : ℤ) : K :=
  if 0 ≤ z ∧ z ≤ M then F ((q : ℤ) * z : ℤ) else 0

namespace EqualCenterCycle

variable {h q t : ℕ} {B C : ZMod h → K}

omit [CharZero K] in
private theorem restr_eq {F : ZMod h → K} {M : ℕ} {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ M) :
    restr q M F z = F ((q : ℤ) * z : ℤ) :=
  ite_eq_left ⟨h0, h1⟩

private theorem skew_restr {F : ZMod h → K} {M : ℕ} (hM : h = q * M) (odd : ∀ x, F (-x) = -F x) :
    SkewList (restr q M F) M := by
  have F0 : F 0 = 0 := by
    have := odd 0
    rw [neg_zero] at this
    exact CharZero.eq_neg_self_iff.1 this
  have cyc : ((q : ℤ) * (M : ℤ) : ℤ) = (h : ℤ) := by exact_mod_cast hM.symm
  have ends : ∀ z : ℤ, restr q M F z ≠ 0 → 0 < z ∧ z < M := by
    intro z hz
    unfold restr at hz
    split_ifs at hz with c
    swap
    · exact absurd rfl hz
    refine ⟨lt_of_le_of_ne c.1 fun e => hz ?_, lt_of_le_of_ne c.2 fun e => hz ?_⟩
    · rw [← e, mul_zero, Int.cast_zero, F0]
    · rw [e, cyc, Int.cast_natCast, ZMod.natCast_self, F0]
  refine ⟨fun z hz => (ends z hz).1, fun z hz => (ends z hz).2, fun z => ?_⟩
  by_cases c : 0 ≤ z ∧ z ≤ M
  · rw [restr_eq (by omega) (by omega), restr_eq c.1 c.2, ← odd]
    congr 1
    rw [mul_sub, Int.cast_sub, cyc, Int.cast_natCast, ZMod.natCast_self, zero_sub]
  · unfold restr
    rw [ite_eq_right (by omega), ite_eq_right c, neg_zero]

/-- The averaged list vanishes on the multiples of `q` up to the lag `t`: restricted to the
multiples of `q`, it is zero or it is the carrier of `lem:lowest` in equal degree. -/
theorem B_grid_zero (E : EqualCenterCycle h q t B C) {i : ℕ} (i0 : 0 < i) (it : i ≤ t)
    (qi : q ∣ i) : B i = 0 := by
  classical
  by_contra hBi
  have h0 : 0 < h := lt_trans E.t_pos E.t_lt
  have : NeZero h := ⟨h0.ne'⟩
  have q0 : 0 < q := Nat.pos_of_dvd_of_pos E.qh h0
  obtain ⟨M, hM⟩ := E.qh
  have qt : q ∣ t := by
    have := E.C_grid _ E.C_t
    rwa [ZMod.val_natCast_of_lt E.t_lt] at this
  obtain ⟨t', ht'⟩ := qt
  obtain ⟨i', hi'⟩ := qi
  have t'0 : 0 < t' := pos_of_mul_pos_right (ht' ▸ E.t_pos) (Nat.zero_le _)
  have i'0 : 0 < i' := pos_of_mul_pos_right (hi' ▸ i0) (Nat.zero_le _)
  have i't : i' ≤ t' := Nat.le_of_mul_le_mul_left (by omega : q * i' ≤ q * t') q0
  have t'M : t' < M := Nat.lt_of_mul_lt_mul_left (show q * t' < q * M by
    rw [← ht', ← hM]; exact E.t_lt)
  set a := restr q M B with ha_def
  set b := restr q M C with hb_def
  have ha : SkewList a M := skew_restr hM E.B_odd
  have hb : SkewList b M := skew_restr hM E.C_odd
  have val : ∀ (F : ZMod h → K) (k : ℕ), k ≤ M → restr q M F k = F ((q * k : ℕ) : ZMod h) := by
    intro F k hk
    rw [restr_eq (by omega) (by omega)]
    congr 1
    push_cast
    ring
  have hE : LowestEq a b M (M + M) := by
    intro x y z x0 xM y0 yM z0 zM s
    rw [ha_def, hb_def]
    simp only [restr_eq x0 xM, restr_eq y0 yM, restr_eq z0 zM]
    refine E.identity _ _ _ ?_
    rw [← Int.cast_add, ← Int.cast_add, ← mul_add, ← mul_add, s,
      show (q : ℤ) * ((M : ℤ) + M) = (h : ℤ) + h by rw [hM]; push_cast; ring]
    simp
  have hbt : b t' ≠ 0 := by
    rw [hb_def, val C t' (by omega), ← ht']
    exact E.C_t
  have hbmin : ∀ y, b y ≠ 0 → (t' : ℤ) ≤ y := by
    intro y hy
    have y0 := hb.pos y hy
    have yM := hb.lt y hy
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le y0.le
    by_contra c
    rw [hb_def, val C k (by omega)] at hy
    refine hy (E.C_min _ ?_)
    rw [ht']
    exact Nat.mul_lt_mul_of_pos_left (by omega) q0
  have hai : a i' ≠ 0 := by
    rw [ha_def, val B i' (by omega), ← hi']
    exact hBi
  obtain ⟨Q, ⟨hQ, -⟩, hQmin⟩ : ∃ Q : ℤ, (a Q ≠ 0 ∧ 0 < Q) ∧ ∀ x, a x ≠ 0 ∧ 0 < x → Q ≤ x := by
    obtain ⟨Q, hQ, hmin⟩ := Int.exists_least_of_bdd (P := fun x => a x ≠ 0 ∧ 0 < x)
      ⟨0, fun z hz => hz.2.le⟩ ⟨i', hai, by omega⟩
    exact ⟨Q, hQ, hmin⟩
  have hamin : ∀ x, a x ≠ 0 → Q ≤ x := fun x hx => hQmin x ⟨hx, ha.pos x hx⟩
  have Q0 := ha.pos Q hQ
  have Qt : Q < (t' : ℤ) := by
    have h1 := hamin _ hai
    have h2 : Q ≠ (t' : ℤ) :=
      lowest_minima_ne ha hb hE le_rfl le_rfl hQ hamin hbt hbmin
    omega
  -- the carrier is primitive on the divided cycle
  have hB1 : AddSubgroup.closure (support b) = AddSubgroup.zmultiples 1 := by
    obtain ⟨g, g0, hg⟩ := exists_closure (support b) (x := t') hbt (by omega)
    have dv : ∀ x, b x ≠ 0 → g ∣ x := fun x hx => by
      have : x ∈ AddSubgroup.zmultiples g := hg ▸ AddSubgroup.subset_closure hx
      exact Int.mem_zmultiples_iff.1 this
    have gM : g ∣ (M : ℤ) := by
      have h1 : b ((M : ℤ) - t') ≠ 0 := by
        rw [hb.odd]; exact neg_ne_zero.2 hbt
      have := (dv _ h1).add (dv _ hbt)
      rwa [sub_add_cancel] at this
    obtain ⟨g', rfl⟩ := Int.eq_ofNat_of_zero_le g0.le
    have gM' : g' ∣ M := Int.natCast_dvd_natCast.1 gM
    have key : q * g' ∣ q := by
      refine E.C_prim _ (hM ▸ Nat.mul_dvd_mul_left q gM') fun x hx => ?_
      obtain ⟨k, hk⟩ := E.C_grid x hx
      have kM : k < M := Nat.lt_of_mul_lt_mul_left (show q * k < q * M by
        rw [← hk, ← hM]; exact ZMod.val_lt x)
      have h1 : b k ≠ 0 := by
        rw [hb_def, val C k kM.le, ← hk, ZMod.natCast_zmod_val]
        exact hx
      rw [hk]
      exact Nat.mul_dvd_mul_left q (Int.natCast_dvd_natCast.1 (dv _ h1))
    have : g' = 1 := by
      have h1 : q * g' ∣ q * 1 := by rwa [mul_one]
      exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left q0 h1)
    rw [hg, this, Nat.cast_one]
  obtain ⟨q₀, q₀0, hA0⟩ := exists_closure (support a) (x := Q) hQ (by omega)
  obtain ⟨-, l, -, -, l0, -, -, -, l1, -, -, Ql, -⟩ :=
    lowest_profile hb ha hE.symm le_rfl le_rfl (p := 1) (q₀ := q₀) (q := t') (t := Q) one_pos q₀0
      hB1 hA0 hbt hbmin hQ hamin Qt
  have := Int.le_of_dvd one_pos l1
  omega

/-- **`eq:short-leading-window`.**  `U` is the actual list `U^0`, which agrees with the averaged
list `B` inside the cycle, and with the completed profile `f` off `q`; `f` is zero on the multiple
`0` of `q`.  Then `U = f` on `0 < i < t + q`.  The endpoint is excluded. -/
theorem short_leading_window (E : EqualCenterCycle h q t B C) {U : ℕ → K} {f : ZMod q → K}
    (inside : ∀ i, 0 < i → i < h → U i = B i) (off : ∀ i, 0 < i → i < h → ¬q ∣ i → U i = f i)
    (f0 : f 0 = 0) {i : ℕ} (i0 : 0 < i) (it : i < t + q) : U i = f i := by
  have h0 : 0 < h := lt_trans E.t_pos E.t_lt
  have : NeZero h := ⟨h0.ne'⟩
  have qt : q ∣ t := by
    have := E.C_grid _ E.C_t
    rwa [ZMod.val_natCast_of_lt E.t_lt] at this
  -- `2 t < h`, by oddness of the carrier
  have two : 2 * t < h := by
    have h1 : C ((h - t : ℕ) : ZMod h) = -C t := by
      rw [Nat.cast_sub E.t_lt.le, ZMod.natCast_self, zero_sub, E.C_odd]
    have h2 : t ≤ h - t := by
      by_contra c
      exact neg_ne_zero.2 E.C_t (h1 ▸ E.C_min _ (by omega))
    have h3 : h - t ≠ t := by
      intro c
      rw [c] at h1
      exact E.C_t (CharZero.eq_neg_self_iff.1 h1)
    omega
  have qlt : q ≤ t := Nat.le_of_dvd E.t_pos qt
  have ih : i < h := by omega
  by_cases qi : q ∣ i
  · have it' : i ≤ t := by
      by_contra c
      have h1 : q ∣ i - t := Nat.dvd_sub qi qt
      have := Nat.le_of_dvd (by omega) h1
      omega
    rw [inside i i0 ih, E.B_grid_zero i0 it' qi, (ZMod.natCast_eq_zero_iff i q).2 qi, f0]
  · exact off i i0 ih qi

end EqualCenterCycle

end SkewExistenceAyb.TermWindows
