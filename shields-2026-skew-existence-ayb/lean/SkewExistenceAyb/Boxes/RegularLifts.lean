/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.RegularLifts

/-!
# Constancy of the regular lifts

The argument of `subsec:two-boxes` from `eq:small-triple` to `subsec:component-projection`, a step
of the proof of `prop:two-boxes`: `regularLiftsConstant : RegularLiftsConstant`.

The three cases of the paper are the nonzero end level `B 0 ≠ 0`, the zero end level with
`ρ ≠ 0`, and the centered case `ρ = 0`.
-/

namespace SkewExistenceAyb

namespace RegularLifts

/-! ## The cycle -/

section Cycle

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- A subset of a finite group closed under a translation is closed under its inverse. -/
theorem of_add_of_closed (P : G → Prop) (z : G) (h : ∀ j, P j → P (j + z)) (j : G)
    (hj : P (j + z)) : P j := by
  have it : ∀ m : ℕ, P (j + z + m • z) := by
    intro m
    induction m with
    | zero => simpa using hj
    | succ m ih => simpa [succ_nsmul, add_assoc] using h _ ih
  have hpos := addOrderOf_pos z
  have e : j + z + (addOrderOf z - 1) • z = j := by
    rw [add_assoc, ← succ_nsmul', Nat.sub_add_cancel hpos, addOrderOf_nsmul_eq_zero, add_zero]
  exact e ▸ it (addOrderOf z - 1)

end Cycle

/-- The representative of a residue in `[1, L]`. -/
def rep {L : ℕ} (r : ZMod L) : ℕ := if r.val = 0 then L else r.val

theorem rep_cast {L : ℕ} [NeZero L] (r : ZMod L) : (rep r : ZMod L) = r := by
  unfold rep
  split_ifs with h
  · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero r).1 h).symm
  · exact ZMod.natCast_zmod_val r

theorem rep_pos {L : ℕ} [NeZero L] (r : ZMod L) : 0 < rep r := by
  unfold rep
  have := NeZero.pos L
  split_ifs <;> omega

theorem rep_le {L : ℕ} [NeZero L] (r : ZMod L) : rep r ≤ L := by
  unfold rep
  have := ZMod.val_lt r
  split_ifs <;> omega

variable {K : Type*} [Field K] [CharZero K] {L ρ δ n : ℕ} [NeZero L] {B : ZMod L → K}
  {x : ℕ → K} (h : RegularLifts L ρ δ n B x)

include h

omit [CharZero K] [NeZero L] in
/-- `x` is skew for the total `n + δ` on the whole range. -/
theorem skew_all {a : ℕ} (ha : a ≤ n + δ) : x (n + δ - a) = -x a := by
  have l := h.long
  rcases le_or_gt a δ with h1 | h1
  · rw [h.zero a (Or.inl h1), h.zero _ (Or.inr (by omega)), neg_zero]
  rcases le_or_gt n a with h2 | h2
  · rw [h.zero a (Or.inr h2), h.zero _ (Or.inl (by omega)), neg_zero]
  linear_combination h.skew a h1 h2

omit [CharZero K] [NeZero L] in
/-- The leading value at the complement of a position. -/
theorem B_compl {m a : ℕ} (e : m + a = n + δ) : B (m : ZMod L) = -B ((a : ZMod L) - δ) := by
  have c : (m : ZMod L) = ρ - ((a : ZMod L) - δ) := by
    have := congrArg (fun k : ℕ => (k : ZMod L)) e
    simp only [Nat.cast_add, h.center] at this
    linear_combination this
  rw [c, h.odd]

omit [CharZero K] [NeZero L] in
theorem cast_compl {m a : ℕ} (e : m + a = n + δ) : (m : ZMod L) = ρ + δ - a := by
  have := congrArg (fun k : ℕ => (k : ZMod L)) e
  simp only [Nat.cast_add, h.center] at this
  linear_combination this

omit [CharZero K] [NeZero L] in
/-- An active regular position: `B i = -B (i - δ)`. -/
theorem active {i : ℕ} (hn : i < n) (r1 : (i : ZMod L) ≠ ρ) (r2 : (i : ZMod L) ≠ δ)
    (hx : x i ≠ 0) : B i + B ((i : ZMod L) - δ) = 0 := by
  have l := h.long
  have hi : δ < i := by
    by_contra hc
    exact hx (h.zero i (Or.inl (by omega)))
  have z0 : (0 : ℕ) = ρ ∨ ((0 : ℕ) : ZMod L) ≠ ρ := by
    rcases Nat.eq_zero_or_pos ρ with e | e
    · exact Or.inl e.symm
    · refine Or.inr fun c => ?_
      rw [Nat.cast_zero, eq_comm, ZMod.natCast_eq_zero_iff] at c
      exact absurd (Nat.le_of_dvd e c) (not_le.2 h.rho_lt)
  have kr : ((n + δ - i : ℕ) : ZMod L) ≠ ρ := by
    rw [h.cast_compl (a := i) (by omega)]
    intro c
    exact r2 (by linear_combination -c)
  have t := h.triple 0 i (n + δ - i) (by omega) (by omega) hn.le (by omega) z0 r1 kr
  rw [h.zero 0 (Or.inl (Nat.zero_le _)), zero_mul, zero_add, Nat.cast_zero,
    h.skew_all (by omega), h.B_compl (a := i) (by omega)] at t
  have : x i * (B i + B ((i : ZMod L) - δ)) = 0 := by linear_combination -t
  exact (mul_eq_zero.1 this).resolve_left hx

omit [CharZero K] in
/-- The subtraction of two triples, with `j` a representative in `[1, L]` and `i` the smaller
partner. -/
theorem relation {i : ℕ} (hn : 2 * i + L ≤ n + δ) (hd : δ < i + L) (ri : (i : ZMod L) ≠ ρ)
    (j : ZMod L) (rj : j ≠ ρ) (hk : (ρ : ZMod L) + δ - i - j ≠ ρ) :
    (x (i + L) - x i) * (B j + -B ((i : ZMod L) + j - δ))
      = (x (rep j + L) - x (rep j)) * (-B ((i : ZMod L) + j - δ) + B i) := by
  have l := h.long
  have j1 := rep_le j
  have e : (n + δ - L - i - rep j) + (L + i + rep j) = n + δ := by omega
  have cs : ((L + i + rep j : ℕ) : ZMod L) = i + j := by
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add, rep_cast]
  have ck : ((n + δ - L - i - rep j : ℕ) : ZMod L) = ρ + δ - i - j := by
    rw [h.cast_compl e, cs]; ring
  have t := h.difference_relation (i := i) (j := rep j) (k := n + δ - L - i - rep j)
    (by omega) (by omega) (by omega) (by omega) ri (by rw [rep_cast]; exact rj)
    (by rw [ck]; exact hk)
  rwa [rep_cast, h.B_compl e, cs] at t

omit [CharZero K] [NeZero L] in
/-- The test at `(L, i, n + δ - L - i)`, for `ρ ≠ 0` (`eq:positive-zero-lift`). -/
theorem lift_eq (hρ : (ρ : ZMod L) ≠ 0) {i : ℕ} (hd : δ ≤ i + L) (hn : i + L ≤ n)
    (r1 : (i : ZMod L) ≠ ρ) (r2 : (i : ZMod L) ≠ δ) :
    x L * (B i - B ((i : ZMod L) - δ)) + x i * (B 0 - B ((i : ZMod L) - δ))
      - x (i + L) * (B 0 + B i) = 0 := by
  have l := h.long
  have e : (n + δ - L - i) + (L + i) = n + δ := by omega
  have cs : ((L + i : ℕ) : ZMod L) = i := by rw [Nat.cast_add, ZMod.natCast_self, zero_add]
  have kr : ((n + δ - L - i : ℕ) : ZMod L) ≠ ρ := by
    rw [h.cast_compl e, cs]
    intro c
    exact r2 (by linear_combination -c)
  have lr : ((L : ℕ) : ZMod L) ≠ ρ := by rw [ZMod.natCast_self]; exact Ne.symm hρ
  have t := h.triple L i (n + δ - L - i) (by omega) (by omega) (by omega) (by omega)
    (Or.inr lr) r1 kr
  have xk : x (n + δ - L - i) = -x (i + L) := by
    rw [show n + δ - L - i = n + δ - (i + L) by omega]
    exact h.skew_all (by omega)
  rw [xk, h.B_compl e, cs, ZMod.natCast_self] at t
  linear_combination t

omit [CharZero K] [NeZero L] in
/-- When `x L ≠ 0`, `δ < L`. -/
theorem delta_lt (hx : x L ≠ 0) : δ < L := by
  by_contra c
  exact hx (h.zero L (Or.inl (by omega)))

omit [CharZero K] [NeZero L] in
/-- The two small tests: when `x L ≠ 0`, `ρ ≢ 0` and `δ ≢ 0`, `B (-δ) = -B 0`, and `B δ = B 0`
if also `δ ≢ ρ`. -/
theorem small_tests (hρ : (ρ : ZMod L) ≠ 0) (hx : x L ≠ 0) (ht : (δ : ZMod L) ≠ 0) :
    B (-(δ : ZMod L)) = -B 0 ∧ ((δ : ZMod L) ≠ ρ → B δ = B 0) := by
  have l := h.long
  have dl := h.delta_lt hx
  have rl := h.rho_lt
  have lr : ((L : ℕ) : ZMod L) ≠ ρ := by rw [ZMod.natCast_self]; exact Ne.symm hρ
  constructor
  · have a := h.active (i := L) (by omega) lr (by rw [ZMod.natCast_self]; exact Ne.symm ht) hx
    rw [ZMod.natCast_self, zero_sub] at a
    linear_combination a
  intro tr
  have z0 : ((0 : ℕ) : ZMod L) ≠ ρ := by rw [Nat.cast_zero]; exact Ne.symm hρ
  have Bk : ∀ m a : ℕ, m + a = n + δ → (a : ZMod L) = ρ → B (m : ZMod L) = B δ := by
    intro m a e ca
    rw [h.B_compl e, ca, ← h.odd ((ρ : ZMod L) - δ)]
    congr 1; ring
  have br : B ρ = -B 0 := by simpa using h.odd 0
  have p1 : x ρ * (B 0 + B δ) = 0 := by
    rcases le_or_gt ρ δ with c | c
    · rw [h.zero ρ (Or.inl c), zero_mul]
    have e : (n + δ - ρ) + ρ = n + δ := by omega
    have kr : ((n + δ - ρ : ℕ) : ZMod L) ≠ ρ := by
      rw [h.cast_compl e]
      intro c'
      exact tr (by linear_combination c')
    have t := h.triple ρ 0 (n + δ - ρ) (by omega) (by omega) (by omega) (by omega)
      (Or.inl rfl) z0 kr
    rw [h.zero 0 (Or.inl (Nat.zero_le _)), Bk _ ρ e rfl, br, Nat.cast_zero] at t
    linear_combination t
  have e : (n + δ - ρ - L) + (ρ + L) = n + δ := by omega
  have cs : ((ρ + L : ℕ) : ZMod L) = ρ := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have kr : ((n + δ - ρ - L : ℕ) : ZMod L) ≠ ρ := by
    rw [h.cast_compl e, cs]
    intro c'
    exact tr (by linear_combination c')
  have t := h.triple ρ L (n + δ - ρ - L) (by omega) (by omega) (by omega) (by omega)
    (Or.inl rfl) lr kr
  rw [Bk _ _ e cs, br, ZMod.natCast_self] at t
  have : x L * (B δ - B 0) = 0 := by linear_combination t - p1
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx)

/-! ## The nonzero end level -/

/-- With `B 0 = 1` and `δ ≢ 0`, `x L = 0`. -/
theorem xL_zero_one (hb : B 0 = 1) (ht : (δ : ZMod L) ≠ 0) : x L = 0 := by
  have l := h.long
  by_contra hx
  have dl := h.delta_lt hx
  have rl := h.rho_lt
  have hρ : (ρ : ZMod L) ≠ 0 := by
    intro c
    have o := h.odd 0
    rw [c, sub_zero, hb] at o
    have : (2 : K) = 0 := by linear_combination o
    exact two_ne_zero this
  have small := h.small_tests hρ hx ht
  rw [hb] at small
  obtain ⟨Bm, Bt⟩ := small
  -- a step by `δ` from level one retains it at a regular landing
  have step : ∀ r : ZMod L, r ≠ ρ → r ≠ δ → B (r - δ) = 1 → B r = 1 := by
    intro r r1 r2 r3
    have j0 := rep_pos r
    have j1 := rep_le r
    have eq := h.lift_eq hρ (i := rep r) (by omega) (by omega) (by rwa [rep_cast])
      (by rwa [rep_cast])
    rw [rep_cast, r3, hb, sub_self, mul_zero, add_zero] at eq
    have act : ∀ a : ℕ, a < n → (a : ZMod L) = r → x a ≠ 0 → B r = -1 := by
      intro a an ca xa
      have := h.active an (ca ▸ r1) (ca ▸ r2) xa
      rw [ca, r3] at this
      linear_combination this
    by_cases xa : x (rep r + L) = 0
    · rw [xa, zero_mul, sub_zero] at eq
      exact sub_eq_zero.1 ((mul_eq_zero.1 eq).resolve_left hx)
    have br := act (rep r + L) (by omega)
      (by rw [Nat.cast_add, ZMod.natCast_self, add_zero, rep_cast]) xa
    rw [br] at eq
    have : (2 : K) * x L = 0 := by linear_combination -eq
    exact absurd ((mul_eq_zero.1 this).resolve_left two_ne_zero) hx
  set t : ZMod L := (δ : ZMod L) with ht'
  have ord := addOrderOf_pos t
  have ord1 : addOrderOf t ≠ 1 := fun c => ht (by simpa using AddMonoid.addOrderOf_eq_one_iff.1 c)
  have mne : ∀ m : ℕ, 0 < m → m < addOrderOf t → m • t ≠ 0 := fun m m0 m1 =>
    nsmul_ne_zero_of_lt_addOrderOf m0.ne' m1
  have last : (addOrderOf t - 1) • t = -t := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← succ_nsmul, Nat.sub_add_cancel ord, addOrderOf_nsmul_eq_zero]
  have contra : B ((addOrderOf t - 1) • t) = 1 → False := by
    intro c
    rw [last, Bm] at c
    have : (2 : K) = 0 := by linear_combination -c
    exact two_ne_zero this
  -- the walk
  have walk : ∀ s : ℕ, 0 < s → B (s • t) = 1 →
      (∀ m : ℕ, s ≤ m → m + 1 < addOrderOf t → B (m • t) = 1 → (m + 1) • t ≠ (ρ : ZMod L)) →
      s < addOrderOf t → False := by
    intro s s0 hs hρm slt
    have all : ∀ m : ℕ, s ≤ m → m < addOrderOf t → B (m • t) = 1 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => hs
      | succ m hm ih =>
        intro lt
        have bm := ih (by omega)
        refine step _ (hρm m hm lt bm) ?_ ?_
        · intro c
          rw [succ_nsmul] at c
          exact mne m (by omega) (by omega) (by linear_combination c)
        · rw [succ_nsmul, add_sub_cancel_right]; exact bm
    exact contra (all _ (by omega) (by omega))
  by_cases tr : t = (ρ : ZMod L)
  · by_cases o2 : addOrderOf t = 2
    · -- `t` has order two
      have tt : t + t = 0 := by
        have := addOrderOf_nsmul_eq_zero t
        rwa [o2, two_nsmul] at this
      have dd : δ + δ = L := by
        have : ((δ + δ : ℕ) : ZMod L) = 0 := by rw [Nat.cast_add]; exact tt
        obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 this
        have d0 : δ ≠ 0 := fun e => ht (by rw [ht', e, Nat.cast_zero])
        have c2 : c < 2 := by
          by_contra cc
          have := Nat.mul_le_mul_left L (show 2 ≤ c by omega)
          omega
        interval_cases c <;> omega
      have dvd : L ∣ n + δ := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h.center, ← tr]; exact tt
      obtain ⟨M, hM⟩ := dvd
      have M4 : 3 < M := by
        by_contra c
        have := Nat.mul_le_mul_left L (show M ≤ 3 by omega)
        omega
      have mult : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ M → x (j * L) = j * x L := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => intro _; simp
        | succ j hj ih =>
          intro jM
          have ij := ih (by omega)
          have le : (j + 1 + 1) * L ≤ M * L := Nat.mul_le_mul_right L jM
          have eq1 : (j + 1) * L = j * L + L := by ring
          have eq2 : (j + 1 + 1) * L = j * L + L + L := by ring
          have eq3 : M * L = n + δ := by rw [mul_comm, hM]
          have jl : 1 * L ≤ j * L := Nat.mul_le_mul_right L hj
          have c0 : ∀ m : ℕ, L ∣ m → (m : ZMod L) = 0 := fun m dm =>
            (ZMod.natCast_eq_zero_iff _ _).2 dm
          have cL : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
          have cj : ((j * L : ℕ) : ZMod L) = 0 := c0 _ (dvd_mul_left _ _)
          have ck : ((n + δ - (j + 1) * L : ℕ) : ZMod L) = 0 :=
            c0 _ (Nat.dvd_sub ⟨M, hM⟩ (dvd_mul_left _ _))
          have tri := h.triple L (j * L) (n + δ - (j + 1) * L) (by omega) (by omega) (by omega)
            (by omega) (Or.inr (by rw [cL]; exact Ne.symm hρ)) (by rw [cj]; exact Ne.symm hρ)
            (by rw [ck]; exact Ne.symm hρ)
          rw [cL, cj, ck, hb, h.skew_all (by omega)] at tri
          have : (2 : K) * (x L + x (j * L) - x ((j + 1) * L)) = 0 := by linear_combination tri
          have := (mul_eq_zero.1 this).resolve_left two_ne_zero
          rw [Nat.cast_add, Nat.cast_one]
          linear_combination -this + ij
      have m1 := mult (M - 1) (by omega) (by omega)
      have e : (M - 1) * L = n + δ - L := by
        rw [Nat.sub_mul, one_mul, mul_comm, ← hM]
      rw [e, h.skew_all (by omega)] at m1
      have : (M : K) * x L = 0 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one] at m1
        linear_combination -m1
      exact hx ((mul_eq_zero.1 this).resolve_left (by exact_mod_cast (by omega : M ≠ 0)))
    · -- start the walk at `2δ`
      have B2 : B (2 • t) = 1 := by
        have o := h.odd (-(ρ : ZMod L))
        rw [sub_neg_eq_add, ← tr, Bm, neg_neg] at o
        rwa [two_nsmul]
      refine walk 2 (by omega) B2 (fun m hm lt _ => ?_) (by omega)
      rw [← tr, succ_nsmul]
      intro c
      exact mne m (by omega) (by omega) (by linear_combination c)
  · refine walk 1 one_pos (by rw [one_nsmul]; exact Bt tr) (fun m _ lt bm c => ?_) (by omega)
    rw [succ_nsmul] at c
    have o := h.odd t
    rw [show (ρ : ZMod L) - t = m • t by linear_combination -c, bm, Bt tr] at o
    have : (2 : K) = 0 := by linear_combination o
    exact two_ne_zero this

/-- The regular lifts for `B 0 = 1`, at the smaller partner. -/
theorem lifts_one (hb : B 0 = 1) {i : ℕ} (hn : 2 * i + L ≤ n + δ) (r1 : (i : ZMod L) ≠ ρ)
    (r2 : (i : ZMod L) ≠ δ) : x (i + L) = x i := by
  have l := h.long
  have rl := h.rho_lt
  have hρ : (ρ : ZMod L) ≠ 0 := by
    intro c
    have o := h.odd 0
    rw [c, sub_zero, hb] at o
    have : (2 : K) = 0 := by linear_combination o
    exact two_ne_zero this
  have hL : ∀ r : ZMod L, x L * (B r - B (r - δ)) = 0 := by
    intro r
    by_cases ht : (δ : ZMod L) = 0
    · rw [ht, sub_zero, sub_self, mul_zero]
    · rw [h.xL_zero_one hb ht, zero_mul]
  -- consecutive regular values agree off level `-1`
  have D : ∀ a : ℕ, a + L < n → (a : ZMod L) ≠ ρ → (a : ZMod L) ≠ δ → x (a + L) ≠ x a →
      B a = -1 ∧ B ((a : ZMod L) - δ) = 1 ∧ δ < a + L := by
    intro a an a1 a2 ne
    have ca : ((a + L : ℕ) : ZMod L) = a := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    have dl : δ < a + L := by
      by_contra c
      exact ne (by rw [h.zero a (Or.inl (by omega)), h.zero (a + L) (Or.inl (by omega))])
    have act : B a + B ((a : ZMod L) - δ) = 0 := by
      by_cases xa : x a = 0
      · have := h.active an (ca.symm ▸ a1) (ca.symm ▸ a2) (fun c => ne (c.trans xa.symm))
        rwa [ca] at this
      · exact h.active (by omega) a1 a2 xa
    have eq := h.lift_eq hρ dl.le an.le a1 a2
    rw [hL, zero_add, hb, show B ((a : ZMod L) - δ) = -B a by linear_combination act] at eq
    have : (1 + B a) * (x a - x (a + L)) = 0 := by linear_combination eq
    have b1 : B a = -1 := by
      have := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm ne))
      linear_combination this
    exact ⟨b1, by linear_combination act - b1, dl⟩
  by_contra ne
  obtain ⟨bi, bz, dl⟩ := D i (by omega) r1 r2 ne
  set t : ZMod L := (δ : ZMod L) with ht'
  set z : ZMod L := (i : ZMod L) - t with hz
  have z0 : z ≠ 0 := sub_ne_zero.2 r2
  have br : B ρ = -1 := by
    have := h.odd 0
    rwa [sub_zero, hb] at this
  have ex : ∃ j : ZMod L, B j ≠ -1 ∧ j + z ≠ 0 ∧ B (j + z) ≠ B j := by
    by_contra none
    push Not at none
    have c1 : ∀ j, B j = 1 → B (j + z) = 1 := by
      intro j hj
      by_cases c : j + z = 0
      · rw [c, hb]
      refine (none j (fun e => ?_) c).trans hj
      rw [hj] at e
      have : (2 : K) = 0 := by linear_combination e
      exact two_ne_zero this
    have c2' : ∀ j, B j = -1 → B (j + -z) = -1 := by
      intro j hj
      have o := h.odd j
      rw [hj, neg_neg] at o
      have := h.odd (j + -z)
      rw [show (ρ : ZMod L) - (j + -z) = ρ - j + z by ring, c1 _ o] at this
      linear_combination this
    have c2 : ∀ j, B j = -1 → B (j + z) = -1 := by
      intro j hj
      refine of_add_of_closed (fun a => B a = -1) (-z) c2' (j + z) ?_
      rwa [add_neg_cancel_right]
    have per : Function.Periodic B z := by
      intro j
      by_cases p1 : B j = 1
      · rw [c1 j p1, p1]
      by_cases p2 : B j = -1
      · rw [c2 j p2, p2]
      refine none j p2 (fun c => p1 ?_)
      refine of_add_of_closed (fun a => B a = 1) z c1 j ?_
      rw [c, hb]
    exact z0 (h.least z per)
  obtain ⟨j, j1, j2, j3⟩ := ex
  have jr : j ≠ ρ := fun c => j1 (by rw [c, br])
  have kr : (ρ : ZMod L) + t - i - j ≠ ρ := fun c => j2 (by rw [hz]; linear_combination -c)
  have rel := h.relation hn dl r1 j jr kr
  rw [show (i : ZMod L) + j - t = j + z by rw [hz]; ring, bi] at rel
  have Dj : (x (rep j + L) - x (rep j)) * (-B (j + z) + -1) = 0 := by
    by_cases jt : j = t
    · rw [show j + z = (i : ZMod L) by rw [jt, hz]; ring, bi]; ring
    have l1 := rep_le j
    have : x (rep j + L) = x (rep j) := by
      by_contra c
      have := (D (rep j) (by omega) (by rwa [rep_cast]) (by rwa [rep_cast]) c).1
      rw [rep_cast] at this
      exact j1 this
    rw [this, sub_self, zero_mul]
  rw [Dj] at rel
  have := (mul_eq_zero.1 rel).resolve_left (sub_ne_zero.2 ne)
  exact j3 (by linear_combination -this)

/-! ## The zero end level with `ρ ≠ 0` -/

/-- With `B 0 = 0`, `ρ ≢ 0` and `δ ≢ 0`, `x L = 0`. -/
theorem xL_zero_zero (hb : B 0 = 0) (hρ : (ρ : ZMod L) ≠ 0) (ht : (δ : ZMod L) ≠ 0) :
    x L = 0 := by
  have l := h.long
  by_contra hx
  have dl := h.delta_lt hx
  have rl := h.rho_lt
  have small := h.small_tests hρ hx ht
  rw [hb, neg_zero] at small
  obtain ⟨Bm, Bt'⟩ := small
  set t : ZMod L := (δ : ZMod L) with ht'
  have br : B ρ = 0 := by
    have := h.odd 0
    rwa [sub_zero, hb, neg_zero] at this
  have Bt : B t = 0 := by
    by_cases c : t = ρ
    · rw [c, br]
    · exact Bt' c
  have brt : B ((ρ : ZMod L) - t) = 0 := by rw [h.odd, Bt, neg_zero]
  have repL : ∀ r : ZMod L, ((rep r + L : ℕ) : ZMod L) = r := fun r => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, rep_cast]
  have eqr : ∀ r : ZMod L, r ≠ ρ → r ≠ t →
      x L * (B r - B (r - t)) - x (rep r) * B (r - t) - x (rep r + L) * B r = 0 := by
    intro r r1 r2
    have j0 := rep_pos r
    have j1 := rep_le r
    have eq := h.lift_eq hρ (i := rep r) (by omega) (by omega) (by rwa [rep_cast])
      (by rwa [rep_cast])
    rw [rep_cast, hb] at eq
    linear_combination eq
  have act : ∀ r : ZMod L, r ≠ ρ → r ≠ t → (x (rep r) ≠ 0 ∨ x (rep r + L) ≠ 0) →
      B (r - t) = -B r := by
    intro r r1 r2 ne
    have j1 := rep_le r
    have : ∀ a : ℕ, a < n → (a : ZMod L) = r → x a ≠ 0 → B (r - t) = -B r := by
      intro a an ca xa
      have := h.active an (ca ▸ r1) (ca ▸ r2) xa
      rw [ca] at this
      linear_combination this
    rcases ne with c | c
    · exact this _ (by omega) (rep_cast r) c
    · exact this _ (by omega) (repL r) c
  have dich : ∀ r : ZMod L, B (r - t) = B r ∨ B (r - t) = -B r := by
    intro r
    by_cases r1 : r = ρ
    · left; rw [r1, brt, br]
    by_cases r2 : r = t
    · left; rw [r2, sub_self, hb, Bt]
    by_cases ne : x (rep r) ≠ 0 ∨ x (rep r + L) ≠ 0
    · exact Or.inr (act r r1 r2 ne)
    push Not at ne
    have eq := eqr r r1 r2
    rw [ne.1, ne.2, zero_mul, zero_mul, sub_zero, sub_zero] at eq
    exact Or.inl (sub_eq_zero.1 ((mul_eq_zero.1 eq).resolve_left hx)).symm
  have nz : ∀ r : ZMod L, B r ≠ 0 → B (r - t) ≠ 0 := by
    intro r hr
    rcases dich r with c | c <;> rw [c]
    · exact hr
    · exact neg_ne_zero.2 hr
  have nz' : ∀ r : ZMod L, B (r - t) ≠ 0 → B r ≠ 0 := by
    intro r hr c
    rcases dich r with e | e
    · exact hr (by rw [e, c])
    · exact hr (by rw [e, c, neg_zero])
  have reg : ∀ r : ZMod L, B r ≠ 0 → r ≠ ρ ∧ r ≠ t := fun r hr =>
    ⟨fun c => hr (by rw [c, br]), fun c => hr (by rw [c, Bt])⟩
  have two : ∀ b : K, b = -b → b = 0 := by
    intro b hb'
    have : (2 : K) * b = 0 := by linear_combination hb'
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  -- at a reversal the lift difference is `2 x L`
  have Drev : ∀ r : ZMod L, B r ≠ 0 → B (r - t) = -B r →
      x (rep r + L) - x (rep r) = 2 * x L := by
    intro r hr rv
    have eq := eqr r (reg r hr).1 (reg r hr).2
    rw [rv] at eq
    have : B r * (2 * x L - (x (rep r + L) - x (rep r))) = 0 := by linear_combination eq
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hr)).symm
  have Dnon : ∀ r : ZMod L, B r ≠ 0 → B (r - t) ≠ -B r →
      x (rep r + L) - x (rep r) = 0 := by
    intro r hr rv
    have : ¬(x (rep r) ≠ 0 ∨ x (rep r + L) ≠ 0) := fun c =>
      rv (act r (reg r hr).1 (reg r hr).2 c)
    push Not at this
    rw [this.1, this.2, sub_zero]
  have i2 : ∀ r s : ZMod L, r ≠ ρ → s ≠ ρ → (ρ : ZMod L) + t - r - s ≠ ρ →
      (x (rep r + L) - x (rep r)) * (B s + -B (r + s - t))
        = (x (rep s + L) - x (rep s)) * (-B (r + s - t) + B r) := by
    intro r s r1 s1 k1
    have j0 := rep_pos r
    have j1 := rep_le r
    have rel := h.relation (i := rep r) (by omega) (by omega) (by rwa [rep_cast]) s s1
      (by rwa [rep_cast])
    rwa [rep_cast] at rel
  have x2 : (2 : K) * x L ≠ 0 := mul_ne_zero two_ne_zero hx
  have uneq : ∀ r s : ZMod L, B r ≠ 0 → B (r - t) = -B r → B s ≠ 0 → B (s - t) = -B s →
      B r ≠ B s → r + s = t := by
    intro r s r0 rv s0 sv ne
    by_contra c
    have rel := i2 r s (reg r r0).1 (reg s s0).1 (fun e => c (by linear_combination -e))
    rw [Drev r r0 rv, Drev s s0 sv] at rel
    have := mul_left_cancel₀ x2 rel
    exact ne (by linear_combination -this)
  have exrev : ∃ r : ZMod L, B r ≠ 0 ∧ B (r - t) = -B r := by
    by_contra none
    push Not at none
    have per : Function.Periodic B (-t) := by
      intro r
      rw [← sub_eq_add_neg]
      by_cases r0 : B r = 0
      · rcases dich r with c | c
        · exact c
        · rw [c, r0, neg_zero]
      · exact (dich r).resolve_right (none r r0)
    exact ht (neg_eq_zero.1 (h.least _ per))
  obtain ⟨r0, b0, v0⟩ := exrev
  have exrev1 : ∃ r : ZMod L, B r = -B r0 ∧ B (r - t) = -B r := by
    by_contra none
    push Not at none
    have c' : ∀ a, B a = -B r0 → B (a + -t) = -B r0 := by
      intro a ha
      rw [← sub_eq_add_neg, (dich a).resolve_right (none a ha), ha]
    have m : B (r0 + -t) = -B r0 := by rw [← sub_eq_add_neg, v0]
    have := of_add_of_closed (fun a => B a = -B r0) (-t) c' r0 m
    exact b0 (two _ this)
  obtain ⟨r1, b1, v1⟩ := exrev1
  have ne01 : B r0 ≠ -B r0 := fun c => b0 (two _ c)
  have b1' : B r1 ≠ 0 := by rw [b1]; exact neg_ne_zero.2 b0
  have s01 : r0 + r1 = t := uneq r0 r1 b0 v0 b1' v1 (by rw [b1]; exact ne01)
  have refl : B ((ρ : ZMod L) + t - r0) = B r0 ∧ B ((ρ : ZMod L) + t - r0 - t) = -B r0 := by
    constructor
    · rw [show (ρ : ZMod L) + t - r0 = ρ - (r0 - t) by ring, h.odd, v0, neg_neg]
    · rw [show (ρ : ZMod L) + t - r0 - t = ρ - r0 by ring, h.odd]
  have r00 : r0 + r0 = ρ + t := by
    have s := uneq ((ρ : ZMod L) + t - r0) r1 (by rw [refl.1]; exact b0)
      (by rw [refl.2, refl.1]) b1' v1 (by rw [refl.1, b1]; exact ne01)
    linear_combination s01 - s
  -- a point of the orbit of `r0` which does not reverse, and whose partner is blank
  have finish : ∀ w : ZMod L, B w ≠ 0 → w ≠ r0 → w ≠ r1 → B (r0 + w - t) = 0 → False := by
    intro w w0 n0 n1 blank
    have nv : B (w - t) ≠ -B w := by
      intro wv
      by_cases e : B w = B r0
      · have s := uneq w r1 w0 wv b1' v1 (by rw [e, b1]; exact ne01)
        exact n0 (by linear_combination s - s01)
      · have s := uneq r0 w b0 v0 w0 wv (Ne.symm e)
        exact n1 (by linear_combination s - s01)
    have rel := i2 r0 w (reg r0 b0).1 (reg w w0).1
      (fun e => n1 (by linear_combination -e - s01))
    rw [Dnon w w0 nv, zero_mul, Drev r0 b0 v0, blank, neg_zero, add_zero] at rel
    exact w0 ((mul_eq_zero.1 rel).resolve_left x2)
  have w1 : B (r0 + t) ≠ 0 := nz' _ (by rwa [add_sub_cancel_right])
  by_cases c : (ρ : ZMod L) + t = 0
  swap
  · refine finish (r0 + t) w1 (fun e => ht (by linear_combination e))
      (fun e => c (by linear_combination -r00 + e + s01)) ?_
    have o := h.odd (-t)
    rw [sub_neg_eq_add, Bm, neg_zero] at o
    rw [show r0 + (r0 + t) - t = ρ + t by linear_combination r00, o]
  by_cases c2 : t + t = 0
  swap
  · have w2 : B (r0 + t + t) ≠ 0 := nz' _ (by rwa [add_sub_cancel_right])
    refine finish (r0 + t + t) w2 (fun e => c2 (by linear_combination e)) (fun e => ht ?_) ?_
    · linear_combination e + s01 - r00 - c
    · rw [show r0 + (r0 + t + t) - t = t by linear_combination r00 + c, Bt]
  · -- the orbit of `δ` has two members
    have rr : r0 + r0 = 0 := by rw [r00, c]
    have half : ∀ a : ZMod L, a + a = 0 → a ≠ 0 → 2 * a.val = L := by
      intro a aa a0
      have : ((a.val + a.val : ℕ) : ZMod L) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; exact aa
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 this
      have v0' : a.val ≠ 0 := fun e => a0 ((ZMod.val_eq_zero a).1 e)
      have vl := ZMod.val_lt a
      have k2 : k < 2 := by
        by_contra cc
        have := Nat.mul_le_mul_left L (show 2 ≤ k by omega)
        omega
      interval_cases k <;> omega
    have h1 := half r0 rr (fun e => b0 (by rw [e, hb]))
    have h2 := half t c2 ht
    have : r0 = t := ZMod.val_injective L (by omega)
    exact b0 (by rw [this, Bt])

omit h [NeZero L] [CharZero K] in
/-- A list on the cycle whose nonzero levels are all closed under a translation has that period. -/
theorem periodic_of_levels [Finite (ZMod L)] (z : ZMod L)
    (c : ∀ j, B j ≠ 0 → B (j + z) = B j) : Function.Periodic B z := by
  intro j
  by_cases j0 : B j = 0
  · by_contra ne
    rw [j0] at ne
    have := of_add_of_closed (fun a => B a = B (j + z)) z
      (fun a ha => (c a (ha ▸ ne)).trans ha) j rfl
    exact ne (by rw [← this, j0])
  · exact c j j0

/-- The regular lifts for `B 0 = 0` and `ρ ≢ 0`, at the smaller partner. -/
theorem lifts_zero (hb : B 0 = 0) (hρ : (ρ : ZMod L) ≠ 0) {i : ℕ} (hn : 2 * i + L ≤ n + δ)
    (r1 : (i : ZMod L) ≠ ρ) (r2 : (i : ZMod L) ≠ δ) : x (i + L) = x i := by
  have l := h.long
  have rl := h.rho_lt
  have hL : ∀ r : ZMod L, x L * (B r - B (r - δ)) = 0 := by
    intro r
    by_cases ht : (δ : ZMod L) = 0
    · rw [ht, sub_zero, sub_self, mul_zero]
    · rw [h.xL_zero_zero hb hρ ht, zero_mul]
  have D : ∀ a : ℕ, a + L < n → (a : ZMod L) ≠ ρ → (a : ZMod L) ≠ δ → x (a + L) ≠ x a →
      B a = 0 ∧ B ((a : ZMod L) - δ) = 0 ∧ δ < a + L := by
    intro a an a1 a2 ne
    have ca : ((a + L : ℕ) : ZMod L) = a := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    have dl : δ < a + L := by
      by_contra c
      exact ne (by rw [h.zero a (Or.inl (by omega)), h.zero (a + L) (Or.inl (by omega))])
    have act : B a + B ((a : ZMod L) - δ) = 0 := by
      by_cases xa : x a = 0
      · have := h.active an (ca.symm ▸ a1) (ca.symm ▸ a2) (fun c => ne (c.trans xa.symm))
        rwa [ca] at this
      · exact h.active (by omega) a1 a2 xa
    have eq := h.lift_eq hρ dl.le an.le a1 a2
    rw [hL, zero_add, hb, show B ((a : ZMod L) - δ) = -B a by linear_combination act] at eq
    have : B a * (x a - x (a + L)) = 0 := by linear_combination eq
    have b1 : B a = 0 := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm ne))
    exact ⟨b1, by linear_combination act - b1, dl⟩
  by_contra ne
  obtain ⟨bi, bz, dl⟩ := D i (by omega) r1 r2 ne
  set t : ZMod L := (δ : ZMod L) with ht'
  set z : ZMod L := (i : ZMod L) - t with hz
  have z0 : z ≠ 0 := sub_ne_zero.2 r2
  have br : B ρ = 0 := by
    have := h.odd 0
    rwa [sub_zero, hb, neg_zero] at this
  have ex : ∃ j : ZMod L, B j ≠ 0 ∧ j + z ≠ 0 ∧ B (j + z) ≠ B j := by
    by_contra none
    push Not at none
    by_cases mz : B (-z) = 0
    · refine z0 (h.least z (periodic_of_levels z fun j j0 => none j j0 fun c => j0 ?_))
      rw [eq_neg_of_add_eq_zero_left c, mz]
    set v := B (-z) with hv
    have nv : v ≠ -v := fun c => mz (by
      have : (2 : K) * v = 0 := by linear_combination c
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero)
    have c1 : ∀ j, B j = -v → B (j + z) = -v := by
      intro j hj
      refine (none j (by rw [hj]; exact neg_ne_zero.2 mz) fun c => nv ?_).trans hj
      rw [eq_neg_of_add_eq_zero_left c] at hj
      exact hj
    have c2 : ∀ j, B j = v → B (j + -z) = v := by
      intro j hj
      have o := h.odd j
      rw [hj] at o
      have := h.odd (j + -z)
      rw [show (ρ : ZMod L) - (j + -z) = ρ - j + z by ring, c1 _ o] at this
      linear_combination this
    have : B (0 : ZMod L) = v :=
      of_add_of_closed (fun a => B a = v) (-z) c2 0 (by rw [zero_add])
    exact mz (this.symm.trans hb)
  obtain ⟨j, j1, j2, j3⟩ := ex
  have jr : j ≠ ρ := fun c => j1 (by rw [c, br])
  have kr : (ρ : ZMod L) + t - i - j ≠ ρ := fun c => j2 (by rw [hz]; linear_combination -c)
  have rel := h.relation hn dl r1 j jr kr
  rw [show (i : ZMod L) + j - t = j + z by rw [hz]; ring, bi] at rel
  have Dj : (x (rep j + L) - x (rep j)) * (-B (j + z) + 0) = 0 := by
    by_cases jt : j = t
    · rw [show j + z = (i : ZMod L) by rw [jt, hz]; ring, bi]; ring
    have l1 := rep_le j
    have : x (rep j + L) = x (rep j) := by
      by_contra c
      have := (D (rep j) (by omega) (by rwa [rep_cast]) (by rwa [rep_cast]) c).1
      rw [rep_cast] at this
      exact j1 this
    rw [this, sub_self, zero_mul]
  rw [Dj] at rel
  have := (mul_eq_zero.1 rel).resolve_left (sub_ne_zero.2 ne)
  exact j3 (by linear_combination -this)

/-! ## The centered case -/

/-- The regular lifts for `ρ ≡ 0`, at the smaller partner. -/
theorem lifts_centered (hρ : (ρ : ZMod L) = 0) {i : ℕ} (hn : 2 * i + L ≤ n + δ)
    (r1 : (i : ZMod L) ≠ ρ) (r2 : (i : ZMod L) ≠ δ) : x (i + L) = x i := by
  have l := h.long
  set t : ZMod L := (δ : ZMod L) with ht'
  have odd : ∀ a : ZMod L, B (-a) = -B a := fun a => by
    have := h.odd a
    rwa [hρ, zero_sub] at this
  have two : ∀ b : K, b = -b → b = 0 := by
    intro b hb'
    have : (2 : K) * b = 0 := by linear_combination hb'
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hb : B 0 = 0 := two _ (by simpa using odd 0)
  have repL : ∀ r : ZMod L, ((rep r + L : ℕ) : ZMod L) = r := fun r => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, rep_cast]
  have addL : ∀ a : ℕ, ((a + L : ℕ) : ZMod L) = a := fun a => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have act : ∀ a : ℕ, a < n → (a : ZMod L) ≠ 0 → (a : ZMod L) ≠ t → x a ≠ 0 →
      B (t - a) = B a := by
    intro a an a1 a2 xa
    have := h.active an (by rwa [hρ]) a2 xa
    rw [show t - (a : ZMod L) = -((a : ZMod L) - t) by ring, odd]
    linear_combination -this
  have cc : ∀ a : ℕ, a ≤ n + δ → ((n + δ - a : ℕ) : ZMod L) = t - a := by
    intro a ha
    rw [h.cast_compl (m := n + δ - a) (a := a) (by omega), hρ, zero_add]
  have Bc : ∀ a : ℕ, a ≤ n + δ → B ((n + δ - a : ℕ) : ZMod L) = -B ((a : ZMod L) - t) :=
    fun a ha => h.B_compl (by omega)
  -- the smaller of the two partners
  have smaller : ∀ a : ℕ, a < n → (a : ZMod L) ≠ 0 → (a : ZMod L) ≠ t → x a ≠ 0 →
      ∃ c : ℕ, c < n ∧ δ < c ∧ 2 * c ≤ n + δ ∧ (c : ZMod L) ≠ 0 ∧ (c : ZMod L) ≠ t ∧
        x c ≠ 0 ∧ B c = B a := by
    intro a an a1 a2 xa
    have ad : δ < a := by
      by_contra c
      exact xa (h.zero a (Or.inl (by omega)))
    by_cases c : 2 * a ≤ n + δ
    · exact ⟨a, an, ad, c, a1, a2, xa, rfl⟩
    have ca := cc a (by omega)
    refine ⟨n + δ - a, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [ca]; exact sub_ne_zero.2 (Ne.symm a2)
    · rw [ca]; intro e; exact a1 (by linear_combination -e)
    · rw [h.skew_all (by omega)]; exact neg_ne_zero.2 xa
    · rw [ca, act a an a1 a2 xa]
  -- no regular term at level `-B δ` is active
  have neg : ∀ a : ℕ, a < n → (a : ZMod L) ≠ 0 → (a : ZMod L) ≠ t → B a = -B t → B t ≠ 0 →
      x a = 0 := by
    intro a an a1 a2 ab bt
    by_contra xa
    obtain ⟨c, cn, cd, c2, c1, ct, xc, Bca⟩ := smaller a an a1 a2 xa
    have t0 : t ≠ 0 := fun e => bt (by rw [e, hb])
    have j0 := rep_pos t
    have j1 := rep_le t
    have ck : ((n + δ - c - rep t : ℕ) : ZMod L) = -c := by
      rw [show n + δ - c - rep t = n + δ - (c + rep t) by omega, cc _ (by omega),
        Nat.cast_add, rep_cast]
      ring
    have tri := h.triple c (rep t) (n + δ - c - rep t) (by omega) cn.le (by omega) (by omega)
      (Or.inr (by rwa [hρ])) (by rwa [hρ, rep_cast]) (by rw [hρ, ck]; exact neg_ne_zero.2 c1)
    rw [ck, odd, rep_cast, Bca, ab] at tri
    have : (2 * B t) * x c = 0 := by linear_combination tri
    exact xc ((mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero bt))
  -- no regular term at level `B δ` is active
  have pos : ∀ a : ℕ, a < n → (a : ZMod L) ≠ 0 → (a : ZMod L) ≠ t → B a = B t → B t ≠ 0 →
      x a = 0 := by
    intro a an a1 a2 ab bt
    by_contra xa
    obtain ⟨c, cn, cd, c2, c1, ct, xc, Bca⟩ := smaller a an a1 a2 xa
    rw [ab] at Bca
    set s : ZMod L := t - c with hs
    have Bs : B s = B t := by rw [hs, act c cn c1 ct xc, Bca]
    have ex : ∃ u : ZMod L, B u = B t ∧ B (u + s) ≠ B t := by
      by_contra none
      push Not at none
      have := of_add_of_closed (fun a => B a = B t) s none 0 (by rw [zero_add]; exact Bs)
      exact bt (this.symm.trans hb)
    obtain ⟨u, u1, u2⟩ := ex
    have j0 := rep_pos (-u)
    have j1 := rep_le (-u)
    have Bp : B (-u) = -B t := by rw [odd, u1]
    have u0 : -u ≠ 0 := by
      intro e
      rw [e, hb] at Bp
      exact bt (neg_eq_zero.1 Bp.symm)
    have ut : -u ≠ t := fun e => bt (two _ (by rw [e] at Bp; exact Bp))
    have xp : x (rep (-u)) = 0 :=
      neg _ (by omega) (by rwa [rep_cast]) (by rwa [rep_cast]) (by rw [rep_cast, Bp]) bt
    have cq : ((n + δ - c - rep (-u) : ℕ) : ZMod L) = u + s := by
      rw [show n + δ - c - rep (-u) = n + δ - (c + rep (-u)) by omega, cc _ (by omega),
        Nat.cast_add, rep_cast, hs]
      ring
    have q0 : u + s ≠ 0 := by
      intro e
      have : u = -s := eq_neg_of_add_eq_zero_left e
      rw [this, odd, Bs] at u1
      exact bt (two _ u1.symm)
    have tri := h.triple c (rep (-u)) (n + δ - c - rep (-u)) (by omega) cn.le (by omega)
      (by omega) (Or.inr (by rwa [hρ])) (by rwa [hρ, rep_cast]) (by rw [hρ, cq]; exact q0)
    rw [xp, cq, rep_cast, Bp, Bca] at tri
    have : (B (u + s) - B t) * x c = 0 := by linear_combination tri
    exact xc ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 u2))
  have live : ∀ a : ℕ, a + L < n → (a : ZMod L) ≠ 0 → (a : ZMod L) ≠ t → x (a + L) ≠ x a →
      B (t - a) = B a ∧ δ < a + L := by
    intro a an a1 a2 ne
    have dl : δ < a + L := by
      by_contra c
      exact ne (by rw [h.zero a (Or.inl (by omega)), h.zero (a + L) (Or.inl (by omega))])
    refine ⟨?_, dl⟩
    by_cases xa : x a = 0
    · have := act (a + L) an (by rwa [addL]) (by rwa [addL]) (fun c => ne (c.trans xa.symm))
      rwa [addL] at this
    · exact act a (by omega) a1 a2 xa
  -- the nonzero levels
  have nonzero : ∀ a : ℕ, 2 * a + L ≤ n + δ → (a : ZMod L) ≠ 0 → (a : ZMod L) ≠ t → B a ≠ 0 →
      x (a + L) = x a := by
    intro a an a1 a2 a0
    have aln : a + L < n := by omega
    by_cases bt : B t = B a
    · rw [pos a (by omega) a1 a2 bt.symm (bt ▸ a0),
        pos (a + L) aln (by rwa [addL]) (by rwa [addL]) (by rw [addL, bt]) (bt ▸ a0)]
    by_contra ne
    obtain ⟨bta, dl⟩ := live a aln a1 a2 ne
    have t0 : t ≠ 0 := by
      intro e
      rw [e, zero_sub, odd] at bta
      exact a0 (two _ bta.symm)
    have kr : (ρ : ZMod L) + t - a - t ≠ ρ := by
      rw [hρ]; intro e; exact a1 (by linear_combination -e)
    have rel := h.relation an dl (by rwa [hρ]) t (by rwa [hρ]) kr
    rw [show (a : ZMod L) + t - t = a by ring, neg_add_cancel, mul_zero, ← sub_eq_add_neg] at rel
    have := (mul_eq_zero.1 rel).resolve_left (sub_ne_zero.2 ne)
    exact bt (sub_eq_zero.1 this)
  by_contra ne
  have i1 : (i : ZMod L) ≠ 0 := by rwa [hρ] at r1
  have bi : B i = 0 := by
    by_contra c
    exact ne (nonzero i hn i1 r2 c)
  obtain ⟨bti, dl⟩ := live i (by omega) i1 r2 ne
  set z : ZMod L := (i : ZMod L) - t with hz
  have z0 : z ≠ 0 := sub_ne_zero.2 r2
  have mz : B (-z) = 0 := by rw [hz, neg_sub, bti, bi]
  have ex : ∃ j : ZMod L, B j ≠ 0 ∧ B (j + z) ≠ B j := by
    by_contra none
    push Not at none
    exact z0 (h.least z (periodic_of_levels z none))
  obtain ⟨j, j1, j3⟩ := ex
  have j0 : j ≠ 0 := fun c => j1 (by rw [c, hb])
  have jz : j + z ≠ 0 := fun c => j1 (by rw [eq_neg_of_add_eq_zero_left c, mz])
  have kr : (ρ : ZMod L) + t - i - j ≠ ρ := by
    rw [hρ]; intro e; exact jz (by rw [hz]; linear_combination -e)
  have rel := h.relation hn dl r1 j (by rwa [hρ]) kr
  rw [show (i : ZMod L) + j - t = j + z by rw [hz]; ring, bi] at rel
  have Dj : (x (rep j + L) - x (rep j)) * (-B (j + z) + 0) = 0 := by
    by_cases jt : j = t
    · rw [show j + z = (i : ZMod L) by rw [jt, hz]; ring, bi]; ring
    have l1 := rep_le j
    rw [nonzero (rep j) (by omega) (by rwa [rep_cast]) (by rwa [rep_cast]) (by rwa [rep_cast]),
      sub_self, zero_mul]
  rw [Dj] at rel
  have := (mul_eq_zero.1 rel).resolve_left (sub_ne_zero.2 ne)
  exact j3 (by linear_combination -this)

omit [NeZero L] [CharZero K] in
/-- The data with `B` rescaled. -/
theorem smul (c : K) (hc : c ≠ 0) : RegularLifts L ρ δ n (fun r => c * B r) x where
  rho_lt := h.rho_lt
  least p hp := h.least p fun r => mul_left_cancel₀ hc (hp r)
  odd r := by simp only [h.odd, mul_neg]
  center := h.center
  long := h.long
  zero := h.zero
  skew := h.skew
  triple i j k s i1 j1 k1 a b d := by
    have t := h.triple i j k s i1 j1 k1 a b d
    linear_combination c * t

/-- The regular lifts are constant at the smaller partner. -/
theorem lifts_smaller {i : ℕ} (hn : 2 * i + L ≤ n + δ) (r1 : (i : ZMod L) ≠ ρ)
    (r2 : (i : ZMod L) ≠ δ) : x (i + L) = x i := by
  by_cases hb : B 0 = 0
  · by_cases hρ : (ρ : ZMod L) = 0
    · exact h.lifts_centered hρ hn r1 r2
    · exact h.lifts_zero hb hρ hn r1 r2
  · exact (h.smul (B 0)⁻¹ (inv_ne_zero hb)).lifts_one (inv_mul_cancel₀ hb) hn r1 r2

/-- **The regular lifts are constant.** -/
theorem lifts_constant {i : ℕ} (hn : i + L < n) (r1 : (i : ZMod L) ≠ ρ)
    (r2 : (i : ZMod L) ≠ δ) : x (i + L) = x i := by
  have l := h.long
  by_cases c : 2 * i + L ≤ n + δ
  · exact h.lifts_smaller c r1 r2
  have di : δ < i := by omega
  have cm : ((n + δ - L - i : ℕ) : ZMod L) = ρ + δ - i := by
    rw [h.cast_compl (m := n + δ - L - i) (a := L + i) (by omega), Nat.cast_add,
      ZMod.natCast_self, zero_add]
  have s := h.lifts_smaller (i := n + δ - L - i) (by omega)
    (by rw [cm]; intro e; exact r2 (by linear_combination -e))
    (by rw [cm]; intro e; exact r1 (by linear_combination -e))
  have d := h.difference_symm di hn
  rw [s, sub_self] at d
  exact sub_eq_zero.1 d.symm

end RegularLifts

/-- **`RegularLiftsConstant`** holds. -/
theorem regularLiftsConstant : RegularLiftsConstant := by
  intro K _ _ L ρ δ n B x h i _ hn r1 r2
  have : NeZero L := ⟨by have := h.rho_lt; omega⟩
  exact h.lifts_constant hn r1 r2

end SkewExistenceAyb
