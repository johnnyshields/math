/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Columns.PrivateLevels

/-! # The descending comparison of reaches

The induction on reaches in the proofs of `lem:two-offsets` and `lem:two-caps`: from the ordered
identity for two placements (`eq:shifted-upper`), a nonzero difference at reach `T` and start `x`
has `d ∣ x` and `d ∣ x + T - c`.

Starts live in `ℤ/M`, the positive profiles `F u` on `ℤ/b`, and the leading list `B` on `ℤ/d`,
with `d ∣ b ∣ M`.  `D T x` is the individual difference at reach `T` and start `x`, and `h` is the
reach of the comparison (`h` in `eq:shorter-lists`, `η` in `subsec:cap-read`).  The shift `s` of
`eq:shifted-upper` is the representative of its residue mod `b` with `1 ≤ h + s ≤ b`.
-/

namespace SkewExistenceAyb.Columns

variable {d b M : ℕ} {K : Type*} [Field K] [CharZero K]

/-- The residue mod `d` of a start. -/
def res (hdb : d ∣ b) (hbM : b ∣ M) (x : ZMod M) : ZMod d :=
  ZMod.castHom hdb (ZMod d) (ZMod.castHom hbM (ZMod b) x)

/-- The shift `s` of residue `r` with `1 ≤ h + s ≤ b`. -/
def shift (h : ℕ) (r : ZMod b) : ℤ := ((r + ((h - 1 : ℕ) : ZMod b)).val : ℤ) + 1 - h

theorem cast_shift [NeZero b] {h : ℕ} (hh : 0 < h) (r : ZMod b) :
    ((shift h r : ℤ) : ZMod b) = r := by
  unfold shift
  push_cast [ZMod.natCast_zmod_val, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hh.ne')]
  ring

/-- `s` is the unique representative in the window. -/
theorem shift_natCast [NeZero b] {h s : ℕ} (hh : 0 < h) (hs : h + s ≤ b) :
    shift h (s : ZMod b) = s := by
  unfold shift
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- **`eq:shifted-upper`**, at every start `x` and shift with `d ∤ x` and `d ∤ x + s`, except the
shift `s = -h` mod `b` at reach zero. -/
def OrderedAt (hdb : d ∣ b) (hbM : b ∣ M) (F : ℕ → ZMod b → K) (h U : ℕ)
    (D : ℕ → ZMod M → K) : Prop :=
  ∀ (T : ℕ) (x : ZMod M) (r : ZMod b), res hdb hbM x ≠ 0 →
    res hdb hbM x + ZMod.castHom hdb (ZMod d) r ≠ 0 → ¬(T = 0 ∧ r = -(h : ZMod b)) →
    ∑ u ∈ Finset.range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
          * D (T + u) (x + (shift h r : ZMod M))) = 0

/-- The turned difference: the interval `[x, x + T]` reflected about `κ`. -/
def turned (κ : ZMod M) (D : ℕ → ZMod M → K) (T : ℕ) (x : ZMod M) : K := D T (κ - x - T)

/-- The hypotheses on the lists. -/
structure Lists (hdb : d ∣ b) (B : ZMod d → K) (F : ℕ → ZMod b → K) (c h : ℕ) : Prop where
  c_pos : 0 < c
  c_lt : c < d
  h_pos : 0 < h
  h_lt : h < d
  leading : ∀ r, F 0 r = B (ZMod.castHom hdb (ZMod d) r)
  refl : ∀ i, B (c - h - i) = -B i
  blank : B c = 0
  least : ∀ p, (∀ i, B (p + i) = B i) → p = 0

/-- A difference of reach `T` is *compared at `d`*. -/
def Compared (hdb : d ∣ b) (hbM : b ∣ M) (c : ℕ) (D : ℕ → ZMod M → K) (T : ℕ) : Prop :=
  ∀ x, D T x ≠ 0 → res hdb hbM x = 0 ∧ res hdb hbM x + T = c

variable {hdb : d ∣ b} {hbM : b ∣ M} {B : ZMod d → K} {F : ℕ → ZMod b → K} {c h U : ℕ}
  {D : ℕ → ZMod M → K}

theorem res_add (x y : ZMod M) : res hdb hbM (x + y) = res hdb hbM x + res hdb hbM y := by
  simp only [res, map_add]

theorem res_sub (x y : ZMod M) : res hdb hbM (x - y) = res hdb hbM x - res hdb hbM y := by
  simp only [res, map_sub]

theorem res_natCast (n : ℕ) : res hdb hbM (n : ZMod M) = n := by
  simp only [res, map_natCast]

theorem res_shift [NeZero b] {h : ℕ} (hh : 0 < h) (r : ZMod b) :
    res hdb hbM ((shift h r : ℤ) : ZMod M) = ZMod.castHom hdb (ZMod d) r := by
  simp only [res, map_intCast]
  rw [← map_intCast (ZMod.castHom hdb (ZMod d)), cast_shift hh]

omit [CharZero K] in
/-- Higher reaches vanish at a start or an end off the grid. -/
theorem eq_zero_of_compared {T : ℕ} (hT : Compared hdb hbM c D T) (x : ZMod M)
    (hx : res hdb hbM x ≠ 0 ∨ res hdb hbM x + T ≠ c) : D T x = 0 := by
  by_contra h0
  obtain ⟨h1, h2⟩ := hT x h0
  exact hx.elim (· h1) (· h2)

/-- **Two private endpoints** at one reach, the higher reaches being compared. -/
theorem two_private [NeZero d] [NeZero b] [NeZero M] (L : Lists hdb B F c h) (hU : 0 < U)
    (hD : OrderedAt hdb hbM F h U D)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, D T x = E T (x + b) - E T x)
    {T : ℕ} (ih : ∀ T', T < T' → Compared hdb hbM c D T') (x : ZMod M)
    (hx : res hdb hbM x ≠ 0) (hx' : res hdb hbM x + T ≠ c) : D T x = 0 := by
  have hbpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hhb : h < b := lt_of_lt_of_le L.h_lt (Nat.le_of_dvd hbpos hdb)
  have hc0 : (c : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => absurd (Nat.le_of_dvd L.c_pos h') (not_le.2 L.c_lt)
  -- the two leading terms
  have reduce : ∀ (y : ZMod M) (r : ZMod b), res hdb hbM y ≠ 0 →
      res hdb hbM y + T ≠ c → res hdb hbM y + ZMod.castHom hdb (ZMod d) r ≠ 0 →
      ¬(T = 0 ∧ r = -(h : ZMod b)) →
      (B (res hdb hbM y + ZMod.castHom hdb (ZMod d) r) - B (ZMod.castHom hdb (ZMod d) r)) * D T y
        + (B (res hdb hbM y + T - h) + B (ZMod.castHom hdb (ZMod d) r))
          * D T (y + (shift h r : ZMod M)) = 0 := by
    intro y r hy hy' hr hex
    have := hD T y r hy hr hex
    rw [Finset.sum_eq_single 0] at this
    · simpa only [L.leading, Nat.cast_zero, add_zero, sub_zero, map_add, map_sub,
        map_natCast, res] using this
    · intro u _ hu
      have hTu : T < T + u := by omega
      rw [eq_zero_of_compared (ih _ hTu) (y - u) (Or.inr ?_),
        eq_zero_of_compared (ih _ hTu) (y + (shift h r : ZMod M)) (Or.inl ?_), mul_zero,
        mul_zero, add_zero]
      · rwa [res_add, res_shift L.h_pos]
      · rw [res_sub, res_natCast, Nat.cast_add]
        intro h'
        exact hy' (by linear_combination h')
    · simp [hU.ne']
  -- the lift of a residue mod `d` to a shift
  set τ : ZMod d → ZMod M := fun q => ((shift h (q.val : ZMod b) : ℤ) : ZMod M) with hτ
  have hlift : ∀ q : ZMod d, ZMod.castHom hdb (ZMod d) (q.val : ZMod b) = q := fun q => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  set π : ZMod M →+ ZMod d :=
    ((ZMod.castHom hdb (ZMod d)).comp (ZMod.castHom hbM (ZMod b))).toAddMonoidHom with hπ
  have hπr : ∀ y, π y = res hdb hbM y := fun _ => rfl
  have refl' : ∀ i, B ((c : ZMod d) - h - i) = -B i := L.refl
  have mirror : ∀ y : ZMod M,
      B (res hdb hbM y + T - h) = -B ((c : ZMod d) - T - res hdb hbM y) := by
    intro y
    rw [← refl']
    congr 1
    ring
  have hP : PrivateData B ((c : ZMod d) - h) c ((c : ZMod d) - T) π τ (D T) := by
    refine ⟨fun q => ?_, refl', fun y hy hy' => ?_, fun y q hy hy' hq hex => ?_⟩
    · rw [hπr, hτ, res_shift L.h_pos, hlift]
    · rw [hπr] at hy hy' ⊢
      have hyc : res hdb hbM y + T ≠ c := fun e => hy' (by linear_combination -e)
      have h0 := reduce y 0 hy hyc (by rwa [map_zero, add_zero]) (by
        rintro ⟨-, e⟩
        have e' : (h : ZMod b) = 0 := neg_eq_zero.1 e.symm
        rw [ZMod.natCast_eq_zero_iff] at e'
        exact absurd (Nat.le_of_dvd L.h_pos e') (not_le.2 hhb))
      have s0 : shift h (0 : ZMod b) = 0 := by
        simpa using shift_natCast (b := b) (s := 0) L.h_pos (by omega)
      rw [map_zero, add_zero, s0, Int.cast_zero, add_zero, mirror] at h0
      linear_combination h0
    · rw [hπr] at hy hy' hq ⊢
      have hyc : res hdb hbM y + T ≠ c := fun e => hy' (by linear_combination -e)
      have h0 := reduce y (q.val : ZMod b) hy hyc (by rwa [hlift]) (by
        rintro ⟨hT, e⟩
        refine hex ⟨by rw [hT, Nat.cast_zero, sub_zero], ?_, L.blank⟩
        rw [← hlift q, e, map_neg, map_natCast]
        ring)
      rw [hlift, mirror] at h0
      linear_combination h0
  by_contra hne
  have hdisc : Discrepancy ((c : ZMod d) - (T : ZMod d)) π (D T) x :=
    ⟨hne, hx, fun e => hx' (by rw [hπr] at e; linear_combination -e)⟩
  obtain ⟨hxa, -, -, hBa, hBa0⟩ := hP.exceptional hc0 L.least hdisc
  rcases hexc with hB0 | ⟨hdlt, E, hE⟩
  · exact hBa0 (by rw [hBa, hB0, neg_zero])
  -- the exceptional progression: the difference is constant along `x + dℤ`
  have hd2 : 2 * d ≤ b := by
    obtain ⟨m, hm⟩ := id hdb
    have : 1 < m := by
      by_contra hm1
      have : d * m ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
      omega
    calc 2 * d = d * 2 := mul_comm _ _
      _ ≤ d * m := Nat.mul_le_mul_left d this
      _ = b := hm.symm
  have sd : shift h (d : ZMod b) = d := by
    have := L.h_lt
    exact shift_natCast L.h_pos (by omega)
  have εd : ZMod.castHom hdb (ZMod d) (d : ZMod b) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have step : ∀ y, res hdb hbM y = res hdb hbM x → D T (y + d) = D T y := by
    intro y hy
    have hy0 : res hdb hbM y ≠ 0 := by rwa [hy]
    have hyc : res hdb hbM y + T ≠ c := by rwa [hy]
    have h0 := reduce y (d : ZMod b) hy0 hyc (by rwa [εd, add_zero]) (by
      rintro ⟨-, e⟩
      have e' : ((d + h : ℕ) : ZMod b) = 0 := by rw [Nat.cast_add, e]; ring
      rw [ZMod.natCast_eq_zero_iff] at e'
      have := L.h_lt
      have := L.h_pos
      exact absurd (Nat.le_of_dvd (by omega) e') (by omega))
    have hsec : B ((c : ZMod d) - T - res hdb hbM x) = B (res hdb hbM x) := by
      simpa only [hπr] using hP.second_level hdisc
    rw [εd, add_zero, mirror, sd, Int.cast_natCast, hy, hsec] at h0
    have hxa' : res hdb hbM x = (c : ZMod d) - h := by rw [← hπr]; exact hxa
    have h1 : (B (res hdb hbM x) - B 0) * (D T y - D T (y + d)) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [hxa', hBa, sub_eq_zero, neg_eq_self] at h2
      exact absurd (by rw [hBa, h2, neg_zero]) hBa0
    · exact (sub_eq_zero.1 h2).symm
  have hdM : d ∣ M := hdb.trans hbM
  have const : ∀ n : ℕ, D T (x + (n * d : ℕ)) = D T x := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have e : x + (((n + 1) * d : ℕ) : ZMod M) = x + (n * d : ℕ) + d := by push_cast; ring
      rw [e, step _ (by rw [res_add, res_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero,
        add_zero]), ihn]
  -- the sum of consecutive `b`-differences over the class vanishes
  set N := M / d with hN
  have hNd : N * d = M := Nat.div_mul_cancel hdM
  have hN0 : N ≠ 0 := fun e => NeZero.ne M (by rw [← hNd, e, zero_mul])
  set f : ℕ → K := fun n => E T (x + (n * d : ℕ)) with hf
  have per : ∀ n, f (n + N) = f n := by
    intro n
    simp only [hf, add_mul, hNd, Nat.cast_add, ZMod.natCast_self, add_zero]
  have rot : ∀ m, ∑ n ∈ Finset.range N, f (n + m) = ∑ n ∈ Finset.range N, f n := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [← ihm]
      have h1 := Finset.sum_range_succ' (fun n => f (n + m)) N
      have h2 := Finset.sum_range_succ (fun n => f (n + m)) N
      rw [h1, zero_add, add_comm N m, per] at h2
      have := add_right_cancel h2
      simpa only [add_right_comm, add_assoc] using this
  have total : ∑ n ∈ Finset.range N, D T (x + (n * d : ℕ)) = 0 := by
    have e : ∀ n, D T (x + (n * d : ℕ)) = f (n + b / d) - f n := by
      intro n
      rw [hE]
      simp only [hf, add_mul, Nat.div_mul_cancel hdb, Nat.cast_add, add_assoc]
    simp only [e, Finset.sum_sub_distrib, rot, sub_self]
  simp only [const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at total
  exact hne ((mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 hN0))

/-- **The mixed test**: a private start whose end is on the grid. -/
theorem mixed [NeZero d] [NeZero b] (L : Lists hdb B F c h) (hU : 0 < U)
    (hD : OrderedAt hdb hbM F h U D) {T : ℕ} (ih : ∀ T', T < T' → Compared hdb hbM c D T')
    (two : ∀ y, res hdb hbM y ≠ 0 → res hdb hbM y + T ≠ c → D T y = 0)
    (x : ZMod M) (hx : res hdb hbM x ≠ 0) (hx' : res hdb hbM x + T = c) : D T x = 0 := by
  classical
  have hc0 : (c : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => absurd (Nat.le_of_dvd L.c_pos h') (not_le.2 L.c_lt)
  obtain ⟨q, hqx, -, hqh, hmove⟩ :=
    exists_moving_shift (a := (c : ZMod d) - (h : ZMod d)) L.refl hc0 L.blank L.least hx
  have hqh' : q ≠ -(h : ZMod d) := fun e => hqh (by rw [e]; ring)
  have hxq : res hdb hbM x + q ≠ 0 := fun e => hqx (eq_neg_of_add_eq_zero_right e)
  set ε := ZMod.castHom hdb (ZMod d) with hε
  set S : Finset (ZMod b) := Finset.univ.filter (fun r => ε r = q) with hS
  have hmem : ∀ r, r ∈ S ↔ ε r = q := fun r => by simp [hS]
  have hSne : S.Nonempty := by
    obtain ⟨r, hr⟩ := ZMod.castHom_surjective hdb q
    exact ⟨r, (hmem r).2 hr⟩
  have id : ∀ r ∈ S, ∑ u ∈ Finset.range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
          * D (T + u) (x + (shift h r : ZMod M))) = 0 := by
    intro r hr
    have hr' := (hmem r).1 hr
    refine hD T x r hx (by rw [← hε, hr']; exact hxq) ?_
    rintro ⟨-, e⟩
    exact hqh' (by rw [← hr', e, map_neg, map_natCast])
  have total := Finset.sum_eq_zero id
  rw [Finset.sum_comm, Finset.sum_eq_single 0] at total
  rotate_left
  · intro u _ hu
    have hTu : T < T + u := by omega
    have second : ∀ r ∈ S, D (T + u) (x + (shift h r : ZMod M)) = 0 := fun r hr =>
      eq_zero_of_compared (ih _ hTu) _ (Or.inl (by
        rw [res_add, res_shift L.h_pos, ← hε, (hmem r).1 hr]; exact hxq))
    rw [Finset.sum_congr rfl (g := fun r =>
      (F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u))
      (fun r hr => by rw [second r hr, mul_zero, add_zero]), ← Finset.sum_mul]
    by_cases hxu : res hdb hbM (x - u) = 0
    swap
    · rw [eq_zero_of_compared (ih _ hTu) _ (Or.inl hxu), mul_zero]
    set e : ZMod b := ZMod.castHom hbM (ZMod b) x - u with he
    have he0 : ε e = 0 := by
      rw [res_sub, res_natCast] at hxu
      rw [he, map_sub, map_natCast]
      exact hxu
    have hperm : ∑ r ∈ S, F u (ZMod.castHom hbM (ZMod b) x + r) = ∑ r ∈ S, F u (r + u) := by
      refine Finset.sum_equiv (Equiv.addRight e) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight, map_add, he0, add_zero]
      · rw [Equiv.coe_addRight, he]
        congr 1
        ring
    rw [Finset.sum_sub_distrib, hperm, sub_self, zero_mul]
  · simp [hU.ne']
  have lead : ∀ r ∈ S,
      (F 0 (ZMod.castHom hbM (ZMod b) x + r) - F 0 (r + (0 : ℕ))) * D (T + 0) (x - (0 : ℕ))
        + (F 0 (ZMod.castHom hbM (ZMod b) x + T - h + (0 : ℕ)) + F 0 (r + (0 : ℕ)))
          * D (T + 0) (x + (shift h r : ZMod M))
      = (B (res hdb hbM x + q) - B q) * D T x := by
    intro r hr
    have hr' := (hmem r).1 hr
    simp only [Nat.cast_zero, add_zero, sub_zero, L.leading, map_add, map_sub, map_natCast,
      ← hε, hr']
    have hres : ε (ZMod.castHom hbM (ZMod b) x) = res hdb hbM x := rfl
    rw [hres]
    refine add_eq_left.2 ?_
    by_cases hq : q = 0
    · have e : res hdb hbM x + T - h = (c : ZMod d) - h - 0 := by rw [hx', sub_zero]
      rw [e, L.refl, hq, neg_add_cancel, zero_mul]
    · have hz : res hdb hbM (x + (shift h r : ZMod M)) = res hdb hbM x + q := by
        rw [res_add, res_shift L.h_pos, ← hε, hr']
      rw [two _ (by rwa [hz]) (by
        rw [hz]
        exact fun e => hq (by linear_combination e - hx')), mul_zero]
  rw [Finset.sum_congr rfl lead, Finset.sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hmove)

/-- **The descending comparison** (`lem:two-offsets`, `lem:two-caps`): every difference is compared
at `d`.  `κ` is the center of the turn, `κ ≡ c (mod d)`. -/
theorem compared [NeZero d] [NeZero b] [NeZero M] (L : Lists hdb B F c h) (hU : 0 < U)
    {κ : ZMod M} (hκ : res hdb hbM κ = c)
    (hD : OrderedAt hdb hbM F h U D) (hD' : OrderedAt hdb hbM F h U (turned κ D))
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, D T x = 0)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, D T x = E T (x + b) - E T x)
    (T : ℕ) : Compared hdb hbM c D T := by
  obtain ⟨Tm, hTm⟩ := hbig
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    by_cases hT : Tm < T
    · exact fun x hx => absurd (hTm T hT x) hx
    have ih : ∀ T', T < T' → Compared hdb hbM c D T' := fun T' h' =>
      IH (Tm + 1 - T') (by omega) T' rfl
    have two := two_private L hU hD hexc ih
    have res_turn : ∀ (t : ℕ) (y : ZMod M), res hdb hbM (κ - y - t) = c - res hdb hbM y - t := by
      intro t y
      rw [res_sub, res_sub, hκ, res_natCast]
    have ih' : ∀ T', T < T' → Compared hdb hbM c (turned κ D) T' := by
      intro T' h' y hy
      obtain ⟨h1, h2⟩ := ih T' h' _ hy
      rw [res_turn] at h1 h2
      exact ⟨by linear_combination -h2, by linear_combination -h1⟩
    have two' : ∀ y, res hdb hbM y ≠ 0 → res hdb hbM y + T ≠ c → turned κ D T y = 0 := by
      intro y hy hy'
      refine two _ ?_ ?_ <;> rw [res_turn]
      · exact fun e => hy' (by linear_combination -e)
      · exact fun e => hy (by linear_combination -e)
    intro x hx
    by_cases h1 : res hdb hbM x = 0
    · by_cases h2 : res hdb hbM x + T = c
      · exact ⟨h1, h2⟩
      exfalso
      have hy : turned κ D T (κ - x - T) = D T x := by
        unfold turned
        congr 1
        ring
      refine hx (hy ▸ mixed L hU hD' ih' two' _ ?_ ?_) <;> rw [res_turn]
      · exact fun e => h2 (by linear_combination -e)
      · rw [h1]; ring
    · exfalso
      by_cases h2 : res hdb hbM x + T = c
      · exact hx (mixed L hU hD ih two x h1 h2)
      · exact hx (two x h1 h2)

/-! ## A nonzero instance -/

/-- Profiles with leading list `exampleList`, `d = 4`, `b = 8`, and no positive profile. -/
def exampleProfiles : ℕ → ZMod 8 → ℚ := fun u r =>
  if u = 0 then exampleList (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) r) else 0

/-- Differences `1` and `-1` at reach `3`, starts `0` and `8`. -/
def exampleReach : ℕ → ZMod 16 → ℚ := fun T x =>
  if T = 3 then (if x = 0 then 1 else if x = 8 then -1 else 0) else 0

/-- The hypotheses of `compared` are satisfied by a nonzero difference, with `B 0 ≠ 0`. -/
theorem example_compared_hyps :
    ∃ (hdb : 4 ∣ 8) (hbM : 8 ∣ 16), Lists hdb exampleList exampleProfiles 3 1 ∧
      res hdb hbM (3 : ZMod 16) = (3 : ℕ) ∧
      OrderedAt hdb hbM exampleProfiles 1 1 exampleReach ∧
      OrderedAt hdb hbM exampleProfiles 1 1 (turned 3 exampleReach) ∧
      (∃ Tm, ∀ T, Tm < T → ∀ x, exampleReach T x = 0) ∧
      (∃ E : ℕ → ZMod 16 → ℚ, ∀ T x, exampleReach T x = E T (x + (8 : ℕ)) - E T x) ∧
      exampleReach 3 0 ≠ 0 := by
  have hdb : 4 ∣ 8 := by norm_num
  have hbM : 8 ∣ 16 := by norm_num
  have supp : ∀ T (x : ZMod 16), res hdb hbM x ≠ 0 → exampleReach T x = 0 := by
    intro T x hx
    unfold exampleReach
    split_ifs with h1 h2 h3
    · exact absurd (by rw [h2]; simp [res]) hx
    · exact absurd (by
        rw [h3]
        simpa using (res_natCast (hdb := hdb) (hbM := hbM) 8).trans
          (by decide : ((8 : ℕ) : ZMod 4) = 0)) hx
    all_goals rfl
  have ord : ∀ D : ℕ → ZMod 16 → ℚ, (∀ T x, res hdb hbM x ≠ 0 → D T x = 0) →
      OrderedAt hdb hbM exampleProfiles 1 1 D := by
    intro D hD T x r hx hr _
    have hs : res hdb hbM (x + ((shift 1 r : ℤ) : ZMod 16))
        = res hdb hbM x + ZMod.castHom hdb (ZMod 4) r := by
      rw [res_add, res_shift Nat.one_pos]
    simp only [Finset.sum_range_one, Nat.cast_zero, sub_zero, add_zero]
    rw [hD T x hx, hD T _ (by rwa [hs]), mul_zero, mul_zero, add_zero]
  have refl : ∀ i : ZMod 4, exampleList (3 - 1 - i) = -exampleList i := by
    unfold exampleList; decide
  refine ⟨hdb, hbM, ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun r => rfl,
    by simpa using refl, by unfold exampleList; decide +kernel, ?_⟩,
    by simpa using res_natCast (hdb := hdb) (hbM := hbM) 3,
    ord _ supp, ord _ fun T x hx => ?_, ⟨3, fun T hT x => ite_eq_right (by omega)⟩,
    ⟨fun T x => if T = 3 ∧ x = 8 then 1 else 0, fun T x => ?_⟩, by simp [exampleReach]⟩
  · exact example_privateData.2.2.1
  · unfold turned exampleReach
    split_ifs with h1 h2 h3
    · have e : x = 3 - (T : ZMod 16) := by linear_combination -h2
      exact absurd (by rw [e, h1]; simp [res]) hx
    · have e : x = 3 - (T : ZMod 16) - 8 := by linear_combination -h3
      exact absurd (by
        rw [e, h1]
        simp only [res, Nat.cast_ofNat, sub_self, zero_sub, map_neg, map_ofNat, neg_eq_zero]
        rfl) hx
    all_goals rfl
  · unfold exampleReach
    by_cases hT : T = 3
    swap
    · simp [hT]
    simp only [hT, ite_true, true_and]
    revert x
    decide +kernel

end SkewExistenceAyb.Columns
