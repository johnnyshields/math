/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CyclePlacement

/-!
# The descending comparison above the width of the head

`Columns.compared`, `reach_increment`, `growth_step`, `compared_next` and
`Offsets.compared_of_growth` use `eq:shifted-upper` only at reaches above `c`.  Here they are
stated with that hypothesis, so that entries of reach up to `b + c` may survive.

* `compared_of_growth_above`: the comparison along restricted growth.
* `compared_of_cycle_above`: the same on the cycle of starts, from `CycleData` alone.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Offsets Finset

variable {d b M : ℕ} {K : Type*} [Field K]

/-- `eq:shifted-upper` at the reach `T`. -/
def OrderedAtReach (hdb : d ∣ b) (hbM : b ∣ M) (F : ℕ → ZMod b → K) (h U : ℕ)
    (D : ℕ → ZMod M → K) (T : ℕ) : Prop :=
  ∀ (x : ZMod M) (r : ZMod b), res hdb hbM x ≠ 0 →
    res hdb hbM x + ZMod.castHom hdb (ZMod d) r ≠ 0 → ¬(T = 0 ∧ r = -(h : ZMod b)) →
    ∑ u ∈ Finset.range U,
      ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * D (T + u) (x - u)
        + (F u (ZMod.castHom hbM (ZMod b) x + T - h + u) + F u (r + u))
          * D (T + u) (x + (shift h r : ZMod M))) = 0

/-- `eq:shifted-upper` at every reach above `c`. -/
def OrderedAbove (hdb : d ∣ b) (hbM : b ∣ M) (F : ℕ → ZMod b → K) (h U : ℕ)
    (D : ℕ → ZMod M → K) (c : ℕ) : Prop :=
  ∀ T, c < T → OrderedAtReach hdb hbM F h U D T

section Base

variable [CharZero K] {hdb : d ∣ b} {hbM : b ∣ M} {B : ZMod d → K} {F : ℕ → ZMod b → K}
  {c h U : ℕ} {D : ℕ → ZMod M → K}

/-- `Columns.two_private` from the identity at its own reach. -/
theorem two_private_at [NeZero d] [NeZero b] [NeZero M] (L : Lists hdb B F c h) (hU : 0 < U)
    {T : ℕ} (hD : OrderedAtReach hdb hbM F h U D T)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, D T x = E T (x + b) - E T x)
    (ih : ∀ T', T < T' → Compared hdb hbM c D T') (x : ZMod M)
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
    have := hD y r hy hr hex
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

/-- `Columns.mixed` from the identity at its own reach. -/
theorem mixed_at [NeZero d] [NeZero b] (L : Lists hdb B F c h) (hU : 0 < U)
    {T : ℕ} (hD : OrderedAtReach hdb hbM F h U D T) (ih : ∀ T', T < T' → Compared hdb hbM c D T')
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
    refine hD x r hx (by rw [← hε, hr']; exact hxq) ?_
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

/-- `Columns.compared` above the width `c`, from the identity at reaches above `c`. -/
theorem compared_above [NeZero d] [NeZero b] [NeZero M] (L : Lists hdb B F c h) (hU : 0 < U)
    {κ : ZMod M} (hκ : res hdb hbM κ = c)
    (hD : OrderedAbove hdb hbM F h U D c)
    (hD' : OrderedAbove hdb hbM F h U (turned κ D) c)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, D T x = 0)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, D T x = E T (x + b) - E T x)
    (T : ℕ) (cT : c < T) : Compared hdb hbM c D T := by
  obtain ⟨Tm, hTm⟩ := hbig
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    by_cases hT : Tm < T
    · exact fun x hx => absurd (hTm T hT x) hx
    have ih : ∀ T', T < T' → Compared hdb hbM c D T' := fun T' h' =>
      IH (Tm + 1 - T') (by omega) T' (by omega) rfl
    have two := two_private_at L hU (hD T cT) hexc ih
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
      refine hx (hy ▸ mixed_at L hU (hD' T cT) ih' two' _ ?_ ?_) <;> rw [res_turn]
      · exact fun e => h2 (by linear_combination -e)
      · rw [h1]; ring
    · exfalso
      by_cases h2 : res hdb hbM x + T = c
      · exact hx (mixed_at L hU (hD T cT) ih two x h1 h2)
      · exact hx (two x h1 h2)

end Base

section Step

variable {D E : ℕ} [CharZero K] {hDb : D ∣ b} {hEb : E ∣ b}
  {hbM : b ∣ M} {F : ℕ → ZMod b → K} {c h U : ℕ} {Δ : ℕ → ZMod M → K}

/-- `reach_increment` from the identity at reaches above `c`. -/
theorem reach_increment_above [NeZero b] (hDE : D ∣ E)
    (hO : OrderedAbove hDb hbM F h U Δ c) (hh : 0 < h) {T i : ℕ} {x : ZMod M} (hi0 : 0 < i) (hiD : i < D)
    (hiT : i < T) (ci : c < T - i) (hiU : i < U) (hx : res hDb hbM x = 0)
    (level : ∀ T' y, T - i ≤ T' → Δ T' y ≠ 0 → res hDb hbM y = 0)
    (higher : ∀ T' y, T < T' → Δ T' y ≠ 0 → res hEb hbM y = 0)
    (per : ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 → ZMod.castHom hDb (ZMod D) r ≠ 0 →
      F i (r + w) = F i r)
    (hne : Δ T x ≠ 0) (z : ZMod b) (hz : ZMod.castHom hDb (ZMod D) z ≠ 0) :
    F i (z + ZMod.castHom hbM (ZMod b) x) = F i z := by
  classical
  set εD := ZMod.castHom hDb (ZMod D) with hεD
  set εE := ZMod.castHom hEb (ZMod E) with hεE
  set χ := ZMod.castHom hbM (ZMod b) x with hχ
  have comp : ∀ w, εE w = εE z → εD w = εD z := by
    intro w hw
    have e : (ZMod.castHom hDE (ZMod D)).comp εE = εD := RingHom.ext_zmod _ _
    rw [← e, RingHom.comp_apply, RingHom.comp_apply, hw]
  have hχD : εD χ = 0 := hx
  have iD : (i : ZMod D) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => absurd (Nat.le_of_dvd hi0 h') (not_le.2 hiD)
  have rx : res hDb hbM (x + (i : ZMod M)) = (i : ZMod D) := by
    rw [res_add, res_natCast, hx, zero_add]
  set S : Finset (ZMod b) := Finset.univ.filter (fun r => εE (r + i) = εE z) with hS
  have hmem : ∀ r, r ∈ S ↔ εE (r + i) = εE z := fun r => by simp [hS]
  have hSne : S.Nonempty := ⟨z - i, (hmem _).2 (by rw [sub_add_cancel])⟩
  have off : ∀ r ∈ S, εD r + (i : ZMod D) ≠ 0 := by
    intro r hr
    have := comp _ ((hmem r).1 hr)
    rw [map_add, map_natCast] at this
    rwa [this]
  have id : ∀ r ∈ S, ∑ u ∈ Finset.range U,
      (F u (χ + i + r) - F u (r + u)) * Δ (T - i + u) (x + i - u) = 0 := by
    intro r hr
    have h0 := hO (T - i) ci (x + i) r (by rw [rx]; exact iD)
      (by rw [rx, add_comm, ← hεD]; exact off r hr) (fun hc => by omega)
    rw [map_add, map_natCast, ← hχ] at h0
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) h0
    have z2 : Δ (T - i + u) (x + i + (shift h r : ZMod M)) = 0 := by
      by_contra hc
      have e := level _ _ (by omega) hc
      rw [res_add, rx, res_shift (hdb := hDb) (hbM := hbM) hh r, ← hεD, add_comm] at e
      exact off r hr e
    rw [z2, mul_zero, add_zero]
  have total := Finset.sum_eq_zero id
  rw [Finset.sum_comm, Finset.sum_eq_single i] at total
  rotate_left
  · intro u _ hu
    by_cases h0 : Δ (T - i + u) (x + i - u) = 0
    · simp only [h0, mul_zero, Finset.sum_const_zero]
    have hD := level _ _ (by omega) h0
    rw [res_sub, rx, res_natCast, sub_eq_zero] at hD
    have hiu : i < u := by
      by_contra hc
      have : ((i - u : ℕ) : ZMod D) = 0 := by rw [Nat.cast_sub (by omega), hD, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hE := higher _ _ (by omega) h0
    have hy : εE (χ + i - u) = 0 := by
      have : ZMod.castHom hbM (ZMod b) (x + i - u) = χ + i - u := by
        rw [map_sub, map_add, map_natCast, map_natCast]
      rw [← this]
      exact hE
    have perm : ∑ r ∈ S, F u (χ + i + r) = ∑ r ∈ S, F u (r + u) := by
      refine Finset.sum_equiv (Equiv.addRight (χ + i - u)) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight,
          show r + (χ + i - u) + i = r + i + (χ + i - u) by ring, map_add εE (r + i), hy,
          add_zero]
      · rw [Equiv.coe_addRight]
        congr 1
        ring
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, perm, sub_self, zero_mul]
  · intro hc
    exact absurd (Finset.mem_range.2 hiU) hc
  have lead : ∀ r ∈ S, (F i (χ + i + r) - F i (r + i)) * Δ (T - i + i) (x + i - i)
      = (F i (z + χ) - F i z) * Δ T x := by
    intro r hr
    have hr' := (hmem r).1 hr
    have hw : εE (r + i - z) = 0 := by rw [map_sub, hr', sub_self]
    have p1 := per _ z hw hz
    have p2 := per _ (z + χ) hw (by
      rw [map_add, hχD, add_zero]; exact hz)
    rw [show z + (r + i - z) = r + i by ring] at p1
    rw [show z + χ + (r + i - z) = χ + i + r by ring] at p2
    rw [p1, p2, Nat.sub_add_cancel hiT.le, add_sub_cancel_right]
  rw [Finset.sum_congr rfl lead, Finset.sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)

/-- `growth_step` from the identity at reaches above `c`. -/
theorem growth_step_above [NeZero b] (hDE : D ∣ E) (hO : OrderedAbove hDb hbM F h U Δ c)
    (hh : 0 < h) (hDU : D ≤ U)
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (level : ∀ T y, c < T → Δ T y ≠ 0 → res hDb hbM y = 0)
    (per : ∀ i, 0 < i → i < D → ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 →
      ZMod.castHom hDb (ZMod D) r ≠ 0 → F i (r + w) = F i r)
    (grow : ∀ y : ZMod b, ZMod.castHom hDb (ZMod D) y = 0 →
      (∀ i, 0 < i → i < D → ∀ z : ZMod b,
        (ZMod.castHom hDb (ZMod D) z ≠ 0 ∨ (i : ZMod D) + c - h ≠ 0) → F i (z + y) = F i z) →
      ZMod.castHom hEb (ZMod E) y = 0)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0) :
    ∀ T x, D + c ≤ T → Δ T x ≠ 0 → res hEb hbM x = 0 := by
  obtain ⟨Tm, hTm⟩ := hbig
  intro T
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro x hT hne
    by_cases hlarge : Tm < T
    · exact absurd (hTm T hlarge x) hne
    have higher : ∀ T' y, T < T' → Δ T' y ≠ 0 → res hEb hbM y = 0 := fun T' y h' hy =>
      IH (Tm + 1 - T') (by omega) T' rfl y (by omega) hy
    have hD0 : 0 < D := Nat.pos_of_ne_zero fun e => by
      subst e
      exact NeZero.ne b (Nat.eq_zero_of_zero_dvd hDb)
    have hx : res hDb hbM x = 0 := level T x (by omega) hne
    refine grow _ hx fun i hi0 hiD z hz => ?_
    have inc : ∀ z : ZMod b, ZMod.castHom hDb (ZMod D) z ≠ 0 →
        F i (z + ZMod.castHom hbM (ZMod b) x) = F i z := fun z hz =>
      reach_increment_above (hEb := hEb) hDE hO hh hi0 hiD (by omega) (by omega) (by omega) hx
        (fun T' y h' hy => level T' y (by omega) hy) higher (per i hi0 hiD) hne z hz
    by_cases hz0 : ZMod.castHom hDb (ZMod D) z = 0
    swap
    · exact inc z hz0
    have hH := hz.resolve_left (fun c' => c' hz0)
    set χ := ZMod.castHom hbM (ZMod b) x with hχ
    set w : ZMod b := (c : ZMod b) - h + i - z - χ with hw
    have hwD : ZMod.castHom hDb (ZMod D) w ≠ 0 := by
      have hχD : ZMod.castHom hDb (ZMod D) χ = 0 := hx
      rw [hw, map_sub, map_sub, hz0, hχD, sub_zero, sub_zero, map_add, map_sub, map_natCast,
        map_natCast, map_natCast]
      intro e
      exact hH (by linear_combination e)
    have e1 := refl i hiD (z + χ)
    have e2 := refl i hiD z
    rw [show (c : ZMod b) - h + i - (z + χ) = w by rw [hw]; ring] at e1
    rw [show (c : ZMod b) - h + i - z = w + χ by rw [hw]; ring, inc w hwD, e1] at e2
    exact neg_injective e2

/-- `compared_next` from the identity at reaches above `c`. -/
theorem compared_next_above [NeZero b] (hDE : D ∣ E) (hO : OrderedAbove hDb hbM F h U Δ c)
    {κ : ZMod M} (hκD : res hDb hbM κ = c) (hκE : res hEb hbM κ = c)
    (hO' : OrderedAbove hDb hbM F h U (turned κ Δ) c) (hh : 0 < h) (hDU : D ≤ U)
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (level : ∀ T, c < T → Compared hDb hbM c Δ T)
    (per : ∀ i, 0 < i → i < D → ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 →
      ZMod.castHom hDb (ZMod D) r ≠ 0 → F i (r + w) = F i r)
    (grow : ∀ y : ZMod b, ZMod.castHom hDb (ZMod D) y = 0 →
      (∀ i, 0 < i → i < D → ∀ z : ZMod b,
        (ZMod.castHom hDb (ZMod D) z ≠ 0 ∨ (i : ZMod D) + c - h ≠ 0) → F i (z + y) = F i z) →
      ZMod.castHom hEb (ZMod E) y = 0)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0) :
    ∀ T, c < T → Compared hEb hbM c Δ T := by
  intro T hT x hne
  have far : D + c ≤ T := by
    have e := (level T hT x hne).2
    rw [(level T hT x hne).1, zero_add, ZMod.natCast_eq_natCast_iff] at e
    have := (Nat.modEq_iff_dvd' hT.le).1 e.symm
    have := Nat.le_of_dvd (by omega) this
    omega
  have turn : ∀ (t : ℕ) (y : ZMod M), turned κ Δ t (κ - y - t) = Δ t y := fun t y => by
    unfold turned
    congr 1
    ring
  have h1 := growth_step_above (hEb := hEb) hDE hO hh hDU refl
    (fun T' y h' hy => (level T' h' y hy).1) per grow hbig T x far hne
  have h2 := growth_step_above (hEb := hEb) (Δ := turned κ Δ) hDE hO' hh hDU refl
    (fun T' y h' hy => by
      have e := (level T' h' _ hy).2
      rw [res_sub, res_sub, hκD, res_natCast] at e
      linear_combination -e) per grow
    (hbig.imp fun _ H t ht y => H t ht _) T (κ - x - T) far (by rwa [turn])
  rw [res_sub, res_sub, hκE, res_natCast] at h2
  exact ⟨h1, by linear_combination -h2⟩

omit [CharZero K] in
/-- The identity at the starts private at `D` gives it at those private at a divisor of `D`. -/
theorem orderedAbove_of_dvd {d : ℕ} (hdD : d ∣ D) (hdb : d ∣ b)
    (hO : OrderedAbove hDb hbM F h U Δ c) : OrderedAbove hdb hbM F h U Δ c := by
  have e : ∀ w : ZMod b, ZMod.castHom hdD (ZMod d) (ZMod.castHom hDb (ZMod D) w)
      = ZMod.castHom hdb (ZMod d) w := fun w => by
    have : (ZMod.castHom hdD (ZMod d)).comp (ZMod.castHom hDb (ZMod D))
        = ZMod.castHom hdb (ZMod d) := RingHom.ext_zmod _ _
    rw [← this, RingHom.comp_apply]
  intro T cT x r hx hr hex
  refine hO T cT x r (fun c' => hx ?_) (fun c' => hr ?_) hex
  · unfold res at c' ⊢
    rw [← e, c', map_zero]
  · unfold res at c' ⊢
    rw [← e, ← e, ← map_add, c', map_zero]

end Step

/-- `Offsets.compared_of_growth` from the identity at reaches above `c`. -/
theorem compared_of_growth_above [CharZero K] [NeZero d] [NeZero b] [NeZero M] {hdb : d ∣ b}
    {hbM : b ∣ M} {B : ZMod d → K} {F : ℕ → ZMod b → K} {c h U : ℕ} {Δ : ℕ → ZMod M → K}
    (L : Lists hdb B F c h) (hbU : b ≤ U) {κ : ZMod M}
    (hκ : ZMod.castHom hbM (ZMod b) κ = c)
    (hO : OrderedAbove (dvd_refl b) hbM F h U Δ c)
    (hO' : OrderedAbove (dvd_refl b) hbM F h U (turned κ Δ) c)
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, Δ T x = E T (x + b) - E T x)
    {D : ℕ} (G : RestrictedGrowth F c h d D) (hDb : D ∣ b) :
    ∀ T, c < T → Compared hDb hbM c Δ T := by
  have atGrid : ∀ (D : ℕ) (hDb : D ∣ b), res hDb hbM κ = c := fun D hDb => by
    unfold res
    rw [hκ, map_natCast]
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction G with
  | base =>
    intro T cT
    exact compared_above L (hb0.trans_le hbU) (atGrid d hDb) (orderedAbove_of_dvd hdb hDb hO)
      (orderedAbove_of_dvd hdb hDb hO') hbig hexc T cT
  | @step D E prev hDE hEb per grow ih =>
    have hD : D ∣ b := hDE.trans hEb
    have : NeZero D := ⟨fun e => NeZero.ne b (Nat.eq_zero_of_zero_dvd (e ▸ hD))⟩
    have hDU : D ≤ U := (Nat.le_of_dvd hb0 hD).trans hbU
    exact compared_next_above hDE (orderedAbove_of_dvd hD hD hO) (atGrid D hD) (atGrid E hEb)
      (orderedAbove_of_dvd hD hD hO') L.h_pos hDU
      (fun i hi => refl i (hi.trans_le (Nat.le_of_dvd hb0 hD))) (ih hD) per grow hbig

/-- **Descending reaches on the cycle** (`lem:two-offsets`): every difference of reach above `c`
is compared at every grid reached, from `CycleData` for the domain and its turn alone. -/
theorem compared_of_cycle_above [CharZero K] [NeZero d] [NeZero b] [NeZero M] {hdb : d ∣ b}
    {hbM : b ∣ M} {B B' : Board K} {F : ℕ → ZMod b → K} {h c : ℕ} {Bl : ZMod d → K}
    (L : Lists hdb Bl F c h) (C : CycleData hbM B F h c)
    (C' : CycleData hbM B' (fun u z => -F u z) h c)
    (ent' : ∀ x j : ℤ, B'.ent x j = B.ent (B.l - j) (B.l - x))
    (kappa : ZMod.castHom hbM (ZMod b) ((B.l : ZMod M) - 3 * (b : ZMod M)) = c)
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (blank : Bl 0 = 0) {D : ℕ} (G : RestrictedGrowth F c h d D) (hDb : D ∣ b) :
    ∀ T, c < T → Compared hDb hbM c (cycleDiff (M := M) B b) T := by
  have up : OrderedAbove (dvd_refl b) hbM F h b (cycleDiff (M := M) B b) c :=
    fun T cT x r _ _ hex =>
      shifted_upper_cycle le_rfl C T (fun le => absurd cT (by omega)) x r hex
  have zeroB : ∀ (B₀ : Board K) (_ : ∀ (z : ℤ) (T : ℕ), b + c < T → B₀.ent z (z + T) = 0)
      (T : ℕ) (w : ZMod M), b + c < T → cycleDiff (M := M) B₀ b T w = 0 := by
    intro B₀ sh T w big
    have zero : ∀ y : ℕ, B₀.ent (y : ℤ) ((y + T : ℕ) : ℤ) = 0 := fun y => by
      rw [Nat.cast_add]
      exact sh _ _ big
    unfold cycleDiff
    rw [zero, zero, sub_self]
  have conv : ∀ (T : ℕ) (w : ZMod M), cycleDiff (M := M) B' b T w
      = -turned ((B.l : ZMod M) - 3 * (b : ZMod M)) (cycleDiff (M := M) B b) T w := by
    intro T w
    rcases le_or_gt T (b + c) with le | big
    · exact cycleDiff_turned C ent' T w le
    rw [zeroB B' C'.large T w big]
    unfold turned
    rw [zeroB B C.large T _ big, neg_zero]
  have turn : OrderedAbove (dvd_refl b) hbM F h b
      (turned ((B.l : ZMod M) - 3 * (b : ZMod M)) (cycleDiff (M := M) B b)) c := by
    intro T cT x r _ _ hex
    have o := shifted_upper_cycle le_rfl C' T (fun le => absurd cT (by omega)) x r hex
    refine Eq.trans (sum_congr rfl fun u _ => ?_) o
    rw [conv, conv]
    ring
  exact compared_of_growth_above L le_rfl kappa up turn refl
    ⟨b + c, fun T bT x => zeroB B C.large T x bT⟩ (Or.inl blank) G hDb

end SkewExistenceAyb.Placements
