/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.DomainEntries
import SkewExistenceAyb.CutDomains.Closings

/-!
# `eq:free-closing` in every domain

At a free closing column `i b + c` of a domain, the smallest-domain entry of the domain of reach
`0 < T < b`, `T ≠ c`, is that of the column `c` (`dcv_free_closing`).

**Differs from the paper's route.**  The offset `h = c` is not used when `T < c`, so no closing
column next after a free one is read: the two increments left out, at `h = c` and at the joint
exception, are equal by oddness, and the increments of `B` sum to zero.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes

variable {F G D D' : Diagram} {N b c A C T len o : ℕ} {B : ZMod b → HField} {h : Coequal F G N}
  {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' len} {kr : ∀ i j, i + j + 0 < len → SkewExistenceAyb.ent k.xM i j = 0}

/-- **The terms of positive grade agree** at a free closing column `J` and at the column `c`,
given the closings of larger reach. -/
theorem dcv_close_higher (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o) (Tb
    : T < b)
    (Tc : T ≠ c)
    (IH : ∀ T', T < T' → T' < b → T' ≠ c → ∀ n, n * b + c + b ≤ len → Free D len b c (n * b + c) →
      ClosedAt k b c T' n) {hh : ℕ} (h0 : 0 < hh) (hb : hh ≤ b) (h0b : c = 0 → hh < b)
    (nh : T < c → hh ≠ c) (h0T : T = 0 → hh < b) (priv : (c : ZMod b) - T + hh ≠ 0) {i u : ℕ}
        (fit : i * b + c + b ≤ len)
    (free : Free D len b c (i * b + c)) (u0 : 0 < u) (_ : u ≤ len) :
    closeTermE k b c (k.board 0 kr) T hh (i * b + c) u
      = closeTermE k b c (k.board 0 kr) T hh c u := by
  have L := S.facts
  have cb := H.cb
  have long := H.long
  set Bd := k.board 0 kr with hBd
  have BdN : Bd.l = len := rfl
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (Bd.l : ZMod b) = c := L.span
  set J := i * b + c with hJ
  have Jz : (J : ZMod b) = c := by
    rw [hJ, Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]
  have nd : ∀ n : ℕ, (n : ZMod b) ≠ 0 → ¬b ∣ n := fun n ne d =>
    ne ((ZMod.natCast_eq_zero_iff n b).2 d)
  have zk : ((i * b : ℕ) : ℤ) + c = J := by rw [hJ]; push_cast; ring
  -- the arm at the start `I`
  set I0 : ℤ := (c : ℤ) - T + hh with hI0
  set I : ℤ := (J : ℤ) - T + hh with hI
  have IJ : I = I0 + (i * b : ℕ) := by rw [hI, hI0, ← zk]; ring
  have I0z : (I0 : ZMod b) = c - T + hh := by rw [hI0]; push_cast; ring
  have Iz : (I : ZMod b) = c - T + hh := by
    rw [IJ, Int.cast_add, Int.cast_natCast, Nat.cast_mul, self, mul_zero, add_zero, I0z]
  have armI : u < b → u ≤ I0 → Bd.arm u I.toNat = Bd.arm u I0.toNat := by
    intro ub uI
    have n0 : ((I0.toNat : ℕ) : ZMod b) = c - T + hh := by
      rw [← I0z, ← Int.cast_natCast (R := ZMod b) I0.toNat, Int.toNat_of_nonneg (by omega)]
    have e : I.toNat = I0.toNat + i * b := by omega
    rw [e]
    exact arm_period L u0 ub (by omega) (fun _ _ => nd _ (n0.symm ▸ priv)) i (by omega)
  have armN : u < b → u ≠ b - c → Bd.arm u (Bd.l - J) = Bd.arm u (Bd.l - c) := by
    intro ub ex
    have e : Bd.l - c = Bd.l - J + i * b := by omega
    rw [e]
    exact (arm_period L u0 ub (by omega) (fun _ e => absurd e ex) i (by omega)).symm
  unfold closeTermE
  rw [← hI, ← hI0]
  rcases lt_or_ge (u + T) b with small | big
  swap
  · -- grades `u ≥ b - T`
    have a1 : cv k b c ((J : ℤ) - T - u) J = 0 := by
      have q := dcv_free S H free (r := T + u) (by omega) (by omega)
      simp only [hJ, Nat.cast_add, Nat.cast_mul, ← sub_sub] at q ⊢
      exact q
    have a2 : cv k b c ((c : ℤ) - T - u) c = 0 := cv_neg (by omega)
    have bz : ∀ s : ℤ, 0 ≤ s → (s : ZMod b) ≠ 0 → cv k b c s (s + T + u) = 0 := by
      intro s s0 sz
      rcases lt_or_ge (Bd.l : ℤ) (s + T + u) with p | p
      · exact cv_past p
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = s := ⟨s.toNat, by omega⟩
      subst hn
      rw [Int.cast_natCast] at sz
      have := dcv_large S H (x := n) (r := T + u) (by omega) (by omega) (Or.inl sz)
      rwa [show ((n + (T + u) : ℕ) : ℤ) = (n : ℤ) + T + u by push_cast; ring] at this
    have b1 : ∀ J' : ℕ, (0 ≤ (J' : ℤ) - T + hh → cv k b c ((J' : ℤ) - T + hh) ((J' : ℤ) + hh + u)
        = 0)
        → cv k b c ((J' : ℤ) - T + hh) ((J' : ℤ) + hh + u) = 0 := by
      intro J' H
      rcases lt_or_ge ((J' : ℤ) - T + hh) 0 with p | p
      exacts [cv_neg p, H p]
    have e1 : cv k b c I ((J : ℤ) + hh + u) = 0 := by
      refine b1 J fun p => ?_
      rw [← hI] at p ⊢
      have := bz I p (Iz.symm ▸ priv)
      rwa [show I + T + u = (J : ℤ) + hh + u by rw [hI]; ring] at this
    have e2 : cv k b c I0 ((c : ℤ) + hh + u) = 0 := by
      refine b1 c fun p => ?_
      rw [← hI0] at p ⊢
      have := bz I0 p (I0z.symm ▸ priv)
      rwa [show I0 + T + u = (c : ℤ) + hh + u by rw [hI0]; ring] at this
    have c3 : Bd.arm u (Bd.l - J) * cv k b c ((hh : ℤ) - T - u) hh
        = Bd.arm u (Bd.l - c) * cv k b c ((hh : ℤ) - T - u) hh := by
      rcases lt_or_ge hh (T + u) with p | p
      · rw [cv_neg (by omega : (hh : ℤ) - T - u < 0), mul_zero, mul_zero]
      rw [armN (by omega) (by omega)]
    have c4 : Bd.arm u I.toNat * cv k b c ((Bd.l : ℤ) - hh) ((Bd.l : ℤ) - hh + T + u)
        = Bd.arm u I0.toNat * cv k b c ((Bd.l : ℤ) - hh) ((Bd.l : ℤ) - hh + T + u) := by
      rcases lt_or_ge hh (T + u) with p | p
      · rw [cv_past (by omega : (len : ℤ) < (Bd.l : ℤ) - hh + T + u), mul_zero, mul_zero]
      rw [armI (by omega) (by omega)]
    rw [a1, a2, e1, e2]
    linear_combination c3 - c4
  · -- grades `0 < u < b - T`
    have ub : u < b := by omega
    have one' : (Bd.arm u I.toNat + Bd.arm u (Bd.l - hh)) * cv k b c ((J : ℤ) - T - u) J
        = (Bd.arm u I0.toNat + Bd.arm u (Bd.l - hh)) * cv k b c ((c : ℤ) - T - u) c := by
      by_cases mix : T + u = c
      · have I0e : I0 = (u + hh : ℕ) := by rw [hI0, ← mix]; push_cast; ring
        have Ie : I.toNat = u + hh + i * b := by omega
        have I0n : I0.toNat = u + hh := by omega
        have nz : ((u + hh : ℕ) : ZMod b) ≠ 0 := by
          have e := I0z
          rw [I0e, Int.cast_natCast] at e
          rwa [e]
        have z1 : ((u + hh + i * b : ℕ) : ZMod b) = u + hh := by
          rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero, Nat.cast_add]
        rw [Ie, I0n,
          mixed_zero L u0 ub (y := u + hh + i * b) (by omega) (by omega) z1
            (by rw [z1, ← Nat.cast_add]; exact nz),
          mixed_zero L u0 ub (y := u + hh) le_rfl (by omega) (Nat.cast_add u hh) nz,
          zero_mul, zero_mul]
      have eqv : cv k b c ((J : ℤ) - T - u) J = cv k b c ((c : ℤ) - T - u) c := by
        have := IH (T + u) (by omega) (by omega) mix i fit free
        unfold ClosedAt at this
        rwa [← hJ, show (J : ℤ) - ((T + u : ℕ) : ℤ) = (J : ℤ) - T - u by push_cast; ring,
          show (c : ℤ) - ((T + u : ℕ) : ℤ) = (c : ℤ) - T - u by push_cast; ring] at this
      rw [eqv]
      rcases lt_or_ge I0 u with p | p
      · rw [cv_neg (by omega : (c : ℤ) - T - u < 0), mul_zero, mul_zero]
      rw [armI ub p]
    have four : Bd.arm u I.toNat * cv k b c ((Bd.l : ℤ) - hh) ((Bd.l : ℤ) - hh + T + u)
        = Bd.arm u I0.toNat * cv k b c ((Bd.l : ℤ) - hh) ((Bd.l : ℤ) - hh + T + u) := by
      rcases lt_or_ge hh (T + u) with p | p
      · rw [cv_past (by omega : (len : ℤ) < (Bd.l : ℤ) - hh + T + u), mul_zero, mul_zero]
      rw [armI ub (by omega)]
    -- a private interval of the second moving family
    have shift : ∀ (s : ℤ) (r n : ℕ), 0 < r → r < b → (s : ZMod b) ≠ 0 → (s : ZMod b) + r ≠ c →
        0 < s + r → ∀ x y : ℤ, x = s + (n * b : ℕ) → y = x + r → x ≤ Bd.l →
        cv k b c x y = cv k b c s (s + r) := by
      intro s r n r0 rb s1 s2 pos x y ex ey start
      rw [ey, ex]
      exact dcv_shift H S r0 rb s1 s2 pos n (ex ▸ start)
    have two' : -(Bd.arm u (Bd.l - J) + Bd.arm u (Bd.l - hh)) * cv k b c I ((J : ℤ) + hh + u)
          + Bd.arm u (Bd.l - J) * cv k b c ((hh : ℤ) - T - u) hh
        = -(Bd.arm u (Bd.l - c) + Bd.arm u (Bd.l - hh)) * cv k b c I0 ((c : ℤ) + hh + u)
          + Bd.arm u (Bd.l - c) * cv k b c ((hh : ℤ) - T - u) hh := by
      by_cases sing : u = b - c
      swap
      · rw [armN ub sing]
        by_cases clos : hh + u = b
        · have z : Bd.arm u (Bd.l - c) + Bd.arm u (Bd.l - hh) = 0 := by
            have p : Bd.arm u (Bd.l - c) = Bd.arm u b := by
              obtain ⟨q, hq⟩ : b ∣ Bd.l - c := by
                refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
                rw [Nat.cast_sub (by omega), lc, sub_self]
              have q0 : 0 < q := by
                refine Nat.pos_of_ne_zero fun e => ?_
                rw [e, mul_zero] at hq
                omega
              have e : Bd.l - c = b + (q - 1) * b := by
                rw [hq, Nat.sub_one_mul, mul_comm q b]
                have := Nat.le_mul_of_pos_right b q0
                omega
              rw [e]
              exact arm_period L u0 ub (by omega) (fun _ e' => absurd e' sing) (q - 1)
                (by omega)
            have sk := Bd.arm_skew (u := u) (i := Bd.l - hh) (j := b) (by rw [L.zero]; omega)
            rw [p, sk, add_neg_cancel]
          rw [z]
          ring
        have s2 : (I0 : ZMod b) + (T + u : ℕ) ≠ c := by
          have e : (I0 : ZMod b) + (T + u : ℕ) = c + ((hh + u : ℕ) : ZMod b) := by
            rw [I0z]; push_cast; ring
          rw [e]
          intro q
          have z : ((hh + u : ℕ) : ZMod b) = 0 := by linear_combination q
          have d := (ZMod.natCast_eq_zero_iff _ b).1 z
          rcases lt_or_ge (hh + u) b with p | p
          · have := Nat.eq_zero_of_dvd_of_lt d p
            omega
          have := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_sub_iff_left p dvd_rfl).2 d)
            (show hh + u - b < b by omega)
          omega
        have t := shift I0 (T + u) i (by omega) (by omega) (I0z.symm ▸ priv) s2 (by omega)
          I ((J : ℤ) + hh + u) IJ (by rw [hI]; push_cast; ring) (by omega)
        rw [t, show I0 + ((T + u : ℕ) : ℤ) = (c : ℤ) + hh + u by rw [hI0]; push_cast; ring]
      · -- `eq:singular-closing`
        have c0 : 0 < c := by omega
        have Tlt : T < c := by omega
        set r := T + u with hr
        have r0 : 0 < r := by omega
        have rb : r < b := by omega
        set s : ℤ := (hh : ℤ) - T - u with hs
        have sz : (s : ZMod b) = c - T + hh := by
          rw [hs, sing]
          push_cast [Nat.cast_sub cb.le]
          rw [self]; ring
        have send : s + r = hh := by rw [hs, hr]; push_cast; ring
        have I0s : I0 = s + (1 * b : ℕ) := by rw [hI0, hs, sing]; omega
        have end0 : (c : ℤ) + hh + u = I0 + r := by rw [hI0, hr]; push_cast; ring
        have endI : (J : ℤ) + hh + u = I + r := by rw [hI, hr]; push_cast; ring
        have eC : cv k b c s hh = cv k b c s (s + r) := by rw [send]
        -- both entries of the second family are the fixed one
        have both : cv k b c I0 ((c : ℤ) + hh + u) = cv k b c s hh ∧
            (¬(hh = c ∧ J + b = Bd.l) → cv k b c I ((J : ℤ) + hh + u) = cv k b c s hh) := by
          by_cases hc : hh = c
          swap
          · have s2 : (s : ZMod b) + r ≠ c := by
              have e : (s : ZMod b) + r = hh := by
                have := congrArg (fun t : ℤ => (t : ZMod b)) send
                simpa only [Int.cast_add, Int.cast_natCast] using this
              rw [e]
              intro q
              have := (ZMod.natCast_eq_natCast_iff hh c b).1 q
              rcases hb.lt_or_eq with p | p
              · exact hc (Nat.ModEq.eq_of_lt_of_lt this p cb)
              · rw [p] at this
                have : c % b = 0 := by rw [← this, Nat.mod_self]
                rw [Nat.mod_eq_of_lt cb] at this
                omega
            have go : ∀ (n : ℕ) (x y : ℤ), x = s + (n * b : ℕ) → y = x + r → x ≤ Bd.l →
                cv k b c x y = cv k b c s hh := fun n x y ex ey start => by
              rw [eC]
              exact shift s r n r0 rb (sz.symm ▸ priv) s2 (by omega) x y ex ey start
            refine ⟨go 1 _ _ I0s end0 (by omega), fun _ => go (i + 1) _ _ ?_ endI (by omega)⟩
            rw [IJ, I0s]; push_cast; ring
          · exact absurd hc (nh Tlt)
        rw [both.1]
        by_cases term : hh = c ∧ J + b = Bd.l
        · -- at the terminal closing skewness gives `z = -D`
          have e1 : Bd.l - J = b := by omega
          have sk := Bd.arm_skew (u := u) (i := b) (j := Bd.l - c) (by rw [L.zero]; omega)
          have z : Bd.arm u (Bd.l - J) + Bd.arm u (Bd.l - hh) = 0 := by
            rw [e1, term.1, sk, neg_add_cancel]
          have z0 : Bd.arm u (Bd.l - J) * cv k b c s hh
              = -Bd.arm u (Bd.l - hh) * cv k b c s hh := by
            rw [eq_neg_of_add_eq_zero_left z]
          rw [z, neg_zero, zero_mul, zero_add, z0]
          ring
        · rw [both.2 term]
          ring
    linear_combination one' + two' - four

/-- **`eq:free-closing`** on the smallest-domain entries: at a free closing column,
`(B (c - T + hh) - B hh)` times the difference from the column `c` vanishes, given the closings of
larger reach. -/
theorem dcv_closing_step (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o) (T0
    : 0 < T)
    (Tb : T < b) (Tc : T ≠ c)
    (IH : ∀ T', T < T' → T' < b → T' ≠ c → ∀ n, n * b + c + b ≤ len → Free D len b c (n * b + c) →
      ClosedAt k b c T' n) {hh : ℕ} (h0 : 0 < hh) (hb : hh ≤ b) (h0b : c = 0 → hh < b)
    (nh : T < c → hh ≠ c) (priv : (c : ZMod b) - T + hh ≠ 0) {i : ℕ} (fit : i * b + c + b ≤ len)
    (free : Free D len b c (i * b + c)) :
    (B ((c : ZMod b) - T + hh) - B hh)
      * (cv k b c (((i * b + c : ℕ) : ℤ) - T) (i * b + c : ℕ) - cv k b c ((c : ℤ) - T) c) = 0 := by
  have L := S.facts
  have cb := H.cb
  have long := H.long
  have deriv0 : ∀ a d n, (k.board 0 kr).X a d = 0 → (k.board 0 kr).deriv a d n = 0 :=
    board_deriv_zero (h := k)
  set Bd := k.board 0 kr with hBd
  have BdN : Bd.l = len := rfl
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (Bd.l : ZMod b) = c := L.span
  set J := i * b + c with hJ
  have Jz : (J : ZMod b) = c := by
    rw [hJ, Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]
  have nd : ∀ n : ℕ, (n : ZMod b) ≠ 0 → ¬b ∣ n := fun n ne d =>
    ne ((ZMod.natCast_eq_zero_iff n b).2 d)
  rcases Nat.eq_zero_or_pos i with i0 | ipos
  · rw [show J = c by rw [hJ, i0, zero_mul, zero_add], sub_self, mul_zero]
  have bJ : b ≤ i * b := Nat.le_mul_of_pos_left b ipos
  set I0 : ℤ := (c : ℤ) - T + hh with hI0
  set I : ℤ := (J : ℤ) - T + hh with hI
  have IJ : I = I0 + (i * b : ℕ) := by rw [hI, hI0, hJ]; push_cast; ring
  have I0z : (I0 : ZMod b) = c - T + hh := by rw [hI0]; push_cast; ring
  have Iz : (I : ZMod b) = c - T + hh := by
    rw [IJ, Int.cast_add, Int.cast_natCast, Nat.cast_mul, self, mul_zero, add_zero, I0z]
  have I0nz : (I0 : ZMod b) ≠ 0 := I0z.symm ▸ priv
  have Il : I ≤ Bd.l := by omega
  have Ipos : 0 < I := by omega
  obtain ⟨In, hIn⟩ : ∃ n : ℕ, (n : ℤ) = I := ⟨I.toNat, by omega⟩
  have eIn : I.toNat = In := by omega
  have Inz : (In : ZMod b) = c - T + hh := by
    rw [← Iz, ← hIn, Int.cast_natCast]
  have Bc : B ((c : ZMod b) - hh) = -B hh := L.odd hh
  have armh : Bd.arm 0 (Bd.l - hh) = -B hh := by
    have e : ((Bd.l - hh : ℕ) : ZMod b) = c - hh := by rw [Nat.cast_sub (by omega), lc]
    rw [L.diag (Bd.l - hh) (by omega) (by omega) (fun c0 => nd _ (by
      rw [e, c0, Nat.cast_zero, zero_sub]
      intro q
      have z := (ZMod.natCast_eq_zero_iff hh b).1 (neg_eq_zero.1 q)
      have := Nat.eq_zero_of_dvd_of_lt z (h0b c0)
      omega)), e, Bc]
  have armI : Bd.arm 0 In = B ((c : ZMod b) - T + hh) := by
    rw [L.diag In (by omega) (by omega) (fun _ => nd _ (Inz.symm ▸ priv)), Inz]
  -- the reference start, when it is a position
  have ref : 0 < I0 → ∀ n : ℕ, (n : ℤ) = I0 →
      (n : ZMod b) = c - T + hh ∧ Bd.arm 0 n = B ((c : ZMod b) - T + hh) ∧ In = n + i * b := by
    intro p n hn
    have nz : (n : ZMod b) = c - T + hh := by rw [← I0z, ← hn, Int.cast_natCast]
    refine ⟨nz, ?_, by omega⟩
    rw [L.diag n (by omega) (by omega) (fun _ => nd _ (nz.symm ▸ priv)), nz]
  have I0ne : I0 ≠ 0 := fun e => I0nz (by rw [e, Int.cast_zero])
  have neg : I0 < 0 → hh < T ∧ c < T := fun p => by omega
  -- a private interval of reach `T`
  have shift : ∀ (s x y : ℤ) (n : ℕ), (s : ZMod b) ≠ 0 → (s : ZMod b) + T ≠ c → 0 < s + T →
      x = s + (n * b : ℕ) → y = x + T → x ≤ Bd.l → cv k b c x y = cv k b c s (s + T) := by
    intro s x y n s1 s2 pos ex ey start
    rw [ey, ex]
    exact dcv_shift H S T0 Tb s1 s2 pos n (ex ▸ start)
  -- the grade `0`
  have zeroth : closeTermE k b c Bd T hh J 0 - closeTermE k b c Bd T hh c 0
      = (B ((c : ZMod b) - T + hh) - B hh)
        * (cv k b c ((J : ℤ) - T) J - cv k b c ((c : ℤ) - T) c) := by
    have two : -(Bd.arm 0 (Bd.l - J) + Bd.arm 0 (Bd.l - hh)) * cv k b c I ((J : ℤ) + hh)
          + Bd.arm 0 (Bd.l - J) * cv k b c ((hh : ℤ) - T) hh
        = -(Bd.arm 0 (Bd.l - c) + Bd.arm 0 (Bd.l - hh)) * cv k b c I0 ((c : ℤ) + hh)
          + Bd.arm 0 (Bd.l - c) * cv k b c ((hh : ℤ) - T) hh := by
      by_cases c0 : c = 0
      · have hlt := h0b c0
        have I0e : I0 = (hh : ℤ) - T := by rw [hI0, c0]; push_cast; ring
        have hz : (((hh : ℤ) - T : ℤ) : ZMod b) = c - T + hh := by rw [← I0e, I0z]
        have s2 : (((hh : ℤ) - T : ℤ) : ZMod b) + T ≠ c := by
          rw [hz, c0, Nat.cast_zero, zero_sub, neg_add_cancel_comm]
          exact zmod_ne_zero_of_lt h0 hlt
        have e1 : cv k b c I ((J : ℤ) + hh) = cv k b c ((hh : ℤ) - T) hh := by
          rw [shift ((hh : ℤ) - T) I ((J : ℤ) + hh) i (hz.symm ▸ priv) s2 (by omega)
            (by rw [IJ, I0e]) (by rw [hI]; ring) Il, sub_add_cancel]
        have e2 : cv k b c I0 ((c : ℤ) + hh) = cv k b c ((hh : ℤ) - T) hh := by
          rw [I0e, c0, Nat.cast_zero, zero_add]
        rw [e1, e2]
        ring
      have cpos : 0 < c := Nat.pos_of_ne_zero c0
      have grid : ∀ n : ℕ, 0 < n → n < Bd.l → (n : ZMod b) = 0 → Bd.arm 0 n = B 0 := by
        intro n n0 nl nz
        rw [L.diag n n0 nl (fun e => absurd e c0), nz]
      have lJ : Bd.arm 0 (Bd.l - J) = B 0 := by
        refine grid _ (by omega) (by omega) ?_
        rw [Nat.cast_sub (by omega), lc, Jz, sub_self]
      have lcc : Bd.arm 0 (Bd.l - c) = B 0 := by
        refine grid _ (by omega) (by omega) ?_
        rw [Nat.cast_sub (by omega), lc, sub_self]
      rw [lJ, lcc]
      rcases hb.lt_or_eq with hlt | heq
      swap
      · have z : B 0 + Bd.arm 0 (Bd.l - hh) = 0 := by
          rw [armh, heq, self, add_neg_cancel]
        rw [z]
        ring
      have s2 : (I0 : ZMod b) + T ≠ c := by
        rw [I0z, show (c : ZMod b) - T + hh + T = c + hh by ring]
        intro q
        exact zmod_ne_zero_of_lt h0 hlt (by linear_combination q)
      have e : cv k b c I ((J : ℤ) + hh) = cv k b c I0 ((c : ℤ) + hh) := by
        rw [shift I0 I ((J : ℤ) + hh) i I0nz s2 (by omega) IJ (by rw [hI]; ring) Il,
          show I0 + (T : ℤ) = (c : ℤ) + hh by rw [hI0]; ring]
      rw [e]
    have four : Bd.arm 0 In * cv k b c ((Bd.l : ℤ) - hh) ((Bd.l : ℤ) - hh + T)
          = Bd.arm 0 I0.toNat * cv k b c ((Bd.l : ℤ) - hh) ((Bd.l : ℤ) - hh + T) ∧
        (Bd.arm 0 I0.toNat - B ((c : ZMod b) - T + hh)) * cv k b c ((c : ℤ) - T) c = 0 := by
      rcases lt_or_gt_of_ne I0ne with p | p
      · obtain ⟨p1, p2⟩ := neg p
        rw [cv_past (by omega : (len : ℤ) < (Bd.l : ℤ) - hh + T),
          cv_neg (by omega : (c : ℤ) - T < 0)]
        exact ⟨by rw [mul_zero, mul_zero], mul_zero _⟩
      · obtain ⟨-, r2, -⟩ := ref p I0.toNat (by omega)
        rw [armI, r2, sub_self, zero_mul]
        exact ⟨rfl, rfl⟩
    unfold closeTermE
    simp only [Nat.cast_zero, sub_zero, add_zero]
    rw [← hI, ← hI0, eIn, armI]
    rw [armI] at four
    rw [armh] at two ⊢
    linear_combination two - four.1 - four.2
  -- `eq:ordered` at the two closings
  have expand : ∀ (n J' : ℕ), (n : ℤ) = (J' : ℤ) - T + hh → n ≤ Bd.l → J' ≤ Bd.l →
      (J' : ZMod b) = c → Free D len b c J' →
      Bd.deriv n (Bd.l - J') (Bd.l - hh)
        = ∑ u ∈ range (Bd.l + 1), closeTermE k b c Bd T hh J' u := by
    intro n J' e nl Jl Jc fr
    have q : quadPart Bd.X n (Bd.l - J') (Bd.l - hh) = 0 :=
      Bd.quadPart_eq_zero (by rw [L.zero]; omega)
    have o := Bd.ordered_armsZ (x := (J' : ℤ) - T) (T := T) (t := hh) (I := n) (J := J')
      (U := Bd.l + 1) (by rw [L.zero]; push_cast; omega) (by ring) nl Jl h0 (by omega)
      (by rw [L.zero]; omega)
    rw [o, q, add_zero]
    refine sum_congr rfl fun u _ => ?_
    rw [← dcloseTerm_eq S H Tb h0 hb Jc fr Jl priv u (Or.inl T0) (fun z => absurd z T0.ne')]
    have en : ((J' : ℤ) - T + hh).toNat = n := by omega
    unfold Board.armsZ closeTerm
    rw [L.zero, Nat.cast_zero, sub_zero, ← e, Int.toNat_natCast]
  have sums : ∑ u ∈ range (Bd.l + 1), closeTermE k b c Bd T hh J u
      = ∑ u ∈ range (Bd.l + 1), closeTermE k b c Bd T hh c u := by
    rw [← expand In J (by omega) (by omega) (by omega) Jz free]
    have xz : hh < T → Bd.X In (Bd.l - J) = 0 := fun p =>
      Bd.reach _ _ (by rw [L.zero]; omega)
    rcases lt_or_gt_of_ne I0ne with p | p
    · obtain ⟨p1, p2⟩ := neg p
      rw [deriv0 _ _ _ (xz p1)]
      refine (sum_eq_zero fun u _ => ?_).symm
      unfold closeTermE
      rw [← hI0, cv_neg (by omega : (c : ℤ) - T - u < 0), cv_neg p,
        cv_neg (by omega : (hh : ℤ) - T - u < 0),
        cv_past (by omega : (len : ℤ) < (Bd.l : ℤ) - hh + T + u)]
      ring
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = I0 := ⟨I0.toNat, by omega⟩
    obtain ⟨nz, arm0n, hIn'⟩ := ref p n hn
    rw [← expand n c (by omega) (by omega) (by omega) rfl (dfree_first S H)]
    refine L.deriv _ _ _ _ _ ?_
    rcases lt_or_ge hh T with q | q
    · rw [xz q, Bd.reach n (Bd.l - c) (by rw [L.zero]; omega)]
    have val : ∀ m J' : ℕ, (m : ℤ) = (J' : ℤ) - T + hh → J' ≤ Bd.l →
        Bd.X m (Bd.l - J') = Bd.arm (hh - T) m := by
      intro m J' e Jl
      unfold Board.arm armF
      rw [L.zero, ite_eq_left (by omega : m + 0 ≤ Bd.l + (hh - T)),
        show Bd.l + (hh - T) - 0 - m = Bd.l - J' by omega]
    rw [val In J (by omega) (by omega), val n c (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos (hh - T) with v0 | v0
    · rw [v0, armI, arm0n]
    rw [hIn']
    exact arm_period L v0 (by omega) (by omega)
      (fun _ _ => nd _ (nz.symm ▸ priv)) i (by omega)
  have split : ∀ J' : ℕ, ∑ u ∈ range (Bd.l + 1), closeTermE k b c Bd T hh J' u
      = ∑ u ∈ range Bd.l, closeTermE k b c Bd T hh J' (u + 1) + closeTermE k b c Bd T hh J' 0 :=
          fun J' =>
    sum_range_succ' _ _
  have higher : ∑ u ∈ range Bd.l, closeTermE k b c Bd T hh J (u + 1)
      = ∑ u ∈ range Bd.l, closeTermE k b c Bd T hh c (u + 1) := by
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    exact dcv_close_higher H S Tb Tc IH h0 hb h0b nh (fun z => absurd z T0.ne') priv fit
      free (Nat.succ_pos u) (by omega)
  rw [split, split, higher] at sums
  have := add_left_cancel sums
  rw [← zeroth, this, sub_self]

/-- **The free closings of `lem:two-cuts`**, with items of any width: at every free closing column
the smallest-domain entry of reach `0 < T < b`, `T ≠ c`, is that of the column `c`, given
`LeafHeads`. -/
theorem dcv_free_closing (H : CutHeading h hreach b c A C B) (S : Sub h hreach b c B k kr o) :
    ∀ T, 0 < T → T < b → T ≠ c → ∀ i, i * b + c + b ≤ len → Free D len b c (i * b + c) →
      ClosedAt k b c T i := by
  have cb := H.cb
  have L := S.facts
  have least := H.least
  have key : ∀ d T, b - T = d → 0 < T → T < b → T ≠ c → ∀ i, i * b + c + b ≤ len → Free D len b c (i
      * b + c) →
      ClosedAt k b c T i := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d IH =>
      intro T hd T0 Tb Tc i fit free
      have b0 : 0 < b := by omega
      have : NeZero b := ⟨b0.ne'⟩
      have self : (b : ZMod b) = 0 := ZMod.natCast_self b
      have larger : ∀ T', T < T' → T' < b → T' ≠ c → ∀ n, n * b + c + b ≤ len →
          Free D len b c (n * b + c) → ClosedAt k b c T' n :=
        fun T' lt T'b T'c => IH (b - T') (by omega) T' rfl (by omega) T'b T'c
      unfold ClosedAt
      by_contra diff
      rw [← sub_eq_zero] at diff
      -- the cycle repeats at every residue met by an equation
      have step : ∀ h, 0 < h → h ≤ b → (c = 0 → h < b) → (T < c → h ≠ c) →
          (c : ZMod b) - T + h ≠ 0 →
          B ((c : ZMod b) - T + h) = B h := by
        intro h h0 hb h0b nh priv
        have z := dcv_closing_step H S T0 Tb Tc larger h0 hb h0b nh priv fit free
        exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right diff)
      set p : ZMod b := (c : ZMod b) - T with hp
      have pne : p ≠ 0 := by
        intro e
        refine Tc ?_
        have q : (T : ZMod b) = c := by
          rw [hp, sub_eq_zero] at e
          exact e.symm
        exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff T c b).1 q) Tb cb
      -- the increments sum to zero
      have total : ∑ z : ZMod b, (B (p + z) - B z) = 0 := by
        rw [sum_sub_distrib, sub_eq_zero]
        exact Equiv.sum_comp (Equiv.addLeft p) B
      have most : ∀ z : ZMod b, z ≠ -p → (c = 0 → z ≠ 0) → (T < c → z ≠ (c : ZMod b)) →
          B (p + z) - B z = 0 := by
        intro z z1 z2 z3
        obtain ⟨h, h0, hb, hz⟩ : ∃ h : ℕ, 0 < h ∧ h ≤ b ∧ (h : ZMod b) = z := by
          rcases Nat.eq_zero_or_pos z.val with v | v
          · exact ⟨b, b0, le_rfl, by rw [self, (ZMod.val_eq_zero z).1 v]⟩
          · exact ⟨z.val, v, (ZMod.val_lt z).le, ZMod.natCast_zmod_val z⟩
        have h0b : c = 0 → h < b := fun c0 => by
          refine lt_of_le_of_ne hb fun e => z2 c0 ?_
          rw [← hz, e, self]
        have priv : p + h ≠ 0 := fun e => z1 (by rw [← hz]; linear_combination e)
        have nh : T < c → h ≠ c := fun tc e => z3 tc (by rw [← hz, e])
        rw [← hz, step h h0 hb h0b nh priv, sub_self]
      have all : ∀ z : ZMod b, B (p + z) - B z = 0 := by
        have nodd : B (p + -p) - B (-p) = -B (-p) + B 0 := by rw [add_neg_cancel]; ring
        by_cases c0 : c = 0
        · -- two equal omissions
          have B0 : B 0 = 0 := by
            have o := L.odd 0
            rw [c0, Nat.cast_zero, sub_zero] at o
            have : (2 : HField) * B 0 = 0 := by linear_combination o
            exact (mul_eq_zero.1 this).resolve_left two_ne_zero
          have Bneg : ∀ z, B (-z) = -B z := fun z => by
            have o := L.odd z
            rwa [c0, Nat.cast_zero, zero_sub] at o
          have mp : (0 : ZMod b) ≠ -p := fun e => pne (neg_eq_zero.1 e.symm)
          have two : ∑ z ∈ ({0, -p} : Finset (ZMod b)), (B (p + z) - B z) = 0 := by
            rw [← total]
            refine sum_subset (subset_univ _) fun z _ n => ?_
            rw [mem_insert, mem_singleton, not_or] at n
            exact most z n.2 (fun _ => n.1) fun q => by omega
          have pc : p = -(T : ZMod b) := by rw [hp, c0, Nat.cast_zero, zero_sub]
          have e0 : B (p + 0) - B 0 = B p := by rw [add_zero, B0, sub_zero]
          have e1 : B (p + -p) - B (-p) = B p := by
            rw [add_neg_cancel, B0, Bneg, zero_sub, neg_neg]
          rw [sum_pair mp, e0, e1] at two
          have Bp : B p = 0 := by
            have : (2 : HField) * B p = 0 := by linear_combination two
            exact (mul_eq_zero.1 this).resolve_left two_ne_zero
          intro z
          by_cases z1 : z = -p
          · rw [z1, e1, Bp]
          by_cases z2 : z = 0
          · rw [z2, e0, Bp]
          exact most z z1 (fun _ => z2) fun q => by omega
        · have two : B (p + -p) - B (-p) = 0 ∧
              (T < c → B (p + (c : ZMod b)) - B (c : ZMod b) = 0) := by
            by_cases tc : T < c
            swap
            · have one : ∑ w ∈ ({-p} : Finset (ZMod b)), (B (p + w) - B w) = 0 := by
                rw [← total]
                refine sum_subset (subset_univ _) fun w _ n => ?_
                rw [mem_singleton] at n
                exact most w n (fun e => absurd e c0) fun q => absurd q tc
              rw [sum_singleton] at one
              exact ⟨one, fun q => absurd q tc⟩
            -- the two omitted increments are equal
            have same : B (p + (c : ZMod b)) - B (c : ZMod b) = B (p + -p) - B (-p) := by
              have e1 : p + (c : ZMod b) = c - -p := by ring
              have e2 : B (c : ZMod b) = -B 0 := by
                have o := L.odd 0
                rwa [sub_zero] at o
              rw [nodd, e1, L.odd, e2]
              ring
            have sum : ∑ w ∈ ({-p, (c : ZMod b)} : Finset (ZMod b)), (B (p + w) - B w) = 0 := by
              rw [← total]
              refine sum_subset (subset_univ _) fun w _ n => ?_
              rw [mem_insert, mem_singleton, not_or] at n
              exact most w n.1 (fun e => absurd e c0) fun _ => n.2
            have zero : B (p + -p) - B (-p) = 0 := by
              by_cases e : -p = (c : ZMod b)
              · rwa [e, insert_eq_of_mem (mem_singleton_self _), sum_singleton, ← e] at sum
              rw [sum_pair e, same] at sum
              have : (2 : HField) * (B (p + -p) - B (-p)) = 0 := by linear_combination sum
              exact (mul_eq_zero.1 this).resolve_left two_ne_zero
            exact ⟨zero, fun _ => same.trans zero⟩
          intro z
          by_cases z1 : z = -p
          · rw [z1]
            exact two.1
          by_cases z2 : T < c ∧ z = (c : ZMod b)
          · rw [z2.2]
            exact two.2 z2.1
          exact most z z1 (fun e => absurd e c0) fun q e => z2 ⟨q, e⟩
      exact pne (least p fun z => by
        rw [add_comm]
        exact sub_eq_zero.1 (all z))
  exact fun T T0 Tb Tc => key (b - T) T rfl T0 Tb Tc

end SkewExistenceAyb.CutDomains
