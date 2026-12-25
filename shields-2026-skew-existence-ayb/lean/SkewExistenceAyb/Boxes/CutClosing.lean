/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutIdem

/-!
# `eq:free-closing` on the lower comparison

At a closing column `J = i b + c` into which no individual entry of reach at least `b` runs
(`ColumnsFree`), the strict entry of reach `0 < T < b`, `T ≠ c`, at `(J - T, J)` is that of the
reference column `c`, which is zero when `T > c` (`free_closing`).  The exceptional term
`eq:singular-closing` at the grade `b - c` is included.

The proof uses `LargeZero`, the two cuts, the vanishing of the differences at every reach below
`b`, and `ColumnsFree`; `ColumnsFree` holds when every `b` consecutive positions contain a cut.

**Differs from the paper's route.**  The two occurrences of the exceptional arm are cancelled
without first comparing the two arm values at the grid: both sides reduce to `-D E`.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements

variable {F G : Diagram} {N b c A C T : ℕ} {B : ZMod b → HField}
variable {Bd : Board HField}

/-- **Translation of a private interval**, over all integer starts whose interval ends past `0`:
positions outside the domain carry zero, as the cuts require. -/
theorem ent_shift (K : BoardCuts Bd b A C) (L : LowerFacts Bd b c B) (cb : c < b)
    (ih : Above Bd b c 0) {r : ℕ} (r0 : 0 < r) (rb : r < b) {s : ℤ} (s1 : (s : ZMod b) ≠ 0)
    (s2 : (s : ZMod b) + r ≠ c) (pos : 0 < s + r) (k : ℕ) (start : s + (k * b : ℕ) ≤ Bd.l) :
    Bd.ent (s + (k * b : ℕ)) (s + (k * b : ℕ) + r) = Bd.ent s (s + r) := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (Bd.l : ZMod b) = c := L.span
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · simp
  have kb : b ≤ k * b := Nat.le_mul_of_pos_left b k0
  -- natural starts
  have up : ∀ z m : ℕ, 0 < z → (z : ZMod b) ≠ 0 → (z : ZMod b) + r ≠ c → z + m * b + r < Bd.l →
      Bd.ent z (z + r : ℕ) = Bd.ent (z + m * b : ℕ) (z + m * b + r : ℕ) :=
    fun z m z0 z1 z2 fit => ent_translate ih r0 rb z0 z1 z2 m fit
  have ne_end : ∀ z : ℕ, (z : ZMod b) + r ≠ c → z + r ≠ Bd.l := by
    intro z z2 e
    refine z2 ?_
    rw [← Nat.cast_add, e, lc]
  -- a private interval with a translate across the closing of the span vanishes
  have past : ∀ z m : ℕ, 0 < z → (z : ZMod b) ≠ 0 → (z : ZMod b) + r ≠ c → z + m * b ≤ Bd.l →
      Bd.l < z + m * b + r → Bd.ent z (z + r : ℕ) = 0 := by
    intro z m z0 z1 z2 start big
    rcases lt_or_ge Bd.l (z + r) with p | p
    · exact ent_past (by exact_mod_cast p)
    have zr : z + r < Bd.l := lt_of_le_of_ne p (ne_end z z2)
    obtain ⟨q, hq⟩ := K.dC
    have CN := K.CN
    have bC := K.bC
    have qb : q * b + C = Bd.l := by
      rw [mul_comm]; omega
    obtain ⟨w, hw⟩ : ∃ w, w + q * b = z + m * b := ⟨z + m * b - q * b, by omega⟩
    have wz : (w : ZMod b) = z := by
      have := congrArg (fun n : ℕ => (n : ZMod b)) hw
      simpa only [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero] using this
    have zero : Bd.ent w (w + r : ℕ) = 0 := K.zC w (w + r) (by omega) (by omega) (by omega)
    rcases le_total q m with qm | mq
    · have e : (m - q) * b + q * b = m * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel qm]
      have t := up z (m - q) z0 z1 z2 (by omega)
      rw [show z + (m - q) * b = w by omega] at t
      rw [t, zero]
    · have e : (q - m) * b + m * b = q * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel mq]
      have t := up w (q - m) (by omega) (wz.symm ▸ z1) (wz.symm ▸ z2) (by omega)
      rw [show w + (q - m) * b = z by omega] at t
      rw [← t, zero]
  rcases lt_or_ge s 0 with neg | nonneg
  · -- the start is off the domain: every translate crosses the cut before `A`
    rw [ent_neg neg]
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = s + b := ⟨(s + b).toNat, by omega⟩
    have zs : (z : ZMod b) = s := by
      have := congrArg (fun t : ℤ => (t : ZMod b)) hz
      simpa only [Int.cast_natCast, Int.cast_add, self, add_zero] using this
    have e : s + ((k * b : ℕ) : ℤ) = ((z + (k - 1) * b : ℕ) : ℤ) := by
      have : (k - 1) * b + b = k * b := by
        rw [Nat.sub_one_mul]; omega
      omega
    rcases lt_or_ge Bd.l (z + (k - 1) * b + r) with p | p
    · rw [e]
      exact ent_past (by exact_mod_cast p)
    have p' : z + (k - 1) * b + r < Bd.l := by
      refine lt_of_le_of_ne p (ne_end _ ?_)
      rwa [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero, zs]
    rw [e, show (((z + (k - 1) * b : ℕ)) : ℤ) + r = ((z + (k - 1) * b + r : ℕ) : ℤ) by omega,
      ← up z (k - 1) (by omega) (zs.symm ▸ s1) (zs.symm ▸ s2) p']
    obtain ⟨m, hm⟩ := K.dA
    have bA := K.bA
    have AN := K.AN
    have m0 : 0 < m := by
      refine Nat.pos_of_ne_zero fun e => ?_
      rw [e, mul_zero] at hm
      omega
    have Am : (m - 1) * b + b = A := by
      rw [Nat.sub_one_mul, hm, mul_comm b m]
      have := Nat.le_mul_of_pos_left b m0
      omega
    have zb : z < b := by omega
    rw [up z (m - 1) (by omega) (zs.symm ▸ s1) (zs.symm ▸ s2) (by omega)]
    exact K.zA _ _ (by omega) (by omega) (by omega)
  · obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = s := ⟨s.toNat, by omega⟩
    subst hz
    rw [Int.cast_natCast] at s1 s2
    have z0 : 0 < z := Nat.pos_of_ne_zero fun e => s1 (by rw [e, Nat.cast_zero])
    have zk : ((z + k * b : ℕ) : ZMod b) = z := by
      rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero]
    rw [show (z : ℤ) + ((k * b : ℕ) : ℤ) = ((z + k * b : ℕ) : ℤ) by omega,
      show ((z + k * b : ℕ) : ℤ) + r = ((z + k * b + r : ℕ) : ℤ) by omega,
      show (z : ℤ) + r = ((z + r : ℕ) : ℤ) by omega]
    rcases lt_or_ge Bd.l (z + k * b + r) with p | p
    · rw [ent_past (by exact_mod_cast p), past z k z0 s1 s2 (by omega) p]
    exact (up z k z0 s1 s2 (lt_of_le_of_ne p (ne_end _ (zk.symm ▸ s2)))).symm

/-! ## The free closing -/

/-- No individual entry of reach at least `b` ends at a closing column. -/
def ColumnsFree (Bd : Board HField) (b c : ℕ) : Prop :=
  ∀ i r : ℕ, i * b + c + b ≤ Bd.l → b ≤ r →
    Bd.ent (((i * b + c : ℕ) : ℤ) - r) (i * b + c : ℕ) = 0

/-- The entry at `(J - T, J)` is that of the reference column `c`. -/
def Closed (Bd : Board HField) (b c T : ℕ) : Prop :=
  ∀ i : ℕ, i * b + c + b ≤ Bd.l →
    Bd.ent (((i * b + c : ℕ) : ℤ) - T) (i * b + c : ℕ) = Bd.ent ((c : ℤ) - T) c

/-- The four families of `eq:padded-arms` at the closing column `J`, over integer positions. -/
noncomputable def closeTerm (Bd : Board HField) (T h J u : ℕ) : HField :=
  (Bd.arm u ((J : ℤ) - T + h).toNat + Bd.arm u (Bd.l - h)) * Bd.ent ((J : ℤ) - T - u) J
    - (Bd.arm u (Bd.l - J) + Bd.arm u (Bd.l - h))
      * Bd.ent ((J : ℤ) - T + h) ((J : ℤ) + h + u)
    + Bd.arm u (Bd.l - J) * Bd.ent ((h : ℤ) - T - u) h
    - Bd.arm u ((J : ℤ) - T + h).toNat * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u)

theorem zmod_ne_zero_of_lt {n : ℕ} (n0 : 0 < n) (nb : n < b) : (n : ZMod b) ≠ 0 := fun e =>
  n0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n b).1 e) nb)

section
variable (L : LowerFacts Bd b c B) (K : BoardCuts Bd b A C) (cb : c < b) (Z : LargeZero Bd b c)
  (free : ColumnsFree Bd b c) (ih : Above Bd b c 0)
  (long : if c = 0 then 4 * b ≤ Bd.l else 5 * b + c ≤ Bd.l)
include L K cb Z free ih long

/-- **The terms of positive grade agree** at a closing column `J` and at the column `c`, given the
closings of larger reach. -/
theorem close_higher (Tb : T < b) (Tc : T ≠ c)
    (IH : ∀ T', T < T' → T' < b → T' ≠ c → Closed Bd b c T') {h : ℕ} (h0 : 0 < h) (hb : h ≤ b)
    (h0b : c = 0 → h < b) (h0T : T = 0 → h < b) (priv : (c : ZMod b) - T + h ≠ 0) {i u : ℕ}
    (fit : i * b + c + b ≤ Bd.l) (u0 : 0 < u) (ul : u ≤ Bd.l) :
    closeTerm Bd T h (i * b + c) u = closeTerm Bd T h c u := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (Bd.l : ZMod b) = c := L.span
  set J := i * b + c with hJ
  have Jz : (J : ZMod b) = c := by
    rw [hJ, Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]
  have N4 : 4 * b ≤ Bd.l := by split_ifs at long <;> omega
  have cl : c + b + b ≤ Bd.l := by split_ifs at long <;> omega
  have nd : ∀ n : ℕ, (n : ZMod b) ≠ 0 → ¬b ∣ n := fun n ne d =>
    ne ((ZMod.natCast_eq_zero_iff n b).2 d)
  have zk : ((i * b : ℕ) : ℤ) + c = J := by rw [hJ]; push_cast; ring
  -- the arm at the start `I`
  set I0 : ℤ := (c : ℤ) - T + h with hI0
  set I : ℤ := (J : ℤ) - T + h with hI
  have IJ : I = I0 + (i * b : ℕ) := by rw [hI, hI0, ← zk]; ring
  have I0z : (I0 : ZMod b) = c - T + h := by rw [hI0]; push_cast; ring
  have Iz : (I : ZMod b) = c - T + h := by
    rw [IJ, Int.cast_add, Int.cast_natCast, Nat.cast_mul, self, mul_zero, add_zero, I0z]
  have armI : u < b → u ≤ I0 → Bd.arm u I.toNat = Bd.arm u I0.toNat := by
    intro ub uI
    have n0 : ((I0.toNat : ℕ) : ZMod b) = c - T + h := by
      rw [← I0z, ← Int.cast_natCast (R := ZMod b) I0.toNat, Int.toNat_of_nonneg (by omega)]
    have e : I.toNat = I0.toNat + i * b := by omega
    rw [e]
    exact arm_period L u0 ub (by omega) (fun _ _ => nd _ (n0.symm ▸ priv)) i (by omega)
  have armN : u < b → u ≠ b - c → Bd.arm u (Bd.l - J) = Bd.arm u (Bd.l - c) := by
    intro ub ex
    have e : Bd.l - c = Bd.l - J + i * b := by omega
    rw [e]
    exact (arm_period L u0 ub (by omega) (fun _ e => absurd e ex) i (by omega)).symm
  unfold closeTerm
  rw [← hI, ← hI0]
  rcases lt_or_ge (u + T) b with small | big
  swap
  · -- grades `u ≥ b - T`
    have a1 : Bd.ent ((J : ℤ) - T - u) J = 0 := by
      have := free i (T + u) fit (by omega)
      rwa [← hJ, show (J : ℤ) - ((T + u : ℕ) : ℤ) = (J : ℤ) - T - u by push_cast; ring] at this
    have a2 : Bd.ent ((c : ℤ) - T - u) c = 0 := ent_neg (by omega)
    have bz : ∀ s : ℤ, 0 ≤ s → (s : ZMod b) ≠ 0 → Bd.ent s (s + T + u) = 0 := by
      intro s s0 sz
      rcases lt_or_ge (Bd.l : ℤ) (s + T + u) with p | p
      · exact ent_past p
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = s := ⟨s.toNat, by omega⟩
      subst hn
      rw [Int.cast_natCast] at sz
      have := Z n (T + u) (by omega) (by omega) (Or.inl sz)
      rwa [show ((n + (T + u) : ℕ) : ℤ) = (n : ℤ) + T + u by push_cast; ring] at this
    have b1 : ∀ J' : ℕ, (0 ≤ (J' : ℤ) - T + h → Bd.ent ((J' : ℤ) - T + h) ((J' : ℤ) + h + u) = 0)
        → Bd.ent ((J' : ℤ) - T + h) ((J' : ℤ) + h + u) = 0 := by
      intro J' H
      rcases lt_or_ge ((J' : ℤ) - T + h) 0 with p | p
      exacts [ent_neg p, H p]
    have e1 : Bd.ent I ((J : ℤ) + h + u) = 0 := by
      refine b1 J fun p => ?_
      rw [← hI] at p ⊢
      have := bz I p (Iz.symm ▸ priv)
      rwa [show I + T + u = (J : ℤ) + h + u by rw [hI]; ring] at this
    have e2 : Bd.ent I0 ((c : ℤ) + h + u) = 0 := by
      refine b1 c fun p => ?_
      rw [← hI0] at p ⊢
      have := bz I0 p (I0z.symm ▸ priv)
      rwa [show I0 + T + u = (c : ℤ) + h + u by rw [hI0]; ring] at this
    have c3 : Bd.arm u (Bd.l - J) * Bd.ent ((h : ℤ) - T - u) h
        = Bd.arm u (Bd.l - c) * Bd.ent ((h : ℤ) - T - u) h := by
      rcases lt_or_ge h (T + u) with p | p
      · rw [ent_neg (by omega : (h : ℤ) - T - u < 0), mul_zero, mul_zero]
      rw [armN (by omega) (by omega)]
    have c4 : Bd.arm u I.toNat * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u)
        = Bd.arm u I0.toNat * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u) := by
      rcases lt_or_ge h (T + u) with p | p
      · rw [ent_past (by omega : (Bd.l : ℤ) < (Bd.l : ℤ) - h + T + u), mul_zero, mul_zero]
      rw [armI (by omega) (by omega)]
    rw [a1, a2, e1, e2]
    linear_combination c3 - c4
  · -- grades `0 < u < b - T`
    have ub : u < b := by omega
    have one' : (Bd.arm u I.toNat + Bd.arm u (Bd.l - h)) * Bd.ent ((J : ℤ) - T - u) J
        = (Bd.arm u I0.toNat + Bd.arm u (Bd.l - h)) * Bd.ent ((c : ℤ) - T - u) c := by
      by_cases mix : T + u = c
      · have I0e : I0 = (u + h : ℕ) := by rw [hI0, ← mix]; push_cast; ring
        have Ie : I.toNat = u + h + i * b := by omega
        have I0n : I0.toNat = u + h := by omega
        have nz : ((u + h : ℕ) : ZMod b) ≠ 0 := by
          have e := I0z
          rw [I0e, Int.cast_natCast] at e
          rwa [e]
        have z1 : ((u + h + i * b : ℕ) : ZMod b) = u + h := by
          rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero, Nat.cast_add]
        rw [Ie, I0n,
          mixed_zero L u0 ub (y := u + h + i * b) (by omega) (by omega) z1
            (by rw [z1, ← Nat.cast_add]; exact nz),
          mixed_zero L u0 ub (y := u + h) le_rfl (by omega) (Nat.cast_add u h) nz,
          zero_mul, zero_mul]
      have eqv : Bd.ent ((J : ℤ) - T - u) J = Bd.ent ((c : ℤ) - T - u) c := by
        have := IH (T + u) (by omega) (by omega) mix i fit
        rwa [← hJ, show (J : ℤ) - ((T + u : ℕ) : ℤ) = (J : ℤ) - T - u by push_cast; ring,
          show (c : ℤ) - ((T + u : ℕ) : ℤ) = (c : ℤ) - T - u by push_cast; ring] at this
      rw [eqv]
      rcases lt_or_ge I0 u with p | p
      · rw [ent_neg (by omega : (c : ℤ) - T - u < 0), mul_zero, mul_zero]
      rw [armI ub p]
    have four : Bd.arm u I.toNat * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u)
        = Bd.arm u I0.toNat * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u) := by
      rcases lt_or_ge h (T + u) with p | p
      · rw [ent_past (by omega : (Bd.l : ℤ) < (Bd.l : ℤ) - h + T + u), mul_zero, mul_zero]
      rw [armI ub (by omega)]
    -- a private interval of the second moving family
    have shift : ∀ (s : ℤ) (r k : ℕ), 0 < r → r < b → (s : ZMod b) ≠ 0 → (s : ZMod b) + r ≠ c →
        0 < s + r → ∀ x y : ℤ, x = s + (k * b : ℕ) → y = x + r → x ≤ Bd.l →
        Bd.ent x y = Bd.ent s (s + r) := by
      intro s r k r0 rb s1 s2 pos x y ex ey start
      rw [ey, ex]
      exact ent_shift K L cb ih r0 rb s1 s2 pos k (ex ▸ start)
    have two' : -(Bd.arm u (Bd.l - J) + Bd.arm u (Bd.l - h)) * Bd.ent I ((J : ℤ) + h + u)
          + Bd.arm u (Bd.l - J) * Bd.ent ((h : ℤ) - T - u) h
        = -(Bd.arm u (Bd.l - c) + Bd.arm u (Bd.l - h)) * Bd.ent I0 ((c : ℤ) + h + u)
          + Bd.arm u (Bd.l - c) * Bd.ent ((h : ℤ) - T - u) h := by
      by_cases sing : u = b - c
      swap
      · rw [armN ub sing]
        by_cases clos : h + u = b
        · have z : Bd.arm u (Bd.l - c) + Bd.arm u (Bd.l - h) = 0 := by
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
            have sk := Bd.arm_skew (u := u) (i := Bd.l - h) (j := b) (by rw [L.zero]; omega)
            rw [p, sk, add_neg_cancel]
          rw [z]
          ring
        have s2 : (I0 : ZMod b) + (T + u : ℕ) ≠ c := by
          have e : (I0 : ZMod b) + (T + u : ℕ) = c + ((h + u : ℕ) : ZMod b) := by
            rw [I0z]; push_cast; ring
          rw [e]
          intro q
          have z : ((h + u : ℕ) : ZMod b) = 0 := by linear_combination q
          have d := (ZMod.natCast_eq_zero_iff _ b).1 z
          rcases lt_or_ge (h + u) b with p | p
          · have := Nat.eq_zero_of_dvd_of_lt d p
            omega
          have := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_sub_iff_left p dvd_rfl).2 d)
            (show h + u - b < b by omega)
          omega
        have t := shift I0 (T + u) i (by omega) (by omega) (I0z.symm ▸ priv) s2 (by omega)
          I ((J : ℤ) + h + u) IJ (by rw [hI]; push_cast; ring) (by omega)
        rw [t, show I0 + ((T + u : ℕ) : ℤ) = (c : ℤ) + h + u by rw [hI0]; push_cast; ring]
      · -- `eq:singular-closing`
        have c0 : 0 < c := by omega
        have Tlt : T < c := by omega
        set r := T + u with hr
        have r0 : 0 < r := by omega
        have rb : r < b := by omega
        set s : ℤ := (h : ℤ) - T - u with hs
        have sz : (s : ZMod b) = c - T + h := by
          rw [hs, sing]
          push_cast [Nat.cast_sub cb.le]
          rw [self]; ring
        have send : s + r = h := by rw [hs, hr]; push_cast; ring
        have I0s : I0 = s + (1 * b : ℕ) := by rw [hI0, hs, sing]; omega
        have end0 : (c : ℤ) + h + u = I0 + r := by rw [hI0, hr]; push_cast; ring
        have endI : (J : ℤ) + h + u = I + r := by rw [hI, hr]; push_cast; ring
        have eC : Bd.ent s h = Bd.ent s (s + r) := by rw [send]
        -- both entries of the second family are the fixed one
        have both : Bd.ent I0 ((c : ℤ) + h + u) = Bd.ent s h ∧
            (¬(h = c ∧ J + b = Bd.l) → Bd.ent I ((J : ℤ) + h + u) = Bd.ent s h) := by
          by_cases hc : h = c
          swap
          · have s2 : (s : ZMod b) + r ≠ c := by
              have e : (s : ZMod b) + r = h := by
                have := congrArg (fun t : ℤ => (t : ZMod b)) send
                simpa only [Int.cast_add, Int.cast_natCast] using this
              rw [e]
              intro q
              have := (ZMod.natCast_eq_natCast_iff h c b).1 q
              rcases hb.lt_or_eq with p | p
              · exact hc (Nat.ModEq.eq_of_lt_of_lt this p cb)
              · rw [p] at this
                have : c % b = 0 := by rw [← this, Nat.mod_self]
                rw [Nat.mod_eq_of_lt cb] at this
                omega
            have go : ∀ (k : ℕ) (x y : ℤ), x = s + (k * b : ℕ) → y = x + r → x ≤ Bd.l →
                Bd.ent x y = Bd.ent s h := fun k x y ex ey start => by
              rw [eC]
              exact shift s r k r0 rb (sz.symm ▸ priv) s2 (by omega) x y ex ey start
            refine ⟨go 1 _ _ I0s end0 (by omega), fun _ => go (i + 1) _ _ ?_ endI (by omega)⟩
            rw [IJ, I0s]; push_cast; ring
          · -- `h = c`: the closings of larger reach at the columns `c + b` and `J + b`
            have rc : r ≠ c := by
              intro q
              refine priv ?_
              have e : T + b = c + c := by omega
              have e' := congrArg (fun n : ℕ => (n : ZMod b)) e
              simp only [Nat.cast_add, self, add_zero] at e'
              rw [hc]
              linear_combination -e'
            have H := IH r (by omega) rb rc
            have es : Bd.ent s h = Bd.ent ((c : ℤ) - r) c := by
              rw [show s = (c : ℤ) - r by omega, hc]
            have col : ∀ n : ℕ, n * b + c + b ≤ Bd.l → ∀ x y : ℤ,
                y = ((n * b + c : ℕ) : ℤ) → x = y - r → Bd.ent x y = Bd.ent s h := by
              intro n le x y ey ex
              rw [es, ex, ey]
              exact H n le
            refine ⟨col 1 (by omega) _ _ (by push_cast; omega) (by omega), fun ne' => ?_⟩
            have ne : J + b ≠ Bd.l := fun q => ne' ⟨hc, q⟩
            have le : (i + 1) * b + c + b ≤ Bd.l := by
              have d : b ∣ Bd.l - (J + b) := by
                refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
                rw [Nat.cast_sub (by omega), lc, Nat.cast_add, Jz, self, add_zero, sub_self]
              have := Nat.le_of_dvd (by omega) d
              rw [Nat.add_mul, one_mul]
              omega
            refine col (i + 1) le _ _ ?_ ?_
            · rw [hJ, sing, hc]
              push_cast [Nat.cast_sub cb.le]
              ring
            · rw [hI, hr, sing, hc]
              push_cast [Nat.cast_sub cb.le]
              ring
        rw [both.1]
        by_cases term : h = c ∧ J + b = Bd.l
        · -- at the terminal closing skewness gives `z = -D`
          have e1 : Bd.l - J = b := by omega
          have sk := Bd.arm_skew (u := u) (i := b) (j := Bd.l - c) (by rw [L.zero]; omega)
          have z : Bd.arm u (Bd.l - J) + Bd.arm u (Bd.l - h) = 0 := by
            rw [e1, term.1, sk, neg_add_cancel]
          have z0 : Bd.arm u (Bd.l - J) * Bd.ent s h
              = -Bd.arm u (Bd.l - h) * Bd.ent s h := by
            rw [eq_neg_of_add_eq_zero_left z]
          rw [z, neg_zero, zero_mul, zero_add, z0]
          ring
        · rw [both.2 term]
          ring
    linear_combination one' + two' - four

/-- **`eq:free-closing`**: at a closing column, `(B (c - T + h) - B h)` times the difference from
the reference column vanishes, given the closings of larger reach. -/
theorem free_closing_step (T0 : 0 < T) (Tb : T < b) (Tc : T ≠ c)
    (IH : ∀ T', T < T' → T' < b → T' ≠ c → Closed Bd b c T')
    (deriv0 : ∀ a d k, Bd.X a d = 0 → Bd.deriv a d k = 0) {h : ℕ} (h0 : 0 < h) (hb : h ≤ b)
    (h0b : c = 0 → h < b) (priv : (c : ZMod b) - T + h ≠ 0) {i : ℕ}
    (fit : i * b + c + b ≤ Bd.l) :
    (B ((c : ZMod b) - T + h) - B h)
      * (Bd.ent (((i * b + c : ℕ) : ℤ) - T) (i * b + c : ℕ) - Bd.ent ((c : ℤ) - T) c) = 0 := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (Bd.l : ZMod b) = c := L.span
  set J := i * b + c with hJ
  have Jz : (J : ZMod b) = c := by
    rw [hJ, Nat.cast_add, Nat.cast_mul, self, mul_zero, zero_add]
  have N4 : 4 * b ≤ Bd.l := by split_ifs at long <;> omega
  have cl : c + b + b ≤ Bd.l := by split_ifs at long <;> omega
  have nd : ∀ n : ℕ, (n : ZMod b) ≠ 0 → ¬b ∣ n := fun n ne d =>
    ne ((ZMod.natCast_eq_zero_iff n b).2 d)
  rcases Nat.eq_zero_or_pos i with i0 | ipos
  · rw [show J = c by rw [hJ, i0, zero_mul, zero_add], sub_self, mul_zero]
  have bJ : b ≤ i * b := Nat.le_mul_of_pos_left b ipos
  set I0 : ℤ := (c : ℤ) - T + h with hI0
  set I : ℤ := (J : ℤ) - T + h with hI
  have IJ : I = I0 + (i * b : ℕ) := by rw [hI, hI0, hJ]; push_cast; ring
  have I0z : (I0 : ZMod b) = c - T + h := by rw [hI0]; push_cast; ring
  have Iz : (I : ZMod b) = c - T + h := by
    rw [IJ, Int.cast_add, Int.cast_natCast, Nat.cast_mul, self, mul_zero, add_zero, I0z]
  have I0nz : (I0 : ZMod b) ≠ 0 := I0z.symm ▸ priv
  have Il : I ≤ Bd.l := by omega
  have Ipos : 0 < I := by omega
  obtain ⟨In, hIn⟩ : ∃ n : ℕ, (n : ℤ) = I := ⟨I.toNat, by omega⟩
  have eIn : I.toNat = In := by omega
  have Inz : (In : ZMod b) = c - T + h := by
    rw [← Iz, ← hIn, Int.cast_natCast]
  have Bc : B ((c : ZMod b) - h) = -B h := L.odd h
  have armh : Bd.arm 0 (Bd.l - h) = -B h := by
    have e : ((Bd.l - h : ℕ) : ZMod b) = c - h := by rw [Nat.cast_sub (by omega), lc]
    rw [L.diag (Bd.l - h) (by omega) (by omega) (fun c0 => nd _ (by
      rw [e, c0, Nat.cast_zero, zero_sub]
      intro q
      have z := (ZMod.natCast_eq_zero_iff h b).1 (neg_eq_zero.1 q)
      have := Nat.eq_zero_of_dvd_of_lt z (h0b c0)
      omega)), e, Bc]
  have armI : Bd.arm 0 In = B ((c : ZMod b) - T + h) := by
    rw [L.diag In (by omega) (by omega) (fun _ => nd _ (Inz.symm ▸ priv)), Inz]
  -- the reference start, when it is a position
  have ref : 0 < I0 → ∀ n : ℕ, (n : ℤ) = I0 →
      (n : ZMod b) = c - T + h ∧ Bd.arm 0 n = B ((c : ZMod b) - T + h) ∧ In = n + i * b := by
    intro p n hn
    have nz : (n : ZMod b) = c - T + h := by rw [← I0z, ← hn, Int.cast_natCast]
    refine ⟨nz, ?_, by omega⟩
    rw [L.diag n (by omega) (by omega) (fun _ => nd _ (nz.symm ▸ priv)), nz]
  have I0ne : I0 ≠ 0 := fun e => I0nz (by rw [e, Int.cast_zero])
  have neg : I0 < 0 → h < T ∧ c < T := fun p => by omega
  -- a private interval of reach `T`
  have shift : ∀ (s x y : ℤ) (k : ℕ), (s : ZMod b) ≠ 0 → (s : ZMod b) + T ≠ c → 0 < s + T →
      x = s + (k * b : ℕ) → y = x + T → x ≤ Bd.l → Bd.ent x y = Bd.ent s (s + T) := by
    intro s x y k s1 s2 pos ex ey start
    rw [ey, ex]
    exact ent_shift K L cb ih T0 Tb s1 s2 pos k (ex ▸ start)
  -- the grade `0`
  have zeroth : closeTerm Bd T h J 0 - closeTerm Bd T h c 0
      = (B ((c : ZMod b) - T + h) - B h)
        * (Bd.ent ((J : ℤ) - T) J - Bd.ent ((c : ℤ) - T) c) := by
    have two : -(Bd.arm 0 (Bd.l - J) + Bd.arm 0 (Bd.l - h)) * Bd.ent I ((J : ℤ) + h)
          + Bd.arm 0 (Bd.l - J) * Bd.ent ((h : ℤ) - T) h
        = -(Bd.arm 0 (Bd.l - c) + Bd.arm 0 (Bd.l - h)) * Bd.ent I0 ((c : ℤ) + h)
          + Bd.arm 0 (Bd.l - c) * Bd.ent ((h : ℤ) - T) h := by
      by_cases c0 : c = 0
      · have hlt := h0b c0
        have I0e : I0 = (h : ℤ) - T := by rw [hI0, c0]; push_cast; ring
        have hz : (((h : ℤ) - T : ℤ) : ZMod b) = c - T + h := by rw [← I0e, I0z]
        have s2 : (((h : ℤ) - T : ℤ) : ZMod b) + T ≠ c := by
          rw [hz, c0, Nat.cast_zero, zero_sub, neg_add_cancel_comm]
          exact zmod_ne_zero_of_lt h0 hlt
        have e1 : Bd.ent I ((J : ℤ) + h) = Bd.ent ((h : ℤ) - T) h := by
          rw [shift ((h : ℤ) - T) I ((J : ℤ) + h) i (hz.symm ▸ priv) s2 (by omega)
            (by rw [IJ, I0e]) (by rw [hI]; ring) Il, sub_add_cancel]
        have e2 : Bd.ent I0 ((c : ℤ) + h) = Bd.ent ((h : ℤ) - T) h := by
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
      · have z : B 0 + Bd.arm 0 (Bd.l - h) = 0 := by
          rw [armh, heq, self, add_neg_cancel]
        rw [z]
        ring
      have s2 : (I0 : ZMod b) + T ≠ c := by
        rw [I0z, show (c : ZMod b) - T + h + T = c + h by ring]
        intro q
        exact zmod_ne_zero_of_lt h0 hlt (by linear_combination q)
      have e : Bd.ent I ((J : ℤ) + h) = Bd.ent I0 ((c : ℤ) + h) := by
        rw [shift I0 I ((J : ℤ) + h) i I0nz s2 (by omega) IJ (by rw [hI]; ring) Il,
          show I0 + (T : ℤ) = (c : ℤ) + h by rw [hI0]; ring]
      rw [e]
    have four : Bd.arm 0 In * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T)
          = Bd.arm 0 I0.toNat * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T) ∧
        (Bd.arm 0 I0.toNat - B ((c : ZMod b) - T + h)) * Bd.ent ((c : ℤ) - T) c = 0 := by
      rcases lt_or_gt_of_ne I0ne with p | p
      · obtain ⟨p1, p2⟩ := neg p
        rw [ent_past (by omega : (Bd.l : ℤ) < (Bd.l : ℤ) - h + T),
          ent_neg (by omega : (c : ℤ) - T < 0)]
        exact ⟨by rw [mul_zero, mul_zero], mul_zero _⟩
      · obtain ⟨-, r2, -⟩ := ref p I0.toNat (by omega)
        rw [armI, r2, sub_self, zero_mul]
        exact ⟨rfl, rfl⟩
    unfold closeTerm
    simp only [Nat.cast_zero, sub_zero, add_zero]
    rw [← hI, ← hI0, eIn, armI]
    rw [armI] at four
    rw [armh] at two ⊢
    linear_combination two - four.1 - four.2
  -- `eq:ordered` at the two closings
  have expand : ∀ (n J' : ℕ), (n : ℤ) = (J' : ℤ) - T + h → n ≤ Bd.l → J' ≤ Bd.l →
      Bd.deriv n (Bd.l - J') (Bd.l - h)
        = ∑ u ∈ range (Bd.l + 1), closeTerm Bd T h J' u := by
    intro n J' e nl Jl
    have q : quadPart Bd.X n (Bd.l - J') (Bd.l - h) = 0 :=
      Bd.quadPart_eq_zero (by rw [L.zero]; omega)
    have o := Bd.ordered_armsZ (x := (J' : ℤ) - T) (T := T) (t := h) (I := n) (J := J')
      (U := Bd.l + 1) (by rw [L.zero]; push_cast; omega) (by ring) nl Jl h0 (by omega)
      (by rw [L.zero]; omega)
    rw [o, q, add_zero]
    refine sum_congr rfl fun u _ => ?_
    have en : ((J' : ℤ) - T + h).toNat = n := by omega
    unfold Board.armsZ closeTerm
    rw [L.zero, Nat.cast_zero, sub_zero, ← e, Int.toNat_natCast]
  have sums : ∑ u ∈ range (Bd.l + 1), closeTerm Bd T h J u
      = ∑ u ∈ range (Bd.l + 1), closeTerm Bd T h c u := by
    rw [← expand In J (by omega) (by omega) (by omega)]
    have xz : h < T → Bd.X In (Bd.l - J) = 0 := fun p =>
      Bd.reach _ _ (by rw [L.zero]; omega)
    rcases lt_or_gt_of_ne I0ne with p | p
    · obtain ⟨p1, p2⟩ := neg p
      rw [deriv0 _ _ _ (xz p1)]
      refine (sum_eq_zero fun u _ => ?_).symm
      unfold closeTerm
      rw [← hI0, ent_neg (by omega : (c : ℤ) - T - u < 0), ent_neg p,
        ent_neg (by omega : (h : ℤ) - T - u < 0),
        ent_past (by omega : (Bd.l : ℤ) < (Bd.l : ℤ) - h + T + u)]
      ring
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = I0 := ⟨I0.toNat, by omega⟩
    obtain ⟨nz, arm0n, hIn'⟩ := ref p n hn
    rw [← expand n c (by omega) (by omega) (by omega)]
    refine L.deriv _ _ _ _ _ ?_
    rcases lt_or_ge h T with q | q
    · rw [xz q, Bd.reach n (Bd.l - c) (by rw [L.zero]; omega)]
    have val : ∀ m J' : ℕ, (m : ℤ) = (J' : ℤ) - T + h → J' ≤ Bd.l →
        Bd.X m (Bd.l - J') = Bd.arm (h - T) m := by
      intro m J' e Jl
      unfold Board.arm armF
      rw [L.zero, ite_eq_left (by omega : m + 0 ≤ Bd.l + (h - T)),
        show Bd.l + (h - T) - 0 - m = Bd.l - J' by omega]
    rw [val In J (by omega) (by omega), val n c (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos (h - T) with v0 | v0
    · rw [v0, armI, arm0n]
    rw [hIn']
    exact arm_period L v0 (by omega) (by omega)
      (fun _ _ => nd _ (nz.symm ▸ priv)) i (by omega)
  have split : ∀ J' : ℕ, ∑ u ∈ range (Bd.l + 1), closeTerm Bd T h J' u
      = ∑ u ∈ range Bd.l, closeTerm Bd T h J' (u + 1) + closeTerm Bd T h J' 0 := fun J' =>
    sum_range_succ' _ _
  have higher : ∑ u ∈ range Bd.l, closeTerm Bd T h J (u + 1)
      = ∑ u ∈ range Bd.l, closeTerm Bd T h c (u + 1) := by
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    exact close_higher L K cb Z free ih long Tb Tc IH h0 hb h0b (by omega) priv fit (Nat.succ_pos u)
      (by omega)
  rw [split, split, higher] at sums
  have := add_left_cancel sums
  rw [← zeroth, this, sub_self]

/-- **The closing columns agree with the column `c`** at every reach `0 < T < b`, `T ≠ c`. -/
theorem free_closing (least : ∀ p, Periodic B p → p = 0)
    (deriv0 : ∀ a d k, Bd.X a d = 0 → Bd.deriv a d k = 0) :
    ∀ T, 0 < T → T < b → T ≠ c → Closed Bd b c T := by
  have key : ∀ d T, b - T = d → 0 < T → T < b → T ≠ c → Closed Bd b c T := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d IH =>
      intro T hd T0 Tb Tc i fit
      have b0 : 0 < b := by omega
      have : NeZero b := ⟨b0.ne'⟩
      have self : (b : ZMod b) = 0 := ZMod.natCast_self b
      have larger : ∀ T', T < T' → T' < b → T' ≠ c → Closed Bd b c T' :=
        fun T' lt T'b T'c => IH (b - T') (by omega) T' rfl (by omega) T'b T'c
      by_contra diff
      rw [← sub_eq_zero] at diff
      -- the cycle repeats at every residue met by an equation
      have step : ∀ h, 0 < h → h ≤ b → (c = 0 → h < b) → (c : ZMod b) - T + h ≠ 0 →
          B ((c : ZMod b) - T + h) = B h := by
        intro h h0 hb h0b priv
        have z := free_closing_step L K cb Z free ih long T0 Tb Tc larger deriv0 h0 hb h0b
          priv fit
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
      have most : ∀ z : ZMod b, z ≠ -p → (c = 0 → z ≠ 0) → B (p + z) - B z = 0 := by
        intro z z1 z2
        obtain ⟨h, h0, hb, hz⟩ : ∃ h : ℕ, 0 < h ∧ h ≤ b ∧ (h : ZMod b) = z := by
          rcases Nat.eq_zero_or_pos z.val with v | v
          · exact ⟨b, b0, le_rfl, by rw [self, (ZMod.val_eq_zero z).1 v]⟩
          · exact ⟨z.val, v, (ZMod.val_lt z).le, ZMod.natCast_zmod_val z⟩
        have h0b : c = 0 → h < b := fun c0 => by
          refine lt_of_le_of_ne hb fun e => z2 c0 ?_
          rw [← hz, e, self]
        have priv : p + h ≠ 0 := fun e => z1 (by rw [← hz]; linear_combination e)
        rw [← hz, step h h0 hb h0b priv, sub_self]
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
            exact most z n.2 fun _ => n.1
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
          exact most z z1 fun _ => z2
        · intro z
          by_cases z1 : z = -p
          swap
          · exact most z z1 fun e => absurd e c0
          have one : ∑ w ∈ ({-p} : Finset (ZMod b)), (B (p + w) - B w) = 0 := by
            rw [← total]
            refine sum_subset (subset_univ _) fun w _ n => ?_
            rw [mem_singleton] at n
            exact most w n fun e => absurd e c0
          rw [sum_singleton] at one
          rw [z1]
          exact one
      exact pne (least p fun z => by
        rw [add_comm]
        exact sub_eq_zero.1 (all z))
  exact fun T T0 Tb Tc => key (b - T) T rfl T0 Tb Tc

end

/-! ## On two words -/

variable {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- The derivative of a zero entry vanishes. -/
theorem board_deriv_zero (a d k : ℕ) (z : (h.board 0 hreach).X a d = 0) :
    (h.board 0 hreach).deriv a d k = 0 := by
  change SkewExistenceAyb.ent h.xM a d = 0 at z
  change ∑ n ∈ Finset.Ico 1 N, SkewExistenceAyb.ent (hankelInv N (wS h.left)) n k
    * dh n.toPNat' (SkewExistenceAyb.ent h.xM a d) = 0
  exact sum_eq_zero fun n _ => by rw [z, dh_zero, mul_zero]

/-- `ColumnsFree` when every `b` consecutive positions contain a cut of the first word. -/
theorem columnsFree_of_cuts
    (cuts : ∀ x, x + b ≤ N → ∃ k, x ≤ k ∧ k < x + b ∧ heightB F k = 1) :
    ColumnsFree (h.board 0 hreach) b c := by
  intro i r fit br
  change i * b + c + b ≤ N at fit
  rcases lt_or_ge (i * b + c) r with p | p
  · exact ent_neg (by omega)
  obtain ⟨k, k1, k2, kh⟩ := cuts (i * b + c - r) (by omega)
  rw [show ((i * b + c : ℕ) : ℤ) - r = ((i * b + c - r : ℕ) : ℤ) by omega]
  exact board_ent_cut kh (by omega) k1 (by omega) (by omega)

/-- **The free closings of `lem:two-cuts`**: under the hypotheses of the lemma, `LargeZero` and
`ColumnsFree`, the strict entry of reach `0 < T < b`, `T ≠ c`, at a closing column is that of the
column `c`. -/
theorem free_closing_of_reach
    (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (NL : b ∣ N - c) (cN : c ≤ N)
    (long : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N) (least : ∀ p, Periodic B p → p = 0)
    (bA : b ≤ A) (AN : A ≤ N - b) (bdA : b ∣ A) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutA : heightB F (A - 1) = 1) (cutC : heightB F C = 1)
    (Z : LargeZero (h.board 0 hreach) b c) (free : ColumnsFree (h.board 0 hreach) b c) :
    ∀ T, 0 < T → T < b → T ≠ c → Closed (h.board 0 hreach) b c T := by
  have b0 : 0 < b := by omega
  have K := boardCuts (h := h) (hreach := hreach) bA AN bdA bC CN bdC b0 cutA cutC
  have d := lower_differences_vanish_of_reach L cb NL cN long least bA AN bdA bC CN bdC cutA
    cutC Z
  exact free_closing L K cb Z free (fun T' _ T'b x => d T' T'b x) long least board_deriv_zero

/-- Above the remainder the free closing entries vanish. -/
theorem Closed.eq_zero {Bd : Board HField} (H : Closed Bd b c T) (cT : c < T) {i : ℕ}
    (fit : i * b + c + b ≤ Bd.l) :
    Bd.ent (((i * b + c : ℕ) : ℤ) - T) (i * b + c : ℕ) = 0 :=
  (H i fit).trans (ent_neg (by omega))

end SkewExistenceAyb.Boxes
