/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.TrueLifts

/-!
# Regular steps of `lem:original-stop`

On the classes off `q` in both exponents: the step `p` on the whole box, the step `L`, and the
period `B` with the separate action of the active shifts.

**Differs from the paper's route.**  The step `L` is obtained from the two probes `i₀`, `i₀ + L`
by differencing, in place of a character moved by `L`.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- The list `Z^t` on the classes of `ℤ/p` off `q` in both exponents, zero elsewhere. -/
def regW (X : ℕ → ℕ → K) (n a q p t : ℕ) (u : ZMod p) : K :=
  if ¬q ∣ u.val ∧ ¬q ∣ u.val + a + t then tabZ X n a t u.val else 0

/-- The positive representative in `(0, p]` of a class of `ℤ/p`. -/
def posRep (p : ℕ) (x : ZMod p) : ℕ := if x.val = 0 then p else x.val

/-- The coefficient sum of `eq:first-full` on the cycle `ℤ/p`. -/
def regE (X Y : ℕ → ℕ → K) (n a q p r : ℕ) (x u : ZMod p) : K :=
  ∑ z ∈ range (r + 1), tabC Y n z (posRep p x)
    * (regW X n a q p (r - z) u - regW X n a q p (r - z) (u + x + (z : ZMod p)))

namespace StopData

variable {X Y : ℕ → ℕ → K} {n e a H Q R q ℓ P h j0 : ℕ} {c : ZMod ℓ → K}
  [NeZero ℓ] [NeZero P]

/-- The step `p` of `Z^r` on the regular classes of the whole box. -/
theorem regular_full [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ} (hr : r ≤ R)
    {j : ℤ} (j0' : -(e : ℤ) ≤ j) (jr : j + a + r + (q * (ℓ * P) : ℕ) ≤ n + e) (off : ¬(q : ℤ) ∣ j)
    (off' : ¬(q : ℤ) ∣ j + a + r) :
    tabZ X n a r (j + (q * (ℓ * P) : ℕ)) = tabZ X n a r j := by
  obtain ⟨i0, iL, iq, idvd, isafe, inz⟩ := D.probe_facts
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have F := D.firstSteps
  have := D.a_le
  have := D.a_lt
  have := D.R_lt
  have := D.H_pos
  have := D.R_old
  have := D.a_le
  set p := q * (ℓ * P) with hp
  set i := probe q ℓ j0 with hi
  by_cases near : j + a + r + i + p ≤ n + e
  · exact F.regular_step r hr j j0' near off off'
  have qn : (q : ℤ) ∣ n := Int.natCast_dvd_natCast.2 D.q_n
  have qp : (q : ℤ) ∣ p := D.q_p
  set k : ℤ := n - a - r - j - p with hk
  have offk : ¬(q : ℤ) ∣ k := fun c1 => off' <| by
    have := dvd_sub (dvd_sub qn qp) c1
    rwa [show (n : ℤ) - p - k = j + a + r by rw [hk]; ring] at this
  have offk' : ¬(q : ℤ) ∣ k + a + r := fun c1 => off <| by
    have := dvd_sub (dvd_sub qn qp) c1
    rwa [show (n : ℤ) - p - (k + a + r) = j by rw [hk]; ring] at this
  have step := F.regular_step r hr k (by omega) (by omega) offk offk'
  have r1 := D.Z_reflect r k
  have r2 := D.Z_reflect r (k + p)
  rw [show (n : ℤ) - a - r - k = j + p by omega] at r1
  rw [show (n : ℤ) - a - r - (k + p) = j by omega] at r2
  rw [r1, r2, step]

/-- The regular classes are read on the cycle. -/
theorem regular_lift [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ} (hr : r ≤ R)
    {s : ℤ} (s0 : -(e : ℤ) ≤ s) (s1 : s + a + r ≤ n + e) (off : ¬(q : ℤ) ∣ s)
    (off' : ¬(q : ℤ) ∣ s + a + r) :
    tabZ X n a r s = regW X n a q (q * (ℓ * P)) r (s : ZMod (q * (ℓ * P))) := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.a_lt
  have := D.R_lt
  have := D.H_pos
  have qp : (q : ℤ) ∣ ((q * (ℓ * P) : ℕ) : ℤ) := D.q_p
  have : NeZero (q * (ℓ * P)) := ⟨p0.ne'⟩
  set p := q * (ℓ * P) with hp
  set u : ZMod p := (s : ZMod p) with hu
  have pZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast p0
  have dv : (p : ℤ) ∣ s - u.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  have uv := ZMod.val_lt u
  have qd : (q : ℤ) ∣ s - u.val := qp.trans dv
  have offu : ¬q ∣ u.val := fun c1 => off <| by
    have := dvd_add qd (Int.natCast_dvd_natCast.2 c1)
    rwa [sub_add_cancel] at this
  have offu' : ¬q ∣ u.val + a + r := fun c1 => off' <| by
    have := dvd_add qd (Int.natCast_dvd_natCast.2 c1)
    rwa [show s - u.val + ((u.val + a + r : ℕ) : ℤ) = s + a + r by push_cast; ring] at this
  rw [regW, ite_eq_left ⟨offu, offu'⟩]
  refine eq_of_step pZ (tabZ X n a r) (-(e : ℤ)) (n + e - a - r)
    (fun t => ¬(q : ℤ) ∣ t ∧ ¬(q : ℤ) ∣ t + a + r) (fun x y dv' => ?_) (fun t t0 t1 ht => ?_) s0
    (by omega) (by omega) (by omega) dv ⟨off, off'⟩
  · have h1 := qp.trans dv'
    refine and_congr (not_congr (dvd_iff_dvd_of_dvd_sub h1)) (not_congr (dvd_iff_dvd_of_dvd_sub ?_))
    rwa [show x + a + r - (y + a + r) = x - y by ring]
  · exact D.regular_full hr t0 (by rw [← hp]; omega) ht.1 ht.2

/-- The coefficient of a positive representative. -/
theorem posRep_facts (D : StopData X Y n e a H Q R q ℓ P h j0 c) (x : ZMod (q * (ℓ * P))) :
    0 < posRep (q * (ℓ * P)) x ∧ posRep (q * (ℓ * P)) x ≤ q * (ℓ * P) ∧
      (posRep (q * (ℓ * P)) x : ZMod (q * (ℓ * P))) = x := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have : NeZero (q * (ℓ * P)) := ⟨p0.ne'⟩
  have := ZMod.val_lt x
  unfold posRep
  split_ifs with h0
  · exact ⟨p0, le_rfl, by rw [ZMod.natCast_self, (ZMod.val_eq_zero x).1 h0]⟩
  · exact ⟨Nat.pos_of_ne_zero h0, by omega, ZMod.natCast_zmod_val x⟩

/-- At a regular class the cyclic sum of `eq:first-full` leaves the older terms of one site. -/
theorem regE_old [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ} (hr : r ≤ R)
    (x u : ZMod (q * (ℓ * P))) (qx : q ∣ posRep (q * (ℓ * P)) x) (ou : ¬q ∣ u.val)
    (ou' : ¬q ∣ u.val + a + r) :
    regE X Y n a q (q * (ℓ * P)) r x u
      + ∑ y ∈ range (H + a), tabX X n H y (posRep (q * (ℓ * P)) x)
        * (tabC Y n (H + a + r - y) u.val
          - tabC Y n (H + a + r - y) ((u.val : ℤ) + posRep (q * (ℓ * P)) x - H + y)) = 0 := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have : NeZero (q * (ℓ * P)) := ⟨p0.ne'⟩
  have := D.a_le
  have := D.a_lt
  have := D.R_lt
  have := D.H_pos
  have := D.H_le
  obtain ⟨i0, i1, ix⟩ := D.posRep_facts x
  have uv := ZMod.val_lt u
  set i := posRep (q * (ℓ * P)) x with hi
  set j : ℤ := (u.val : ℤ) with hj
  have qn : (q : ℤ) ∣ n := Int.natCast_dvd_natCast.2 D.q_n
  have qi : (q : ℤ) ∣ i := Int.natCast_dvd_natCast.2 qx
  have offj : ¬(q : ℤ) ∣ j := fun c1 => ou (Int.natCast_dvd_natCast.1 c1)
  set l : ℤ := n - (a + r) - i - j with hl
  have offl : ¬(q : ℤ) ∣ l := fun c1 => ou' <| Int.natCast_dvd_natCast.1 <| by
    have := dvd_sub (dvd_sub qn qi) c1
    rwa [show (n : ℤ) - i - l = ((u.val + a + r : ℕ) : ℤ) by rw [hl, hj]; push_cast; ring] at this
  have full := first_full_of_polarized D.X_skew D.Y_skew D.X_low D.Y_low D.pol (a := a) (r := r)
    (i := i) (j := j) (l := l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have zeroC : ∀ s : ℤ, ¬(q : ℤ) ∣ s → ∀ t : ℕ → K,
      ∑ z ∈ range (r + 1), tabC Y n z s * t z = 0 := fun s os t =>
    sum_eq_zero fun z hz => by
      have : tabC Y n z s = 0 := by_contra fun c1 =>
        os (D.C_support (by have := mem_range.1 hz; omega) c1).1
      rw [this, zero_mul]
  have sj : Safe q ℓ H j := D.safe_of_off offj
  have sl : Safe q ℓ H l := D.safe_of_off offl
  simp only [D.old_safe r sj, D.old_safe r sl, add_zero, zeroC j offj, zeroC l offl] at full
  rw [← full]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  have hzr := mem_range.1 hz
  by_cases hC : tabC Y n z i = 0
  · rw [hC, zero_mul, zero_mul]
  have q_z : q ∣ z := (D.C_support (by omega) hC).2
  have qz : (q : ℤ) ∣ z := Int.natCast_dvd_natCast.2 q_z
  have W1 : regW X n a q (q * (ℓ * P)) (r - z) u = tabZ X n a (r - z) j := by
    rw [regW, ite_eq_left ⟨ou, fun c1 => ou' <| by
      have := Nat.dvd_add c1 q_z
      rwa [show u.val + a + (r - z) + z = u.val + a + r by omega] at this⟩]
  have W2 : regW X n a q (q * (ℓ * P)) (r - z) (u + x + (z : ZMod (q * (ℓ * P))))
      = tabZ X n a (r - z) (j + i + z) := by
    have off1 : ¬(q : ℤ) ∣ j + i + z := fun c1 => offj <| by
      have := dvd_sub (dvd_sub c1 qz) qi
      rwa [show j + i + z - z - i = j by ring] at this
    have off2 : ¬(q : ℤ) ∣ j + i + z + a + (r - z : ℕ) := fun c1 => ou' <|
      Int.natCast_dvd_natCast.1 <| by
        have := dvd_sub c1 qi
        rwa [show j + i + z + a + ((r - z : ℕ) : ℤ) - i = ((u.val + a + r : ℕ) : ℤ) by
          rw [hj]; omega] at this
    rw [D.regular_lift (r := r - z) (by omega) (s := j + i + z) (by omega) (by omega) off1 off2]
    congr 1
    rw [Int.cast_add, Int.cast_add, hj, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ix]
  rw [W1, W2]

/-- **Regular steps of `lem:original-stop`**, the step `L` and the vanishing of the cyclic sum. -/
theorem regular_period [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) :
    ∀ r ≤ R, (∀ u : ZMod (q * (ℓ * P)), regW X n a q (q * (ℓ * P)) r (u + (q * ℓ : ℕ))
        = regW X n a q (q * (ℓ * P)) r u) ∧
      ∀ x u, regE X Y n a q (q * (ℓ * P)) r x u = 0 := by
  obtain ⟨i0, iL, iq, idvd, isafe, inz⟩ := D.probe_facts
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have : NeZero (q * (ℓ * P)) := ⟨p0.ne'⟩
  have := D.a_le
  have := D.a_lt
  have := D.R_lt
  have := D.R_old
  have := D.H_pos
  have := D.H_le
  have hq := D.q_pos
  have L0 : 0 < q * ℓ := Nat.mul_pos hq (NeZero.pos ℓ)
  set p := q * (ℓ * P) with hp
  set L := q * ℓ with hL
  set i := probe q ℓ j0 with hi
  have pPL : p = P * L := by rw [hp, hL]; ring
  have qLd : q ∣ L := hL ▸ dvd_mul_right q ℓ
  have qpd : q ∣ p := hp ▸ dvd_mul_right q _
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    -- regularity of a class is preserved by shifts on `q`
    have shiftq : ∀ (u : ZMod p) (d : ℕ), q ∣ d →
        (q ∣ (u + (d : ZMod p)).val ↔ q ∣ u.val) ∧
          (q ∣ (u + (d : ZMod p)).val + a + r ↔ q ∣ u.val + a + r) := by
      intro u d qd
      have key : q ∣ (u + (d : ZMod p)).val ↔ q ∣ u.val := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.dvd_mod_iff qpd,
          Nat.dvd_add_left ((Nat.dvd_mod_iff qpd).2 qd)]
      refine ⟨key, ?_⟩
      have m : (u + (d : ZMod p)).val ≡ u.val [MOD q] := by
        rw [ZMod.val_add, ZMod.val_natCast]
        have h1 : (u.val + d % p) % p ≡ u.val + d % p [MOD q] := (Nat.mod_modEq _ p).of_dvd qpd
        have h2 : d % p ≡ 0 [MOD q] :=
          Nat.modEq_zero_iff_dvd.2 ((Nat.dvd_mod_iff qpd).2 qd)
        simpa using h1.trans (h2.add_left u.val)
      exact ((m.add_right a).add_right r).dvd_iff dvd_rfl
    have irreg : ∀ u : ZMod p, ¬(¬q ∣ u.val ∧ ¬q ∣ u.val + a + r) → ∀ x : ZMod p,
        q ∣ posRep p x → regE X Y n a q p r x u = 0 := by
      intro u iu x qx
      refine sum_eq_zero fun z hz => ?_
      have hzr := mem_range.1 hz
      by_cases hC : tabC Y n z (posRep p x) = 0
      · rw [hC, zero_mul]
      have q_z : q ∣ z := (D.C_support (by omega) hC).2
      have qx' : q ∣ x.val := by
        unfold posRep at qx
        split_ifs at qx with h0
        · rw [h0]
          exact dvd_zero _
        · exact qx
      have ex : x + (z : ZMod p) = ((x.val + z : ℕ) : ZMod p) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      have W1 : regW X n a q p (r - z) u = 0 := by
        refine ite_eq_right fun c1 => iu ⟨c1.1, fun c2 => c1.2 ?_⟩
        refine (Nat.dvd_add_left q_z).1 ?_
        rwa [show u.val + a + (r - z) + z = u.val + a + r by omega]
      have W2 : regW X n a q p (r - z) (u + x + (z : ZMod p)) = 0 := by
        rw [add_assoc, ex]
        obtain ⟨s1, s2⟩ := shiftq u (x.val + z) (dvd_add qx' q_z)
        refine ite_eq_right fun c1 => iu ⟨fun c2 => c1.1 (s1.2 c2), fun c2 => c1.2 ?_⟩
        refine (Nat.dvd_add_left q_z).1 ?_
        rw [show (u + ((x.val + z : ℕ) : ZMod p)).val + a + (r - z) + z
          = (u + ((x.val + z : ℕ) : ZMod p)).val + a + r by omega]
        exact s2.2 c2
      rw [W1, W2, sub_self, mul_zero]
    have offx : ∀ x : ZMod p, ¬q ∣ posRep p x → ∀ u, regE X Y n a q p r x u = 0 := by
      intro x ox u
      refine sum_eq_zero fun z hz => ?_
      have : tabC Y n z (posRep p x) = 0 := by_contra fun c1 => ox <|
        Int.natCast_dvd_natCast.1 (D.C_support (by have := mem_range.1 hz; omega) c1).1
      rw [this, zero_mul]
    have lowL : ∀ z, 1 ≤ z → z ≤ r → q ∣ z → ∀ u : ZMod p,
        regW X n a q p (r - z) (u + (L : ZMod p)) = regW X n a q p (r - z) u := fun z z1 hz _ u =>
      (ih (r - z) (by omega) (by omega)).1 u
    -- the two probes
    set D0 : ZMod p → K := fun u => regW X n a q p r (u + (L : ZMod p)) - regW X n a q p r u
      with hD0
    have probeStep : ∀ d : ℕ, q ∣ d → 0 < d → d ≤ p → Safe q ℓ H d → tabC Y n 0 d ≠ 0 →
        ∀ u, D0 (u + (d : ZMod p)) = D0 u := by
      intro d qd d0 dp sd Cd u
      set x : ZMod p := (d : ZMod p) with hx
      have rx : posRep p x = d := by
        unfold posRep
        rw [hx, ZMod.val_natCast]
        rcases dp.lt_or_eq with lt | eq
        · rw [Nat.mod_eq_of_lt lt, ite_eq_right d0.ne']
        · rw [eq, Nat.mod_self, ite_eq_left rfl]
      have zero : ∀ u, regE X Y n a q p r x u = 0 := by
        intro u
        by_cases reg : ¬q ∣ u.val ∧ ¬q ∣ u.val + a + r
        · have := D.regE_old hr x u (by rw [rx]; exact qd) reg.1 reg.2
          rw [rx, D.old_safe r sd, add_zero] at this
          exact this
        · exact irreg u reg x (by rw [rx]; exact qd)
      have diff := congrArg₂ (· - ·) (zero (u + (L : ZMod p))) (zero u)
      simp only [sub_zero] at diff
      unfold regE at diff
      rw [← sum_sub_distrib, sum_eq_single 0, rx] at diff
      · simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at diff
        have : tabC Y n 0 d * (D0 u - D0 (u + x)) = 0 := by
          simp only [hD0]
          rw [show u + x + (L : ZMod p) = u + (L : ZMod p) + x by ring]
          linear_combination diff
        exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left Cd)).symm
      · intro z hz hz0
        have hzr := mem_range.1 hz
        rw [rx]
        by_cases hC : tabC Y n z d = 0
        · rw [hC, zero_mul, zero_mul, sub_zero]
        have q_z : q ∣ z := (D.C_support (by omega) hC).2
        have z1 : 1 ≤ z := by omega
        rw [show u + (L : ZMod p) + x + (z : ZMod p) = u + x + (z : ZMod p) + (L : ZMod p) by
          ring, lowL z z1 (by omega) q_z u, lowL z z1 (by omega) q_z (u + x + z), sub_self]
      · intro h1
        exact absurd (mem_range.2 (by omega)) h1
    have Lstep : ∀ u, D0 u = 0 := by
      have qi : (q : ℤ) ∣ i := Int.natCast_dvd_natCast.2 idvd
      have Ci : tabC Y n 0 i ≠ 0 := D.firstSteps.lead
      have h1 := probeStep i idvd i0 (iL.trans (by omega)) isafe Ci
      -- the second probe, `L` further on
      set d2 : ℕ := if i + L ≤ p then i + L else i + L - p with hd2
      have d2x : (d2 : ZMod p) = (i : ZMod p) + (L : ZMod p) := by
        rw [hd2]
        split_ifs with c1
        · rw [Nat.cast_add]
        · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, sub_zero]
      have d2dv : q ∣ d2 := by
        rw [hd2]
        split_ifs
        · exact dvd_add idvd qLd
        · exact Nat.dvd_sub (dvd_add idvd qLd) qpd
      have d20 : 0 < d2 := by
        rw [hd2]
        split_ifs <;> omega
      have d2p : d2 ≤ p := by
        rw [hd2]
        split_ifs <;> omega
      have dvd2 : ((L : ℕ) : ℤ) ∣ (d2 : ℤ) - i := by
        have Lpz : (L : ℤ) ∣ (p : ℤ) := D.L_p
        rw [hd2]
        split_ifs with c1
        · rw [Nat.cast_add, add_sub_cancel_left]
        · rw [Nat.cast_sub (by omega), Nat.cast_add,
            show (i : ℤ) + L - p - i = L - p by ring]
          exact dvd_sub dvd_rfl Lpz
      have sd2 : Safe q ℓ H d2 := by
        intro c1
        apply isafe
        have := dvd_sub c1 dvd2
        rwa [show (d2 : ℤ) - H - (d2 - i) = i - H by ring] at this
      have C2 : tabC Y n 0 d2 ≠ 0 := by
        have qd2 : (q : ℤ) ∣ d2 := Int.natCast_dvd_natCast.2 d2dv
        have lead : ∀ d : ℕ, q ∣ d → 0 < d → d ≤ p → Safe q ℓ H d →
            tabC Y n 0 d = c (((d : ℤ) / q : ℤ) : ZMod ℓ) := fun d qd d0 dp =>
          fun sd => D.leading d (by omega) (by omega) (by omega) (Int.natCast_dvd_natCast.2 qd)
            (Or.inl sd)
        rw [lead d2 d2dv d20 d2p sd2]
        rw [lead i idvd i0 (iL.trans (by omega)) isafe] at Ci
        have e1 : (((d2 : ℤ) / q : ℤ) : ZMod ℓ) = (((i : ℤ) / q : ℤ) : ZMod ℓ) := by
          obtain ⟨t, ht⟩ := dvd2
          have e2 : (d2 : ℤ) = i + q * (ℓ * t) := by
            have : (d2 : ℤ) = i + (L : ℤ) * t := by omega
            rw [this, hL]
            push_cast
            ring
          rw [e2, Int.add_mul_ediv_left _ _ (by exact_mod_cast hq.ne'), Int.cast_add,
            Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
        rwa [e1]
      have h2 := probeStep d2 d2dv d20 d2p sd2 C2
      -- the step `L` of the difference, and its vanishing on an orbit
      have per : ∀ v, D0 (v + (L : ZMod p)) = D0 v := by
        intro v
        have e1 := h2 (v - (i : ZMod p))
        have e2 := h1 (v - (i : ZMod p))
        rw [d2x, show v - (i : ZMod p) + ((i : ZMod p) + (L : ZMod p)) = v + (L : ZMod p) by
          ring] at e1
        rw [sub_add_cancel] at e2
        rw [e1, e2]
      intro u
      have orbit : ∀ k : ℕ, D0 (u + (k : ZMod p) * (L : ZMod p)) = D0 u := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, per, ih]
      have tele : ∑ k ∈ range P, D0 (u + (k : ZMod p) * (L : ZMod p)) = 0 := by
        have := sum_range_sub (fun k : ℕ => regW X n a q p r (u + (k : ZMod p) * (L : ZMod p))) P
        have e0 : (P : ZMod p) * (L : ZMod p) = 0 := by
          rw [← Nat.cast_mul, ← pPL, ZMod.natCast_self]
        rw [e0, Nat.cast_zero, zero_mul, sub_self] at this
        rw [← this]
        refine sum_congr rfl fun k _ => ?_
        simp only [hD0]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      rw [sum_congr rfl fun k _ => orbit k, sum_const, card_range, nsmul_eq_mul] at tele
      exact (mul_eq_zero.1 tele).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne P))
    have Lper : ∀ u : ZMod p, regW X n a q p r (u + (L : ZMod p)) = regW X n a q p r u :=
      fun u => sub_eq_zero.1 (Lstep u)
    refine ⟨Lper, fun x u => ?_⟩
    by_cases qx : q ∣ posRep p x
    swap
    · exact offx x qx u
    -- the cyclic sum is `L`-periodic and its sum over an orbit vanishes
    have Eper : ∀ v, regE X Y n a q p r x (v + (L : ZMod p)) = regE X Y n a q p r x v := by
      intro v
      refine sum_congr rfl fun z hz => ?_
      have hzr := mem_range.1 hz
      by_cases hC : tabC Y n z (posRep p x) = 0
      · rw [hC, zero_mul, zero_mul]
      have q_z : q ∣ z := (D.C_support (by omega) hC).2
      have per : ∀ w, regW X n a q p (r - z) (w + (L : ZMod p)) = regW X n a q p (r - z) w := by
        intro w
        rcases Nat.eq_zero_or_pos z with rfl | z0
        · exact Lper w
        · exact lowL z z0 (by omega) q_z w
      rw [per, show v + (L : ZMod p) + x + (z : ZMod p) = v + x + (z : ZMod p) + (L : ZMod p) by
        ring, per]
    by_cases reg : ¬q ∣ u.val ∧ ¬q ∣ u.val + a + r
    swap
    · exact irreg u reg x qx
    obtain ⟨ix0, ix1, ixx⟩ := D.posRep_facts x
    set iv := posRep p x with hiv
    set j1 := u.val % L with hj1
    have j1L : j1 < L := Nat.mod_lt _ L0
    have oj1 : ¬q ∣ j1 := fun c1 => reg.1 ((Nat.dvd_mod_iff qLd).1 c1)
    have oj1' : ¬q ∣ j1 + a + r := fun c1 => reg.2 <| by
      have m : j1 ≡ u.val [MOD q] := (Nat.mod_modEq _ L).of_dvd qLd
      exact (((m.add_right a).add_right r).dvd_iff dvd_rfl).1 c1
    have small : ∀ k < P, j1 + k * L < p := by
      intro k hk
      have := Nat.mul_le_mul_right L (show k + 1 ≤ P by omega)
      rw [add_mul, one_mul] at this
      omega
    have val : ∀ k < P, ((j1 + k * L : ℕ) : ZMod p).val = j1 + k * L := fun k hk =>
      ZMod.val_cast_of_lt (small k hk)
    -- the values on the orbit
    have orbit : ∀ k : ℕ, regE X Y n a q p r x ((j1 + k * L : ℕ) : ZMod p)
        = regE X Y n a q p r x u := by
      have step : ∀ (v : ZMod p) (k : ℕ),
          regE X Y n a q p r x (v + (k : ZMod p) * (L : ZMod p)) = regE X Y n a q p r x v := by
        intro v k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Eper, ih]
      intro k
      have eu : u = (j1 : ZMod p) + ((u.val / L : ℕ) : ZMod p) * (L : ZMod p) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, mul_comm, hj1, Nat.mod_add_div,
          ZMod.natCast_zmod_val]
      rw [Nat.cast_add, Nat.cast_mul, step]
      conv_rhs => rw [eu, step]
    -- each value is an older sum
    have each : ∀ k ∈ range P, regE X Y n a q p r x u
        + ∑ y ∈ range (H + a), tabX X n H y iv
          * (tabC Y n (H + a + r - y) ((j1 + k * L : ℕ) : ℤ)
            - tabC Y n (H + a + r - y) (((j1 + k * L : ℕ) : ℤ) + iv - H + y)) = 0 := by
      intro k hk
      have hk' := mem_range.1 hk
      have qk : q ∣ k * L := qLd.mul_left k
      have o1 : ¬q ∣ ((j1 + k * L : ℕ) : ZMod p).val := by
        rw [val k hk']
        exact fun c1 => oj1 ((Nat.dvd_add_left qk).1 c1)
      have o2 : ¬q ∣ ((j1 + k * L : ℕ) : ZMod p).val + a + r := by
        rw [val k hk']
        exact fun c1 => oj1' ((Nat.dvd_add_left qk).1 (by
          rwa [show j1 + a + r + k * L = j1 + k * L + a + r by omega]))
      have := D.regE_old hr x ((j1 + k * L : ℕ) : ZMod p) qx o1 o2
      rw [← hiv, val k hk', orbit k] at this
      exact this
    -- the older sums have zero sum over the orbit
    have rest : ∑ k ∈ range P, ∑ y ∈ range (H + a), tabX X n H y iv
        * (tabC Y n (H + a + r - y) ((j1 + k * L : ℕ) : ℤ)
          - tabC Y n (H + a + r - y) (((j1 + k * L : ℕ) : ℤ) + iv - H + y)) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun y hy => ?_
      have hy' := mem_range.1 hy
      by_cases hX : tabX X n H y iv = 0
      · exact sum_eq_zero fun k _ => by rw [hX, zero_mul]
      have us := D.old_leg_safe hy' hX
      obtain ⟨Ly, sh⟩ := D.old_leg hy' hX us
      rw [← hL] at Ly
      have y0 : y ≠ 0 := by
        rintro rfl
        apply hX
        unfold tabX zent
        split_ifs with c1
        swap
        · rfl
        obtain ⟨c1, c2⟩ := c1
        have lt : (((iv : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - H).toNat < Q := by omega
        have := D.col_low _ lt
        rwa [show n - H - (((iv : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - H).toNat
          = ((n : ℤ) - (iv : ℕ)).toNat by omega] at this
      have yL : L ≤ y := Nat.le_of_dvd (by omega) Ly
      have Ls : ((L : ℕ) : ℤ) ∣ (iv : ℤ) - H + y :=
        dvd_add (not_not.1 us) (Int.natCast_dvd_natCast.2 Ly)
      obtain ⟨d, hd⟩ := Ls
      obtain ⟨d, rfl⟩ : ∃ d' : ℕ, (d' : ℤ) = d := by
        refine ⟨d.toNat, Int.toNat_of_nonneg ?_⟩
        have pos : (0 : ℤ) < ((L : ℕ) : ℤ) := by exact_mod_cast L0
        exact nonneg_of_mul_nonneg_right (hd ▸ sh) pos
      set w := H + a + r - y with hw
      have wlt : w < H + a := by omega
      have w1 : 1 ≤ w := by omega
      have qH : q ∣ H := Int.natCast_dvd_natCast.1 D.q_H
      have qy : q ∣ y := qLd.trans Ly
      set f : ℕ → K := fun k => tabC Y n w ((j1 + k % P * L : ℕ) : ℤ) with hf
      have fper : ∀ k, f (k + P) = f k := fun k => by simp only [hf, Nat.add_mod_right]
      have first : ∀ k < P, tabC Y n w ((j1 + k * L : ℕ) : ℤ) = f k := fun k hk => by
        simp only [hf, Nat.mod_eq_of_lt hk]
      have second : ∀ k < P, tabC Y n w (((j1 + k * L : ℕ) : ℤ) + iv - H + y) = f (k + d) := by
        intro k hk
        have e1 : ((j1 + k * L : ℕ) : ℤ) + iv - H + y = ((j1 + (k + d) * L : ℕ) : ℤ) := by
          have e2 : ((j1 + (k + d) * L : ℕ) : ℤ)
              = ((j1 + k * L : ℕ) : ℤ) + ((L : ℕ) : ℤ) * d := by push_cast; ring
          rw [e2, ← hd]
          ring
        rw [e1]
        have s1 := small k hk
        have s2 := small ((k + d) % P) (Nat.mod_lt _ (NeZero.pos P))
        have o3 : ¬q ∣ j1 + (k + d) * L := fun c1 => oj1 ((Nat.dvd_add_left (qLd.mul_left _)).1 c1)
        have fit : j1 + (k + d) * L + w ≤ n + e := by
          have key : ((j1 + (k + d) * L + w : ℕ) : ℤ) ≤ ((n + e : ℕ) : ℤ) := by
            rw [Nat.cast_add (j1 + (k + d) * L), ← e1]
            omega
          exact_mod_cast key
        have dv : ((q * (ℓ * P) : ℕ) : ℤ)
            ∣ ((j1 + (k + d) * L : ℕ) : ℤ) - ((j1 + (k + d) % P * L : ℕ) : ℤ) := by
          rw [← hp]
          refine ⟨((k + d) / P : ℕ), ?_⟩
          have e3 : (k + d) * L = (k + d) % P * L + (k + d) / P * p := by
            conv_lhs => rw [← Nat.mod_add_div (k + d) P]
            rw [pPL]
            ring
          rw [e3]
          push_cast
          ring
        refine D.C_congr w1 wlt (by omega) (by exact_mod_cast fit) (by omega) ?_ dv ?_ ?_
        · have : j1 + (k + d) % P * L + w ≤ n + e := by omega
          exact_mod_cast this
        · exact D.safe_of_off fun c1 => o3 (Int.natCast_dvd_natCast.1 c1)
        · rw [← hL]
          intro c1
          apply oj1'
          have h1 := (Int.natCast_dvd_natCast.2 qLd).trans c1
          rw [← Nat.cast_add, Int.natCast_dvd_natCast] at h1
          refine (Nat.dvd_add_left (dvd_add qH (qLd.mul_left (k + d)))).1 ?_
          have qy' : q ∣ y := qy
          refine (Nat.dvd_sub_iff_left (show y ≤ j1 + a + r + (H + (k + d) * L) by omega) qy').1 ?_
          rwa [show j1 + a + r + (H + (k + d) * L) - y = w + (j1 + (k + d) * L) by omega]
      rw [← mul_sum, sum_sub_distrib, sum_congr rfl fun k hk => first k (mem_range.1 hk),
        sum_congr rfl fun k hk => second k (mem_range.1 hk), sum_range_shift fper d, sub_self,
        mul_zero]
    have total := sum_eq_zero each
    rw [sum_add_distrib, rest, add_zero, sum_const, card_range, nsmul_eq_mul] at total
    exact (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne P))

/-- **Regular steps of `lem:original-stop`**: every active shift of a cost `z` acts on the regular
classes of the partners `w` with `z + w ≤ R` in the progression. -/
theorem regular_shift [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {z w : ℕ}
    (hz : z + w ≤ R) (x : ZMod (q * (ℓ * P))) (hC : tabC Y n z (posRep (q * (ℓ * P)) x) ≠ 0)
    (u : ZMod (q * (ℓ * P))) :
    regW X n a q (q * (ℓ * P)) w (u + (x + (z : ZMod (q * (ℓ * P)))))
      = regW X n a q (q * (ℓ * P)) w u := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have : NeZero (q * (ℓ * P)) := ⟨p0.ne'⟩
  have hq := D.q_pos
  have E := D.regular_period
  obtain ⟨v, hv⟩ : q ∣ z := (D.C_support (by omega) hC).2
  set r0 := w % q with hr0
  set m := w / q with hm
  have split : r0 + m * q = w := by rw [hr0, hm, mul_comm]; exact Nat.mod_add_div w q
  have r0q : r0 < q := Nat.mod_lt _ hq
  set T := v + m with hT
  have top : r0 + T * q = z + w := by
    rw [hT, add_mul, hv, mul_comm v q]
    omega
  set cf : ℕ → K := fun k => tabC Y n (k * q) (posRep (q * (ℓ * P)) x) with hcf
  set sf : ℕ → ZMod (q * (ℓ * P)) := fun k => x + ((k * q : ℕ) : ZMod (q * (ℓ * P))) with hsf
  set F : ℕ → ZMod (q * (ℓ * P)) → K := fun k => regW X n a q (q * (ℓ * P)) (r0 + k * q) with hF
  have eqn : ∀ t ≤ T, ∃ β : K, ∀ y : ZMod (q * (ℓ * P)),
      ∑ pr ∈ antidiagonal t, cf pr.1 * (F pr.2 (y + sf pr.1) - F pr.2 y) = β := by
    intro t ht
    refine ⟨0, fun y => ?_⟩
    have htq := Nat.mul_le_mul_right q ht
    have zero := (E (r0 + t * q) (by omega)).2 x y
    have re : regE X Y n a q (q * (ℓ * P)) (r0 + t * q) x y
        = ∑ k ∈ range (t + 1), cf k * (F (t - k) y - F (t - k) (y + sf k)) := by
      unfold regE
      symm
      refine sum_of_injOn (fun k => k * q) (fun s _ s' _ e1 => Nat.eq_of_mul_eq_mul_right hq e1)
        (fun k hk => ?_) (fun s hs hs' => ?_) (fun k hk => ?_)
      · have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
        have := Nat.mul_le_mul_right q hk'
        exact mem_range.2 (show k * q < r0 + t * q + 1 by omega)
      · have hsr := mem_range.1 hs
        have : tabC Y n s (posRep (q * (ℓ * P)) x) = 0 := by
          by_contra c1
          obtain ⟨k, rfl⟩ := (D.C_support (by omega) c1).2
          refine hs' ⟨k, mem_range.2 ?_, mul_comm k q⟩
          by_contra hk
          have h1 : (t + 1) * q ≤ q * k := by
            rw [mul_comm q k]
            exact Nat.mul_le_mul_right q (by omega)
          rw [Nat.add_mul, one_mul] at h1
          omega
        rw [this, zero_mul]
      · have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
        have e1 : r0 + (t - k) * q = r0 + t * q - k * q := by
          have := Nat.mul_le_mul_right q hk'
          rw [Nat.sub_mul]
          omega
        simp only [hcf, hF, hsf, e1, add_assoc]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← neg_eq_zero, ← sum_neg_distrib, ← zero,
      re]
    exact sum_congr rfl fun k _ => by ring
  have fin := mul_diff_eq_zero cf sf F T eqn (a := v) (b := m) le_rfl u
  have ev : v * q = z := by rw [hv, mul_comm]
  have c0 : cf v ≠ 0 := by simpa only [hcf, ev] using hC
  have h1 := sub_eq_zero.1 ((mul_eq_zero.1 fin).resolve_left c0)
  simpa only [hF, hsf, ev, split] using h1

end StopData

end SkewExistenceAyb.OriginalStop
