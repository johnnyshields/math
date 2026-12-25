/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Main
import SkewExistenceAyb.Periods.Increments

/-!
# Support before counting in `lem:original-stop`

At a cost `e < r` with the grid of `Y'` known through `r - 1`, one zero of `C^r` in every nonzero
class modulo the trial divisor `d` gives the `d`-grid at the cost `r`.  The lag of `Y'` gives the
zeros except on the rows `K + x` with `K - d + x < r - e`, `K` the lag.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- A least-period profile `P` odd about `-a/2` moves by every `t ≠ 0` at some class other than
`0` and `-a - t`. -/
theorem exists_moving {d : ℕ} [NeZero d] [CharZero K] {P : ZMod d → K} {a t : ZMod d}
    (odd : ∀ x, P (-a - x) = -P x) (least : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (t0 : t ≠ 0) : ∃ v, v ≠ 0 ∧ v ≠ -a - t ∧ P (v + t) ≠ P v := by
  by_contra none
  push Not at none
  refine t0 (least t (forall_increment_eq_zero (u := 0) (v := -a - t) (fun w hw => ?_) none ?_))
  · rw [← two_mul] at hw
    exact (mul_eq_zero.1 hw).resolve_left two_ne_zero
  · rw [zero_add, show -a - t + t = -a - 0 by ring, odd, odd]
    ring

namespace StopData

variable {X Y : ℕ → ℕ → K} {n e a H Q r d ℓ N h j0 : ℕ} {c : ZMod ℓ → K}
  [NeZero ℓ] [NeZero N]

/-- **Support before counting.**  Let the data hold with the grid of `Y'` on `d` through `r - 1`,
`e < r`, let `Z^0` be read off the profile `P` of least period `d` on the private positions, let
`C^r` have the step `p`, and let `C^r` vanish somewhere in every nonzero class modulo `d`.  Then
`C^r` is supported on the `d`-grid. -/
theorem support [CharZero K] [NeZero d]
    (D : StopData X Y n e a H Q (r - 1) d ℓ N h j0 c) (er : e < r) (rL : r < d * ℓ)
    (rH : r < H + a) (P : ZMod d → K) (odd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (least : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n → (¬(d : ℤ) ∣ s ∨ ¬(d : ℤ) ∣ s + a) →
      tabZ X n a 0 s = P s)
    (periodC : ∀ s : ℤ, -(e : ℤ) ≤ s → s + (d * (ℓ * N) : ℕ) + r ≤ n + e →
      tabC Y n r (s + (d * (ℓ * N) : ℕ)) = tabC Y n r s)
    (zeros : ∀ x : ZMod d, x ≠ 0 → ∃ s : ℤ, -(e : ℤ) ≤ s ∧ s + r ≤ n + e ∧ (s : ZMod d) = x ∧
      tabC Y n r s = 0) :
    ∀ s : ℤ, -(e : ℤ) ≤ s → s + r ≤ n + e → tabC Y n r s ≠ 0 → (d : ℤ) ∣ s ∧ d ∣ r := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.a_lt
  have := D.e_lt
  have := D.e_lt_L
  have := D.H_pos
  have := D.H_le
  have r0 : 0 < r := by omega
  have hd := D.q_pos
  set p := d * (ℓ * N) with hp
  set M := ℓ * N with hM
  have pdM : p = d * M := hp
  have M0 : 0 < M := Nat.mul_pos (NeZero.pos ℓ) (NeZero.pos N)
  have pZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast p0
  have dp : (d : ℤ) ∣ (p : ℤ) := D.q_p
  have dn : (d : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.2 D.q_n
  have dH : (d : ℤ) ∣ (H : ℤ) := D.q_H
  -- the list `C^r` read at the positive representatives
  set rep : ℤ → ℤ := fun s => (s - 1) % (p : ℤ) + 1 with hrep
  have rep_bounds : ∀ s, 0 < rep s ∧ rep s ≤ p := fun s => by
    have h1 := Int.emod_nonneg (s - 1) pZ.ne'
    have h2 := Int.emod_lt_of_pos (s - 1) pZ
    simp only [hrep]
    omega
  have rep_dv : ∀ s, (p : ℤ) ∣ s - rep s := fun s => by
    have := Int.dvd_self_sub_emod (x := s - 1) (m := (p : ℤ))
    simp only [hrep]
    rwa [show s - ((s - 1) % (p : ℤ) + 1) = s - 1 - (s - 1) % (p : ℤ) by ring]
  set G : ℤ → K := fun s => tabC Y n r (rep s) with hG
  have Gper : ∀ s t : ℤ, (p : ℤ) ∣ s - t → G s = G t := fun s t dv => by
    have : rep s = rep t := by
      simp only [hrep]
      have : (s - 1) % (p : ℤ) = (t - 1) % (p : ℤ) :=
        Int.ModEq.eq (Int.modEq_iff_dvd.2 (by
          rw [show t - 1 - (s - 1) = -(s - t) by ring]
          exact dv.neg_right))
      rw [this]
    simp only [hG, this]
  have CG : ∀ s : ℤ, -(e : ℤ) ≤ s → s + r ≤ n + e → tabC Y n r s = G s := fun s s0 s1 => by
    obtain ⟨b1, b2⟩ := rep_bounds s
    refine eq_of_step pZ (tabC Y n r) (-(e : ℤ)) (n + e - r) (fun _ => True) (fun _ _ _ => Iff.rfl)
      (fun t t0 t1 _ => periodC t t0 (by omega)) s0 (by omega) (by omega) (by omega) (rep_dv s)
      trivial
  -- reflection
  have Grefl : ∀ s, G s = -G (n - r - s) := fun s => by
    obtain ⟨b1, b2⟩ := rep_bounds s
    have h1 : G s = tabC Y n r (rep s) := rfl
    rw [h1, D.C_reflect r (rep s), CG (n - r - rep s) (by omega) (by omega)]
    congr 1
    refine Gper _ _ ?_
    rw [show (n : ℤ) - r - rep s - (n - r - s) = s - rep s by ring]
    exact rep_dv s
  have dcast : ∀ s : ℤ, (s : ZMod d) = 0 ↔ (d : ℤ) ∣ s := fun s =>
    ZMod.intCast_zmod_eq_zero_iff_dvd s d
  have Zpriv : ∀ s : ℤ, 0 < s + a → s < n → ¬(d : ℤ) ∣ s →
      tabZ X n a 0 s = P s := fun s s0 s1 os => profile s s0 s1 (Or.inl os)
  have Pp : ∀ s t : ℤ, (d : ℤ) ∣ s - t → P s = P t := fun s t dv => by
    have : (s : ZMod d) = (t : ZMod d) := by
      rw [← sub_eq_zero, ← Int.cast_sub, dcast]
      exact dv
    rw [this]
  -- the vanishing of the other costs off the grid
  have Czero : ∀ z < r, ∀ s : ℤ, ¬(d : ℤ) ∣ s → tabC Y n z s = 0 := fun z hz s os =>
    by_contra fun c1 => os (D.C_support (by omega) c1).1
  -- `eq:first-full` at three sites
  have full := fun (u v w : ℤ) (u0 : -(e : ℤ) ≤ u) (u1 : u ≤ n) (v0 : -(e : ℤ) ≤ v) (v1 : v ≤ n)
      (w0 : -(e : ℤ) ≤ w) (w1 : w ≤ n) (sum : u + v + w = n - (a + r)) =>
    first_full_of_polarized D.X_skew D.Y_skew D.X_low D.Y_low D.pol (a := a) (r := r)
      (i := u) (j := v) (l := w) u0 u1 v0 v1 w0 w1 sum
  -- a term with its first two sites off the grid
  have offNew : ∀ u v : ℤ, ¬(d : ℤ) ∣ u →
      ∑ z ∈ range (r + 1), tabC Y n z u * (tabZ X n a (r - z) v - tabZ X n a (r - z) (v + u + z))
        = tabC Y n r u * (tabZ X n a 0 v - tabZ X n a 0 (v + u + r)) := by
    intro u v ou
    rw [sum_eq_single r, Nat.sub_self]
    · intro z hz zr
      have := mem_range.1 hz
      rw [Czero z (by omega) u ou, zero_mul]
    · intro h1
      exact absurd (mem_range.2 (by omega)) h1
  have Z0r : ∀ k : ℤ, tabZ X n a 0 (n - a - k) = -tabZ X n a 0 k := fun k => by
    have := D.Z_reflect 0 k
    rwa [Nat.cast_zero, sub_zero] at this
  -- **constancy on the regular classes**
  have three : ∀ u v w : ℤ, ¬(d : ℤ) ∣ u → ¬(d : ℤ) ∣ v → ¬(d : ℤ) ∣ w →
      (p : ℤ) ∣ n - a - r - u - v - w →
      G u * (P v + P w) + G v * (P w + P u) + G w * (P u + P v) = 0 := by
    intro u v w ou ov ow dv
    obtain ⟨i0, i1⟩ := rep_bounds u
    obtain ⟨j0', j1⟩ := rep_bounds v
    set i := rep u with hi
    set j := rep v with hj
    set l : ℤ := n - (a + r) - i - j with hl
    have oi : ¬(d : ℤ) ∣ i := fun c1 => ou (by
      have := dvd_add (dp.trans (rep_dv u)) c1
      rwa [sub_add_cancel] at this)
    have oj : ¬(d : ℤ) ∣ j := fun c1 => ov (by
      have := dvd_add (dp.trans (rep_dv v)) c1
      rwa [sub_add_cancel] at this)
    have lw : (p : ℤ) ∣ w - l := by
      have h1 := dvd_add (dvd_add dv (rep_dv u)) (rep_dv v)
      rw [← hi, ← hj] at h1
      rw [show w - l = -((n : ℤ) - a - r - u - v - w + (u - i) + (v - j)) by rw [hl]; ring]
      exact h1.neg_right
    have ol : ¬(d : ℤ) ∣ l := fun c1 => ow (by
      have := dvd_add (dp.trans lw) c1
      rwa [sub_add_cancel] at this)
    have l0 : -(e : ℤ) ≤ l := by omega
    have l1 : l < n := by omega
    have eq := full i j l (by omega) (by omega) (by omega) (by omega) l0 l1.le (by omega)
    simp only [D.old_safe r (D.safe_of_off oi), D.old_safe r (D.safe_of_off oj),
      D.old_safe r (D.safe_of_off ol), add_zero] at eq
    rw [offNew i j oi, offNew j l oj, offNew l i ol] at eq
    have r1 := Z0r l
    have r2 := Z0r i
    have r3 := Z0r j
    rw [show (n : ℤ) - a - l = j + i + r by omega] at r1
    rw [show (n : ℤ) - a - i = l + j + r by omega] at r2
    rw [show (n : ℤ) - a - j = i + l + r by omega] at r3
    rw [r1, r2, r3, Zpriv i (by omega) (by omega) oi, Zpriv j (by omega) (by omega) oj,
      Zpriv l (by omega) l1 ol] at eq
    have Gi : tabC Y n r i = G u := CG i (by omega) (by omega) |>.trans
      (Gper i u (by
        rw [show i - u = -(u - i) by ring]
        exact (rep_dv u).neg_right))
    have Gj : tabC Y n r j = G v := CG j (by omega) (by omega) |>.trans
      (Gper j v (by
        rw [show j - v = -(v - j) by ring]
        exact (rep_dv v).neg_right))
    have Gl : tabC Y n r l = G w := CG l l0 (by omega) |>.trans
      (Gper l w (by
        rw [show l - w = -(w - l) by ring]
        exact lw.neg_right))
    have Pi : P i = P u := Pp i u (by
      rw [show i - u = -(u - i) by ring]
      exact (dp.trans (rep_dv u)).neg_right)
    have Pj : P j = P v := Pp j v (by
      rw [show j - v = -(v - j) by ring]
      exact (dp.trans (rep_dv v)).neg_right)
    have Pl : P l = P w := Pp l w (by
      rw [show l - w = -(w - l) by ring]
      exact (dp.trans lw).neg_right)
    rw [Gi, Gj, Gl, Pi, Pj, Pl] at eq
    linear_combination eq
  have constant : ∀ u : ℤ, ¬(d : ℤ) ∣ u → ¬(d : ℤ) ∣ u + r → G (u + d) = G u := by
    intro u ou our
    have t0 : ((r + u : ℤ) : ZMod d) ≠ 0 := by
      rw [Ne, dcast, add_comm]
      exact our
    obtain ⟨vb, v0, v1, mv⟩ := exists_moving odd least t0
    obtain ⟨v, rfl⟩ := ZMod.intCast_surjective vb
    set w : ℤ := n - a - r - u - v with hw
    have ov : ¬(d : ℤ) ∣ v := fun c1 => v0 ((dcast _).2 c1)
    have ow : ¬(d : ℤ) ∣ w := fun c1 => v1 (by
      rw [← sub_eq_zero]
      have : (v : ZMod d) - (-(a : ZMod d) - ((r + u : ℤ) : ZMod d)) = -(w : ZMod d) := by
        rw [hw]
        push_cast
        rw [(ZMod.natCast_eq_zero_iff n d).2 D.q_n]
        ring
      rw [this, (dcast _).2 c1, neg_zero])
    have sum : P v + P w ≠ 0 := by
      intro c1
      apply mv
      have : (w : ZMod d) = -(a : ZMod d) - ((v : ZMod d) + ((r + u : ℤ) : ZMod d)) := by
        rw [hw]
        push_cast
        rw [(ZMod.natCast_eq_zero_iff n d).2 D.q_n]
        ring
      rw [this, odd] at c1
      linear_combination -c1
    have od : ¬(d : ℤ) ∣ u + d := fun c1 => ou (by simpa using dvd_sub c1 (dvd_refl (d : ℤ)))
    have Pud : P ((u + d : ℤ) : ZMod d) = P u := by
      rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    have Pk : ∀ (s : ℤ) (k : ℤ), P ((s + k * d : ℤ) : ZMod d) = P s := fun s k => by
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
    -- the sums over the orbit
    set f : ℕ → K := fun k => G (v + k * d) with hf
    set g : ℕ → K := fun k => G (w - k * d) with hg
    have period : (p : ℤ) = (M : ℤ) * d := by rw [pdM]; push_cast; ring
    have fper : ∀ k, f (k + M) = f k := fun k => Gper _ _ ⟨1, by
      rw [period]
      push_cast
      ring⟩
    have gper : ∀ k, g (k + M) = g k := fun k => Gper _ _ ⟨-1, by
      rw [period]
      push_cast
      ring⟩
    have dk : ∀ k : ℕ, (d : ℤ) ∣ (k : ℤ) * d := fun k => dvd_mul_left _ _
    have eq1 : ∀ k : ℕ, G u * (P v + P w) + f k * (P w + P u) + g k * (P u + P v) = 0 := by
      intro k
      have h1 := three u (v + k * d) (w - k * d) ou
        (fun c1 => ov (by simpa using dvd_sub c1 (dk k)))
        (fun c1 => ow (by simpa using dvd_add c1 (dk k)))
        (by rw [show (n : ℤ) - a - r - u - (v + k * d) - (w - k * d) = 0 by rw [hw]; ring]
            exact dvd_zero _)
      rw [Pk, show w - (k : ℤ) * d = w + (-k) * d by ring, Pk] at h1
      simpa only [hf, hg, sub_eq_add_neg, neg_mul] using h1
    have eq2 : ∀ k : ℕ, G (u + d) * (P v + P w) + f k * (P w + P u) + g (k + 1) * (P u + P v)
        = 0 := by
      intro k
      have e1 : w - ((k + 1 : ℕ) : ℤ) * d = w + (-((k : ℤ) + 1)) * d := by push_cast; ring
      have h1 := three (u + d) (v + k * d) (w - ((k + 1 : ℕ) : ℤ) * d) od
        (fun c1 => ov (by simpa using dvd_sub c1 (dk k)))
        (fun c1 => ow (by simpa using dvd_add c1 (dk (k + 1))))
        (by rw [show (n : ℤ) - a - r - (u + d) - (v + k * d) - (w - ((k + 1 : ℕ) : ℤ) * d) = 0 by
              rw [hw]; push_cast; ring]
            exact dvd_zero _)
      rw [Pud, Pk, e1, Pk, ← e1] at h1
      exact h1
    have s1 := sum_eq_zero (s := range M) fun k _ => eq1 k
    have s2 := sum_eq_zero (s := range M) fun k _ => eq2 k
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul,
      ← sum_mul] at s1 s2
    rw [sum_range_shift gper 1] at s2
    have : (M : K) * ((G u - G (u + d)) * (P v + P w)) = 0 := by linear_combination s1 - s2
    have h1 := (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M0.ne')
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right sum)).symm
  have regular : ∀ u : ℤ, ¬(d : ℤ) ∣ u → ¬(d : ℤ) ∣ u + r → G u = 0 := by
    intro u ou our
    have shift : ∀ (k : ℤ), G (u + k * d) = G u := by
      have reg : ∀ k : ℤ, ¬(d : ℤ) ∣ u + k * d ∧ ¬(d : ℤ) ∣ u + k * d + r := by
        intro k
        have dk : (d : ℤ) ∣ k * d := dvd_mul_left _ _
        refine ⟨fun c1 => ou (by simpa using dvd_sub c1 dk), fun c1 => our ?_⟩
        have := dvd_sub c1 dk
        rwa [show u + k * d + r - k * d = u + r by ring] at this
      have step : ∀ k : ℤ, G (u + (k + 1) * d) = G (u + k * d) := fun k => by
        rw [show u + (k + 1) * d = u + k * d + d by ring]
        exact constant _ (reg k).1 (reg k).2
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [step, ih]
      | pred k ih =>
        have := step (-(k : ℤ) - 1)
        rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at this
        rw [← this, ih]
    obtain ⟨s, s0, s1, sx, sz⟩ := zeros (u : ZMod d) (fun c1 => ou ((dcast _).1 c1))
    have dv : (d : ℤ) ∣ s - u := by
      rw [← dcast, Int.cast_sub, sx, sub_self]
    obtain ⟨k, hk⟩ := dv
    rw [← shift k, show u + k * d = s by rw [mul_comm]; omega, ← CG s s0 s1, sz]
  -- **the other classes, when `d ∤ r`**
  have grid : ¬(d : ℤ) ∣ r → ∀ i : ℤ, 0 < i → i ≤ p → (d : ℤ) ∣ i → tabC Y n r i = 0 := by
    intro or_ i i0 ip di
    -- the step `p` of `Z^r` on the regular classes
    have near : ∀ j : ℤ, -(a : ℤ) < j → j + a + r + probe d ℓ j0 + p ≤ n + e → ¬(d : ℤ) ∣ j →
        ¬(d : ℤ) ∣ j + a + r → tabZ X n a r (j + p) = tabZ X n a r j := by
      intro j j0' jr oj ojr
      obtain ⟨s0, sL, sd, sdvd, ssafe, -⟩ := D.probe_facts
      have F := D.firstSteps
      set s : ℕ := probe d ℓ j0 with hs
      have ds : (d : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.2 sdvd
      have dsp : (d : ℤ) ∣ (s : ℤ) + p := dvd_add ds dp
      set l : ℤ := n - (a + r) - s - p - j with hl
      have ojp : ¬(d : ℤ) ∣ j + p := fun c1 => oj (by simpa using dvd_sub c1 dp)
      have ol : ¬(d : ℤ) ∣ l := fun c1 => ojr (by
        have := dvd_sub (dvd_sub (dvd_sub dn ds) dp) c1
        rwa [show (n : ℤ) - s - p - l = j + a + r by rw [hl]; ring] at this)
      have ssafep : Safe d ℓ H ((s : ℤ) + p) := (D.safe_congr (by rw [← hp]; simp)).2 ssafe
      have e1 := full ((s : ℤ) + p) j l (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have e2 := full (s : ℤ) (j + p) l (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [D.old_safe r ssafep, D.old_safe r (D.safe_of_off oj),
        D.old_safe r (D.safe_of_off ol), add_zero] at e1
      simp only [D.old_safe r ssafe, D.old_safe r (D.safe_of_off ojp),
        D.old_safe r (D.safe_of_off ol), add_zero] at e2
      rw [offNew j l oj, offNew l ((s : ℤ) + p) ol] at e1
      rw [offNew (j + p) l ojp, offNew l (s : ℤ) ol] at e2
      have Cj : tabC Y n r (j + p) = tabC Y n r j := periodC j (by omega) (by omega)
      -- the two other terms agree at the two probes
      have second : tabC Y n r j * (tabZ X n a 0 l - tabZ X n a 0 (l + j + r))
          = tabC Y n r (j + p) * (tabZ X n a 0 l - tabZ X n a 0 (l + (j + p) + r)) := by
        rw [Cj]
        by_cases cz : tabC Y n r j = 0
        · rw [cz, zero_mul, zero_mul]
        have djr : (d : ℤ) ∣ j + r := by
          by_contra c1
          exact cz (by rw [CG j (by omega) (by omega)]; exact regular j oj c1)
        have oa : ¬(d : ℤ) ∣ (a : ℤ) := fun c1 => ojr (by
          rw [show j + a + r = (j + r) + a by ring]
          exact dvd_add djr c1)
        have r1 := Z0r ((s : ℤ) + p)
        have r2 := Z0r (s : ℤ)
        rw [show (n : ℤ) - a - ((s : ℤ) + p) = l + j + r by omega] at r1
        rw [show (n : ℤ) - a - (s : ℤ) = l + (j + p) + r by omega] at r2
        have z1 : tabZ X n a 0 ((s : ℤ) + p) = P ((s : ℤ) + p : ℤ) :=
          profile _ (by omega) (by omega) (Or.inr fun c1 => oa (by
            have := dvd_sub c1 dsp
            rwa [show (s : ℤ) + p + a - (s + p) = a by ring] at this))
        have z2 : tabZ X n a 0 (s : ℤ) = P (s : ℤ) :=
          profile _ (by omega) (by omega) (Or.inr fun c1 => oa (by
            have := dvd_sub c1 ds
            rwa [show (s : ℤ) + a - s = a by ring] at this))
        have eP : P ((s : ℤ) + p : ℤ) = P (s : ℤ) := Pp _ _ (by simpa using dp)
        rw [r1, r2, z1, z2, eP]
      have third : tabC Y n r l * (tabZ X n a 0 ((s : ℤ) + p)
            - tabZ X n a 0 ((s : ℤ) + p + l + r))
          = tabC Y n r l * (tabZ X n a 0 (s : ℤ) - tabZ X n a 0 ((s : ℤ) + l + r)) := by
        by_cases cz : tabC Y n r l = 0
        · rw [cz, zero_mul, zero_mul]
        have dlr : (d : ℤ) ∣ l + r := by
          by_contra c1
          exact cz (by rw [CG l (by omega) (by omega)]; exact regular l ol c1)
        have dja : (d : ℤ) ∣ j + a := by
          have := dvd_sub (dvd_sub (dvd_sub dn ds) dp) dlr
          rwa [show (n : ℤ) - s - p - (l + r) = j + a by rw [hl]; ring] at this
        have oa : ¬(d : ℤ) ∣ (a : ℤ) := fun c1 => oj (by simpa using dvd_sub dja c1)
        have r1 := Z0r j
        have r2 := Z0r (j + p)
        rw [show (n : ℤ) - a - j = (s : ℤ) + p + l + r by omega] at r1
        rw [show (n : ℤ) - a - (j + p) = (s : ℤ) + l + r by omega] at r2
        have z1 : tabZ X n a 0 ((s : ℤ) + p) = P (s : ℤ) := by
          rw [profile _ (by omega) (by omega) (Or.inr fun c1 => oa (by
            have := dvd_sub c1 dsp
            rwa [show (s : ℤ) + p + a - (s + p) = a by ring] at this))]
          exact Pp _ _ (by simpa using dp)
        have z2 : tabZ X n a 0 (s : ℤ) = P (s : ℤ) :=
          profile _ (by omega) (by omega) (Or.inr fun c1 => oa (by
            have := dvd_sub c1 ds
            rwa [show (s : ℤ) + a - s = a by ring] at this))
        have z3 : tabZ X n a 0 j = P j := Zpriv j (by omega) (by omega) oj
        have z4 : tabZ X n a 0 (j + p) = P j := by
          rw [Zpriv _ (by omega) (by omega) ojp]
          exact Pp _ _ (by simpa using dp)
        rw [r1, r2, z1, z2, z3, z4]
      -- the terms of the probe
      have diff : (∑ z ∈ range (r + 1), tabC Y n z ((s : ℤ) + p)
              * (tabZ X n a (r - z) j - tabZ X n a (r - z) (j + ((s : ℤ) + p) + z)))
            - ∑ z ∈ range (r + 1), tabC Y n z (s : ℤ)
              * (tabZ X n a (r - z) (j + p) - tabZ X n a (r - z) (j + p + (s : ℤ) + z))
          = tabC Y n 0 (s : ℤ) * (tabZ X n a r j - tabZ X n a r (j + p)) := by
        have Cr : tabC Y n r ((s : ℤ) + p) = tabC Y n r s :=
          periodC s (by omega) (by omega)
        rw [← sum_sub_distrib, sum_eq_single 0]
        · have C0 : tabC Y n 0 ((s : ℤ) + p) = tabC Y n 0 s := by
            have := F.anchor 0 (Nat.zero_le _)
            rwa [Nat.cast_add, ← hp] at this
          rw [C0, Nat.sub_zero,
            show j + ((s : ℤ) + p) + ((0 : ℕ) : ℤ) = j + p + s + ((0 : ℕ) : ℤ) by push_cast; ring]
          ring
        · intro z hz z0
          have hzr := mem_range.1 hz
          have Cz : tabC Y n z ((s : ℤ) + p) = tabC Y n z s := by
            by_cases zr : z = r
            · rw [zr, Cr]
            have := F.anchor z (by omega)
            rwa [Nat.cast_add, ← hp] at this
          rw [Cz, show j + ((s : ℤ) + p) + z = j + p + s + z by ring]
          by_cases cz : tabC Y n z (s : ℤ) = 0
          · rw [cz, zero_mul, zero_mul, sub_zero]
          have step : tabZ X n a (r - z) (j + p) = tabZ X n a (r - z) j := by
            by_cases zr : z = r
            · rw [zr, Nat.sub_self, Zpriv j (by omega) (by omega) oj,
              Zpriv _ (by omega) (by omega) ojp]
              exact Pp _ _ (by simpa using dp)
            have dz : d ∣ z := (D.C_support (by omega) cz).2
            have dz' : (d : ℤ) ∣ z := Int.natCast_dvd_natCast.2 dz
            rw [hp]
            refine D.regular_full (r := r - z) (by omega) (by omega) (by omega) oj
              fun c1 => ojr ?_
            have := dvd_add c1 dz'
            rwa [show j + a + ((r - z : ℕ) : ℤ) + z = j + a + r by omega] at this
          rw [step]
          ring
        · intro h1
          exact absurd (mem_range.2 (by omega)) h1
      have : tabC Y n 0 (s : ℤ) * (tabZ X n a r j - tabZ X n a r (j + p)) = 0 := by
        rw [← diff]
        linear_combination e1 - e2 - second - third
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left F.lead)).symm
    have step : ∀ j : ℤ, 0 ≤ j → j < p → ¬(d : ℤ) ∣ j → ¬(d : ℤ) ∣ j + a + r →
        tabZ X n a r (j + p) = tabZ X n a r j := by
      intro j j0' jp oj ojr
      obtain ⟨s0, sL, sd, sdvd, -, -⟩ := D.probe_facts
      set s : ℕ := probe d ℓ j0 with hs
      by_cases cl : j + a + r + s + p ≤ n + e
      · exact near j (lt_of_le_of_ne (by omega) fun c1 => oj (by
          rw [show j = 0 by omega]; exact dvd_zero _)) cl oj ojr
      set k : ℤ := n - a - r - j - p with hk
      have offk : ¬(d : ℤ) ∣ k := fun c1 => ojr (by
        have := dvd_sub (dvd_sub dn dp) c1
        rwa [show (n : ℤ) - p - k = j + a + r by rw [hk]; ring] at this)
      have offk' : ¬(d : ℤ) ∣ k + a + r := fun c1 => oj (by
        have := dvd_sub (dvd_sub dn dp) c1
        rwa [show (n : ℤ) - p - (k + a + r) = j by rw [hk]; ring] at this)
      have st := near k (by omega) (by omega) offk offk'
      have r1 := D.Z_reflect r k
      have r2 := D.Z_reflect r (k + p)
      rw [show (n : ℤ) - a - r - k = j + p by omega] at r1
      rw [show (n : ℤ) - a - r - (k + p) = j by omega] at r2
      rw [r1, r2, st]
    -- a moving class for the second site
    have t0 : ((r : ℤ) : ZMod d) ≠ 0 := by
      rw [Ne, dcast]
      exact or_
    obtain ⟨vb, v0, v1, mv⟩ := exists_moving odd least t0
    obtain ⟨v, rfl⟩ := ZMod.intCast_surjective vb
    have ov : ¬(d : ℤ) ∣ v := fun c1 => v0 ((dcast _).2 c1)
    have ovr : ¬(d : ℤ) ∣ v + a + r := fun c1 => v1 (by
      have := (dcast _).2 c1
      push_cast at this ⊢
      linear_combination this)
    have dz : (0 : ℤ) < d := by exact_mod_cast hd
    set v1' : ℤ := v % d with hv1
    have v10 : 0 ≤ v1' := Int.emod_nonneg _ dz.ne'
    have v1d : v1' < d := Int.emod_lt_of_pos _ dz
    have vdv : (d : ℤ) ∣ v - v1' := Int.dvd_self_sub_emod
    have ov1 : ¬(d : ℤ) ∣ v1' := fun c1 => ov (by simpa using dvd_add vdv c1)
    have ov1r : ¬(d : ℤ) ∣ v1' + a + r := fun c1 => ovr (by
      have := dvd_add vdv c1
      rwa [show v - v1' + (v1' + a + r) = v + a + r by ring] at this)
    have Pv1 : P v1' = P v := Pp _ _ (by
      rw [show v1' - v = -(v - v1') by ring]
      exact vdv.neg_right)
    have Pvr : P ((v1' + r : ℤ)) ≠ P v1' := by
      rw [Pv1]
      have : P ((v1' + r : ℤ)) = P ((v : ZMod d) + ((r : ℤ) : ZMod d)) := by
        rw [← Int.cast_add]
        refine Pp _ _ ?_
        rw [show v1' + r - (v + r) = -(v - v1') by ring]
        exact vdv.neg_right
      rw [this]
      exact mv
    -- the class of the second site
    set jk : ℕ → ℤ := fun k => v1' + (k % M : ℕ) * d with hjk
    have period : (p : ℤ) = (M : ℤ) * d := by rw [pdM]; push_cast; ring
    have dk : ∀ k : ℤ, (d : ℤ) ∣ k * d := fun k => dvd_mul_left _ _
    have jkb : ∀ k, 0 ≤ jk k ∧ jk k < p := fun k => by
      have h1 : ((k % M : ℕ) : ℤ) + 1 ≤ M := by exact_mod_cast Nat.mod_lt k M0
      have h2 := mul_le_mul_of_nonneg_right h1 dz.le
      rw [add_mul, one_mul] at h2
      have h3 := mul_nonneg (Int.natCast_nonneg (k % M)) dz.le
      simp only [hjk]
      omega
    have jko : ∀ k, ¬(d : ℤ) ∣ jk k ∧ ¬(d : ℤ) ∣ jk k + a + r := fun k => by
      refine ⟨fun c1 => ov1 (by simpa [hjk] using dvd_sub c1 (dk ((k % M : ℕ) : ℤ))),
        fun c1 => ov1r ?_⟩
      have := dvd_sub c1 (dk ((k % M : ℕ) : ℤ))
      rwa [show jk k + a + r - ((k % M : ℕ) : ℤ) * d = v1' + a + r by simp only [hjk]; ring]
        at this
    -- the shift of a list with the step `p` by a multiple of `d` permutes the class
    have shiftsum : ∀ (F : ℤ → K) (hi : ℤ) (t : ℕ),
        (∀ x, 0 ≤ x → x + p ≤ hi → ¬(d : ℤ) ∣ x → ¬(d : ℤ) ∣ x + a + r → F (x + p) = F x) →
        (p : ℤ) + t * d ≤ hi →
        ∑ k ∈ range M, F (jk k + t * d) = ∑ k ∈ range M, F (jk k) := by
      intro F hi t Fstep room
      have key : ∀ k < M, F (jk k + t * d) = F (jk (k + t)) := by
        intro k hk
        have b1 := jkb k
        have b2 := jkb (k + t)
        have td := mul_nonneg (Int.natCast_nonneg t) dz.le
        have dv : (p : ℤ) ∣ jk k + t * d - jk (k + t) := by
          refine ⟨((k + t) / M : ℕ), ?_⟩
          have e1 : k % M = k := Nat.mod_eq_of_lt hk
          have e2 : ((k + t : ℕ) : ℤ) = (((k + t) % M : ℕ) : ℤ) + M * ((k + t) / M : ℕ) := by
            exact_mod_cast (Nat.mod_add_div (k + t) M).symm
          rw [period]
          simp only [hjk, e1]
          rw [Nat.cast_add] at e2
          linear_combination (d : ℤ) * e2
        have o1 := jko (k + t)
        have reg : ∀ x y : ℤ, (p : ℤ) ∣ x - y →
            ((¬(d : ℤ) ∣ x ∧ ¬(d : ℤ) ∣ x + a + r) ↔
              (¬(d : ℤ) ∣ y ∧ ¬(d : ℤ) ∣ y + a + r)) := by
          intro x y dv'
          have h1 := dp.trans dv'
          refine and_congr (not_congr (dvd_iff_dvd_of_dvd_sub h1))
            (not_congr (dvd_iff_dvd_of_dvd_sub ?_))
          rwa [show x + a + r - (y + a + r) = x - y by ring]
        refine eq_of_step pZ F 0 hi (fun x => ¬(d : ℤ) ∣ x ∧ ¬(d : ℤ) ∣ x + a + r) reg
          (fun x x0 x1 hx => Fstep x x0 x1 hx.1 hx.2) (by omega) (by omega) b2.1 (by omega) dv
          ((reg _ _ dv).2 o1)
      rw [sum_congr rfl fun k hk => key k (mem_range.1 hk)]
      exact sum_range_shift (f := fun k => F (jk k))
        (fun k => by simp only [hjk, Nat.add_mod_right]) t
    -- the equation at the site `i`
    have each : ∀ k ∈ range M,
        (∑ z ∈ range (r + 1), tabC Y n z i
            * (tabZ X n a (r - z) (jk k) - tabZ X n a (r - z) (jk k + i + z)))
          + ∑ y ∈ range (H + a), tabX X n H y i
            * (tabC Y n (H + a + r - y) (jk k) - tabC Y n (H + a + r - y) (jk k + i - H + y))
          = 0 := by
      intro k _
      set j := jk k with hj
      obtain ⟨b1, b2⟩ := jkb k
      obtain ⟨oj, ojr⟩ := jko k
      rw [← hj] at b1 b2 oj ojr
      set l : ℤ := n - (a + r) - i - j with hl
      have ol : ¬(d : ℤ) ∣ l := fun c1 => ojr (by
        have := dvd_sub (dvd_sub dn di) c1
        rwa [show (n : ℤ) - i - l = j + a + r by rw [hl]; ring] at this)
      have eq := full i j l (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      simp only [D.old_safe r (D.safe_of_off oj), D.old_safe r (D.safe_of_off ol), add_zero] at eq
      rw [offNew j l oj, offNew l i ol] at eq
      have r1 := Z0r i
      have r2 := Z0r j
      rw [show (n : ℤ) - a - i = l + j + r by omega] at r1
      rw [show (n : ℤ) - a - j = i + l + r by omega] at r2
      have private_ : ¬(d : ℤ) ∣ (a : ℤ) → tabZ X n a 0 i = P ((-(a : ℤ) : ℤ)) * -1 := by
        intro oa
        rw [profile i (by omega) (by omega) (Or.inr fun c1 => oa (by simpa using dvd_sub c1 di))]
        have h1 := odd ((i : ℤ) : ZMod d)
        rw [(dcast i).2 di, sub_zero] at h1
        rw [(dcast i).2 di, Int.cast_neg, Int.cast_natCast, h1]
        ring
      have Pa : ∀ x : ℤ, (d : ℤ) ∣ x + a → P x = P ((-(a : ℤ) : ℤ)) := fun x dv =>
        Pp _ _ (by rwa [show x - -(a : ℤ) = x + a by ring])
      have two : tabC Y n r j * (tabZ X n a 0 l - tabZ X n a 0 (l + j + r)) = 0 := by
        by_cases cz : tabC Y n r j = 0
        · rw [cz, zero_mul]
        have djr : (d : ℤ) ∣ j + r := by
          by_contra c1
          exact cz (by rw [CG j (by omega) (by omega)]; exact regular j oj c1)
        have dla : (d : ℤ) ∣ l + a := by
          have := dvd_sub (dvd_sub dn di) djr
          rwa [show (n : ℤ) - i - (j + r) = l + a by rw [hl]; ring] at this
        have oa : ¬(d : ℤ) ∣ (a : ℤ) := fun c1 => ol (by simpa using dvd_sub dla c1)
        rw [r1, private_ oa, Zpriv l (by omega) (by omega) ol, Pa l dla]
        ring
      have three' : tabC Y n r l * (tabZ X n a 0 i - tabZ X n a 0 (i + l + r)) = 0 := by
        by_cases cz : tabC Y n r l = 0
        · rw [cz, zero_mul]
        have dlr : (d : ℤ) ∣ l + r := by
          by_contra c1
          exact cz (by rw [CG l (by omega) (by omega)]; exact regular l ol c1)
        have dja : (d : ℤ) ∣ j + a := by
          have := dvd_sub (dvd_sub dn di) dlr
          rwa [show (n : ℤ) - i - (l + r) = j + a by rw [hl]; ring] at this
        have oa : ¬(d : ℤ) ∣ (a : ℤ) := fun c1 => oj (by simpa using dvd_sub dja c1)
        have j00 : j ≠ 0 := fun c1 => oj (c1 ▸ dvd_zero _)
        rw [r2, private_ oa, Zpriv j (by omega) (by omega) oj, Pa j dja]
        ring
      rw [two, three', add_zero, add_zero] at eq
      exact eq
    -- the older terms have zero sum over the class
    have old : ∑ k ∈ range M, ∑ y ∈ range (H + a), tabX X n H y i
        * (tabC Y n (H + a + r - y) (jk k) - tabC Y n (H + a + r - y) (jk k + i - H + y)) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun y hy => ?_
      have hy' := mem_range.1 hy
      by_cases hX : tabX X n H y i = 0
      · exact sum_eq_zero fun k _ => by rw [hX, zero_mul]
      have us := D.old_leg_safe hy' hX
      obtain ⟨Ly, sh⟩ := D.old_leg hy' hX us
      have y0 : y ≠ 0 := by
        rintro rfl
        apply hX
        unfold tabX zent
        split_ifs with c1
        swap
        · rfl
        obtain ⟨c1, c2⟩ := c1
        have lt : (i + ((0 : ℕ) : ℤ) - H).toNat < Q := by omega
        have := D.col_low _ lt
        rwa [show n - H - (i + ((0 : ℕ) : ℤ) - H).toNat = ((n : ℤ) - i).toNat by omega] at this
      have yL : d * ℓ ≤ y := Nat.le_of_dvd (by omega) Ly
      have dy : (d : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.2 ((dvd_mul_right d ℓ).trans Ly)
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) * d = i - H + y := by
        have dv : (d : ℤ) ∣ i - H + y := dvd_add (dvd_sub di dH) dy
        obtain ⟨t, ht⟩ := dv
        have t0 : 0 ≤ t := nonneg_of_mul_nonneg_right (ht ▸ sh) dz
        exact ⟨t.toNat, by rw [Int.toNat_of_nonneg t0, ht, mul_comm]⟩
      set w := H + a + r - y with hw
      have wlt : w < H + a := by omega
      have w1 : 1 ≤ w := by omega
      have wstep : ∀ x : ℤ, 0 ≤ x → x + p ≤ n + e - w → ¬(d : ℤ) ∣ x → ¬(d : ℤ) ∣ x + a + r →
          tabC Y n w (x + p) = tabC Y n w x := by
        intro x x0 x1 ox oxr
        have offw : ¬((d * ℓ : ℕ) : ℤ) ∣ w + x := fun c1 => oxr (by
          have h1 := dvd_add (D.q_L.trans c1) (dvd_sub dy dH)
          rwa [show (w : ℤ) + x + (y - H) = x + a + r by omega] at h1)
        have dv : ((d * (ℓ * N) : ℕ) : ℤ) ∣ x - (x + p) := by
          rw [← hp, show x - (x + (p : ℤ)) = -p by ring]
          exact (dvd_refl _).neg_right
        refine (D.C_congr w1 wlt (by omega) (by omega) (by omega) (by omega) dv
          (D.safe_of_off ox) offw).symm
      have shifted : ∀ k, tabC Y n w (jk k + i - H + y) = tabC Y n w (jk k + t * d) := fun k => by
        rw [show jk k + i - H + y = jk k + t * d by rw [ht]; ring]
      rw [← mul_sum, sum_sub_distrib, sum_congr rfl fun k _ => shifted k,
        shiftsum (tabC Y n w) (n + e - w) t wstep (by omega), sub_self, mul_zero]
    -- the new terms reduce to the current coefficient
    have new : ∑ k ∈ range M, ∑ z ∈ range (r + 1), tabC Y n z i
          * (tabZ X n a (r - z) (jk k) - tabZ X n a (r - z) (jk k + i + z))
        = (M : K) * (tabC Y n r i * (P v1' - P ((v1' + r : ℤ)))) := by
      rw [sum_comm, sum_eq_single r]
      · have each' : ∀ k ∈ range M, tabC Y n r i
            * (tabZ X n a (r - r) (jk k) - tabZ X n a (r - r) (jk k + i + r))
            = tabC Y n r i * (P v1' - P ((v1' + r : ℤ))) := by
          intro k _
          obtain ⟨b1, b2⟩ := jkb k
          obtain ⟨oj, ojr⟩ := jko k
          have z1 : tabZ X n a 0 (jk k) = P v1' := by
            have j00 : jk k ≠ 0 := fun c1 => oj (c1 ▸ dvd_zero _)
            rw [Zpriv _ (by omega) (by omega) oj]
            exact Pp _ _ (by
              rw [show jk k - v1' = ((k % M : ℕ) : ℤ) * d by simp only [hjk]; ring]
              exact dk _)
          have z2 : tabZ X n a 0 (jk k + i + r) = P ((v1' + r : ℤ)) := by
            rw [profile _ (by omega) (by omega) (Or.inr fun c1 => ojr (by
              have := dvd_sub c1 di
              rwa [show jk k + i + r + a - i = jk k + a + r by ring] at this))]
            exact Pp _ _ (by
              rw [show jk k + i + r - (v1' + r) = ((k % M : ℕ) : ℤ) * d + i by
                simp only [hjk]; ring]
              exact dvd_add (dk _) di)
          rw [Nat.sub_self, z1, z2]
        rw [sum_congr rfl each', sum_const, card_range, nsmul_eq_mul]
      · intro z hz zr
        have hzr := mem_range.1 hz
        by_cases cz : tabC Y n z i = 0
        · exact sum_eq_zero fun k _ => by rw [cz, zero_mul]
        have dzz : d ∣ z := (D.C_support (by omega) cz).2
        obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) * d = i + z := by
          have dv : (d : ℤ) ∣ i + z := dvd_add di (Int.natCast_dvd_natCast.2 dzz)
          obtain ⟨t, ht⟩ := dv
          have t0 : 0 ≤ t := nonneg_of_mul_nonneg_right (ht ▸ (by omega)) dz
          exact ⟨t.toNat, by rw [Int.toNat_of_nonneg t0, ht, mul_comm]⟩
        have dz' : (d : ℤ) ∣ z := Int.natCast_dvd_natCast.2 dzz
        have zstep : ∀ x : ℤ, 0 ≤ x → x + p ≤ p + t * d → ¬(d : ℤ) ∣ x →
            ¬(d : ℤ) ∣ x + a + r → tabZ X n a (r - z) (x + p) = tabZ X n a (r - z) x := by
          intro x x0 x1 ox oxr
          by_cases z0 : z = 0
          · rw [z0, Nat.sub_zero]
            have xp : x ≠ p := fun c1 => ox (c1 ▸ dp)
            exact step x x0 (by omega) ox oxr
          rw [hp]
          refine D.regular_full (r := r - z) (by omega) (by omega) ?_ ox fun c1 => oxr ?_
          · have : x + a + ((r - z : ℕ) : ℤ) + (p : ℕ) ≤ n + e := by omega
            simpa only [hp, hM] using this
          have := dvd_add c1 dz'
          rwa [show x + a + ((r - z : ℕ) : ℤ) + z = x + a + r by omega] at this
        have shifted : ∀ k, tabZ X n a (r - z) (jk k + i + z)
            = tabZ X n a (r - z) (jk k + t * d) := fun k => by
          rw [show jk k + i + z = jk k + t * d by rw [ht]; ring]
        rw [← mul_sum, sum_sub_distrib, sum_congr rfl fun k _ => shifted k,
          shiftsum (tabZ X n a (r - z)) (p + t * d) t zstep le_rfl, sub_self,
          mul_zero]
      · intro h1
        exact absurd (mem_range.2 (by omega)) h1
    have total := sum_eq_zero each
    rw [sum_add_distrib, old, add_zero, new] at total
    have h1 := (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 M0.ne')
    exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 (Ne.symm Pvr))
  -- assembly
  intro s s0 s1 hs
  rw [CG s s0 s1] at hs
  by_cases dr : (d : ℤ) ∣ r
  · refine ⟨?_, Int.natCast_dvd_natCast.1 dr⟩
    by_contra os
    exact hs (regular s os fun c1 => os (by simpa using dvd_sub c1 dr))
  refine absurd ?_ hs
  have onGrid : ∀ x : ℤ, (d : ℤ) ∣ x → G x = 0 := by
    intro x dx
    obtain ⟨b1, b2⟩ := rep_bounds x
    refine grid dr (rep x) b1 b2 ?_
    have := dvd_sub dx (dp.trans (rep_dv x))
    rwa [sub_sub_cancel] at this
  by_cases ds : (d : ℤ) ∣ s
  · exact onGrid s ds
  by_cases dsr : (d : ℤ) ∣ s + r
  · rw [Grefl, onGrid, neg_zero]
    have := dvd_sub dn dsr
    rwa [show (n : ℤ) - (s + r) = n - r - s by ring] at this
  exact regular s ds dsr

/-- **The grid at the next cost.**  Under the hypotheses of `support`, the grid of `Y'` on `d`
extends from the cost `r - 1` to the cost `r`. -/
theorem grid_step [CharZero K] [NeZero d]
    (D : StopData X Y n e a H Q (r - 1) d ℓ N h j0 c) (er : e < r) (rL : r < d * ℓ)
    (rH : r < H + a) (P : ZMod d → K) (odd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (least : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n → (¬(d : ℤ) ∣ s ∨ ¬(d : ℤ) ∣ s + a) →
      tabZ X n a 0 s = P s)
    (periodC : ∀ s : ℤ, -(e : ℤ) ≤ s → s + (d * (ℓ * N) : ℕ) + r ≤ n + e →
      tabC Y n r (s + (d * (ℓ * N) : ℕ)) = tabC Y n r s)
    (zeros : ∀ x : ZMod d, x ≠ 0 → ∃ s : ℤ, -(e : ℤ) ≤ s ∧ s + r ≤ n + e ∧ (s : ZMod d) = x ∧
      tabC Y n r s = 0)
    (edge : ∀ u v, u < r - e → Y u v = 0) :
    ∀ u v, Y u v ≠ 0 → u + v ≤ n + r → d ∣ u ∧ d ∣ v := by
  intro u v hY le
  by_cases low : u + v ≤ n + (r - 1)
  · exact D.grid u v hY low
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.e_lt_L
  have := D.H_pos
  have := D.H_le
  have total : u + v = n + r := by omega
  have u0 : u ≠ 0 := by
    rintro rfl
    apply hY
    rw [D.Y_skew, D.Y_zero, neg_zero]
  have v0 : v ≠ 0 := by
    rintro rfl
    exact hY (D.Y_zero u)
  have supp := D.support er rL rH P odd least profile periodC zeros
  have dn : d ∣ n := D.q_n
  have CY : tabC Y n r ((n : ℤ) - u) = Y u v := by
    unfold tabC zent
    rw [ite_eq_left (by omega), show ((n : ℤ) - (n - u)).toNat = u by omega,
      show ((n : ℤ) - u + r).toNat = v by omega]
  -- both exponents are at least `r - e`, so the position is in the box
  have ur : r - e ≤ u := by
    by_contra c1
    exact hY (edge u v (by omega))
  have vr : r - e ≤ v := by
    by_contra c1
    apply hY
    rw [D.Y_skew, edge v u (by omega), neg_zero]
  obtain ⟨t, t0, t1, ht, rel⟩ : ∃ t : ℤ, -(e : ℤ) ≤ t ∧ t + r ≤ n + e ∧ tabC Y n r t ≠ 0 ∧
      (t = (n : ℤ) - u ∨ t = (n : ℤ) - v) :=
    ⟨n - u, by omega, by omega, by rwa [CY], Or.inl rfl⟩
  obtain ⟨dt, dr⟩ := supp t t0 t1 ht
  have dnr : d ∣ u + v := total ▸ dvd_add dn dr
  rcases rel with rfl | rfl
  · have du : d ∣ u := by
      have := dvd_sub (Int.natCast_dvd_natCast.2 dn) dt
      rw [sub_sub_cancel] at this
      exact Int.natCast_dvd_natCast.1 this
    exact ⟨du, (Nat.dvd_add_right du).1 dnr⟩
  · have dv : d ∣ v := by
      have := dvd_sub (Int.natCast_dvd_natCast.2 dn) dt
      rw [sub_sub_cancel] at this
      exact Int.natCast_dvd_natCast.1 this
    exact ⟨(Nat.dvd_add_left dv).1 dnr, dv⟩

/-- **The grid at the next cost from the lag.**  `K` is the least first exponent of `Y'`.  Every
zero of the support step is then given by the lag, except on the rows `K + x` with
`K - d + x < r - e`, which are the hypothesis `rows`. -/
theorem grid_step_lag [CharZero K] [NeZero d]
    (D : StopData X Y n e a H Q (r - 1) d ℓ N h j0 c) (er : e < r) (rL : r < d * ℓ)
    (rH : r < H + a) (P : ZMod d → K) (odd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (least : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n → (¬(d : ℤ) ∣ s ∨ ¬(d : ℤ) ∣ s + a) →
      tabZ X n a 0 s = P s)
    (periodC : ∀ s : ℤ, -(e : ℤ) ≤ s → s + (d * (ℓ * N) : ℕ) + r ≤ n + e →
      tabC Y n r (s + (d * (ℓ * N) : ℕ)) = tabC Y n r s)
    {lag : ℕ} (dlag : d ∣ lag) (lag0 : 0 < lag) (rlag : r ≤ e + lag) (lagn : lag + d ≤ n)
    (below : ∀ u v, u < lag → Y u v = 0)
    (rows : ∀ x, 0 < x → x < d → lag + x < r - e + d → ∀ v ≤ n + e, Y (lag + x) v = 0) :
    ∀ u v, Y u v ≠ 0 → u + v ≤ n + r → d ∣ u ∧ d ∣ v := by
  have dle : d ≤ lag := Nat.le_of_dvd lag0 dlag
  refine D.grid_step er rL rH P odd least profile periodC (fun y y0 => ?_)
    (fun u v hu => below u v (by omega))
  set x := (-y).val with hx
  have xd : x < d := ZMod.val_lt _
  have x0 : 0 < x := Nat.pos_of_ne_zero fun c1 => y0 (by
    rw [ZMod.val_eq_zero] at c1
    exact neg_eq_zero.1 c1)
  have xy : (x : ZMod d) = -y := by rw [hx, ZMod.natCast_zmod_val]
  have lag_cast : (lag : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dlag
  have entry : ∀ u : ℕ, u ≤ n → r ≤ u + e → tabC Y n r ((n : ℤ) - u) = Y u (n + r - u) := by
    intro u un ur
    unfold tabC zent
    rw [ite_eq_left (by omega), show ((n : ℤ) - (n - u)).toNat = u by omega,
      show ((n : ℤ) - u + r).toNat = n + r - u by omega]
  have class_ : ∀ u : ℕ, (u : ZMod d) = x → (((n : ℤ) - u : ℤ) : ZMod d) = y := by
    intro u hu
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hu, xy,
      (ZMod.natCast_eq_zero_iff n d).2 D.q_n]
    ring
  by_cases good : r - e + d ≤ lag + x
  · set u := lag - d + x with hu
    have uc : (u : ZMod d) = x := by
      rw [hu, Nat.cast_add, Nat.cast_sub dle, lag_cast, ZMod.natCast_self, sub_zero, zero_add]
    refine ⟨n - u, by omega, by omega, class_ u uc, ?_⟩
    rw [entry u (by omega) (by omega)]
    exact below _ _ (by omega)
  · set u := lag + x with hu
    have uc : (u : ZMod d) = x := by rw [hu, Nat.cast_add, lag_cast, zero_add]
    refine ⟨n - u, by omega, by omega, class_ u uc, ?_⟩
    rw [entry u (by omega) (by omega)]
    exact rows x x0 xd (by omega) _ (by omega)

end StopData

end SkewExistenceAyb.OriginalStop
