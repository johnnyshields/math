/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# `app:cutoffs`: the restricted growth of `eq:short-history`

`Y v x` is the normalized entry with first exponent `x` and second exponent `n + v - x`, completed
to all integers `x`.  A class at step `z` and grade `v` is admitted unless both exponents are on
`z`.  The growth takes, from the current step, its least multiple preserving every admitted class
at the positive grades below the step.  This module proves that the growth stops, that the stopped
step divides every period of the table, and that no positive multiple of the first step below it
preserves the grades which it reaches.
-/

namespace SkewExistenceAyb.History

variable {V : Type*}

/-- A class at step `z` and grade `v` is admitted unless both exponents are on `z`. -/
def Admitted (n : ℤ) (z v : ℕ) (x : ℤ) : Prop := ¬((z : ℤ) ∣ x ∧ (z : ℤ) ∣ n + v - x)

/-- The shift `h` preserves every admitted class of step `z` at the grades `0 < v < z`. -/
def Preserves (Y : ℕ → ℤ → V) (n : ℤ) (z : ℕ) (h : ℤ) : Prop :=
  ∀ v, 0 < v → v < z → ∀ x, Admitted n z v x → Y v (x + h) = Y v x

/-- A step is stable when it is a period of each of its admitted classes below itself. -/
def Stable (Y : ℕ → ℤ → V) (n : ℤ) (z : ℕ) : Prop := Preserves Y n z z

/-- A shift which preserves every step dividing it: a period of the table, or a stable step. -/
def Closed (Y : ℕ → ℤ → V) (n : ℤ) (q : ℕ) : Prop := ∀ z, 0 < z → z ∣ q → Preserves Y n z q

variable {Y : ℕ → ℤ → V} {n : ℤ}

theorem admitted_add {z v : ℕ} {x h : ℤ} (hz : (z : ℤ) ∣ h) :
    Admitted n z v (x + h) ↔ Admitted n z v x := by
  unfold Admitted
  rw [dvd_add_left hz, show n + v - (x + h) = (n + v - x) - h by ring, dvd_sub_left hz]

/-- Admission persists at a multiple of the step. -/
theorem Admitted.mono {z z' v : ℕ} {x : ℤ} (hz : z ∣ z') (h : Admitted n z v x) :
    Admitted n z' v x := fun ⟨h₁, h₂⟩ =>
  h ⟨(Int.natCast_dvd_natCast.2 hz).trans h₁, (Int.natCast_dvd_natCast.2 hz).trans h₂⟩

theorem closed_of_period {q : ℕ} (period : ∀ v x, Y v (x + q) = Y v x) : Closed Y n q :=
  fun _ _ _ v _ _ x _ => period v x

theorem Stable.closed {q : ℕ} (hq : 0 < q) (h : Stable Y n q) : Closed Y n q :=
  fun _ _ hz v v0 hv x hx =>
    h v v0 (hv.trans_le (Nat.le_of_dvd hq hz)) x (hx.mono hz)

theorem preserves_sub {z : ℕ} {a b : ℤ} (hb : (z : ℤ) ∣ b) (ha' : Preserves Y n z a)
    (hb' : Preserves Y n z b) : Preserves Y n z (a - b) := by
  intro v v0 hv x hx
  have h : Admitted n z v (x - b) := by
    rw [sub_eq_add_neg]; exact (admitted_add (dvd_neg.2 hb)).2 hx
  have h' : Admitted n z v (x - b + a) ∨ True := Or.inr trivial
  have e₁ : Y v (x - b + a) = Y v (x - b) := ha' v v0 hv _ h
  have e₂ : Y v (x - b + b) = Y v (x - b) := hb' v v0 hv _ h
  rw [sub_add_cancel] at e₂
  rw [show x + (a - b) = x - b + a by ring, e₁, e₂]

theorem preserves_mul {z : ℕ} {a : ℤ} (ha : (z : ℤ) ∣ a) (h : Preserves Y n z a) (k : ℕ) :
    Preserves Y n z (a * k) := by
  induction k with
  | zero => intro v _ _ x _; simp
  | succ k ih =>
    intro v v0 hv x hx
    have hx' : Admitted n z v (x + a * k) := (admitted_add (ha.mul_right _)).2 hx
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, h v v0 hv _ hx', ih v v0 hv x hx]

/-- **The successor of a step.**  The least positive multiple of `z` preserving the admitted
classes of step `z` divides every such multiple. -/
theorem exists_successor {z q : ℕ} (hq : 0 < q) (hzq : z ∣ q) (hp : Preserves Y n z q) :
    ∃ s, 0 < s ∧ z ∣ s ∧ Preserves Y n z s ∧
      ∀ t, z ∣ t → Preserves Y n z t → s ∣ t := by
  classical
  have ex : ∃ s, 0 < s ∧ z ∣ s ∧ Preserves Y n z s := ⟨q, hq, hzq, hp⟩
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2.1, (Nat.find_spec ex).2.2,
    fun t hzt ht => ?_⟩
  obtain ⟨s0, hzs, hs⟩ := Nat.find_spec ex
  set s := Nat.find ex with hsdef
  have hzmul : (z : ℤ) ∣ (s : ℤ) * (t / s : ℕ) :=
    (Int.natCast_dvd_natCast.2 hzs).mul_right _
  have hrem : Preserves Y n z ((t % s : ℕ) : ℤ) := by
    have e : ((t % s : ℕ) : ℤ) = (t : ℤ) - (s : ℤ) * (t / s : ℕ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast Nat.mod_add_div t s
    rw [e]
    exact preserves_sub hzmul ht (preserves_mul (Int.natCast_dvd_natCast.2 hzs) hs _)
  refine Nat.dvd_of_mod_eq_zero (by_contra fun h => ?_)
  have hlt : t % s < s := Nat.mod_lt _ s0
  exact Nat.find_min ex hlt ⟨Nat.pos_of_ne_zero h, (Nat.dvd_mod_iff hzs).2 hzt, hrem⟩

/-- **The restricted growth.**  From a step `d` dividing a period `p` of the table, the growth
stops at a stable step `b`, with `d ∣ b`, which divides every closed multiple of `d`: in
particular every period of the table divisible by `d`, and every stable multiple of `d`. -/
theorem exists_stopped_step {d p : ℕ} (d0 : 0 < d) (p0 : 0 < p) (dp : d ∣ p)
    (period : ∀ v x, Y v (x + p) = Y v x) :
    ∃ b, 0 < b ∧ d ∣ b ∧ Stable Y n b ∧ ∀ q, 0 < q → d ∣ q → Closed Y n q → b ∣ q := by
  have key : ∀ k z, p - z = k → 0 < z → d ∣ z → z ∣ p →
      (∀ q, 0 < q → d ∣ q → Closed Y n q → z ∣ q) →
      ∃ b, 0 < b ∧ d ∣ b ∧ Stable Y n b ∧ ∀ q, 0 < q → d ∣ q → Closed Y n q → b ∣ q := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro z hk z0 dz zp below
      obtain ⟨s, s0, zs, hs, least⟩ := exists_successor p0 zp
        (closed_of_period period z z0 zp)
      have sq : ∀ q, 0 < q → d ∣ q → Closed Y n q → s ∣ q := fun q q0 dq hq =>
        least q (below q q0 dq hq) (hq z z0 (below q q0 dq hq))
      have sp : s ∣ p := sq p p0 dp (closed_of_period period)
      rcases eq_or_lt_of_le (Nat.le_of_dvd s0 zs) with h | h
      · exact ⟨z, z0, dz, h ▸ hs, below⟩
      · have : s ≤ p := Nat.le_of_dvd p0 sp
        exact ih (p - s) (by omega) s rfl s0 (dz.trans zs) sp sq
  exact key _ d rfl d0 dvd_rfl dp fun q _ dq _ => dq

/-- **No shift of the first step survives below the stopped step.**  A shift `u`, on `d` and below
`b`, preserving every grade `j` with `u + j < b` does not exist.  This removes a cap of cost `u`
below the stopped step. -/
theorem no_shift_below {d b u : ℕ} (b0 : 0 < b) (db : d ∣ b)
    (stable : Stable Y n b) (least : ∀ q, 0 < q → d ∣ q → Closed Y n q → b ∣ q)
    (du : d ∣ u) (u0 : 0 < u) (ub : u < b)
    (keeps : ∀ z, 0 < z → z ∣ u → z ∣ b → ∀ j, 0 < j → u + j < b → ∀ x, Admitted n z j x →
      Y j (x + u) = Y j x) : False := by
  set z := Nat.gcd u b with hz
  have z0 : 0 < z := Nat.gcd_pos_of_pos_left _ u0
  have zu : z ∣ u := Nat.gcd_dvd_left _ _
  have zb : z ∣ b := Nat.gcd_dvd_right _ _
  have dz : d ∣ z := Nat.dvd_gcd du db
  have zlt : z < b := (Nat.le_of_dvd u0 zu).trans_lt ub
  have hzu : Preserves Y n z u := by
    intro v v0 hv x hx
    have : u + z ≤ b := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub zb zu)
      omega
    exact keeps z z0 zu zb v v0 (by omega) x hx
  obtain ⟨s, s0, zs, hs, hmin⟩ := exists_successor u0 zu hzu
  have su : s ∣ u := hmin u zu hzu
  have sb : s ∣ b := hmin b zb (stable.closed b0 z z0 zb)
  have sz : s = z := Nat.dvd_antisymm (Nat.dvd_gcd su sb) zs
  have : b ∣ z := least z z0 dz (Stable.closed z0 (sz ▸ hs))
  exact absurd (Nat.le_of_dvd z0 this) (by omega)

/-- The hypotheses of the growth are satisfiable: a constant table stops at its first step. -/
example : Stable (fun _ _ => (0 : ℤ)) 0 2 := fun _ _ _ _ _ => rfl

end SkewExistenceAyb.History
