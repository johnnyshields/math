/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Regular

/-!
# `lem:original-stop`: the induction on the grade

The true lifts at every grade of the progression, and from them the period of the lists `Z^v` at
every position of the box off the simultaneous pairs.

The trial divisor `q` is a parameter: the conclusion is `eq:original-stop` for the grid of `Y'`
assumed in `StopData`.  With `q = E` that grid is the definition of `E`; the grid on `d` needed
for `d ∣ E` is in `Support.lean`.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- The shifts counted at the grade `v`: the period `p`, the spacing `L`, and every active shift
`x + z` of a positive representative `x` with `z + v ≤ R`. -/
def shiftGroup (Y : ℕ → ℕ → K) (n q ℓ P R v : ℕ) : AddSubgroup ℤ :=
  AddSubgroup.closure ({((q * (ℓ * P) : ℕ) : ℤ), ((q * ℓ : ℕ) : ℤ)} ∪
    {g | ∃ x z : ℕ, 0 < x ∧ x ≤ q * (ℓ * P) ∧ z + v ≤ R ∧ tabC Y n z x ≠ 0 ∧ g = x + z})

namespace StopData

variable {X Y : ℕ → ℕ → K} {n e a H Q R q ℓ P h j0 : ℕ} {c : ZMod ℓ → K}
  [NeZero ℓ] [NeZero P]

/-- **The induction of `lem:original-stop`**: true lifts at every grade with `q ∤ a + r`. -/
theorem lifted [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) :
    ∀ r ≤ R, ¬q ∣ a + r → Lifted X n e a H q ℓ P r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr off
    refine D.lifted_step hr off fun w hw dv => ih w hw (by omega) fun c1 => off ?_
    have := Nat.dvd_add c1 dv
    rwa [show a + w + (r - w) = a + r by omega] at this

/-- A positive representative on `q` is read on the cycle. -/
theorem siteRep_cls (D : StopData X Y n e a H Q R q ℓ P h j0 c) {x : ℕ} (x0 : 0 < x)
    (xp : x ≤ q * (ℓ * P)) (qx : (q : ℤ) ∣ x) : siteRep q (cls q (ℓ * P) x) = x := by
  obtain ⟨b1, b2, -⟩ := D.rep_bounds (cls q (ℓ * P) x)
  have dv := D.rep_cls qx
  have small : |(x : ℤ) - siteRep q (cls q (ℓ * P) x)| < ((q * (ℓ * P) : ℕ) : ℤ) := by
    rw [abs_lt]
    omega
  have := Int.eq_zero_of_abs_lt_dvd dv small
  omega

/-- A shift counted at `v` is on `q`, and it is a period of the lists `Z^v` on both cycles. -/
theorem shift_period [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {v : ℕ} (hv : v ≤ R)
    {g : ℤ} (hg : g ∈ shiftGroup Y n q ℓ P R v) :
    (q : ℤ) ∣ g ∧
      (∀ u : ZMod (q * (ℓ * P)), regW X n a q (q * (ℓ * P)) v (u + (g : ZMod (q * (ℓ * P))))
        = regW X n a q (q * (ℓ * P)) v u) ∧
      (¬q ∣ a + v → ∀ y : ZMod (ℓ * P),
        cycW X n a q (ℓ * P) v (y + cls q (ℓ * P) g) = cycW X n a q (ℓ * P) v y) := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have : NeZero (q * (ℓ * P)) := ⟨p0.ne'⟩
  have qp := D.q_p
  have qL' := D.q_L
  unfold shiftGroup at hg
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    rcases hg with hg | ⟨x, z, x0, xp, zv, hC, rfl⟩
    · rcases hg with rfl | hg
      · refine ⟨qp, fun u => by rw [Int.cast_natCast, ZMod.natCast_self, add_zero],
          fun _ y => ?_⟩
        have := D.cls_add_p (s := 0) (dvd_zero _)
        rw [zero_add] at this
        have e0 : cls q (ℓ * P) 0 = 0 := by simp [cls]
        rw [this, e0, add_zero]
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        refine ⟨qL', fun u => ?_, fun off y => ?_⟩
        · rw [Int.cast_natCast]
          exact (D.regular_period v hv).1 u
        · have low : ∀ w < v, q ∣ v - w → Lifted X n e a H q ℓ P w := fun w hw dv =>
            D.lifted w (by omega) fun c1 => off (by
              have := Nat.dvd_add c1 dv
              rwa [show a + w + (v - w) = a + v by omega] at this)
          have lm : cls q (ℓ * P) ((q * ℓ : ℕ) : ℤ) ∈ lam ℓ P := by
            rw [Nat.cast_mul q, D.cls_mul]
            exact (D.mem_lam _).2 dvd_rfl
          exact (D.averages hv off low).1 v le_rfl (by simp) _
            (AddSubgroup.subset_closure (Or.inl lm)) y
    · have q_z : q ∣ z := by
        by_contra c1
        exact c1 (D.C_support (by omega) hC).2
      have qx : (q : ℤ) ∣ x := (D.C_support (by omega) hC).1
      have qz : (q : ℤ) ∣ z := Int.natCast_dvd_natCast.2 q_z
      refine ⟨dvd_add qx qz, fun u => ?_, fun off y => ?_⟩
      · have hx : posRep (q * (ℓ * P)) (x : ZMod (q * (ℓ * P))) = x := by
          unfold posRep
          rw [ZMod.val_natCast]
          rcases xp.lt_or_eq with lt | eq
          · rw [Nat.mod_eq_of_lt lt, ite_eq_right x0.ne']
          · rw [eq, Nat.mod_self, ite_eq_left rfl]
        have := D.regular_shift (z := z) (w := v) zv (x : ZMod (q * (ℓ * P))) (by rwa [hx]) u
        rwa [show (((x : ℤ) + z : ℤ) : ZMod (q * (ℓ * P)))
          = (x : ZMod (q * (ℓ * P))) + z by push_cast; ring]
      · have vz : v + z ≤ R := by omega
        have off' : ¬q ∣ a + (v + z) := fun c1 => off <| by
          rw [← add_assoc] at c1
          exact (Nat.dvd_add_left q_z).1 c1
        have low : ∀ w < v + z, q ∣ v + z - w → Lifted X n e a H q ℓ P w := fun w hw dv =>
          D.lifted w (by omega) fun c1 => off' (by
            have := Nat.dvd_add c1 dv
            rwa [show a + w + (v + z - w) = a + (v + z) by omega] at this)
        have e1 : cls q (ℓ * P) ((x : ℤ) + z)
            = cls q (ℓ * P) x + ((z / q : ℕ) : ZMod (ℓ * P)) := by
          rw [D.cls_add qx]
          congr 1
          unfold cls
          rw [← Int.natCast_ediv, Int.cast_natCast]
        by_cases x1 : listC Y n q (ℓ * P) c z (cls q (ℓ * P) x) = 0
        · -- an exceptional leading value sits at a multiple of `L`
          have z0 : z = 0 := by
            by_contra z0
            rw [listC, ite_eq_right z0] at x1
            unfold cycV at x1
            rw [D.siteRep_cls x0 xp qx] at x1
            exact hC x1
          subst z0
          have size := D.numbers.2.2.2.1
          have := D.H_pos
          have Lx : ((q * ℓ : ℕ) : ℤ) ∣ (x : ℤ) := by
            have bad : ¬(Safe q ℓ H x ∨ (h : ZMod ℓ) ≠ 0) := by
              intro st
              apply hC
              rw [D.leading x (by omega) (by omega) (by omega) qx st, ← D.C0_cycle]
              exact x1
            push Not at bad
            have LH : ((q * ℓ : ℕ) : ℤ) ∣ (H : ℤ) := by
              rw [D.H_eq]
              exact Int.natCast_dvd_natCast.2
                (mul_dvd_mul_left q ((ZMod.natCast_eq_zero_iff _ _).1 bad.2))
            have := dvd_add (not_not.1 bad.1) LH
            rwa [sub_add_cancel] at this
          have xΛ : cls q (ℓ * P) x ∈ lam ℓ P := by
            obtain ⟨t, ht⟩ := Lx
            rw [ht, Nat.cast_mul q, mul_assoc, D.cls_mul]
            exact (D.mem_lam _).2 (dvd_mul_right _ _)
          have := (D.averages vz off' low).1 v (by omega)
            (by rw [Nat.add_zero, Nat.sub_self]; exact dvd_zero _) _
            (AddSubgroup.subset_closure (Or.inl xΛ)) y
          rw [Nat.cast_zero, add_zero]
          exact this
        have := (D.averages vz off' low).2 z v (by omega)
          (by rwa [show v + z - v = z by omega]) _ x1 y
        rwa [e1]
  | zero =>
    refine ⟨dvd_zero _, fun u => by simp, fun _ y => ?_⟩
    have e0 : cls q (ℓ * P) 0 = 0 := by simp [cls]
    rw [e0, add_zero]
  | add s t _ _ hs ht =>
    refine ⟨dvd_add hs.1 ht.1, fun u => ?_, fun off y => ?_⟩
    · rw [Int.cast_add, ← add_assoc, ht.2.1, hs.2.1]
    · rw [D.cls_add hs.1, ← add_assoc, ht.2.2 off, hs.2.2 off]
  | neg s _ hs =>
    refine ⟨hs.1.neg_right, fun u => ?_, fun off y => ?_⟩
    · have := hs.2.1 (u + ((-s : ℤ) : ZMod (q * (ℓ * P))))
      rw [Int.cast_neg, neg_add_cancel_right] at this
      rw [Int.cast_neg]
      exact this.symm
    · have e1 : cls q (ℓ * P) (-s) + cls q (ℓ * P) s = 0 := by
        rw [← D.cls_add hs.1.neg_right, neg_add_cancel]
        simp [cls]
      have := hs.2.2 off (y + cls q (ℓ * P) (-s))
      rw [add_assoc, e1, add_zero] at this
      exact this.symm

/-- The period on a class on `q` in the first exponent. -/
private theorem mixed [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {v : ℕ} (hv : v ≤ R)
    (off : ¬q ∣ a + v) {g : ℤ} (hg : g ∈ shiftGroup Y n q ℓ P R v) {y : ℤ} (qy : (q : ℤ) ∣ y)
    (y0 : -(e : ℤ) ≤ y) (y1 : y + a + v ≤ n + e) (z0 : -(e : ℤ) ≤ y + g)
    (z1 : y + g + a + v ≤ n + e) (yn : y ≠ n) (zn : y + g ≠ n) :
    tabZ X n a v (y + g) = tabZ X n a v y := by
  obtain ⟨qg, -, per⟩ := D.shift_period hv hg
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.e_lt_L
  -- an unsafe position of the box is below the axis
  have side : ∀ s : ℤ, s + a + v ≤ n + e → s ≠ n → Safe q ℓ H s ∨ s < n := by
    intro s s1 sn
    by_cases ss : Safe q ℓ H s
    · exact Or.inl ss
    refine Or.inr (lt_of_le_of_ne ?_ sn)
    by_contra c1
    have d := dvd_sub (not_not.1 ss) D.L_nH
    rw [show s - H - ((n : ℤ) - H) = s - n by ring] at d
    have := Int.le_of_dvd (by omega) d
    omega
  have L := D.lifted v hv off
  rw [L (y + g) z0 z1 (dvd_add qy qg) (side _ z1 zn), L y y0 y1 qy (side _ y1 yn), D.cls_add qy,
    per off]

/-- **`eq:original-stop`** for the grid of `Y'` of the data: at every grade `v ≤ R` the list `Z^v`
has every counted shift as a period at the positions of the box, blank strips included, off the
simultaneous pairs on `q` and off the two axes. -/
theorem original_stop [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {v : ℕ}
    (hv : v ≤ R) {g : ℤ} (hg : g ∈ shiftGroup Y n q ℓ P R v) {y : ℤ}
    (pair : ¬((q : ℤ) ∣ y ∧ (q : ℤ) ∣ y + a + v))
    (y0 : -(e : ℤ) ≤ y) (y1 : y + a + v ≤ n + e) (z0 : -(e : ℤ) ≤ y + g)
    (z1 : y + g + a + v ≤ n + e) (yn : y ≠ n) (zn : y + g ≠ n) (ym : y + a + v ≠ 0)
    (zm : y + g + a + v ≠ 0) :
    tabZ X n a v (y + g) = tabZ X n a v y := by
  obtain ⟨qg, reg, -⟩ := D.shift_period hv hg
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have qn : (q : ℤ) ∣ n := Int.natCast_dvd_natCast.2 D.q_n
  by_cases qy : (q : ℤ) ∣ y
  · have off : ¬q ∣ a + v := fun c1 => pair ⟨qy, by
      rw [add_assoc, ← Nat.cast_add]
      exact dvd_add qy (Int.natCast_dvd_natCast.2 c1)⟩
    exact D.mixed hv off hg qy y0 y1 z0 z1 yn zn
  by_cases qs : (q : ℤ) ∣ y + a + v
  · -- the other mixed class, by reflection
    have off : ¬q ∣ a + v := fun c1 => qy <| by
      have := dvd_sub qs (Int.natCast_dvd_natCast.2 c1)
      rwa [show y + a + v - ((a + v : ℕ) : ℤ) = y by push_cast; ring] at this
    have r1 := D.Z_reflect v ((n : ℤ) - a - v - y)
    have r2 := D.Z_reflect v ((n : ℤ) - a - v - y - g)
    rw [show (n : ℤ) - a - v - (n - a - v - y) = y by ring] at r1
    rw [show (n : ℤ) - a - v - (n - a - v - y - g) = y + g by ring] at r2
    have qy' : (q : ℤ) ∣ (n : ℤ) - a - v - y := by
      have := dvd_sub qn qs
      rwa [show (n : ℤ) - (y + a + v) = n - a - v - y by ring] at this
    have := D.mixed hv off ((shiftGroup Y n q ℓ P R v).neg_mem hg) (y := (n : ℤ) - a - v - y) qy'
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← sub_eq_add_neg] at this
    rw [r1, r2, this]
  -- the regular classes
  have off1 : ¬(q : ℤ) ∣ y + g := fun c1 => qy (by simpa using dvd_sub c1 qg)
  have off2 : ¬(q : ℤ) ∣ y + g + a + v := fun c1 => qs (by
    have := dvd_sub c1 qg
    rwa [show y + g + a + v - g = y + a + v by ring] at this)
  rw [D.regular_lift hv z0 z1 off1 off2, D.regular_lift hv y0 y1 qy qs, Int.cast_add, reg]

/-- When the counted shifts generate the grid, `Z^v` is constant on each class of the box off the
simultaneous pairs: the `q`-period of `eq:original-stop`. -/
theorem original_stop_period [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {v : ℕ}
    (hv : v ≤ R) (gen : (q : ℤ) ∈ shiftGroup Y n q ℓ P R v) {y : ℤ}
    (pair : ¬((q : ℤ) ∣ y ∧ (q : ℤ) ∣ y + a + v))
    (y0 : -(e : ℤ) ≤ y) (y1 : y + q + a + v ≤ n + e) (yn : y ≠ n) (zn : y + q ≠ n)
    (ym : y + a + v ≠ 0) (zm : y + q + a + v ≠ 0) :
    tabZ X n a v (y + q) = tabZ X n a v y :=
  D.original_stop hv gen pair y0 (by have := D.q_pos; omega) (by omega) y1 yn zn ym zm

end StopData

end SkewExistenceAyb.OriginalStop
