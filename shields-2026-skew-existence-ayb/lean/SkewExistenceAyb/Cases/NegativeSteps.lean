/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeInduction
import SkewExistenceAyb.Algebra.Age

/-!
# The induction on the grade: the steps off `q ℤ`, the leading rows and the list on `q ℤ`

The second half of the induction of `subsec:negative-ages` (`Data.good`).
-/

namespace SkewExistenceAyb.Induction

open Finset Function

namespace Data

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M : ℕ}

/-! ## The steps `p` and `q` off `q ℤ` -/

/-- The two lifts of the first support site have the same leading coefficient. -/
theorem V0_lift (D : Data X Y m n p q l r t M) :
    V Y n 0 (n - t) ≠ 0 ∧ V Y n 0 (n - t - p) = V Y n 0 (n - t) ∧ q ∣ t := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have tn := D.tn
  have ne : V Y n 0 (n - t) ≠ 0 := by
    unfold V Guard.layer
    rw [ite_eq_left (by omega), show n + 0 - (n - t) = t by omega]
    exact D.lead
  refine ⟨ne, (D.same 0 q0).symm, ?_⟩
  obtain ⟨d, -, -⟩ := D.lead_site ne
  have := Nat.dvd_sub D.qn d
  rwa [show n - (n - t) = t by omega] at this

/-- A position off `q ℤ` carries no leading coefficient of either array. -/
theorem off_q (D : Data X Y m n p q l r t M) {y : ℤ} (yn : y ≤ n) (ly : (l : ℤ) ∣ y)
    (qy : ¬(q : ℤ) ∣ y) :
    V Y n 0 ((n : ℤ) - y).toNat = 0 ∧ l ∣ ((n : ℤ) - y).toNat ∧
      X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) = 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have bz : ((((n : ℤ) - y).toNat : ℕ) : ℤ) = n - y := Int.toNat_of_nonneg (by omega)
  have qn : (q : ℤ) ∣ n := by exact_mod_cast D.qn
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨d, -, -⟩ := D.lead_site h
    refine qy ?_
    have d' : (q : ℤ) ∣ (((n : ℤ) - y).toNat : ℤ) := by exact_mod_cast d
    rw [bz] at d'
    have := dvd_sub qn d'
    rwa [sub_sub_cancel] at this
  · have : (l : ℤ) ∣ ((((n : ℤ) - y).toNat : ℕ) : ℤ) := by
      rw [bz]
      exact dvd_sub (by exact_mod_cast ln) ly
    exact_mod_cast this
  · refine D.off fun d => qy ?_
    have d' : (q : ℤ) ∣ (((n : ℤ) - y).toNat : ℤ) := by exact_mod_cast D.qp.trans d
    rw [bz] at d'
    have := dvd_sub qn d'
    rwa [sub_sub_cancel] at this

/-- The second family of terms of the square vanishes on a settled row. -/
theorem row_term (D : Data X Y m n p q l r t M) {w s : ℕ} (wq : w < q) {y x : ℤ}
    (ly : (l : ℤ) ∣ y) (yn : y ≤ n) (_yH : -((m - n : ℕ) : ℤ) ≤ y)
    (row : RowZero X Y m n q l r w ((n : ℤ) - y).toNat) (s1 : 1 ≤ s) (sw : s ≤ w) :
    V Y n s ((n : ℤ) - y).toNat
      * (F X m n q l r (w - s) ((x / l : ℤ) : ZMod (q / l))
        - F X m n q l r (w - s) (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l))
            + ((s / l : ℕ) : ZMod (q / l)))) = 0 := by
  obtain ⟨l0, q0, p0, ln, -⟩ := D.facts
  have nm := D.guard.nm
  by_cases h : V Y n s ((n : ℤ) - y).toNat = 0
  · rw [h, zero_mul]
  have lc : l ∣ ((n : ℤ) - y).toNat := by
    have : (l : ℤ) ∣ (((n : ℤ) - y).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      exact dvd_sub (by exact_mod_cast ln) ly
    exact_mod_cast this
  have ls := (D.toNegative.cost lc (show s < q by omega) h).1
  have es := D.sig_eq (b := ((n : ℤ) - y).toNat) (x := y) ls ly (by omega)
  have := row s s1 sw h ((x / l : ℤ) : ZMod (q / l))
  rw [es, ← add_assoc] at this
  rw [this, sub_self, mul_zero]

/-- **The `p`-step** off `q ℤ`, from the two comparisons at `t` and `t + p`, given the rows of
the positions up to `B`. -/
theorem p_step (D : Data X Y m n p q l r t M) {w : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) {B : ℤ}
    (rows : ∀ y : ℤ, (l : ℤ) ∣ y → -((m - n : ℕ) : ℤ) ≤ y → y ≤ B → ¬(q : ℤ) ∣ y →
      RowZero X Y m n q l r w ((n : ℤ) - y).toNat)
    {J : ℤ} (lJ : (l : ℤ) ∣ J) (qJ : ¬(q : ℤ) ∣ J) (JH : -((m - n : ℕ) : ℤ) ≤ J)
    (JB : J + p ≤ B) (Jn : J + p ≤ (n : ℤ) - l) (Jt : J + p ≤ (n : ℤ) + (M - m - r : ℕ) - w) :
    T X m n r w (J + p) = T X m n r w J := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  obtain ⟨V0, Vp, qt⟩ := D.V0_lift
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qtle := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  have tp : t < p := by omega
  have lt' : (l : ℤ) ∣ t := by exact_mod_cast lt
  have lp' : (l : ℤ) ∣ p := by exact_mod_cast lp
  have qt' : (q : ℤ) ∣ t := by exact_mod_cast qt
  have qp' : (q : ℤ) ∣ p := by exact_mod_cast D.qp
  -- the second lift has the same shift class and the same layers
  have cls : ((((t + p : ℕ) : ℤ) / l : ℤ) : ZMod (q / l)) = (((t : ℤ) / l : ℤ) : ZMod (q / l)) := by
    rw [Nat.cast_add, Int.add_ediv_of_dvd_right lp', Int.cast_add, D.cast_qmul qp', add_zero]
  have layers : ∀ s, s ≤ w → V Y n s ((n : ℤ) - ((t + p : ℕ) : ℤ)).toNat
      = V Y n s ((n : ℤ) - (t : ℤ)).toNat := by
    intro s sw
    rw [show ((n : ℤ) - ((t + p : ℕ) : ℤ)).toNat = n - t - p by omega,
      show ((n : ℤ) - (t : ℤ)).toNat = n - t by omega]
    exact (D.same s (by omega)).symm
  have xoff : ∀ x : ℤ, x = t ∨ x = ((t + p : ℕ) : ℤ) →
      X ((n : ℤ) - x).toNat (m - ((n : ℤ) - x).toNat) = 0 := by
    rintro x (rfl | rfl)
    · exact D.off_of_range (by omega) (by omega) (by omega)
    · refine D.off fun d => ?_
      have pm : (p : ℤ) ∣ m := by exact_mod_cast D.guard.p_dvd
      have d' : (p : ℤ) ∣ ((((n : ℤ) - ((t + p : ℕ) : ℤ)).toNat : ℕ) : ℤ) := by exact_mod_cast d
      rw [Int.toNat_of_nonneg (by omega)] at d'
      have := dvd_sub (dvd_sub pm d') (dvd_refl (p : ℤ))
      rw [show (m : ℤ) - ((n : ℤ) - ((t + p : ℕ) : ℤ)) - p = ((m - n : ℕ) : ℤ) + t by
        push_cast
        omega] at this
      have := Int.le_of_dvd (by omega) this
      omega
  -- one comparison: the lift `x`, the row `y`
  have compare : ∀ x y : ℤ, x = t ∨ x = ((t + p : ℕ) : ℤ) → (l : ℤ) ∣ y → ¬(q : ℤ) ∣ y →
      -((m - n : ℕ) : ℤ) ≤ y → y ≤ B → y ≤ (n : ℤ) - l → x + y ≤ J + p + t →
      x + y + w ≤ (n : ℤ) + (M - m - r : ℕ) → y ≤ (n : ℤ) + (M - m - r : ℕ) - w →
      V Y n 0 ((n : ℤ) - (t : ℤ)).toNat * (T X m n r w y - T X m n r w (x + y))
        + ∑ s ∈ Ico 1 (w + 1), V Y n s ((n : ℤ) - (t : ℤ)).toNat
          * (F X m n q l r (w - s) ((y / l : ℤ) : ZMod (q / l))
            - F X m n q l r (w - s) ((((t : ℤ) / l : ℤ) : ZMod (q / l))
              + ((y / l : ℤ) : ZMod (q / l)) + ((s / l : ℕ) : ZMod (q / l)))) = 0 := by
    intro x y hx ly qy yH yB yn _ top yR
    have lx : (l : ℤ) ∣ x := by
      rcases hx with rfl | rfl
      · exact lt'
      · exact_mod_cast Nat.dvd_add lt lp
    have x0 : 0 ≤ x := by rcases hx with rfl | rfl <;> omega
    have xn : x ≤ (n : ℤ) - l := by
      have : l ≤ p := Nat.le_of_dvd p0 lp
      rcases hx with rfl | rfl <;> omega
    have off := D.off_q (y := y) (by omega) ly qy
    have key := D.csquare (x := x) (y := y) wq hw IH lx ly xn yn (by omega) yH (by omega) top
      (fun _ _ _ _ => by rcases hx with rfl | rfl <;> omega) (fun _ _ _ _ => by omega)
      (Or.inl ⟨xoff x hx, off.2.2⟩)
    rw [off.1, zero_mul, add_zero] at key
    have e1 : V Y n 0 ((n : ℤ) - x).toNat = V Y n 0 ((n : ℤ) - (t : ℤ)).toNat := by
      rcases hx with rfl | rfl
      exacts [rfl, layers 0 (Nat.zero_le _)]
    have e2 : ((x / l : ℤ) : ZMod (q / l)) = (((t : ℤ) / l : ℤ) : ZMod (q / l)) := by
      rcases hx with rfl | rfl
      exacts [rfl, cls]
    rw [e1] at key
    rw [← key]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [mem_Ico] at hs
    have e3 : V Y n s ((n : ℤ) - x).toNat = V Y n s ((n : ℤ) - (t : ℤ)).toNat := by
      rcases hx with rfl | rfl
      exacts [rfl, layers s (by omega)]
    rw [e3, e2, D.row_term wq ly (by omega) yH (rows y ly yH yB qy) hs.1 (by omega), add_zero]
  have V0' : V Y n 0 ((n : ℤ) - (t : ℤ)).toNat ≠ 0 := by
    rwa [show ((n : ℤ) - (t : ℤ)).toNat = n - t by omega]
  rcases le_or_gt (-((m - n : ℕ) : ℤ) + t) J with c | c
  · -- the same start
    have ly : (l : ℤ) ∣ J - t := dvd_sub lJ lt'
    have qy : ¬(q : ℤ) ∣ J - t := fun d => qJ (by
      have := dvd_add d qt'
      rwa [sub_add_cancel] at this)
    have e1 := compare t (J - t) (Or.inl rfl) ly qy (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have e2 := compare ((t + p : ℕ) : ℤ) (J - t) (Or.inr rfl) ly qy (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [show (t : ℤ) + (J - t) = J by ring] at e1
    rw [show ((t + p : ℕ) : ℤ) + (J - t) = J + p by push_cast; ring] at e2
    have := e2.trans e1.symm
    have h := mul_left_cancel₀ V0' (add_right_cancel this)
    linear_combination -h
  · -- the same landing
    have qJp : ¬(q : ℤ) ∣ J + p := fun d => qJ (by
      have := dvd_sub d qp'
      rwa [add_sub_cancel_right] at this)
    have e1 := compare t (J + p) (Or.inl rfl) (dvd_add lJ lp') qJp (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have e2 := compare ((t + p : ℕ) : ℤ) J (Or.inr rfl) lJ qJ JH (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have cyc : (((J + p) / l : ℤ) : ZMod (q / l)) = ((J / l : ℤ) : ZMod (q / l)) := by
      rw [Int.add_ediv_of_dvd_right lp', Int.cast_add, D.cast_qmul qp', add_zero]
    rw [cyc, show (t : ℤ) + (J + p) = J + p + t by ring] at e1
    rw [show ((t + p : ℕ) : ℤ) + J = J + p + t by push_cast; ring] at e2
    have := e1.trans e2.symm
    have h := mul_left_cancel₀ V0' (add_right_cancel this)
    linear_combination h

/-- A value of the window off `q ℤ`, read on the cycle of length `p`. -/
theorem p_value (D : Data X Y m n p q l r t M) {w : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) {B : ℤ}
    (rows : ∀ y : ℤ, (l : ℤ) ∣ y → -((m - n : ℕ) : ℤ) ≤ y → y ≤ B → ¬(q : ℤ) ∣ y →
      RowZero X Y m n q l r w ((n : ℤ) - y).toNat)
    {y : ℤ} (ly : (l : ℤ) ∣ y) (qy : ¬(q : ℤ) ∣ y) (yH : -((m - n : ℕ) : ℤ) ≤ y)
    (yB : y ≤ B) (yn : y ≤ (n : ℤ) - l) (yt : y ≤ (n : ℤ) + (M - m - r : ℕ) - w)
    (pB : (p : ℤ) ≤ B) : T X m n r w y = T X m n r w (y % p) := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have bound := D.bound
  have qtle := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  have lp' : (l : ℤ) ∣ p := by exact_mod_cast lp
  have qp' : (q : ℤ) ∣ p := by exact_mod_cast D.qp
  have lple : l ≤ p := Nat.le_of_dvd p0 lp
  have main : ∀ k : ℕ, ∀ y : ℤ, y.natAbs = k → (l : ℤ) ∣ y → ¬(q : ℤ) ∣ y →
      -((m - n : ℕ) : ℤ) ≤ y → y ≤ B → y ≤ (n : ℤ) - l →
      y ≤ (n : ℤ) + (M - m - r : ℕ) - w → T X m n r w y = T X m n r w (y % p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro y yk ly qy yH yB yn yt
    rcases lt_or_ge y 0 with neg | pos
    · have qy' : ¬(q : ℤ) ∣ y + p := fun d => qy (by
        have := dvd_sub d qp'
        rwa [add_sub_cancel_right] at this)
      have step := D.p_step wq hw IH rows ly qy yH (by omega) (by omega) (by omega)
      have e : y % (p : ℤ) = y + p := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [e, step]
    rcases lt_or_ge y p with small | large
    · rw [Int.emod_eq_of_lt pos small]
    have qy' : ¬(q : ℤ) ∣ y - p := fun d => qy (by
      have := dvd_add d qp'
      rwa [sub_add_cancel] at this)
    have step := D.p_step wq hw IH rows (J := y - p) (dvd_sub ly lp') qy' (by omega) (by omega)
      (by omega) (by omega)
    rw [sub_add_cancel] at step
    rw [step, ih (y - p).natAbs (by omega) (y - p) rfl (dvd_sub ly lp') qy' (by omega)
      (by omega) (by omega) (by omega), Int.sub_emod_right]
  exact main y.natAbs y rfl ly qy yH yB yn yt

/-- **The `q`-step** off `q ℤ`: the list is read on the cycle of length `q`. -/
theorem q_value (D : Data X Y m n p q l r t M) {w : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w)
    (free : ∀ b ≤ m, l ∣ b → V Y n 0 b = 0 → RowZero X Y m n q l r w b)
    {y : ℤ} (ly : (l : ℤ) ∣ y) (qy : ¬(q : ℤ) ∣ y) (yH : -((m - n : ℕ) : ℤ) ≤ y)
    (yn : y ≤ (n : ℤ) - l) (yt : y ≤ (n : ℤ) + (M - m - r : ℕ) - w) :
    T X m n r w y = F X m n q l r w ((y / l : ℤ) : ZMod (q / l)) := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qtle := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  have lp' : (l : ℤ) ∣ p := by exact_mod_cast lp
  have qp' : (q : ℤ) ∣ p := by exact_mod_cast D.qp
  have lq'' : (l : ℤ) ∣ q := by exact_mod_cast lq
  have lple : l ≤ p := Nat.le_of_dvd p0 lp
  have rows : ∀ y : ℤ, (l : ℤ) ∣ y → -((m - n : ℕ) : ℤ) ≤ y → y ≤ (n : ℤ) → ¬(q : ℤ) ∣ y →
      RowZero X Y m n q l r w ((n : ℤ) - y).toNat := fun y ly yH yn qy => by
    have off := D.off_q yn ly qy
    exact free _ (by omega) off.2.1 off.1
  set W : ℤ → HField := fun z => T X m n r w (z % p) with hW
  have Wp : ∀ z k : ℤ, W (z + k * p) = W z := fun z k => by
    simp only [hW, Int.add_mul_emod_self_right]
  have value : ∀ z : ℤ, (l : ℤ) ∣ z → ¬(q : ℤ) ∣ z → -((m - n : ℕ) : ℤ) ≤ z →
      z ≤ (n : ℤ) - l → z ≤ (n : ℤ) + (M - m - r : ℕ) - w → T X m n r w z = W z :=
    fun z lz qz zH zn zt => D.p_value wq hw IH rows lz qz zH (by omega) zn zt (by omega)
  -- the shifts preserving the list off `q ℤ`
  set S : AddSubgroup ℤ :=
    { carrier := {z | (q : ℤ) ∣ z ∧ ∀ y : ℤ, (l : ℤ) ∣ y → ¬(q : ℤ) ∣ y → W (y + z) = W y}
      zero_mem' := ⟨dvd_zero _, fun y _ _ => by rw [add_zero]⟩
      add_mem' := by
        rintro a b ⟨qa, ha⟩ ⟨qb, hb⟩
        refine ⟨dvd_add qa qb, fun y ly qy => ?_⟩
        have qy' : ¬(q : ℤ) ∣ y + a := fun d => qy (by
          have := dvd_sub d qa
          rwa [add_sub_cancel_right] at this)
        rw [← add_assoc, hb _ (dvd_add ly (lq''.trans qa)) qy', ha y ly qy]
      neg_mem' := by
        rintro a ⟨qa, ha⟩
        refine ⟨dvd_neg.2 qa, fun y ly qy => ?_⟩
        have qy' : ¬(q : ℤ) ∣ y + -a := fun d => qy (by
          have := dvd_add d qa
          rwa [neg_add_cancel_right] at this)
        have := ha _ (dvd_add ly (lq''.trans (dvd_neg.2 qa))) qy'
        rw [neg_add_cancel_right] at this
        exact this.symm } with hS
  have pS : (p : ℤ) ∈ S := ⟨qp', fun y _ _ => by
    have := Wp y 1
    rwa [one_mul] at this⟩
  -- an active small site acts
  have small : ∀ j : ℕ, j < p → Y (n - j) j ≠ 0 → (j : ℤ) ∈ S := by
    intro j jp ne
    have jn : j ≤ n := by omega
    have Vj : V Y n 0 (n - j) ≠ 0 := by
      unfold V Guard.layer
      rwa [ite_eq_left (by omega), show n + 0 - (n - j) = j by omega]
    obtain ⟨d, dp, dn⟩ := D.lead_site Vj
    have qj : q ∣ j := by
      have := Nat.dvd_sub D.qn d
      rwa [show n - (n - j) = j by omega] at this
    have qj' : (q : ℤ) ∣ j := by exact_mod_cast qj
    have lj : (l : ℤ) ∣ j := lq''.trans qj'
    have j0 : 0 < j := by omega
    refine ⟨qj', fun y ly qy => ?_⟩
    set yk : ℕ → ℤ := fun k => (y + k * j) % p with hyk
    have facts_k : ∀ k : ℕ, 0 ≤ yk k ∧ yk k < p ∧ (q : ℤ) ∣ yk k - y := by
      intro k
      refine ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), ?_⟩
      have e : yk k - y = k * j - p * ((y + k * j) / p) := by
        simp only [hyk, Int.emod_def]
        ring
      rw [e]
      exact dvd_sub (qj'.mul_left _) (qp'.mul_right _)
    set g : HField := ∑ s ∈ Ico 1 (w + 1), V Y n s ((n : ℤ) - (j : ℤ)).toNat
      * (F X m n q l r (w - s) ((y / l : ℤ) : ZMod (q / l))
        - F X m n q l r (w - s) (((y / l : ℤ) : ZMod (q / l))
          + ((s / l : ℕ) : ZMod (q / l)))) with hg
    have V0j : V Y n 0 ((n : ℤ) - (j : ℤ)).toNat ≠ 0 := by
      rwa [show ((n : ℤ) - (j : ℤ)).toNat = n - j by omega]
    have eq : ∀ k : ℕ, V Y n 0 ((n : ℤ) - (j : ℤ)).toNat * (W (y + k * j) - W (y + (k + 1 : ℕ) * j))
        + g = 0 := by
      intro k
      obtain ⟨k0, kp, qk⟩ := facts_k k
      have lk : (l : ℤ) ∣ yk k := by
        have := dvd_add (lq''.trans qk) ly
        rwa [sub_add_cancel] at this
      have qyk : ¬(q : ℤ) ∣ yk k := fun d => qy (by
        have := dvd_sub d qk
        rwa [sub_sub_cancel] at this)
      have offk := D.off_q (y := yk k) (by omega) lk qyk
      have xoff : X ((n : ℤ) - (j : ℤ)).toNat (m - ((n : ℤ) - (j : ℤ)).toNat) = 0 := by
        rw [show ((n : ℤ) - (j : ℤ)).toNat = n - j by omega]
        refine D.old q0 ?_
        exact Vj
      have key := D.csquare (x := (j : ℤ)) (y := yk k) wq hw IH lj lk (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (fun _ _ _ _ => by omega)
        (fun _ _ _ _ => by omega) (Or.inl ⟨xoff, offk.2.2⟩)
      rw [offk.1, zero_mul, add_zero] at key
      have cyc : ((yk k / l : ℤ) : ZMod (q / l)) = ((y / l : ℤ) : ZMod (q / l)) := by
        have e : yk k = y + (yk k - y) := by ring
        rw [e, Int.add_ediv_of_dvd_right (lq''.trans qk), Int.cast_add, D.cast_qmul qk, add_zero]
      have xc : (((j : ℤ) / l : ℤ) : ZMod (q / l)) = 0 := D.cast_qmul qj'
      have v1 : T X m n r w (yk k) = W (y + k * j) := by
        simp only [hW]
        rfl
      have v2 : T X m n r w ((j : ℤ) + yk k) = W (y + (k + 1 : ℕ) * j) := by
        have qjk : ¬(q : ℤ) ∣ (j : ℤ) + yk k := fun d => qyk (by
          have := dvd_sub d qj'
          rwa [add_sub_cancel_left] at this)
        rw [value _ (dvd_add lj lk) qjk (by omega) (by omega) (by omega)]
        simp only [hW, hyk]
        congr 1
        rw [Int.add_emod_emod]
        congr 1
        push_cast
        ring
      rw [← v1, ← v2, ← key]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      rw [mem_Ico] at hs
      rw [D.row_term wq lk (by omega) (by omega)
        (rows _ lk (by omega) (by omega) qyk) hs.1 (by omega), add_zero, cyc, xc, zero_add]
    have total : ∑ k ∈ range p, (V Y n 0 ((n : ℤ) - (j : ℤ)).toNat
        * (W (y + k * j) - W (y + (k + 1 : ℕ) * j)) + g) = 0 := sum_eq_zero fun k _ => eq k
    rw [sum_add_distrib, ← mul_sum, sum_range_sub' (fun k : ℕ => W (y + k * j)), sum_const,
      card_range, nsmul_eq_mul] at total
    have wrap : W (y + (p : ℤ) * j) = W y := by rw [mul_comm]; exact Wp y j
    rw [wrap, Nat.cast_zero, zero_mul, add_zero, sub_self, mul_zero, zero_add] at total
    have g0 : g = 0 := (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 p0.ne')
    have first := eq 0
    rw [g0, add_zero, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul] at first
    exact (sub_eq_zero.1 ((mul_eq_zero.1 first).resolve_left V0j)).symm
  have qS : (q : ℤ) ∈ S := by
    refine (AddSubgroup.closure_le _).2 ?_ D.gen
    rintro x (rfl | ⟨j, jp, ne, rfl⟩)
    exacts [pS, small j jp ne]
  -- reduce to `[0, q)`
  set y0 : ℤ := y % q with hy0
  have y00 := Int.emod_nonneg y (by omega : (q : ℤ) ≠ 0)
  have y01 := Int.emod_lt_of_pos y (by omega : (0 : ℤ) < q)
  have split : y = y0 + (y / q) * q := (Int.emod_add_ediv_mul y q).symm
  have ly0 : (l : ℤ) ∣ y0 := by
    rw [hy0, Int.emod_def]
    exact dvd_sub ly (lq''.mul_right _)
  have qy0 : ¬(q : ℤ) ∣ y0 := fun d => qy (by
    rw [split]
    exact dvd_add d (dvd_mul_left _ _))
  have mem : (y / q) * (q : ℤ) ∈ S := by
    have := AddSubgroup.zsmul_mem _ qS (y / q)
    rwa [smul_eq_mul] at this
  have cyc : ((y / l : ℤ) : ZMod (q / l)) = ((y0 / l : ℤ) : ZMod (q / l)) := by
    conv_lhs => rw [split]
    rw [Int.add_ediv_of_dvd_right (lq''.mul_left _), Int.cast_add,
      D.cast_qmul (dvd_mul_left _ _), add_zero]
  have val : ((l * (((y0 / l : ℤ) : ZMod (q / l))).val : ℕ) : ℤ) = y0 := by
    obtain ⟨e, he⟩ := ly0
    have e0 : 0 ≤ e := by
      have : 0 ≤ (l : ℤ) * e := he ▸ y00
      exact nonneg_of_mul_nonneg_right this (by omega)
    have eq : e < ((q / l : ℕ) : ℤ) := by
      have h1 : (l : ℤ) * e < l * ((q / l : ℕ) : ℤ) := by
        rw [← he, show (l : ℤ) * ((q / l : ℕ) : ℤ) = q by exact_mod_cast Nat.mul_div_cancel' lq]
        exact y01
      exact lt_of_mul_lt_mul_left h1 (by omega)
    obtain ⟨e', rfl⟩ := Int.eq_ofNat_of_zero_le e0
    rw [he, Int.mul_ediv_cancel_left _ (by omega : (l : ℤ) ≠ 0), Int.cast_natCast,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by exact_mod_cast eq), Nat.cast_mul]
  have Fv : F X m n q l r w ((y / l : ℤ) : ZMod (q / l)) = T X m n r w y0 := by
    rw [F, cyc, val]
  rw [Fv, value y ly qy yH yn yt,
    value y0 ly0 qy0 (by omega) (by omega) (by omega)]
  conv_lhs => rw [split]
  exact mem.2 y0 ly0 qy0

/-! ## The leading rows -/

/-- **The rows with a leading coefficient.** -/
theorem row_leading (D : Data X Y m n p q l r t M) {w b : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w)
    (free : ∀ b ≤ m, l ∣ b → V Y n 0 b = 0 → RowZero X Y m n q l r w b)
    (b0 : V Y n 0 b ≠ 0) : RowZero X Y m n q l r w b := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  obtain ⟨qb, bpos, bn⟩ := D.lead_site b0
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qtle := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  have lb : l ∣ b := lq.trans qb
  have bm : b ≤ m := by omega
  have qble := Nat.le_of_dvd bpos qb
  have qbn : b + q ≤ n := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub D.qn qb)
    omega
  have lq'' : (l : ℤ) ∣ q := by exact_mod_cast lq
  set x : ℤ := (n : ℤ) - b with hx
  have qx : (q : ℤ) ∣ x := dvd_sub (by exact_mod_cast D.qn) (by exact_mod_cast qb)
  have lx : (l : ℤ) ∣ x := lq''.trans qx
  have eb : ((n : ℤ) - x).toNat = b := by omega
  refine D.row_of_sum wq hw IH bm lb fun g => ?_
  set S : ZMod (q / l) → HField := fun g => ∑ s ∈ Ico 1 (w + 1), V Y n s b
    * (F X m n q l r (w - s) (g + sig n q l s b) - F X m n q l r (w - s) g) with hS
  change S g = 0
  have off : ∀ g : ZMod (q / l), g ≠ 0 → S g = 0 := by
    intro g g0
    have vg := D.val_lt g
    have gpos : 0 < l * g.val := Nat.mul_pos l0 (Nat.pos_of_ne_zero fun h =>
      g0 ((ZMod.val_eq_zero g).1 h))
    set y : ℤ := -(q : ℤ) + (l * g.val : ℕ) with hy
    have ly : (l : ℤ) ∣ y := dvd_add (dvd_neg.2 lq'') (by exact_mod_cast dvd_mul_right _ _)
    have qy : ¬(q : ℤ) ∣ y := fun d => by
      have d' : (q : ℤ) ∣ ((l * g.val : ℕ) : ℤ) := by
        have := dvd_add d (dvd_refl (q : ℤ))
        rwa [show y + q = ((l * g.val : ℕ) : ℤ) by rw [hy]; ring] at this
      have := Nat.le_of_dvd gpos (by exact_mod_cast d')
      omega
    have gy : ((y / l : ℤ) : ZMod (q / l)) = g := by
      rw [hy, Int.add_ediv_of_dvd_left (dvd_neg.2 lq''), Int.cast_add,
        D.cast_qmul (dvd_neg.2 dvd_rfl), zero_add, D.cast_val]
    have xc : ((x / l : ℤ) : ZMod (q / l)) = 0 := D.cast_qmul qx
    have old := D.old q0 b0
    have offy : X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) = 0 :=
      D.off_top (by omega) (by omega) (by omega)
    have key := D.csquare (x := x) (y := y) wq hw IH lx ly (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega)
      (Or.inl ⟨by rw [eb]; exact old, offy⟩)
    have z2 : V Y n 0 ((n : ℤ) - y).toNat = 0 := V_far (by omega)
    have qxy : ¬(q : ℤ) ∣ x + y := fun d => qy (by
      have := dvd_sub d qx
      rwa [add_sub_cancel_left] at this)
    have v1 := D.q_value wq hw IH free ly qy (by omega) (by omega) (by omega)
    have v2 := D.q_value wq hw IH free (dvd_add lx ly) qxy (by omega) (by omega) (by omega)
    have cyc : (((x + y) / l : ℤ) : ZMod (q / l)) = g := by
      rw [Int.add_ediv_of_dvd_left lx, Int.cast_add, xc, zero_add, gy]
    rw [gy] at v1
    rw [cyc] at v2
    rw [eb, z2, zero_mul, add_zero, v1, v2, sub_self, mul_zero, zero_add, gy, xc] at key
    simp only [hS]
    rw [← neg_eq_zero, ← sum_neg_distrib, ← key]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_Ico] at hs
    have second : V Y n s ((n : ℤ) - y).toNat
        * (F X m n q l r (w - s) 0
          - F X m n q l r (w - s) (0 + g + ((s / l : ℕ) : ZMod (q / l)))) = 0 := by
      by_cases h : V Y n s ((n : ℤ) - y).toNat = 0
      · rw [h, zero_mul]
      have le : ((n : ℤ) - y).toNat ≤ n + s := by
        by_contra c
        exact h (V_far (by omega))
      have lc : l ∣ ((n : ℤ) - y).toNat := by
        have : (l : ℤ) ∣ (((n : ℤ) - y).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg (by omega)]
          exact dvd_sub (by exact_mod_cast ln) ly
        exact_mod_cast this
      have row := D.row_top (b := ((n : ℤ) - y).toNat) wq hw IH (by omega) lc (by omega)
      have := D.row_term (x := x) wq ly (by omega) (by omega) row hs.1 (by omega)
      rwa [xc, gy] at this
    rw [second, add_zero]
    by_cases h : V Y n s b = 0
    · rw [h, zero_mul, zero_mul, neg_zero]
    have ls := (D.toNegative.cost lb (show s < q by omega) h).1
    rw [D.sig_eq (x := x) ls lx (by omega), xc,
      show g + (0 + ((s / l : ℕ) : ZMod (q / l))) = 0 + g + ((s / l : ℕ) : ZMod (q / l)) by ring]
    ring
  by_cases g0 : g = 0
  swap
  · exact off g g0
  subst g0
  have zero : ∑ g, S g = 0 := by
    simp only [hS]
    rw [sum_comm]
    refine sum_eq_zero fun s _ => ?_
    rw [← mul_sum, sum_sub_distrib]
    have : ∑ g, F X m n q l r (w - s) (g + sig n q l s b) = ∑ g, F X m n q l r (w - s) g :=
      Equiv.sum_comp (Equiv.addRight (sig n q l s b)) (F X m n q l r (w - s))
    rw [this, sub_self, mul_zero]
  rwa [sum_eq_single (0 : ZMod (q / l)) (fun g _ h => off g h)
    (fun h => absurd (mem_univ _) h)] at zero

/-- **Every row** at the grade `w`. -/
theorem row_all (D : Data X Y m n p q l r t M) {w b : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (bm : b ≤ m) (lb : l ∣ b) : RowZero X Y m n q l r w b := by
  have free : ∀ b ≤ m, l ∣ b → V Y n 0 b = 0 → RowZero X Y m n q l r w b :=
    fun b bm lb b0 => D.row_free wq hw IH bm lb b0
  by_cases b0 : V Y n 0 b = 0
  · exact free b bm lb b0
  · exact D.row_leading wq hw IH free b0

/-! ## The list on `q ℤ`, and the induction -/

/-- **The list on `q ℤ`** when the layer of cost `r + w` vanishes, by `lem:age`. -/
theorem q_constant (D : Data X Y m n p q l r t M) {w : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w) (gone : ∀ d, V Y n (r + w) d = 0) {y : ℤ}
    (qy : (q : ℤ) ∣ y) (yH : -((m - n : ℕ) : ℤ) ≤ y) (yn : y ≤ (n : ℤ) - q) :
    T X m n r w y = T X m n r w 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  obtain ⟨V0, -, qt⟩ := D.V0_lift
  have nm := D.guard.nm
  have mM := D.mM
  have bound := D.bound
  have qtle := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  have big : 2 * p + q ≤ n := by omega
  have lq'' : (l : ℤ) ∣ q := by exact_mod_cast lq
  have rows : ∀ b ≤ m, l ∣ b → RowZero X Y m n q l r w b :=
    fun b bm lb => D.row_all wq hw IH bm lb
  -- the lower terms vanish on `q ℤ`
  have lower : ∀ x y : ℤ, (q : ℤ) ∣ x → (q : ℤ) ∣ y → -((m - n : ℕ) : ℤ) ≤ x →
      x ≤ (n : ℤ) → ∀ s, 1 ≤ s → s ≤ w → V Y n s ((n : ℤ) - x).toNat
        * (F X m n q l r (w - s) ((y / l : ℤ) : ZMod (q / l))
          - F X m n q l r (w - s) (((x / l : ℤ) : ZMod (q / l)) + ((y / l : ℤ) : ZMod (q / l))
            + ((s / l : ℕ) : ZMod (q / l)))) = 0 := by
    intro x y qx qy xH xn s s1 sw
    have lx := lq''.trans qx
    have lc : l ∣ ((n : ℤ) - x).toNat := by
      have : (l : ℤ) ∣ (((n : ℤ) - x).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega)]
        exact dvd_sub (by exact_mod_cast ln) lx
      exact_mod_cast this
    have h := D.row_term (x := y) wq lx xn xH (rows _ (by omega) lc) s1 sw
    rw [D.cast_qmul qx, D.cast_qmul qy] at *
    simpa using h
  have square : ∀ x y : ℤ, (q : ℤ) ∣ x → (q : ℤ) ∣ y → -((m - n : ℕ) : ℤ) ≤ x →
      -((m - n : ℕ) : ℤ) ≤ y → -((m - n : ℕ) : ℤ) ≤ x + y → x ≤ (n : ℤ) - l →
      y ≤ (n : ℤ) - l → x + y + w ≤ (n : ℤ) →
      x ≤ (n : ℤ) - w → y ≤ (n : ℤ) - w →
      V Y n 0 ((n : ℤ) - x).toNat * (T X m n r w y - T X m n r w (x + y))
        + V Y n 0 ((n : ℤ) - y).toNat * (T X m n r w x - T X m n r w (x + y)) = 0 := by
    intro x y qx qy xH yH sum xn yn top xw yw
    have key := D.csquare (x := x) (y := y) wq hw IH (lq''.trans qx) (lq''.trans qy) xn yn xH yH
      sum (by omega) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega) (Or.inr gone)
    rw [sum_eq_zero fun s hs => ?_, add_zero] at key
    · exact key
    rw [mem_Ico] at hs
    have h1 := lower x y qx qy xH (by omega) s hs.1 (by omega)
    have h2 := lower y x qy qx yH (by omega) s hs.1 (by omega)
    rw [add_comm (((y / l : ℤ)) : ZMod (q / l))] at h2
    rw [h1, h2, add_zero]
  -- the ages
  set N := n / q with hN
  have qN : q * N = n := Nat.mul_div_cancel' D.qn
  have N3 : 3 ≤ N := (Nat.le_div_iff_mul_le q0).2 (by omega)
  have qi : ∀ i < N, q * i + q ≤ n := fun i hi => by
    have : q * (i + 1) ≤ q * N := Nat.mul_le_mul_left _ hi
    rw [mul_add, mul_one] at this
    omega
  set A : ℕ → HField := fun i => V Y n 0 (n - q * i) with hA
  set W : ℕ → HField := fun i => T X m n r w ((q * i : ℕ) : ℤ) - T X m n r w 0 with hW
  have AY : ∀ i < N, A i = Y (n - q * i) (q * i) := fun i hi => by
    have := qi i hi
    simp only [hA, V, Guard.layer]
    rw [ite_eq_left (by omega), show n + 0 - (n - q * i) = q * i by omega]
  have A0 : A 0 = 0 := by
    rw [AY 0 (by omega), mul_zero, Nat.sub_zero, D.guard.skY, D.guard.rows 0 one_pos, neg_zero]
  have ages := age_eq_zero (K := HField) N3 (A := A) (W := W) A0
    (by simp only [hW, mul_zero, Nat.cast_zero, sub_self])
    (fun i i0 iN ne => by
      have h1 := qi i iN
      have pos : 0 < q * i := Nat.mul_pos q0 i0
      have e : q * (N - i) = n - q * i := by rw [Nat.mul_sub, qN]
      rw [AY _ (by omega), e, show n - (n - q * i) = q * i by omega, D.guard.skY, ← AY i iN]
      exact neg_ne_zero.2 ne)
    (by
      rw [eq_top_iff]
      rintro z -
      obtain ⟨v, rfl⟩ := ZMod.intCast_surjective z
      have sub : ∀ x : ℤ, x ∈ AddSubgroup.closure
          {x : ℤ | ∃ j : ℕ, j ≤ n ∧ Y j (n - j) ≠ 0 ∧ (j : ℤ) = x} →
          ∃ u : ℤ, x = q * u ∧ (u : ZMod N) ∈ AddSubgroup.closure
            {z : ZMod N | ∃ i, i < N ∧ A i ≠ 0 ∧ (i : ZMod N) = z} := by
        intro x hx
        induction hx using AddSubgroup.closure_induction with
        | mem x hx =>
          obtain ⟨j, jn, ne, rfl⟩ := hx
          obtain ⟨i, rfl⟩ := D.leadq j ne
          have iN : i < N := by
            refine lt_of_le_of_ne (Nat.le_of_mul_le_mul_left (qN.symm ▸ jn) q0) fun e => ne ?_
            rw [e, qN, Nat.sub_self, D.guard.skY, D.guard.rows 0 one_pos, neg_zero]
          refine ⟨i, by push_cast; ring, AddSubgroup.subset_closure ⟨i, iN, ?_, ?_⟩⟩
          · rw [AY i iN, D.guard.skY]
            exact neg_ne_zero.2 ne
          · rw [Int.cast_natCast]
        | zero => exact ⟨0, by simp, by simp⟩
        | add x y _ _ hx hy =>
          obtain ⟨a, rfl, pa⟩ := hx
          obtain ⟨b, rfl, pb⟩ := hy
          refine ⟨a + b, by ring, ?_⟩
          rw [Int.cast_add]
          exact add_mem pa pb
        | neg x _ hx =>
          obtain ⟨a, rfl, pa⟩ := hx
          refine ⟨-a, by ring, ?_⟩
          rw [Int.cast_neg]
          exact neg_mem pa
      have mem : (q : ℤ) * v ∈ AddSubgroup.closure
          {x : ℤ | ∃ j : ℕ, j ≤ n ∧ Y j (n - j) ≠ 0 ∧ (j : ℤ) = x} := by
        have := AddSubgroup.zsmul_mem _ D.base v
        rwa [smul_eq_mul, mul_comm] at this
      obtain ⟨u, e, h⟩ := sub _ mem
      have : v = u := mul_left_cancel₀ (by exact_mod_cast q0.ne') e
      rwa [this])
    (fun i j ij => by
      have h1 := qi i (by omega)
      have h2 := qi j (by omega)
      have h3 := qi (i + j) ij
      have split : q * (i + j) = q * i + q * j := mul_add _ _ _
      have key := square ((q * i : ℕ) : ℤ) ((q * j : ℕ) : ℤ) (by exact_mod_cast dvd_mul_right _ _)
        (by exact_mod_cast dvd_mul_right _ _) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      rw [show ((n : ℤ) - ((q * i : ℕ) : ℤ)).toNat = n - q * i by omega,
        show ((n : ℤ) - ((q * j : ℕ) : ℤ)).toNat = n - q * j by omega,
        show ((q * i : ℕ) : ℤ) + ((q * j : ℕ) : ℤ) = ((q * (i + j) : ℕ) : ℤ) by
          rw [split, Nat.cast_add]] at key
      simp only [hA, hW]
      linear_combination -key)
  have nonneg : ∀ y : ℤ, (q : ℤ) ∣ y → 0 ≤ y → y ≤ (n : ℤ) - q →
      T X m n r w y = T X m n r w 0 := by
    intro y qy y0 yn
    obtain ⟨e, rfl⟩ := qy
    have e0 : 0 ≤ e := nonneg_of_mul_nonneg_right y0 (by exact_mod_cast q0)
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le e0
    have iN : i < N := by
      have h1 : q * i + q ≤ n := by
        have : (q : ℤ) * i + q ≤ n := by omega
        exact_mod_cast this
      refine Nat.lt_of_mul_lt_mul_left (a := q) ?_
      omega
    have := ages i iN
    simp only [hW] at this
    rw [Nat.cast_mul] at this
    exact sub_eq_zero.1 this
  -- the negative positions advance by `t`
  have main : ∀ k : ℕ, ∀ y : ℤ, y.natAbs = k → (q : ℤ) ∣ y → -((m - n : ℕ) : ℤ) ≤ y →
      y ≤ (n : ℤ) - q → T X m n r w y = T X m n r w 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro y yk qy yH yn
    rcases le_or_gt 0 y with c | c
    · exact nonneg y qy c yn
    have qt' : (q : ℤ) ∣ t := by exact_mod_cast qt
    have tp : t < p := by omega
    have lpq : l ≤ p := Nat.le_of_dvd p0 lp
    have key := square (t : ℤ) y qt' qy (by omega) yH (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have z : V Y n 0 ((n : ℤ) - y).toNat = 0 := V_far (by omega)
    rw [z, zero_mul, add_zero,
      show ((n : ℤ) - (t : ℤ)).toNat = n - t by omega] at key
    have step := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left V0)
    rw [step]
    have qtle' : q ≤ t := D.qt
    have gap : y ≤ -(q : ℤ) := by
      have := Int.le_of_dvd (by omega) (dvd_neg.2 qy)
      omega
    rcases le_or_gt 0 ((t : ℤ) + y) with c' | c'
    · exact nonneg _ (dvd_add qt' qy) c' (by omega)
    · exact ih ((t : ℤ) + y).natAbs (by omega) _ rfl (dvd_add qt' qy) (by omega) (by omega)
  exact main y.natAbs y rfl qy yH yn

/-- One grade: the constancy of `T^w` on `q ℤ` completes `Good`. -/
theorem good_at (D : Data X Y m n p q l r t M) {w : ℕ} (wq : w < q) (hw : ¬l ∣ r + w)
    (IH : Below X Y m n q l r M w)
    (const : ∀ y : ℤ, (q : ℤ) ∣ y → -((m - n : ℕ) : ℤ) ≤ y → y ≤ (n : ℤ) - q →
      T X m n r w y = T X m n r w 0) : Good X Y m n q l r M w := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have rows : ∀ b ≤ m, l ∣ b → RowZero X Y m n q l r w b :=
    fun b bm lb => D.row_all wq hw IH bm lb
  refine ⟨fun y ly yH yn yt => ?_, rows⟩
  by_cases qy : (q : ℤ) ∣ y
  swap
  · exact D.q_value wq hw IH (fun b bm lb _ => rows b bm lb) ly qy yH yn yt
  have yq : y ≤ (n : ℤ) - q := by
    have d : (q : ℤ) ∣ n - y := dvd_sub (by exact_mod_cast D.qn) qy
    have := Nat.le_of_dvd q0 lq
    have := Int.le_of_dvd (by omega) d
    omega
  rw [const y qy yH yq, D.cast_qmul qy, F, ZMod.val_zero, mul_zero, Nat.cast_zero]

/-- **The induction on the grade** (`subsec:negative-ages`).  The premise `lift` is the constancy
of `T^w` on `q ℤ` at the grades whose layer of cost `r + w` does not vanish. -/
theorem good (D : Data X Y m n p q l r t M)
    (lift : ∀ w < q, ¬l ∣ r + w → (∃ d, V Y n (r + w) d ≠ 0) → ∀ y : ℤ, (q : ℤ) ∣ y →
      -((m - n : ℕ) : ℤ) ≤ y → y ≤ (n : ℤ) - q → T X m n r w y = T X m n r w 0) :
    ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro wq hw
  have IH : Below X Y m n q l r M w := fun w' lt' h => ih w' lt' (by omega) h
  refine D.good_at wq hw IH fun y qy yH yq => ?_
  by_cases gone : ∀ d, V Y n (r + w) d = 0
  · exact D.q_constant wq hw IH gone qy yH yq
  · push Not at gone
    exact lift w wq hw gone y qy yH yq

/-- Below `q` the layer of cost `r + w` vanishes, `l` not dividing `r + w`. -/
theorem layer_gone (D : Data X Y m n p q l r t M) {w : ℕ} (rw : r + w < q) (hw : ¬l ∣ r + w) :
    ∀ d, V Y n (r + w) d = 0 := by
  intro d
  obtain ⟨l0, -, -, ln, -⟩ := D.facts
  by_contra h
  unfold V Guard.layer at h
  split_ifs at h with c
  swap
  · exact h rfl
  have g := D.gcd.grid (r + w) rw d (n + (r + w) - d) (by omega) h
  have := Nat.dvd_add g.1 g.2
  rw [Nat.add_sub_cancel' c] at this
  exact hw ((Nat.dvd_add_right ln).1 this)

/-- **No premise on the grid of `q`**: when both indices of `Y` are multiples of `q` at the costs
below `r + q`, the layer of cost `r + w` vanishes at every grade with `l` not dividing `r + w`. -/
theorem good_of_grid (D : Data X Y m n p q l r t M)
    (grid : ∀ s < r + q, ∀ I J, I + J = n + s → Y I J ≠ 0 → q ∣ I ∧ q ∣ J) :
    ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w := by
  obtain ⟨-, -, -, ln, -, -, lq, -⟩ := D.facts
  refine D.good fun w wq hw ⟨d, ne⟩ => absurd ?_ hw
  unfold V Guard.layer at ne
  split_ifs at ne with c
  swap
  · exact absurd rfl ne
  have g := grid (r + w) (by omega) d (n + (r + w) - d) (by omega) ne
  have h := Nat.dvd_add g.1 g.2
  rw [Nat.add_sub_cancel' c] at h
  exact lq.trans ((Nat.dvd_add_right D.qn).1 h)

end Data

/-! ## On an entry of `sec:consequences` -/

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- **The data of the induction on an entry** with `n < m`: after further common changes of
variable above the cost `r`, the arrays satisfy `Negative`, and `Data` once `N - m - r < l`
(`η < h ≤ l` in the paper). -/
theorem exists_negative_data {F B : Diagram} {N m n Q t D q₀ p l₀ r k : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l₀ W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m) (tl : t < l₀)
    (q0l : q₀ ∣ l₀) {X' Y' : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    {f : ℤ → HField} (per : Periodic f k) (kq : k ∣ q₀) (rt : r + t < p) (mr : m + r ≤ N)
    (lower : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0)
    (slice : ∀ u w : ℕ, 0 < u → u < m + r → u + w = m + r → X' u w = f (-u)) :
    ∃ (X'' Y'' : ℕ → ℕ → HField) (l : ℕ), Changed (ent h.xM) (ent h.turn.xM) X'' Y'' ∧
      (∀ i j, i + j ≤ m + r → X'' i j = X' i j) ∧ (∀ i j, i + j ≤ n + r → Y'' i j = Y' i j) ∧
      Negative X'' Y'' m n p q₀ l r t N ∧ (N < m + r + l → Data X'' Y'' m n p q₀ l r t N) := by
  obtain ⟨X'', Y'', l, c, eX, eY, N'⟩ :=
    exists_negative data nm LD pQ room tl q0l ch per kq rt mr lower slice
  refine ⟨X'', Y'', l, c, eX, eY, N', fun eta => ?_⟩
  obtain ⟨-, -, -, bound⟩ := higherData_bounds data nm LD tl q0l
  have l0p : l₀ ≤ p := Nat.le_of_dvd LD.p_pos LD.l_dvd
  -- the leading diagonal is unchanged
  have diag : ∀ i j, i + j = n → Y'' i j = ent h.turn.xM i j := by
    clear N' eX eY eta
    induction c with
    | refl => exact fun _ _ _ => rfl
    | step θ r' hr c' ih =>
      intro i j e
      have h0 := constantCoeff_shift θ r'
      have h1 := coeff_one_shift θ hr
      rw [substXY_diag h0 h1
        (changed_keeps (v := 0) data c' (fun i hi => by omega)).2.2.2.2.2.1 e]
      exact ih i j e
  have val : ∀ j : ℕ, j ≤ n → intList (diagList (ent h.turn.xM) n) j
      = ent h.turn.xM j (n - j) := fun j jn => by
    rw [intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast, diagList, ite_eq_left jn]
  exact
    { toNegative := N'
      eta := eta
      bound := by omega
      leadq := fun d ne => by
        have dn : d ≤ n := by
          by_contra c'
          refine ne ?_
          rw [Nat.sub_eq_zero_of_le (by omega), N'.guard.skY, N'.guard.rows 0 one_pos, neg_zero]
        rw [diag d (n - d) (by omega)] at ne
        have : (d : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) := by
          rw [← data.gcdY]
          refine AddSubgroup.subset_closure ?_
          rw [mem_support, val d dn]
          exact ne
        exact_mod_cast Int.mem_zmultiples_iff.1 this
      base := by
        have le : AddSubgroup.closure (support (intList (diagList (ent h.turn.xM) n)))
            ≤ AddSubgroup.closure
              {x : ℤ | ∃ j : ℕ, j ≤ n ∧ Y'' j (n - j) ≠ 0 ∧ (j : ℤ) = x} := by
          refine AddSubgroup.closure_mono fun x hx => ?_
          rw [mem_support] at hx
          obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ℤ) = x := by
            refine ⟨x.toNat, Int.toNat_of_nonneg (not_lt.1 fun c' => hx ?_)⟩
            exact ite_eq_right (by omega)
          have jn : j ≤ n := by
            by_contra c'
            rw [intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast, diagList,
              ite_eq_right c'] at hx
            exact hx rfl
          refine ⟨j, jn, ?_, rfl⟩
          rw [diag j (n - j) (by omega), ← val j jn]
          exact hx
        exact le (data.gcdY ▸ AddSubgroup.mem_zmultiples (q₀ : ℤ)) }

end SkewExistenceAyb.Induction
