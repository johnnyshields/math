/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Data
import SkewExistenceAyb.Periods.IndependentPeriod

/-!
# The independent period with its singular classes

**An independent period** in the proof of `lem:original-stop`: at a cost `w` below the older
spacing, the list `C^w` has the step `p` on the positive pairs and the blanks of the box, except on
the simultaneous `p`-pairs.  The classes off `H` and `-w` modulo `p` are `PureGrade.period`; here
the class `H`, with its lifts below `H` by the test at the column `Q`, and the class `-w` by
reflection.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- The independent `p`-step on a pure grade, including the two nonsimultaneous singular classes.
Only the positive carrier costs through the tested grade need to be absent. -/
theorem independent_period_of_pure [CharZero K] {X Y : ℕ → ℕ → K} {n e H Q p w : ℕ}
    (X_skew : ∀ u v, X u v = -X v u) (Y_skew : ∀ u v, Y u v = -Y v u)
    (X_zero : ∀ u, X u 0 = 0) (X_low : ∀ u v, u + v < n - H → X u v = 0)
    (Y_low : ∀ u v, u + v < n → Y u v = 0)
    (pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
      (∑ s ∈ range (β + 1), X α s * Y (β - s) γ + ∑ s ∈ range (α + 1), X s β * Y γ (α - s))
        + (∑ s ∈ range (γ + 1), X β s * Y (γ - s) α + ∑ s ∈ range (β + 1), X s γ * Y α (β - s))
        + (∑ s ∈ range (α + 1), X γ s * Y (α - s) β
          + ∑ s ∈ range (γ + 1), X s α * Y β (γ - s)) = 0)
    (H_le : H ≤ n) (p_m : p ∣ n - H) (p_Q : p ∣ Q) (Q_pos : 0 < Q) (m_big : 2 * Q + p ≤ n - H)
    (e_lt : e < p) (w_p : w < p) (w_le : w ≤ H + e)
    (pure : ∀ u v, n - H < u + v → u + v ≤ n - H + w → X u v = 0)
    (col_supp : ∀ u, X (n - H - u) u ≠ 0 → p ∣ u)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧ X (n - H - i * p) (i * p) ≠ 0 ∧
        (i : ZMod ((n - H) / p)) = z} = ⊤)
    (col_lead : X (n - H - Q) Q ≠ 0) :
    ∀ s : ℤ, -(e : ℤ) ≤ s → s + p < n → s + p + w ≤ n + e → s + w ≠ 0 →
      ¬((p : ℤ) ∣ (n : ℤ) - s ∧ (p : ℤ) ∣ s + w) → tabC Y n w (s + p) = tabC Y n w s := by
  intro s s0 s1 s2 sw ns
  have p0 : 0 < p := by omega
  have pQ : p ≤ Q := Nat.le_of_dvd Q_pos p_Q
  have pZ : (0 : ℤ) < p := by exact_mod_cast p0
  set M := (n - H) / p with hM
  have mM : n - H = M * p := (Nat.div_mul_cancel p_m).symm
  have M3 : 3 ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le p0]
    omega
  have pH : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 p_m
    rwa [Nat.cast_sub H_le] at this
  have D : PureGrade X Y n e H w p M :=
    { X_skew := X_skew
      Y_skew := Y_skew
      X_zero := X_zero
      X_low := X_low
      Y_low := Y_low
      pol := pol
      pure := pure
      H_le := H_le
      m_eq := mM
      M_ge := M3
      e_lt := e_lt
      w_lt := w_p
      w_le := w_le
      support := fun x _ hx => col_supp x hx
      generates := col_gen }
  have refl : ∀ t : ℤ, tabC Y n w t = -tabC Y n w (n - w - t) := fun t => by
    unfold tabC
    rw [zent_skew Y_skew]
    congr 2 <;> ring
  -- the regular classes
  have regular : ¬(p : ℤ) ∣ s - H → ¬(p : ℤ) ∣ s + w → tabC Y n w (s + p) = tabC Y n w s := by
    intro r1 r2
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = s + e := ⟨(s + e).toNat, by omega⟩
    have e1 : (u : ℤ) - e = s := by omega
    have e2 : ((u + p : ℕ) : ℤ) - e = s + p := by push_cast; omega
    have h1 := D.period (s := u) (by omega) (by rwa [e1]) (by rwa [e1])
    have h2 := D.period (s := u + p) (by omega)
      (fun c => r1 (by
        rw [e2, show s + p - H = (s - H) + p by ring] at c
        exact (dvd_add_left dvd_rfl).1 c))
      (fun c => r2 (by
        rw [e2, show s + p + w = (s + w) + p by ring] at c
        exact (dvd_add_left dvd_rfl).1 c))
    rw [e1] at h1
    rw [e2, Nat.add_mod_right] at h2
    rw [h1, h2]
  by_cases off : p ∣ H + w
  · have both : ∀ t : ℤ, (p : ℤ) ∣ t - H ↔ (p : ℤ) ∣ t + w := fun t =>
      dvd_iff_dvd_of_dvd_sub (by
        rw [show t - H - (t + w) = -((H + w : ℕ) : ℤ) by push_cast; ring]
        exact (Int.natCast_dvd_natCast.2 off).neg_right)
    have r1 : ¬(p : ℤ) ∣ s - H := fun c => ns ⟨by
      have := dvd_sub pH c
      rwa [show (n : ℤ) - H - (s - H) = n - s by ring] at this, (both s).1 c⟩
    exact regular r1 fun c => r1 ((both s).2 c)
  -- the class `H`
  have classH : ∀ t : ℤ, -(e : ℤ) ≤ t → t ≤ (n : ℤ) - p → (p : ℤ) ∣ t - H →
      tabC Y n w t = tabC Y n w H := by
    suffices H' : ∀ k : ℕ, ∀ t : ℤ, (H - t).toNat = k → -(e : ℤ) ≤ t → t ≤ (n : ℤ) - p →
        (p : ℤ) ∣ t - H → tabC Y n w t = tabC Y n w H from
      fun t => H' _ t rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t hk t0 t1 dv
      by_cases Ht : (H : ℤ) ≤ t
      · obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = t - H := ⟨(t - H).toNat, by omega⟩
        have pu : p ∣ u := Int.natCast_dvd_natCast.1 (hu ▸ dv)
        obtain ⟨i, rfl⟩ := pu
        have iM : i < M := by
          by_contra c
          have := Nat.mul_le_mul_left p (show M ≤ i by omega)
          rw [mul_comm p M] at this
          omega
        rw [show t = (H : ℤ) + ((i * p : ℕ) : ℤ) by rw [mul_comm i p]; omega]
        exact D.sampled_constant off i iM
      push Not at Ht
      -- the lift by `Q`, from the test at `H + Q`
      set l : ℤ := n - w - Q - t with hl
      have id := graded_identity (w := w) X_skew Y_skew X_low Y_low pol (i := (H : ℤ) + Q)
        (j := t) (l := l) (by omega) (by omega) t0 (by omega) (by omega) (by omega) (by omega)
      have vanish : ∀ (y : ℕ), 0 < y → y ≤ w → ∀ x : ℤ, tabX X n H y x = 0 := by
        intro y y0 yw x
        unfold tabX zent
        split_ifs with c
        swap
        · rfl
        refine D.pure _ _ (by omega) (by omega)
      have collapse : ∀ i j l : ℤ, i + j + l = n + H - w →
          (∑ z ∈ range (w + 1), tabC Y n z i
              * (tabX X n H (w - z) j - tabX X n H (w - z) (j + i + z)))
            = tabC Y n w i * (tabX X n H 0 j + tabX X n H 0 l) := by
        intro i j l hs
        rw [sum_range_succ, sum_eq_zero, zero_add, Nat.sub_self]
        · congr 1
          rw [sub_eq_add_neg]
          congr 1
          unfold tabX
          rw [zent_skew X_skew, neg_neg]
          congr 1 <;> push_cast <;> omega
        intro z hz
        have := mem_range.1 hz
        rw [vanish _ (by omega) (by omega), vanish _ (by omega) (by omega), sub_zero, mul_zero]
      dsimp only at id
      rw [collapse _ _ l (by omega), collapse t l ((H : ℤ) + Q) (by omega),
        collapse l ((H : ℤ) + Q) t (by omega)] at id
      have Xt : tabX X n H 0 t = 0 := zent_neg_right X (by push_cast; omega)
      have XQ : tabX X n H 0 ((H : ℤ) + Q) = X (n - H - Q) Q := by
        unfold tabX zent
        rw [ite_eq_left (by omega), show ((n : ℤ) - (H + Q)).toNat = n - H - Q by omega,
          show ((H : ℤ) + Q + ((0 : ℕ) : ℤ) - H).toNat = Q by omega]
      have Xl : tabX X n H 0 l = 0 := by
        unfold tabX zent
        split_ifs with c
        swap
        · rfl
        by_contra c1
        have h1 : p ∣ (l + ((0 : ℕ) : ℤ) - H).toNat := col_supp _ (by
          rwa [show n - H - (l + ((0 : ℕ) : ℤ) - H).toNat = ((n : ℤ) - l).toNat by omega])
        have h2 := Int.natCast_dvd_natCast.2 h1
        rw [Int.toNat_of_nonneg c.2, Nat.cast_zero, add_zero] at h2
        refine off (Int.natCast_dvd_natCast.1 ?_)
        have h3 := dvd_sub (dvd_sub (dvd_sub pH (Int.natCast_dvd_natCast.2 p_Q)) dv) h2
        rwa [show (n : ℤ) - H - Q - (t - H) - (l - H) = ((H + w : ℕ) : ℤ) by
          rw [hl]; push_cast; ring] at h3
      rw [Xt, XQ, Xl] at id
      have sum : (tabC Y n w t + tabC Y n w l) * X (n - H - Q) Q = 0 := by
        linear_combination id
      have h1 := (mul_eq_zero.1 sum).resolve_right col_lead
      have h2 := refl l
      rw [show (n : ℤ) - w - l = t + Q by rw [hl]; ring] at h2
      have step : tabC Y n w t = tabC Y n w (t + Q) := by linear_combination h1 - h2
      rw [step]
      refine ih (H - (t + Q)).toNat (by omega) (t + Q) rfl (by omega) (by omega) ?_
      rw [show t + Q - H = (t - H) + Q by ring]
      exact dvd_add dv (Int.natCast_dvd_natCast.2 p_Q)
  have below : ∀ t : ℤ, t + p < n → (p : ℤ) ∣ (n : ℤ) - (t + p) → t + p ≤ (n : ℤ) - p := by
    intro t lt dv
    have := Int.le_of_dvd (by omega) dv
    omega
  by_cases r1 : (p : ℤ) ∣ s - H
  · have dv : (p : ℤ) ∣ s + p - H := by
      rw [show s + p - H = (s - H) + p by ring]
      exact dvd_add r1 dvd_rfl
    have le : s + p ≤ (n : ℤ) - p := below s s1 (by
      have := dvd_sub pH dv
      rwa [show (n : ℤ) - H - (s + p - H) = n - (s + p) by ring] at this)
    rw [classH (s + p) (by omega) le dv, classH s s0 (by omega) r1]
  by_cases r2 : (p : ℤ) ∣ s + w
  swap
  · exact regular r1 r2
  -- the class `-w`, by reflection
  have top : (p : ℤ) - w ≤ s := by
    by_contra c
    have h1 : (p : ℤ) ∣ s + w - p := dvd_sub r2 dvd_rfl
    have h2 : s + w < 0 := by
      have : s + w < p := by omega
      by_contra c1
      have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) this r2
      exact sw this
    have h3 : (p : ℤ) ∣ -(s + w) := r2.neg_right
    have := Int.le_of_dvd (by omega) h3
    omega
  have cls : ∀ t : ℤ, (p : ℤ) ∣ t + w → (p : ℤ) ∣ n - w - t - H := fun t dv => by
    have := dvd_sub pH dv
    rwa [show (n : ℤ) - H - (t + w) = n - w - t - H by ring] at this
  have r3 : (p : ℤ) ∣ s + p + w := by
    rw [show s + p + w = (s + w) + p by ring]
    exact dvd_add r2 dvd_rfl
  rw [refl (s + p), refl s, classH (n - w - (s + p)) (by omega) (by omega) (cls _ r3),
    classH (n - w - s) (by omega) (by omega) (cls s r2)]

/-- **An independent period in `lem:original-stop`.** Before age `a` both carrier exponents
are on `L`. Since `w < L`, only the leading carrier layer can enter the grade `w` test. -/
theorem independent_period [CharZero K] {X Y : ℕ → ℕ → K} {n e a H Q L p w : ℕ}
    (X_skew : ∀ u v, X u v = -X v u) (Y_skew : ∀ u v, Y u v = -Y v u)
    (X_zero : ∀ u, X u 0 = 0) (X_low : ∀ u v, u + v < n - H → X u v = 0)
    (Y_low : ∀ u v, u + v < n → Y u v = 0)
    (pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
      (∑ s ∈ range (β + 1), X α s * Y (β - s) γ + ∑ s ∈ range (α + 1), X s β * Y γ (α - s))
        + (∑ s ∈ range (γ + 1), X β s * Y (γ - s) α + ∑ s ∈ range (β + 1), X s γ * Y α (β - s))
        + (∑ s ∈ range (α + 1), X γ s * Y (α - s) β
          + ∑ s ∈ range (γ + 1), X s α * Y β (γ - s)) = 0)
    (H_le : H ≤ n) (p_m : p ∣ n - H) (p_Q : p ∣ Q) (Q_pos : 0 < Q) (m_big : 2 * Q + p ≤ n - H)
    (L_p : L ∣ p) (a_le : a ≤ e) (e_lt : e < p) (w_L : w < L) (w_R : w < H + a)
    (old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → L ∣ u ∧ L ∣ v)
    (col_supp : ∀ u, X (n - H - u) u ≠ 0 → p ∣ u)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧ X (n - H - i * p) (i * p) ≠ 0 ∧
        (i : ZMod ((n - H) / p)) = z} = ⊤)
    (col_lead : X (n - H - Q) Q ≠ 0) :
    ∀ s : ℤ, -(e : ℤ) ≤ s → s + p < n → s + p + w ≤ n + e → s + w ≠ 0 →
      ¬((p : ℤ) ∣ (n : ℤ) - s ∧ (p : ℤ) ∣ s + w) → tabC Y n w (s + p) = tabC Y n w s := by
  have Lp : L ≤ p := Nat.le_of_dvd (by omega) L_p
  refine independent_period_of_pure X_skew Y_skew X_zero X_low Y_low pol H_le p_m p_Q Q_pos
    m_big e_lt (w_L.trans_le Lp) (by omega) (fun i j lo hi => ?_) col_supp col_gen col_lead
  by_contra c
  obtain ⟨h1, h2⟩ := old_on_L i j c (by omega)
  have h3 : L ∣ i + j - (n - H) := Nat.dvd_sub (dvd_add h1 h2) (L_p.trans p_m)
  have := Nat.le_of_dvd (by omega) h3
  omega

/-- **The step `p` of `C^w` at a cost `w > e`** off the simultaneous class, on the whole box, from
the data and the first column. -/
theorem StopData.period_above [CharZero K] {X Y : ℕ → ℕ → K}
    {n e a H Q R q ℓ P h j0 w : ℕ} {c : ZMod ℓ → K} [NeZero ℓ] [NeZero P]
    (D : StopData X Y n e a H Q R q ℓ P h j0 c)
    (col_supp : ∀ u, X (n - H - u) u ≠ 0 → q * (ℓ * P) ∣ u)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / (q * (ℓ * P))) | ∃ i, i < (n - H) / (q * (ℓ * P)) ∧
        X (n - H - i * (q * (ℓ * P))) (i * (q * (ℓ * P))) ≠ 0 ∧
        (i : ZMod ((n - H) / (q * (ℓ * P)))) = z} = ⊤)
    (col_lead : X (n - H - Q) Q ≠ 0) (ew : e < w) (wL : w < q * ℓ) (wR : w < H + a)
    (off : ¬q * (ℓ * P) ∣ H + w) :
    ∀ s : ℤ, -(e : ℤ) ≤ s → s + (q * (ℓ * P) : ℕ) + w ≤ n + e →
      tabC Y n w (s + (q * (ℓ * P) : ℕ)) = tabC Y n w s := by
  intro s s0 s1
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.e_lt_L
  refine independent_period (L := q * ℓ) D.X_skew D.Y_skew D.X_zero D.X_low D.Y_low D.pol D.H_le
    D.p_m D.p_Q D.Q_pos D.m_big (mul_dvd_mul_left q (dvd_mul_right ℓ P)) D.a_le (by omega) wL wR
    D.old_on_L col_supp col_gen col_lead s s0 (by omega) (by omega) (by omega) fun c1 => off ?_
  have h1 := dvd_add c1.1 c1.2
  have h2 := dvd_sub h1 D.p_nH
  rw [show (n : ℤ) - s + (s + w) - (n - H) = ((H + w : ℕ) : ℤ) by push_cast; ring] at h2
  exact Int.natCast_dvd_natCast.1 h2

end SkewExistenceAyb.OriginalStop
