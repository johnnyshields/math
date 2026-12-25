/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Data
import SkewExistenceAyb.OriginalStop.Independent
import SkewExistenceAyb.OriginalStop.OlderSafePeriods
import SkewExistenceAyb.Periods.Anchor

/-!
# The data of `lem:original-stop` from actual words

The changed tables of a coequal pair are skew, vanish on the axes and satisfy `eq:polarized`, and
a further change of the common variable imposes `eq:fixed-first-anchor` without altering any other
field of `StopData`.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewGluing SkewExistenceAyb PowerSeries

/-- A change of variable preserves the vanishing below a total. -/
theorem substXY_low {K : Type*} [Field K] (φ : PowerSeries K) {M : ℕ → ℕ → K} {m : ℕ}
    (hM : ∀ i j, i + j < m → M i j = 0) (i j : ℕ) (h : i + j < m) : substXY φ M i j = 0 := by
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  have := mem_range.1 hp
  have := mem_range.1 hq
  rw [hM p q (by omega), mul_zero]

theorem ent_axis {F G : Diagram} {N : ℕ} (h : Coequal F G N) (i : ℕ) :
    ent h.xM i 0 = 0 ∧ ent h.turn.xM i 0 = 0 := by
  constructor
  all_goals
    rw [Coequal.ent_skew, neg_eq_zero]
    unfold ent
    split_ifs
    · exact Coequal.xM_zero_row _ _
    · rfl

theorem substXY_axis {M : ℕ → ℕ → HField} (φ : PowerSeries HField)
    (hM : ∀ i, M i 0 = 0) (u : ℕ) : substXY φ M u 0 = 0 := by
  unfold substXY
  refine sum_eq_zero fun p _ => sum_eq_zero fun q hq => ?_
  obtain rfl : q = 0 := by simpa using hq
  rw [hM, mul_zero]

/-- **The data of `lem:original-stop` from a coequal pair.** One normalizing variable supplies
the grade data for every initial segment, once that segment's grid is available.
The leading pulse and all opposite entries at counted costs are unchanged. -/
theorem stopData_of_coequal {F G : Diagram} {n e a H Q R q ℓ P h j0 : ℕ}
    {c : ZMod ℓ → HField} [NeZero ℓ] [NeZero P] (co : Coequal F G (n + e))
    {φ : PowerSeries HField} (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (rawX : ∀ i j, i + j < n - H → ent co.xM i j = 0)
    (rawY : ∀ i j, i + j < n → ent co.turn.xM i j = 0)
    (q_pos : 0 < q) (H_pos : 0 < H) (H_le : H ≤ n) (H_eq : H = q * h)
    (p_m : q * (ℓ * P) ∣ n - H) (p_Q : q * (ℓ * P) ∣ Q) (Q_pos : 0 < Q)
    (m_big : 2 * Q + q * (ℓ * P) ≤ n - H)
    (col_low : ∀ u < Q, substXY φ (ent co.xM) (n - H - u) u = 0)
    (col_lead : substXY φ (ent co.xM) (n - H - Q) Q ≠ 0)
    (col_supp : ∀ u, substXY φ (ent co.xM) (n - H - u) u ≠ 0 → q * (ℓ * P) ∣ u)
    (col_period : ∀ y, 0 < y → y < H + a → substXY φ (ent co.xM) (n - H - Q) (Q + y) ≠ 0 →
      q * (ℓ * P) ∣ y)
    (a_le : a ≤ e) (e_lt : e < a + q) (e_lt_L : e < q * ℓ) (a_lt : a < q * ℓ)
    (R_lt : R < q * ℓ) (R_old : R < H + a)
    (old_on_L : ∀ u v, substXY φ (ent co.xM) u v ≠ 0 → u + v < n + a → q * ℓ ∣ u ∧ q * ℓ ∣ v)
    (leading : ∀ s : ℤ, -(e : ℤ) ≤ s → s < n → s ≠ 0 → (q : ℤ) ∣ s →
      (¬((q * ℓ : ℕ) : ℤ) ∣ s - H ∨ (h : ZMod ℓ) ≠ 0) →
      tabC (substXY φ (ent co.turn.xM)) n 0 s = c ((s / q : ℤ) : ZMod ℓ))
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / (q * (ℓ * P))) | ∃ i, i < (n - H) / (q * (ℓ * P)) ∧
        substXY φ (ent co.xM) (n - H - i * (q * (ℓ * P))) (i * (q * (ℓ * P))) ≠ 0 ∧
        (i : ZMod ((n - H) / (q * (ℓ * P)))) = z} = ⊤)
    (leadingAnchor : ¬q ∣ a → tabZ (substXY φ (ent co.xM)) n a 0 (H + Q) =
      tabZ (substXY φ (ent co.xM)) n a 0 H)
    (odd : ∀ x, c ((h : ZMod ℓ) - x) = -c x)
    (least : ∀ s : ZMod ℓ, (∀ x, c (x + s) = c x) → s = 0)
    (j0_lt : j0 + R < q * ℓ) (q_j0 : q ∣ j0) (c_j0 : c ((j0 / q : ℕ) : ZMod ℓ) ≠ 0)
    (j0_zero : c 0 ≠ 0 → j0 = 0) :
    ∃ ψ : PowerSeries HField, constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ k ≤ H + a + 1, coeff k ψ = coeff k φ) ∧
      (∀ u v, u + v ≤ n + a → substXY ψ (ent co.xM) u v = substXY φ (ent co.xM) u v) ∧
      (∀ u v, u + v ≤ n + R →
        substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v) ∧
      ∀ r ≤ R, (∀ u v, substXY ψ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r →
        q ∣ u ∧ q ∣ v) →
        StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q r q ℓ P h j0 c := by
  have pQ : q * (ℓ * P) ≤ Q := Nat.le_of_dvd Q_pos p_Q
  have p0 : 0 < q * (ℓ * P) :=
    Nat.mul_pos q_pos (Nat.mul_pos (NeZero.pos ℓ) (NeZero.pos P))
  have Qm : Q ≤ n - H := by omega
  -- the lowest layer does not move under a change of variable with unit linear term
  have id0 : constantCoeff (X : PowerSeries HField) = 0 := constantCoeff_X
  have layer : ∀ (θ : PowerSeries HField), constantCoeff θ = 0 → coeff 1 θ = 1 →
      ∀ i j, i + j ≤ n - H → substXY θ (ent co.xM) i j = substXY φ (ent co.xM) i j := by
    intro θ θ0 θ1 i j le
    refine substXY_congr θ0 φ0 (k := 0) (fun k hk => ?_) rawX (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, θ0, φ0]
    · rw [θ1, φ1]
  have raw : ∀ i j, i + j ≤ n - H → ent co.xM i j = substXY φ (ent co.xM) i j := by
    intro i j le
    rw [← layer X id0 (by simp) i j le]
    unfold substXY
    have pow : ∀ i p : ℕ, powC (X : PowerSeries HField) i p = if i = p then 1 else 0 := by
      intro i p
      rw [powC, coeff_X_pow]
    simp only [pow]
    rw [sum_eq_single i, sum_eq_single j]
    · simp
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb), mul_zero, zero_mul]
    · exact fun h1 => absurd (mem_range.2 (by omega)) h1
    · intro b _ hb
      exact sum_eq_zero fun _ _ => by rw [ite_eq_right (Ne.symm hb), zero_mul, zero_mul]
    · exact fun h1 => absurd (mem_range.2 (by omega)) h1
  set O := ((range (R + 1)).filter fun r => 0 < r ∧ ¬q ∣ a + r).image fun r => H + a + r
  have offO : ∀ o ∈ O, H + a < o ∧ ¬q ∣ o := by
    intro o ho
    obtain ⟨r, hr, rfl⟩ := mem_image.1 ho
    obtain ⟨pos, off⟩ := (mem_filter.1 hr).2
    refine ⟨by omega, fun c1 => off ?_⟩
    rw [show H + a + r = H + (a + r) by omega] at c1
    exact (Nat.dvd_add_right (H_eq ▸ dvd_mul_right q h)).1 c1
  have qp : q ∣ q * (ℓ * P) := dvd_mul_right _ _
  obtain ⟨ψ, ψ0, ψ1, keep, eqs⟩ := exists_anchor (M := ent co.xM) (m := n - H) (Q := Q) Q_pos Qm
    rawX (by rw [raw _ _ (by omega)]; exact col_lead) φ0 φ1 O
    (fun o ho => by have := (offO o ho).1; omega)
    (fun o ho le => by
      rw [raw _ _ (by omega)]
      by_contra c1
      rw [show n - H - Q - o = n - H - (Q + o) by omega] at c1
      exact (offO o ho).2 ((Nat.dvd_add_right (qp.trans p_Q)).1 (qp.trans (col_supp _ c1))))
    (fun o ho le => by
      rw [raw _ _ (by omega)]
      by_contra c1
      exact (offO o ho).2 (qp.trans (col_supp _ c1)))
  have agree : ∀ k ≤ H + a + 1, coeff k ψ = coeff k φ := by
    intro k hk
    refine keep k fun o ho c1 => ?_
    have := (offO o ho).1
    omega
  have eqX : ∀ i j, i + j ≤ n + a → substXY ψ (ent co.xM) i j = substXY φ (ent co.xM) i j := by
    intro i j le
    exact substXY_congr ψ0 φ0 (k := H + a) agree rawX (by omega)
  have eqY : ∀ i j, i + j < n + (H + a) →
      substXY ψ (ent co.turn.xM) i j = substXY φ (ent co.turn.xM) i j := by
    intro i j lt
    exact substXY_congr ψ0 φ0 (k := H + a - 1) (fun k hk => agree k (by omega)) rawY (by omega)
  have eqC : ∀ w < H + a, ∀ s : ℤ, tabC (substXY ψ (ent co.turn.xM)) n w s
      = tabC (substXY φ (ent co.turn.xM)) n w s := by
    intro w hw s
    unfold tabC zent
    split_ifs with c1
    · exact eqY _ _ (by omega)
    · rfl
  have pulse : ∀ i : ℤ, tabZ (substXY ψ (ent co.xM)) n a 0 i =
      tabZ (substXY φ (ent co.xM)) n a 0 i := by
    intro i
    unfold tabZ zent
    split_ifs with fit
    · exact eqX _ _ (by omega)
    · rfl
  refine ⟨ψ, ψ0, ψ1, agree, eqX, fun u v fit => eqY u v (by omega), ?_⟩
  intro s hs grid
  refine
    { X_skew := substXY_skew ψ co.ent_skew
      Y_skew := substXY_skew ψ co.turn.ent_skew
      X_zero := substXY_axis ψ fun i => (ent_axis co i).1
      Y_zero := substXY_axis ψ fun i => (ent_axis co i).2
      X_low := substXY_low ψ rawX
      Y_low := substXY_low ψ rawY
      pol := fun α hα β hβ γ hγ => polarized_subst ψ0 (ent co.xM) (ent co.turn.xM)
        (fun x hx y hy z hz => co.polarized hx hy hz) hα hβ hγ
      q_pos := q_pos
      H_pos := H_pos
      H_le := H_le
      H_eq := H_eq
      p_m := p_m
      p_Q := p_Q
      Q_pos := Q_pos
      m_big := m_big
      col_low := fun u hu => by rw [eqX _ _ (by omega)]; exact col_low u hu
      col_Q := fun _ _ => by rw [eqX _ _ (by omega)]; exact col_lead
      col_period := fun y y0 y1 hy => col_period y y0 y1 (by rwa [eqX _ _ (by omega)] at hy)
      a_le := a_le
      e_lt := e_lt
      e_lt_L := e_lt_L
      a_lt := a_lt
      R_lt := hs.trans_lt R_lt
      R_old := hs.trans_lt R_old
      old_on_L := fun u v huv lt => old_on_L u v (by rwa [eqX _ _ lt.le] at huv) lt
      grid := grid
      leading := fun s s0 s1 sne qs st => by
        rw [eqC 0 (by omega)]
        exact leading s s0 s1 sne qs st
      periodSafe := fun w _ hw s s0 s1 sw sz ss wl => by
        rw [eqC w hw, eqC w hw]
        by_cases wL : q * ℓ ≤ w
        · have Lp : q * ℓ ≤ q * (ℓ * P) := Nat.mul_le_mul_left q
            (Nat.le_mul_of_pos_right ℓ (NeZero.pos P))
          exact older_safe_step (X := substXY φ (ent co.xM)) (Y := substXY φ (ent co.turn.xM))
            (n := n) (e := e) (a := a) (H := H) (Q := Q) (L := q * ℓ) (p := q * (ℓ * P))
            (substXY_skew φ co.ent_skew) (substXY_skew φ co.turn.ent_skew)
            (substXY_low φ rawX) (substXY_low φ rawY)
            (fun α hα β hβ γ hγ => polarized_subst φ0 (ent co.xM) (ent co.turn.xM)
              (fun x hx y hy z hz => co.polarized hx hy hz) hα hβ hγ)
            H_le (mul_dvd_mul_left q (dvd_mul_right ℓ P)) p_m p_Q Q_pos m_big a_le (by omega)
            old_on_L col_low col_lead col_supp col_period col_gen w hw s s0 sw ss
            (wl.resolve_left (by omega))
        -- below the older spacing this is the independent period
        have Lp : q * ℓ ≤ q * (ℓ * P) := Nat.mul_le_mul_left q
          (Nat.le_mul_of_pos_right ℓ (NeZero.pos P))
        have pH : ((q * (ℓ * P) : ℕ) : ℤ) ∣ (n : ℤ) - H := by
          have := Int.natCast_dvd_natCast.2 p_m
          rwa [Nat.cast_sub H_le] at this
        have pL : ((q * ℓ : ℕ) : ℤ) ∣ ((q * (ℓ * P) : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.2 (mul_dvd_mul_left q (dvd_mul_right ℓ P))
        have nn : s + (q * (ℓ * P) : ℕ) ≠ n := fun c1 => ss (by
          have := dvd_sub (pL.trans pH) pL
          rwa [show (n : ℤ) - H - (q * (ℓ * P) : ℕ) = s - H by omega] at this)
        have ns : ¬(((q * (ℓ * P) : ℕ) : ℤ) ∣ (n : ℤ) - s ∧
            ((q * (ℓ * P) : ℕ) : ℤ) ∣ s + w) := fun c1 => ss (by
          have := dvd_sub (pL.trans pH) (pL.trans c1.1)
          rwa [show (n : ℤ) - H - (n - s) = s - H by ring] at this)
        exact independent_period (X := substXY φ (ent co.xM)) (Y := substXY φ (ent co.turn.xM))
          (n := n) (e := e) (a := a) (H := H) (Q := Q) (L := q * ℓ) (p := q * (ℓ * P)) (w := w)
          (substXY_skew φ co.ent_skew) (substXY_skew φ co.turn.ent_skew)
          (substXY_axis φ fun i => (ent_axis co i).1) (substXY_low φ rawX) (substXY_low φ rawY)
          (fun α hα β hβ γ hγ => polarized_subst φ0 (ent co.xM) (ent co.turn.xM)
            (fun x hx y hy z hz => co.polarized hx hy hz) hα hβ hγ)
          H_le p_m p_Q Q_pos m_big (mul_dvd_mul_left q (dvd_mul_right ℓ P)) a_le (by omega)
          (by omega) hw old_on_L col_supp col_gen col_lead s s0 (by omega) sw sz ns
      periodGrid := fun w w1 hw s s0 s1 sw sz _ ns => by
        rw [eqC w (by omega), eqC w (by omega)]
        have Lp : q * ℓ ≤ q * (ℓ * P) := Nat.mul_le_mul_left q
          (Nat.le_mul_of_pos_right ℓ (NeZero.pos P))
        exact independent_period (X := substXY φ (ent co.xM)) (Y := substXY φ (ent co.turn.xM))
          (n := n) (e := e) (a := a) (H := H) (Q := Q) (L := q * ℓ) (p := q * (ℓ * P)) (w := w)
          (substXY_skew φ co.ent_skew) (substXY_skew φ co.turn.ent_skew)
          (substXY_axis φ fun i => (ent_axis co i).1) (substXY_low φ rawX) (substXY_low φ rawY)
          (fun α hα β hβ γ hγ => polarized_subst φ0 (ent co.xM) (ent co.turn.xM)
            (fun x hx y hy z hz => co.polarized hx hy hz) hα hβ hγ)
          H_le p_m p_Q Q_pos m_big (mul_dvd_mul_left q (dvd_mul_right ℓ P)) a_le (by omega)
          (by omega) (by omega) old_on_L col_supp col_gen col_lead s s0 s1 sw sz ns
      anchor := fun r hr off => by
        rcases Nat.eq_zero_or_pos r with rfl | r0
        · rw [pulse, pulse]
          exact leadingAnchor (by simpa using off)
        have mem : H + a + r ∈ O :=
          mem_image.2 ⟨r, mem_filter.2 ⟨mem_range.2 (by omega), r0, off⟩, rfl⟩
        have := eqs _ mem
        unfold tabZ zent
        rw [ite_eq_left (by omega), ite_eq_left (by omega),
          show ((n : ℤ) - (H + Q)).toNat = n - H - Q by omega,
          show ((H : ℤ) + Q + a + r).toNat = Q + (H + a + r) by omega,
          show ((n : ℤ) - H).toNat = n - H by omega,
          show ((H : ℤ) + a + r).toNat = H + a + r by omega]
        exact this
      odd := odd
      least := least
      j0_lt := by omega
      q_j0 := q_j0
      c_j0 := c_j0
      j0_zero := j0_zero }

end SkewExistenceAyb.OriginalStop
