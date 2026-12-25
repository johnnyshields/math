/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Main

/-!
# Counted exponents in `lem:original-stop`

The finite list of shifts in `shiftGroup` only uses representatives in `(0,p]`. A counted
exponent elsewhere in the fitted box gives the same shift modulo `p`; at a simultaneous
`p`-pair the exponent is itself a multiple of `p`.
-/

namespace SkewExistenceAyb.OriginalStop

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e a H Q R q ℓ P h j₀ : ℕ} {c : ZMod ℓ → K}

private theorem dvd_congr {d s t : ℤ} (h : d ∣ s - t) : d ∣ s ↔ d ∣ t := by
  constructor
  · intro hs
    simpa using dvd_sub hs h
  · intro ht
    simpa using dvd_add h ht

/-- Each positive-cost exponent counted in `lem:original-stop` belongs to the shift subgroup of
any partner grade for which the total cost remains in range. -/
theorem StopData.counted_exponent (D : StopData X Y n e a H Q R q ℓ P h j₀ c)
    {v z i j : ℕ} (hz : 0 < z) (hzv : z + v ≤ R) (hi : i ≤ n + e) (hj : j ≤ n + e)
    (total : i + j = n + z) (active : Y i j ≠ 0) :
    (j : ℤ) ∈ shiftGroup Y n q ℓ P R v := by
  let p : ℕ := q * (ℓ * P)
  have ppos : 0 < p := Nat.pos_of_dvd_of_pos D.p_Q D.Q_pos
  have Lp : q * ℓ ≤ p := Nat.le_of_dvd ppos (mul_dvd_mul_left q (dvd_mul_right ℓ P))
  have pQ : p ≤ Q := Nat.le_of_dvd D.Q_pos D.p_Q
  have pfit : 3 * p + H ≤ n := by have := D.m_big; omega
  have zp : z < p := (show z ≤ R by omega).trans_lt (D.R_lt.trans_le Lp)
  have pZ : (0 : ℤ) < p := by exact_mod_cast ppos
  have i0 : 0 < i := Nat.pos_of_ne_zero fun e => by
    subst i
    exact active (by rw [D.Y_skew, D.Y_zero, neg_zero])
  have j0 : 0 < j := Nat.pos_of_ne_zero fun e => by
    subst j
    exact active (D.Y_zero _)
  let s : ℤ := (n : ℤ) - i
  have sj : s + z = j := by dsimp [s]; omega
  let S := shiftGroup Y n q ℓ P R v
  have pin : (p : ℤ) ∈ S := AddSubgroup.subset_closure (Or.inl (Or.inl rfl))
  by_cases sing : (p : ℤ) ∣ (n : ℤ) - s ∧ (p : ℤ) ∣ s + z
  · rw [sj] at sing
    obtain ⟨k, hk⟩ := sing.2
    rw [hk, mul_comm]
    exact S.zsmul_mem pin k
  let x : ℤ := (s - 1) % p + 1
  have x0 : 0 < x := by
    dsimp [x]
    have := Int.emod_nonneg (s - 1) pZ.ne'
    omega
  have xp : x ≤ p := by
    dsimp [x]
    have := Int.emod_lt_of_pos (s - 1) pZ
    omega
  have dv : (p : ℤ) ∣ s - x := by
    refine ⟨(s - 1) / p, ?_⟩
    have := Int.emod_add_mul_ediv (s - 1) (p : ℤ)
    dsimp [x]
    omega
  have q_s : (q : ℤ) ∣ s := by
    have qi := (D.grid i j active (by omega)).1
    have qH : q ∣ H := D.H_eq.symm ▸ dvd_mul_right q h
    have qn : q ∣ n := by
      rw [← Nat.sub_add_cancel D.H_le]
      exact dvd_add ((dvd_mul_right q (ℓ * P)).trans D.p_m) qH
    exact dvd_sub (Int.natCast_dvd_natCast.2 qn) (Int.natCast_dvd_natCast.2 qi)
  have qp : (q : ℤ) ∣ p := Int.natCast_dvd_natCast.2 (dvd_mul_right q (ℓ * P))
  let admissible (t : ℤ) := (q : ℤ) ∣ t ∧ ¬((p : ℤ) ∣ (n : ℤ) - t ∧ (p : ℤ) ∣ t + z)
  have invariant (u w : ℤ) (huw : (p : ℤ) ∣ u - w) : admissible u ↔ admissible w := by
    have l : (p : ℤ) ∣ ((n : ℤ) - u) - ((n : ℤ) - w) := by
      rw [show ((n : ℤ) - u) - ((n : ℤ) - w) = -(u - w) by ring]
      exact dvd_neg.2 huw
    have r : (p : ℤ) ∣ (u + z) - (w + z) := by simpa using huw
    dsimp [admissible]
    rw [dvd_congr (qp.trans huw), dvd_congr l, dvd_congr r]
  have eq := eq_of_step pZ (tabC Y n z) (max (-(e : ℤ)) (1 - z))
    (min ((n : ℤ) - 1) ((n : ℤ) + e - z)) admissible invariant
    (fun t tl th adm => D.periodGrid z (by omega) (by omega) t (by omega) (by omega)
      (by omega) (by omega) adm.1 adm.2)
    (s := s) (s' := x) (by dsimp [s]; omega) (by omega) (by omega) (by omega) dv ⟨q_s, sing⟩
  have cy : tabC Y n z s = Y i j := by
    unfold tabC zent
    rw [sj, show (n : ℤ) - s = (i : ℤ) by dsimp [s]; omega, ite_eq_left (by omega)]
    simp
  have shift_in : x + z ∈ S := by
    have xnat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg x0.le
    apply AddSubgroup.subset_closure
    right
    refine ⟨x.toNat, z, by omega, by omega, hzv, ?_, by rw [xnat]⟩
    rw [xnat, ← eq, cy]
    exact active
  have sub_in : s - x ∈ S := by
    obtain ⟨k, hk⟩ := dv
    rw [hk, mul_comm]
    exact S.zsmul_mem pin k
  have same := S.add_mem sub_in shift_in
  rwa [show s - x + (x + z) = (j : ℤ) by omega] at same

/-- The counted inputs of `lem:original-stop`: `B` and both exponents of every active
positive-cost pair strictly before the stop `J`. The order of the pair encodes its second exponent;
skewness allows the other exponent to be counted by reversing it. -/
def countedShifts (Y : ℕ → ℕ → K) (n e B J : ℕ) : Set ℤ :=
  {(B : ℤ)} ∪ {g | ∃ i j z : ℕ, i ≤ n + e ∧ j ≤ n + e ∧ 0 < z ∧ z < J ∧
    i + j = n + z ∧ Y i j ≠ 0 ∧ g = j}

/-- The leading generators of `lem:original-stop`, read at actual positive
representatives. The spacing is counted even when its coefficient vanishes. -/
def leadingShifts (Y : ℕ → ℕ → K) (n L p : ℕ) : Set ℤ :=
  {(L : ℤ)} ∪ {g | ∃ x : ℕ, 0 < x ∧ x ≤ p ∧ tabC Y n 0 x ≠ 0 ∧ g = x}

/-- The leading divisor belongs to the shift subgroup at each partner grade. -/
theorem leading_shift_mem {B v : ℕ} (hv : v ≤ R)
    (gen : AddSubgroup.closure (leadingShifts Y n (q * ℓ) (q * (ℓ * P))) =
      AddSubgroup.zmultiples (B : ℤ)) :
    (B : ℤ) ∈ shiftGroup Y n q ℓ P R v := by
  have incl : AddSubgroup.closure (leadingShifts Y n (q * ℓ) (q * (ℓ * P))) ≤
      shiftGroup Y n q ℓ P R v := by
    rw [AddSubgroup.closure_le]
    intro g hg
    apply AddSubgroup.subset_closure
    rcases hg with hg | ⟨x, hx, xp, active, rfl⟩
    · exact Or.inl (Or.inr hg)
    · exact Or.inr ⟨x, 0, hx, xp, by simpa using hv, active, by simp⟩
  exact incl (gen ▸ AddSubgroup.mem_zmultiples (B : ℤ))

/-- A grid supporting all the counted pairs and the leading divisor divides the new divisor. -/
theorem dvd_of_counted_grid {B J d E : ℕ} (hdB : d ∣ B)
    (grid : ∀ i j z : ℕ, i ≤ n + e → j ≤ n + e → 0 < z → z < J →
      i + j = n + z → Y i j ≠ 0 → d ∣ j)
    (gen : AddSubgroup.closure (countedShifts Y n e B J) = AddSubgroup.zmultiples (E : ℤ)) :
    d ∣ E := by
  have incl : AddSubgroup.closure (countedShifts Y n e B J) ≤ AddSubgroup.zmultiples (d : ℤ) := by
    rw [AddSubgroup.closure_le]
    intro g hg
    apply Int.mem_zmultiples_iff.2
    rcases hg with hg | ⟨i, j, z, hi, hj, hz, hJ, total, active, rfl⟩
    · have : g = (B : ℤ) := Set.mem_singleton_iff.1 hg
      rw [this]
      exact Int.natCast_dvd_natCast.2 hdB
    · exact Int.natCast_dvd_natCast.2 (grid i j z hi hj hz hJ total active)
  exact Int.natCast_dvd_natCast.1
    (Int.mem_zmultiples_iff.1 (incl (gen ▸ AddSubgroup.mem_zmultiples (E : ℤ))))

/-- The final period in `lem:original-stop` once the counted support and the grid induction
are available. Each counted cost is a multiple of the divisor, so its sum with a partner
grade strictly below the divisor is still below `J`. -/
theorem StopData.period_of_count [CharZero K] [NeZero ℓ] [NeZero P]
    (D : StopData X Y n e a H Q R q ℓ P h j₀ c)
    {B J v : ℕ} (hv : v ≤ R) (vq : v < q) (cut : J ≤ R + 1) (qJ : q ∣ J)
    (base : AddSubgroup.closure (leadingShifts Y n (q * ℓ) (q * (ℓ * P))) =
      AddSubgroup.zmultiples (B : ℤ))
    (gen : AddSubgroup.closure (countedShifts Y n e B J) = AddSubgroup.zmultiples (q : ℤ))
    {y : ℤ} (pair : ¬((q : ℤ) ∣ y ∧ (q : ℤ) ∣ y + a + v))
    (y0 : -(e : ℤ) ≤ y) (y1 : y + q + a + v ≤ n + e) (yn : y ≠ n) (zn : y + q ≠ n)
    (ym : y + a + v ≠ 0) (zm : y + q + a + v ≠ 0) :
    tabZ X n a v (y + q) = tabZ X n a v y := by
  let S := shiftGroup Y n q ℓ P R v
  have count : AddSubgroup.closure (countedShifts Y n e B J) ≤ S := by
    rw [AddSubgroup.closure_le]
    intro g hg
    rcases hg with hg | ⟨i, j, z, hi, hj, hz, hJ, total, active, rfl⟩
    · have : g = (B : ℤ) := Set.mem_singleton_iff.1 hg
      rw [this]
      exact leading_shift_mem hv base
    · have ⟨qi, qj⟩ := D.grid i j active (by omega)
      have qz : q ∣ z := (Nat.dvd_add_right D.q_n).1 (total ▸ dvd_add qi qj)
      have gap : q ≤ J - z := Nat.le_of_dvd (by omega) (Nat.dvd_sub qJ qz)
      exact D.counted_exponent hz (by omega) hi hj total active
  exact D.original_stop_period hv (count (gen ▸ AddSubgroup.mem_zmultiples (q : ℤ)))
    pair y0 y1 yn zn ym zm

end SkewExistenceAyb.OriginalStop
