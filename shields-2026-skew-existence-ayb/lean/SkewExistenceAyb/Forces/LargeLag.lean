/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Closing

/-!
# Tied wholes of large lag

Two tied first wholes are coequal words `D, D'` of span `K`.  If their turned inputs first differ
at a lag `τ > z`, the difference of rows zero uses letters only through `h_{K-τ}`, so the
equation `B f = 0` reads `χ X + n W = 0` with `W` free of `h_K` and nonzero.  Then `n = 0`.

* `equal_monic_lag`: for `K ≥ z` the rows agree, or the numerator vanishes, or the lag is exactly
  `z`: rows zero agree beyond column `K - z` and differ there.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- Masks with one row zero over a first whole have one post row. -/
theorem post_row_eq_of_row_zero (A B : WeakMask n) (hA : (0 : Fin (n + 1)) ∈ A.S)
    (hB : (0 : Fin (n + 1)) ∈ B.S) (K : Fin (n + 1)) (fA : A.stopFrom 0 = K)
    (fB : B.stopFrom 0 = K) (w : Fin (n + 1)) (tA : A.stopFrom w = K) (tB : B.stopFrom w = K)
    (rows : A.inverse 0 = B.inverse 0) (u : PowerSeries HField) (η : HField) :
    A.stopPostRow u w η = B.stopPostRow u w η := by
  obtain ⟨sS, sP⟩ := row_zero_determines A B hA hB K fA fB rows
  have stopA : A.IsStop K := fA ▸ (A.stopFrom_spec 0).2
  have stopB : B.IsStop K := fB ▸ (B.stopFrom_spec 0).2
  have cuts : (A.cut K stopA).inverse = (B.cut K stopB).inverse := by
    refine (B.cut K stopB).eq_inverse ?_
    change IsPaddedInverse (heatSquare n) (B.S.filter (· ≤ K)) (B.P.filter (· ≤ K))
      (A.cut K stopA).inverse
    rw [← sS, ← sP]
    exact (A.cut K stopA).isPaddedInverse
  have eA : A.stopInverse w = (A.cut K stopA).inverse := by
    unfold stopInverse
    subst tA
    rfl
  have eB : B.stopInverse w = (B.cut K stopB).inverse := by
    unfold stopInverse
    subst tB
    rfl
  funext y
  unfold stopPostRow
  rw [eA, eB, cuts]

/-- **Tied wholes of lag other than `z`.** -/
theorem equal_monic_lag (A B : WeakMask n) (hA : (0 : Fin (n + 1)) ∈ A.S)
    (hB : (0 : Fin (n + 1)) ∈ B.S) (K : Fin (n + 1)) (fA : A.stopFrom 0 = K)
    (fB : B.stopFrom 0 = K) (K0 : 0 < K.val) (w : Fin (n + 1)) (tA : A.stopFrom w = K)
    (tB : B.stopFrom w = K) (monic : A.inverse 0 K = B.inverse 0 K) {z : ℕ} (z0 : 0 < z)
    (zK : z ≤ K.val) (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (hu : ∀ t < z, coeff t u ∈ lettersBefore z)
    (hinv : ∀ t ≤ w.val, coeff t u⁻¹ ∈ lettersBefore K.val) (η : HField)
    (hη : η ∈ lettersBefore K.val)
    (scalar : ∑ l, (B.stopPostRow u w η l - A.stopPostRow u w η l) * postForce u z l.val = 0) :
    A.stopPostRow u w η = B.stopPostRow u w η ∨ A.stopPostRow u w η K = 0 ∨
      ((∀ y : Fin (n + 1), K.val < y.val + z → A.inverse 0 y = B.inverse 0 y) ∧
        ∃ y : Fin (n + 1), y.val + z = K.val ∧ A.inverse 0 y ≠ B.inverse 0 y) := by
  rcases equal_monic_border A B hA hB K fA fB K0 w tA tB monic z0 zK u u0 hu hinv η hη
    scalar with h | h | far
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  by_cases rows : A.inverse 0 = B.inverse 0
  · exact Or.inl (post_row_eq_of_row_zero A B hA hB K fA fB w tA tB rows u η)
  obtain ⟨D, hD, sD, LD, rowD⟩ := whole_word A hA K fA K0
  obtain ⟨D', hD', sD', LD', rowD'⟩ := whole_word B hB K fB K0
  have χeq : chi hD = chi hD' := by
    rw [LD, LD', _root_.inv_inj] at monic
    exact monic
  have sch : cellSchur D = cellSchur D' :=
    cellSchur_eq_of_chi_eq hD hD' (sD.trans sD'.symm) χeq
  set χ := chi hD with hχ
  have χ0 : χ ≠ 0 := chi_ne_zero _
  have Kn := K.isLt
  have beyond : ∀ (W : WeakMask n), W.stopFrom 0 = K → ∀ y, K < y → W.inverse 0 y = 0 :=
    fun W f y hy => inverse_eq_zero_of_stop W K (f ▸ (W.stopFrom_spec 0).2) 0 y
      (Fin.zero_le _) hy
  set Δ : Fin (n + 1) → HField := fun y => B.inverse 0 y - A.inverse 0 y with hΔ
  have ne : ∃ y, Δ y ≠ 0 := by
    by_contra c
    push Not at c
    exact rows (funext fun y => (sub_eq_zero.1 (c y)).symm)
  obtain ⟨y0, hy0⟩ := ne
  obtain ⟨m, hm, top⟩ := (univ.filter fun y => Δ y ≠ 0).exists_max_image (fun y => y.val)
    ⟨y0, mem_filter.2 ⟨mem_univ _, hy0⟩⟩
  have Δm : Δ m ≠ 0 := (mem_filter.1 hm).2
  have after : ∀ y : Fin (n + 1), m.val < y.val → Δ y = 0 := by
    intro y hy
    by_contra c
    have := top y (mem_filter.2 ⟨mem_univ _, c⟩)
    omega
  have mK : m < K := by
    rcases lt_trichotomy m K with h | h | h
    · exact h
    · exact absurd (by rw [hΔ, h]; exact sub_eq_zero.2 monic.symm) Δm
    · exact absurd (by rw [hΔ]; simp only [beyond A fA m h, beyond B fB m h, sub_self]) Δm
  have mKv : m.val < K.val := mK
  have mz : m.val + z ≤ K.val := by
    by_contra c
    exact Δm (by rw [hΔ]; exact sub_eq_zero.2 (far m (by omega)).symm)
  rcases eq_or_lt_of_le mz with exact_ | strict
  · exact Or.inr (Or.inr ⟨far, m, exact_, fun c => Δm (sub_eq_zero.2 c.symm)⟩)
  refine Or.inr (Or.inl ?_)
  -- the lag and the letters of the turned difference
  set E := rotate D with hE
  set E' := rotate D' with hE'
  have Ec : IsConnectedSkew E := isConnectedSkew_rotate hD
  have Ec' : IsConnectedSkew E' := isConnectedSkew_rotate hD'
  have sE : span E = K.val := span_rotate.trans sD
  have sE' : span E' = K.val := span_rotate.trans sD'
  have schE : cellSchur E = cellSchur E' := by
    rw [hE, hE', cellSchur_rotate, cellSchur_rotate, sch]
  set τ := K.val - m.val with hτ
  have σ : ∀ y : Fin (n + 1), y ≤ K →
      χ * Δ y = uA Ec' (K.val - y.val) - uA Ec (K.val - y.val) := by
    intro y hy
    rw [hΔ]
    change χ * (B.inverse 0 y - A.inverse 0 y) = _
    rw [rowD y hy, rowD' y hy, ← χeq, mul_sub, mul_div_cancel₀ _ χ0, mul_div_cancel₀ _ χ0]
  have low : ∀ t < τ, uA Ec t = uA Ec' t := by
    intro t ht
    have tK : t ≤ K.val := by omega
    set y : Fin (n + 1) := ⟨K.val - t, by omega⟩ with hy
    have yK : y ≤ K := by
      rw [Fin.le_def]
      exact Nat.sub_le _ _
    have z' := σ y yK
    rw [after y (by change m.val < K.val - t; omega), mul_zero] at z'
    have e : K.val - y.val = t := by
      change K.val - (K.val - t) = t
      omega
    rw [e] at z'
    exact (sub_eq_zero.1 z'.symm).symm
  have τd : uA Ec τ ≠ uA Ec' τ := by
    intro c
    have z' := σ m mK.le
    rw [← hτ, c, sub_self] at z'
    exact (mul_ne_zero χ0 Δm) z'
  have τ0 : 0 < τ := by omega
  have nt : ¬IsTranslate E E' := by
    intro h
    have words : ∀ k ≤ span E, wordX E' k = wordX E k ∧ wordY E' k = wordY E k := fun k hk =>
      words_of_isTranslate Ec h hk
    exact τd (congrFun (uA_congr Ec Ec' (sE.trans sE'.symm) words) τ)
  have half := eq_half Ec Ec' schE nt τ0 low τd
  rw [sE] at half
  obtain ⟨hwin, -, hcut1, -, hcut2⟩ := cutWindow E E' Ec Ec' schE τ τ0 low τd
  rw [sE] at hwin hcut1 hcut2
  have letters : ∀ y : Fin (n + 1), y ≤ K → ∀ a : ℕ+, m.val < a → dh a (χ * Δ y) = 0 := by
    intro y hy a ha
    rw [σ y hy]
    have d := dh_class_diff Ec Ec' sE sE' (fun i hi h => hwin i hi (Or.inr h)) hcut1 hcut2 low
      a (by omega) (K.val - y.val)
    rw [dh_sub] at d ⊢
    rw [← neg_sub, d, neg_zero]
  -- the numerator and the monic
  obtain ⟨g, γ, g0, glow, γlow, χ0', col⟩ := first_column A hA K fA K0
  have L0K : A.inverse 0 K = (hK K.val + γ)⁻¹ := by
    rw [col 0 (Fin.zero_le _), g0, one_div]
  have χγ : χ = hK K.val + γ := by
    rw [LD, _root_.inv_inj] at L0K
    exact L0K
  set N := A.stopPostRow u w η K / A.inverse 0 K with hN
  have wK : w ≤ K := tA ▸ (A.stopFrom_spec w).1
  have Nlow : N ∈ lettersBefore K.val := by
    have e : A.stopPostRow u w η K = ((∑ x, toep n u⁻¹ w x * g x) - η) * χ⁻¹ := by
      rw [stopPostRow_eq]
      change (∑ x, toep n u⁻¹ w x * A.inverse x K) - η * A.inverse 0 K = _
      rw [LD, sub_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x ≤ w
      · rw [col x (le_trans h wK), ← χγ, div_eq_mul_inv, ← mul_assoc]
      · rw [toep, of_apply, ite_eq_right h, zero_mul, zero_mul, zero_mul]
    rw [hN, e, LD, mul_div_assoc, div_self (inv_ne_zero χ0), mul_one]
    refine sub_mem (sum_mem fun x _ => mul_mem ?_ (glow x)) hη
    rw [toep, of_apply]
    split_ifs
    · exact hinv _ (Nat.sub_le _ _)
    · exact zero_mem _
  have le : K.val ≤ max z (K.val + 1) := le_trans (Nat.le_succ _) (le_max_right _ _)
  have atK : A.stopPostRow u w η K = B.stopPostRow u w η K :=
    rows_agree_beyond A B (K := K.val) z0 u u0 hu w η (by rw [tA]) (by rw [tB])
      (fun t ht => lettersBefore_mono le (hinv t ht)) (lettersBefore_mono le hη) scalar K
      (by omega)
  set R : Fin (n + 1) → HField := fun y =>
    (B.stopPostRow u w η y - N * B.inverse 0 y)
      - (A.stopPostRow u w η y - N * A.inverse 0 y) with hR
  have Rlow : ∀ y < K, R y ∈ lettersBefore K.val := by
    intro y hy
    have a := row_decomposition A hA K fA K0 w tA u hinv η y hy
    have b := row_decomposition B hB K fB K0 w tB u hinv η y hy
    rw [← atK, ← monic, ← hN] at b
    exact sub_mem b a
  set f : Fin (n + 1) → HField := fun y => postForce u z y.val with hf
  set X := ∑ y : Fin (n + 1), if y < K then R y * f y else 0 with hX
  set W := ∑ y : Fin (n + 1), if y < K then (χ * Δ y) * f y else 0 with hW
  have eq : χ * X + N * W = 0 := by
    have e : ∀ y : Fin (n + 1),
        χ * ((B.stopPostRow u w η y - A.stopPostRow u w η y) * f y)
          = χ * (if y < K then R y * f y else 0)
            + N * (if y < K then (χ * Δ y) * f y else 0) := by
      intro y
      split_ifs with h
      · rw [hR, hΔ]
        ring
      rw [mul_zero, mul_zero, add_zero]
      rcases eq_or_lt_of_le (not_lt.1 h) with c | c
      · rw [← c, atK, sub_self, zero_mul, mul_zero]
      · rw [stopPostRow_eq_zero A u w η y (by rw [tA]; exact c),
          stopPostRow_eq_zero B u w η y (by rw [tB]; exact c), sub_self, zero_mul, mul_zero]
    rw [hX, hW, mul_sum, mul_sum, ← sum_add_distrib, sum_congr rfl fun y _ => (e y).symm,
      ← mul_sum, show ∑ y, (B.stopPostRow u w η y - A.stopPostRow u w η y) * f y = 0 from
        scalar, mul_zero]
  -- derivatives of the force
  have df : ∀ (t : ℕ) (ℓ : ℕ+), (ℓ : ℕ) = z + t → ∀ (s : Fin (n + 1)), s.val = t →
      ∀ y, dh ℓ (f y) = toep n (PowerSeries.trunc z u : PowerSeries HField) y s :=
    fun t ℓ hℓ s hs y => dh_postForce u hu ℓ hℓ y s hs
  have entry : ∀ (y s : Fin (n + 1)) (ℓ : ℕ+), z ≤ ℓ.val →
      dh ℓ (toep n (PowerSeries.trunc z u : PowerSeries HField) y s) = 0 := by
    intro y s ℓ hℓ
    rw [toep, of_apply]
    split_ifs
    · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with c
      · exact hu _ c ℓ hℓ
      · exact dh_zero ℓ
    · exact dh_zero ℓ
  set κ : ℕ+ := ⟨K.val, K0⟩ with hκ
  have hκv : (κ : ℕ) = K.val := rfl
  have free : ∀ x ∈ lettersBefore K.val, dh κ x = 0 := fun x hx => hx κ (by omega)
  set s : Fin (n + 1) := ⟨K.val - z, by omega⟩ with hs
  have dfK : ∀ y, dh κ (f y) = toep n (PowerSeries.trunc z u : PowerSeries HField) y s :=
    df (K.val - z) κ (by rw [hκv]; omega) s rfl
  -- `W` does not use `h_K`
  have W0 : dh κ W = 0 := by
    rw [hW, dh_sum]
    refine sum_eq_zero fun y _ => ?_
    split_ifs with h
    swap
    · exact dh_zero κ
    rw [dh_mul, letters y h.le κ (by rw [hκv]; exact mKv), zero_mul, zero_add, dfK]
    by_cases c : m.val < y.val
    · rw [after y c, mul_zero, zero_mul]
    · rw [toep, of_apply, ite_eq_right, mul_zero]
      rw [Fin.le_def, hs]
      change ¬K.val - z ≤ y.val
      omega
  -- `W` is nonzero
  have Wne : W ≠ 0 := by
    intro c
    set ℓ : ℕ+ := ⟨z + m.val, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = z + m.val := rfl
    have d := congrArg (dh ℓ) c
    rw [hW, dh_sum, dh_zero] at d
    have term : ∀ y : Fin (n + 1), dh ℓ (if y < K then (χ * Δ y) * f y else 0)
        = if y = m then χ * Δ m else 0 := by
      intro y
      by_cases h : y < K
      swap
      · rw [ite_eq_right h, dh_zero, ite_eq_right]
        exact fun e => h (e ▸ mK)
      rw [ite_eq_left h, dh_mul, letters y h.le ℓ (by rw [hℓv]; omega), zero_mul, zero_add,
        df m.val ℓ hℓv m rfl, toep, of_apply]
      rcases lt_trichotomy y m with c' | c' | c'
      · rw [ite_eq_right (not_le.2 c'), mul_zero, ite_eq_right c'.ne]
      · rw [c', ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, Polynomial.coeff_coe,
          PowerSeries.coeff_trunc, ite_eq_left z0, u0, mul_one]
      · rw [after y c', mul_zero, zero_mul, ite_eq_right c'.ne']
    rw [sum_congr rfl fun y _ => term y, sum_ite_eq' univ m, ite_eq_left (mem_univ _)] at d
    exact (mul_ne_zero χ0 Δm) d
  set X1 := dh κ X with hX1
  have X1e : X1 = ∑ y : Fin (n + 1), if y < K then R y
      * toep n (PowerSeries.trunc z u : PowerSeries HField) y s else 0 := by
    rw [hX1, hX, dh_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [dh_mul, free _ (Rlow y h), zero_mul, zero_add, dfK]
    · exact dh_zero κ
  have X10 : dh κ X1 = 0 := by
    rw [X1e, dh_sum]
    refine sum_eq_zero fun y _ => ?_
    split_ifs with h
    · rw [dh_mul, free _ (Rlow y h), zero_mul, zero_add,
        entry y s κ (by rw [hκv]; exact zK), mul_zero]
    · exact dh_zero κ
  have dχ : dh κ χ = 1 := by
    rw [χγ, dh_add, dh_hK, ite_eq_left hκv.symm, free _ γlow, add_zero]
  have first : X + χ * X1 = 0 := by
    have d := congrArg (dh κ) eq
    rwa [dh_add, dh_mul, dh_mul, dχ, one_mul, free _ Nlow, zero_mul, zero_add, W0, mul_zero,
      add_zero, ← hX1, dh_zero] at d
  have second : X1 = 0 := by
    have d := congrArg (dh κ) first
    rw [dh_add, dh_mul, dχ, one_mul, X10, mul_zero, add_zero, ← hX1, dh_zero] at d
    have two : (1 + 1 : HField) ≠ 0 := by
      rw [one_add_one_eq_two]
      exact two_ne_zero
    have : (1 + 1 : HField) * X1 = 0 := by
      rw [add_mul, one_mul]
      exact d
    exact (mul_eq_zero.1 this).resolve_left two
  rw [second, mul_zero, add_zero] at first
  rw [first, mul_zero, zero_add] at eq
  have N0 : N = 0 := (mul_eq_zero.1 eq).resolve_right Wne
  have A0 : A.inverse 0 K ≠ 0 := by
    have := inverse_first_ne_zero A hA
    rwa [fA] at this
  rw [hN, div_eq_zero_iff] at N0
  exact N0.resolve_right A0

end SkewExistenceAyb.Forces
