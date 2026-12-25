/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Tie
import SkewExistenceAyb.Forces.FirstBorder

/-!
# The equal-monic case of the bottom first border

Two bottom masks whose first whole `[0, K]` touches `w`, with one monic and one numerator `n`.
The row of each is its proper row plus `n` times row zero, and the proper row does not use `h_K`.
Differentiating `B f = 0` at the letter of the last column where the rows zero differ leaves a
term affine in `h_K`, so `n = 0`.  This needs the letter to lie above the rows, that is, that
column to lie beyond `K - z`.

* `row_decomposition`: `H(y) - n L_{0y}` uses only the letters below `K`.
* `equal_monic_border`: the rows agree, or the numerator vanishes, or rows zero agree beyond
  column `K - z`.

The last alternative (turned inputs first differing at a lag at least `z`) is not excluded.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The row is its proper part plus the numerator times row zero.**  For `y < K`,
`H(y) - χ H(K) L_{0y}` uses only the letters below `K`. -/
theorem row_decomposition (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S) (K : Fin (n + 1))
    (first : W.stopFrom 0 = K) (K0 : 0 < K.val) (w : Fin (n + 1)) (touch : W.stopFrom w = K)
    (u : PowerSeries HField) (hinv : ∀ t ≤ w.val, coeff t u⁻¹ ∈ lettersBefore K.val)
    (η : HField) (y : Fin (n + 1)) (hy : y < K) :
    W.stopPostRow u w η y - W.stopPostRow u w η K / W.inverse 0 K * W.inverse 0 y
      ∈ lettersBefore K.val := by
  obtain ⟨g, γ, g0, glow, _, χ0, col⟩ := first_column W h0 K first K0
  set χ := hK K.val + γ with hχ
  obtain ⟨V, j, jv, Vstop, VS, VP, KP⟩ := properMask_exists W h0 K first K0
  have stop : W.IsStop K := first ▸ (W.stopFrom_spec 0).2
  set C := W.cut K stop with hC
  have hL := C.isPaddedInverse
  have hV := V.isPaddedInverse
  have CS : ∀ s, s ∈ C.S ↔ s ∈ W.S ∧ s ≤ K := fun s => mem_filter
  have CP : ∀ p, p ∈ C.P ↔ p ∈ W.P ∧ p ≤ K := fun p => mem_filter
  have KC : K ∈ C.P := (CP K).2 ⟨KP, le_rfl⟩
  have eC : ∀ x z, x ≤ K → z ≤ K → C.inverse x z = W.inverse x z := fun x z hx hz =>
    W.inverse_cut K stop x z hx hz
  have wK : w ≤ K := touch ▸ (W.stopFrom_spec w).1
  have colC : ∀ x, C.inverse x K = χ⁻¹ * g x * (if x ≤ K then 1 else 0) := by
    intro x
    split_ifs with h
    · rw [eC x K h le_rfl, col x h, mul_one, div_eq_inv_mul]
    · rw [mul_zero]
      exact by_contra fun c => h ((CS x).1 (hL.support _ _ c).1).2
  have L0K : W.inverse 0 K = χ⁻¹ := by
    rw [col 0 (Fin.zero_le _), g0, one_div]
  -- the column of the proper mask
  have proper : y ∈ V.P → ∀ x, x ≤ K →
      W.inverse x y = V.inverse x y + g x * W.inverse 0 y := by
    intro yV x xK
    obtain ⟨yW, ylt⟩ := (VP y).1 yV
    have yC : y ∈ C.P := (CP y).2 ⟨yW, ylt.le⟩
    set r := (heatSquare n *ᵥ fun s => V.inverse s y) K with hr
    have zero : (fun s => C.inverse s y)
        - ((fun s => V.inverse s y) - r • fun s => C.inverse s K) = 0 := by
      refine eq_zero_of_paddedInverse hL _ (fun s hs => ?_) (fun p hp => ?_)
      · have a : C.inverse s y = 0 := by_contra fun c => hs (hL.support _ _ c).1
        have b : C.inverse s K = 0 := by_contra fun c => hs (hL.support _ _ c).1
        have d : V.inverse s y = 0 := by
          by_contra c
          obtain ⟨sW, _, sk⟩ := (VS s).1 (hV.support _ _ c).1
          exact hs ((CS s).2 ⟨sW, sk.le⟩)
        rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply]
        simp only [a, b, d, smul_zero, sub_zero]
      · have c1 : (heatSquare n *ᵥ fun s => C.inverse s y) p = if p = y then 1 else 0 :=
          hL.right p hp y yC
        have c2 : (heatSquare n *ᵥ fun s => C.inverse s K) p = if p = K then 1 else 0 :=
          hL.right p hp K KC
        rw [mulVec_sub, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
          c1, c2, smul_eq_mul]
        obtain ⟨pW, pk⟩ := (CP p).1 hp
        rcases eq_or_lt_of_le pk with e | e
        · rw [ite_eq_right (by rw [e]; exact ylt.ne'), ite_eq_left e, mul_one, e, ← hr,
            sub_self, sub_zero]
        · have pV : p ∈ V.P := (VP p).2 ⟨pW, e⟩
          have c3 : (heatSquare n *ᵥ fun s => V.inverse s y) p = if p = y then 1 else 0 :=
            hV.right p pV y yV
          rw [c3, ite_eq_right e.ne, mul_zero, sub_zero, sub_self]
    have at_ : ∀ x, C.inverse x y = V.inverse x y - r * C.inverse x K := by
      intro x
      have := congrFun zero x
      rwa [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero,
        smul_eq_mul] at this
    have V0 : V.inverse 0 y = 0 := by
      by_contra c
      exact ((VS 0).1 (hV.support _ _ c).1).2.1 rfl
    have row0 : W.inverse 0 y = -(r * χ⁻¹) := by
      rw [← eC 0 y (Fin.zero_le _) ylt.le, at_, V0, zero_sub,
        eC 0 K (Fin.zero_le _) le_rfl, L0K]
    rw [← eC x y xK ylt.le, at_, eC x K xK le_rfl, col x xK, row0]
    ring
  have other : y ∉ V.P → ∀ x, x ≤ K → W.inverse x y = 0 := by
    intro yV x xK
    rw [← eC x y xK hy.le]
    by_contra c
    have m := (CP y).1 (hL.support _ _ c).2
    exact yV ((VP y).2 ⟨m.1, hy⟩)
  have Vlow : ∀ x z, V.inverse x z ∈ lettersBefore K.val := by
    intro x z
    by_cases h : V.inverse x z = 0
    · rw [h]
      exact zero_mem _
    obtain ⟨xS, zP⟩ := hV.support _ _ h
    have xj : x ≤ j := by
      have : x.val < K.val := ((VS x).1 xS).2.2
      rw [Fin.le_def]
      omega
    have zj : z ≤ j := by
      have : z.val < K.val := ((VP z).1 zP).2
      rw [Fin.le_def]
      omega
    exact lettersBefore_mono (by omega) (inverse_low V j Vstop x z xj zj)
  have row : ∀ z, W.stopPostRow u w η z
      = (∑ x, toep n u⁻¹ w x * W.inverse x z) - η * W.inverse 0 z := by
    intro z
    rw [stopPostRow_eq]
    rfl
  have supp : ∀ x, toep n u⁻¹ w x ≠ 0 → x ≤ K := by
    intro x hx
    rw [toep, of_apply] at hx
    split_ifs at hx with c
    · exact le_trans c wK
    · exact absurd rfl hx
  have tlow : ∀ x, toep n u⁻¹ w x ∈ lettersBefore K.val := by
    intro x
    rw [toep, of_apply]
    split_ifs
    · exact hinv _ (Nat.sub_le _ _)
    · exact zero_mem _
  have atK : W.stopPostRow u w η K / W.inverse 0 K
      = (∑ x, toep n u⁻¹ w x * g x) - η := by
    have e : W.stopPostRow u w η K = ((∑ x, toep n u⁻¹ w x * g x) - η) * χ⁻¹ := by
      rw [row, L0K, sub_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      by_cases h : toep n u⁻¹ w x = 0
      · rw [h, zero_mul, zero_mul, zero_mul]
      · rw [col x (supp x h), div_eq_mul_inv, ← mul_assoc]
    rw [e, L0K, mul_div_assoc, div_self (inv_ne_zero χ0), mul_one]
  rw [atK]
  by_cases yV : y ∈ V.P
  · have e : W.stopPostRow u w η y - ((∑ x, toep n u⁻¹ w x * g x) - η) * W.inverse 0 y
        = ∑ x, toep n u⁻¹ w x * V.inverse x y := by
      have s : ∑ x, toep n u⁻¹ w x * W.inverse x y
          = ∑ x, toep n u⁻¹ w x * V.inverse x y
            + (∑ x, toep n u⁻¹ w x * g x) * W.inverse 0 y := by
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        by_cases h : toep n u⁻¹ w x = 0
        · rw [h]
          ring
        · rw [proper yV x (supp x h)]
          ring
      rw [row, s]
      ring
    rw [e]
    exact sum_mem fun x _ => mul_mem (tlow x) (Vlow x y)
  · have z : W.stopPostRow u w η y = 0 := by
      rw [row, other yV 0 (Fin.zero_le _), mul_zero, sub_zero]
      refine sum_eq_zero fun x _ => ?_
      by_cases h : toep n u⁻¹ w x = 0
      · rw [h, zero_mul]
      · rw [other yV x (supp x h), mul_zero]
    rw [z, other yV 0 (Fin.zero_le _), mul_zero, sub_zero]
    exact zero_mem _

/-- **The equal-monic case of the first border.**  Two bottom masks with first whole `[0, K]`
touching `w`, equal entry `L_{0K} = 1/χ`, and `B f = 0`.  Then the post rows agree, or their
common entry at `K` vanishes, or rows zero of the weak inverses agree on every column beyond
`K - z`. -/
theorem equal_monic_border (A B : WeakMask n) (hA : (0 : Fin (n + 1)) ∈ A.S)
    (hB : (0 : Fin (n + 1)) ∈ B.S) (K : Fin (n + 1)) (fA : A.stopFrom 0 = K)
    (fB : B.stopFrom 0 = K) (K0 : 0 < K.val) (w : Fin (n + 1)) (tA : A.stopFrom w = K)
    (tB : B.stopFrom w = K) (monic : A.inverse 0 K = B.inverse 0 K) {z : ℕ} (z0 : 0 < z)
    (zK : z ≤ K.val)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1) (hu : ∀ t < z, coeff t u ∈ lettersBefore z)
    (hinv : ∀ t ≤ w.val, coeff t u⁻¹ ∈ lettersBefore K.val) (η : HField)
    (hη : η ∈ lettersBefore K.val)
    (scalar : ∑ l, (B.stopPostRow u w η l - A.stopPostRow u w η l) * postForce u z l.val = 0) :
    A.stopPostRow u w η = B.stopPostRow u w η ∨ A.stopPostRow u w η K = 0 ∨
      ∀ y : Fin (n + 1), K.val < y.val + z → A.inverse 0 y = B.inverse 0 y := by
  set HA := A.stopPostRow u w η with hHA
  set HB := B.stopPostRow u w η with hHB
  have le : K.val ≤ max z (K.val + 1) := le_trans (Nat.le_succ _) (le_max_right _ _)
  have atK : HA K = HB K := rows_agree_beyond A B (K := K.val) z0 u u0 hu w η (by rw [tA])
    (by rw [tB]) (fun t ht => lettersBefore_mono le (hinv t ht)) (lettersBefore_mono le hη)
    scalar K (by omega)
  set Δ : Fin (n + 1) → HField := fun y => B.inverse 0 y - A.inverse 0 y with hΔ
  by_cases same : A.inverse 0 = B.inverse 0
  · refine Or.inl ?_
    obtain ⟨sS, sP⟩ := row_zero_determines A B hA hB K fA fB same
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
    rw [hHA, hHB]
    unfold stopPostRow
    rw [eA, eB, cuts]
  by_cases far : ∀ y : Fin (n + 1), K.val < y.val + z → A.inverse 0 y = B.inverse 0 y
  · exact Or.inr (Or.inr far)
  refine Or.inr (Or.inl ?_)
  push Not at far
  -- the last column where the rows zero differ
  obtain ⟨y0, y0z, y0d⟩ := far
  obtain ⟨m, hm, top⟩ := (univ.filter fun y => Δ y ≠ 0).exists_max_image (fun y => y.val)
    ⟨y0, mem_filter.2 ⟨mem_univ _, sub_ne_zero.2 (Ne.symm y0d)⟩⟩
  have Δm : Δ m ≠ 0 := (mem_filter.1 hm).2
  have mz : K.val < m.val + z := by
    have := top y0 (mem_filter.2 ⟨mem_univ _, sub_ne_zero.2 (Ne.symm y0d)⟩)
    omega
  have after : ∀ y : Fin (n + 1), m.val < y.val → Δ y = 0 := by
    intro y hy
    by_contra c
    have := top y (mem_filter.2 ⟨mem_univ _, c⟩)
    omega
  have beyond : ∀ (W : WeakMask n), W.stopFrom 0 = K → ∀ y, K < y → W.inverse 0 y = 0 :=
    fun W f y hy => inverse_eq_zero_of_stop W K (f ▸ (W.stopFrom_spec 0).2) 0 y
      (Fin.zero_le _) hy
  have mK : m < K := by
    rcases lt_trichotomy m K with h | h | h
    · exact h
    · exact absurd (by rw [hΔ, h]; exact sub_eq_zero.2 monic.symm) Δm
    · exact absurd (by rw [hΔ]; simp only [beyond A fA m h, beyond B fB m h, sub_self]) Δm
  have χ0 : A.inverse 0 K ≠ 0 := by
    have := inverse_first_ne_zero A hA
    rwa [fA] at this
  set N := HA K / A.inverse 0 K with hN
  -- the monic and the numerator
  obtain ⟨g, γ, g0, glow, γlow, χ0', col⟩ := first_column A hA K fA K0
  set χ := hK K.val + γ with hχ
  have L0K : A.inverse 0 K = χ⁻¹ := by
    rw [col 0 (Fin.zero_le _), g0, one_div]
  have wK : w ≤ K := tA ▸ (A.stopFrom_spec w).1
  have Nlow : N ∈ lettersBefore K.val := by
    have e : HA K = ((∑ x, toep n u⁻¹ w x * g x) - η) * χ⁻¹ := by
      rw [hHA, stopPostRow_eq]
      change (∑ x, toep n u⁻¹ w x * A.inverse x K) - η * A.inverse 0 K = _
      rw [L0K, sub_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x ≤ w
      · rw [col x (le_trans h wK), div_eq_mul_inv, ← mul_assoc]
      · rw [toep, of_apply, ite_eq_right h, zero_mul, zero_mul, zero_mul]
    rw [hN, e, L0K, mul_div_assoc, div_self (inv_ne_zero χ0'), mul_one]
    refine sub_mem (sum_mem fun x _ => mul_mem ?_ (glow x)) hη
    rw [toep, of_apply]
    split_ifs
    · exact hinv _ (Nat.sub_le _ _)
    · exact zero_mem _
  set R : Fin (n + 1) → HField := fun y =>
    (HB y - N * B.inverse 0 y) - (HA y - N * A.inverse 0 y) with hR
  have Rlow : ∀ y < K, R y ∈ lettersBefore K.val := by
    intro y hy
    have a := row_decomposition A hA K fA K0 w tA u hinv η y hy
    have b := row_decomposition B hB K fB K0 w tB u hinv η y hy
    rw [← hHB, ← atK, ← monic, ← hN] at b
    exact sub_mem b a
  have split : ∀ y, HB y - HA y = R y + N * Δ y := fun y => by
    rw [hR, hΔ]
    ring
  set ℓ : ℕ+ := ⟨z + m.val, by omega⟩ with hℓ
  have hℓv : (ℓ : ℕ) = z + m.val := rfl
  -- the rows do not use `h_ℓ`
  have rowsLow : ∀ (W : WeakMask n), W.stopFrom w = K → ∀ y,
      W.stopPostRow u w η y ∈ lettersBefore (K.val + 1) := by
    intro W t y
    exact stopPostRow_low W u w η (by rw [t]; omega)
      (fun t' ht => lettersBefore_mono (Nat.le_succ _) (hinv t' ht))
      (lettersBefore_mono (Nat.le_succ _) hη) y
  have dB : ∀ y, dh ℓ (HB y - HA y) = 0 := fun y =>
    (lettersBefore (K.val + 1)).sub_mem (rowsLow B tB y) (rowsLow A tA y) ℓ (by omega)
  have zeroBeyond : ∀ y, K < y → HB y - HA y = 0 := by
    intro y hy
    rw [hHA, hHB, stopPostRow_eq_zero A u w η y (by rw [tA]; exact hy),
      stopPostRow_eq_zero B u w η y (by rw [tB]; exact hy), sub_zero]
  have d := congrArg (dh ℓ) scalar
  rw [dh_sum, dh_zero] at d
  have term : ∀ y : Fin (n + 1), dh ℓ ((HB y - HA y) * postForce u z y.val)
      = if m ≤ y ∧ y < K then (HB y - HA y) * coeff (y.val - m.val) u else 0 := by
    intro y
    rw [dh_mul, dB, zero_mul, zero_add]
    rcases lt_trichotomy y K with h | h | h
    swap
    · rw [h, atK, sub_self, zero_mul, ite_eq_right fun c => lt_irrefl K c.2]
    swap
    · rw [zeroBeyond y h, zero_mul, ite_eq_right fun c => (lt_asymm h) c.2]
    rw [dh_postForce u hu ℓ hℓv y m rfl, toep, of_apply]
    by_cases c : m ≤ y
    · have yK : y.val < K.val := h
      have my : m.val ≤ y.val := c
      rw [ite_eq_left c, ite_eq_left ⟨c, h⟩, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
        ite_eq_left (by omega)]
    · rw [ite_eq_right c, ite_eq_right fun c' => c c'.1, mul_zero]
  rw [sum_congr rfl fun y _ => term y] at d
  set X := ∑ y : Fin (n + 1), if m ≤ y ∧ y < K then R y * coeff (y.val - m.val) u else 0
    with hX
  have key : X + N * Δ m = 0 := by
    have e : ∀ y : Fin (n + 1),
        (if m ≤ y ∧ y < K then (HB y - HA y) * coeff (y.val - m.val) u else 0)
          = (if m ≤ y ∧ y < K then R y * coeff (y.val - m.val) u else 0)
            + (if y = m then N * Δ m else 0) := by
      intro y
      by_cases c : y = m
      · subst c
        rw [ite_eq_left ⟨le_rfl, mK⟩, ite_eq_left ⟨le_rfl, mK⟩, ite_eq_left rfl,
          Nat.sub_self, u0, mul_one, mul_one, split]
      rw [ite_eq_right c, add_zero]
      split_ifs with h
      · have : m.val < y.val := lt_of_le_of_ne h.1 fun e => c (Fin.ext e.symm)
        rw [split, after y this, mul_zero, add_zero]
      · rfl
    rw [sum_congr rfl fun y _ => e y, sum_add_distrib, sum_ite_eq' univ m,
      ite_eq_left (mem_univ _)] at d
    exact d
  have Xlow : X ∈ lettersBefore K.val := by
    refine sum_mem fun y _ => ?_
    split_ifs with h
    · have yK : y.val < K.val := h.2
      exact mul_mem (Rlow y h.2) (lettersBefore_mono zK (hu _ (by omega)))
    · exact zero_mem _
  -- multiply by the monic
  set σ := B.inverse 0 m / B.inverse 0 K - A.inverse 0 m / A.inverse 0 K with hσ
  have σlow : σ ∈ lettersBefore K.val :=
    sub_mem (row_zero_low B hB K fB K0 m) (row_zero_low A hA K fA K0 m)
  have σe : σ = χ * Δ m := by
    rw [hσ, ← monic, L0K, hΔ, div_inv_eq_mul, div_inv_eq_mul]
    ring
  have σ0 : σ ≠ 0 := by
    rw [σe]
    exact mul_ne_zero χ0' Δm
  have eq : χ * X + N * σ = 0 := by
    rw [σe]
    linear_combination χ * key
  set κ : ℕ+ := ⟨K.val, K0⟩ with hκ
  have hκv : (κ : ℕ) = K.val := rfl
  have free : ∀ x ∈ lettersBefore K.val, dh κ x = 0 := fun x hx => hx κ (by omega)
  have X0 : X = 0 := by
    have d' := congrArg (dh κ) eq
    have dχ : dh κ χ = 1 := by
      rw [hχ, dh_add, dh_hK, ite_eq_left hκv.symm, free _ γlow, add_zero]
    rwa [dh_add, dh_mul, dh_mul, dχ, free _ Xlow, free _ Nlow, free _ σlow, dh_zero, one_mul,
      mul_zero, add_zero, zero_mul, zero_add, mul_zero, add_zero] at d'
  rw [X0, mul_zero, zero_add] at eq
  have N0 : N = 0 := (mul_eq_zero.1 eq).resolve_right σ0
  rw [hN, div_eq_zero_iff] at N0
  exact N0.resolve_right χ0

end SkewExistenceAyb.Forces
