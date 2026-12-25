/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.FirstBorder

/-!
# Removing a first border

Once the numerator of the border of a first whole `[0, K]` vanishes, the row of the whole is the
row of its proper mask: it ends before `K` and uses only the letters below `K`.

* `properMask_exists`: the proper mask of a first whole, without the input `0` and the test `K`.
* `row_eq_proper`: `H(K) = 0` gives `H = H_proper`.
* `row_low_of_border_zero`: the letters and the support of the row left.
* `rows_agree_from`: two bottom rows over the letters below `K` agree from column `K - z` on.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The proper mask of a first whole** `[0, K]`, `0 < K`: inputs without `0`, tests without
`K`, balanced at `K - 1`. -/
theorem properMask_exists (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S) (K : Fin (n + 1))
    (first : W.stopFrom 0 = K) (K0 : 0 < K.val) :
    ∃ (V : WeakMask n) (j : Fin (n + 1)), j.val = K.val - 1 ∧ V.IsStop j ∧
      (∀ s, s ∈ V.S ↔ s ∈ W.S ∧ s ≠ 0 ∧ s < K) ∧ (∀ p, p ∈ V.P ↔ p ∈ W.P ∧ p < K) ∧
      K ∈ W.P := by
  have stop : W.IsStop K := first ▸ (W.stopFrom_spec 0).2
  have before : ∀ j : Fin (n + 1), j < K →
      (W.P.filter (· ≤ j)).card < (W.S.filter (· ≤ j)).card := by
    intro j hj
    refine lt_of_le_of_ne (W.weak j) fun c => ?_
    have : W.stopFrom 0 ≤ j := min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.zero_le _, c.symm⟩)
    exact not_le.2 hj (first ▸ this)
  set j : Fin (n + 1) := ⟨K.val - 1, by omega⟩ with hj
  have jv : j.val = K.val - 1 := rfl
  have jK : j < K := by
    rw [Fin.lt_def]
    omega
  have lej : ∀ x : Fin (n + 1), x ≤ j ↔ x < K := by
    intro x
    rw [Fin.le_def, Fin.lt_def, jv]
    omega
  have h1 := before j jK
  have h2 := card_le_step W.P j K (by omega)
  have h3 := card_le_step W.S j K (by omega)
  have h4 : (W.S.filter (· ≤ K)).card = (W.P.filter (· ≤ K)).card := stop
  have KP : K ∈ W.P := by
    by_contra c
    have : W.P.filter (· ≤ K) = W.P.filter (· ≤ j) := by
      refine filter_congr fun x hx => ?_
      have : x.val ≠ K.val := fun e => c (Fin.ext e ▸ hx)
      simp only [Fin.le_def, jv]
      omega
    have := congrArg card this
    omega
  have Scard : (W.S.filter (· ≤ K)).card = (W.S.filter (· ≤ j)).card := by
    omega
  have h0j : (0 : Fin (n + 1)) ∈ W.S.filter (· ≤ j) := mem_filter.2 ⟨h0, Fin.zero_le _⟩
  have bal : ((W.S.filter (· ≤ j)).erase 0).card = (W.P.filter (· ≤ j)).card := by
    rw [card_erase_of_mem h0j]
    omega
  let V : WeakMask n :=
    { S := (W.S.filter (· ≤ j)).erase 0
      P := W.P.filter (· ≤ j)
      card_eq := bal
      weak := fun i => by
        have cut : ∀ (s : Finset (Fin (n + 1))),
            (s.filter (· ≤ j)).filter (· ≤ i) = s.filter (· ≤ min i j) := by
          intro s
          rw [filter_filter]
          exact filter_congr fun x _ => by rw [le_min_iff, and_comm]
        have m : (0 : Fin (n + 1)) ∈ W.S.filter (· ≤ min i j) :=
          mem_filter.2 ⟨h0, Fin.zero_le _⟩
        rw [filter_erase, cut, cut, card_erase_of_mem m]
        have : min i j < K := lt_of_le_of_lt (min_le_right _ _) jK
        have := before _ this
        omega }
  refine ⟨V, j, jv, ?_, fun s => ?_, fun p => ?_, KP⟩
  · change (((W.S.filter (· ≤ j)).erase 0).filter (· ≤ j)).card
      = ((W.P.filter (· ≤ j)).filter (· ≤ j)).card
    rw [filter_true_of_mem fun x hx => (mem_filter.1 (mem_erase.1 hx).2).2,
      filter_true_of_mem fun x hx => (mem_filter.1 hx).2, bal]
  · change s ∈ (W.S.filter (· ≤ j)).erase 0 ↔ _
    rw [mem_erase, mem_filter, lej]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  · change p ∈ W.P.filter (· ≤ j) ↔ _
    rw [mem_filter, lej]

/-- **The descent after the border.**  A row of a first whole whose entry at the last column
vanishes is the row of the proper mask. -/
theorem row_eq_proper (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S) (K : Fin (n + 1))
    (first : W.stopFrom 0 = K) (K0 : 0 < K.val) (w : Fin (n + 1)) (touch : W.stopFrom w = K)
    (u : PowerSeries HField) (η : HField) (zero : W.stopPostRow u w η K = 0) :
    ∃ (V : WeakMask n) (j : Fin (n + 1)), j.val = K.val - 1 ∧ V.IsStop j ∧
      (∀ s ∈ V.S, s < K) ∧ (∀ p ∈ V.P, p < K) ∧ (0 : Fin (n + 1)) ∉ V.S ∧
      W.stopPostRow u w η = postRow u V.inverse w η := by
  obtain ⟨V, j, jv, Vstop, VS, VP, KP⟩ := properMask_exists W h0 K first K0
  refine ⟨V, j, jv, Vstop, fun s hs => ((VS s).1 hs).2.2, fun p hp => ((VP p).1 hp).2,
    fun c => ((VS 0).1 c).2.1 rfl, ?_⟩
  have stop : W.IsStop K := first ▸ (W.stopFrom_spec 0).2
  set C := W.cut K stop with hC
  have hL := C.isPaddedInverse
  have hV := V.isPaddedInverse
  have CS : ∀ s, s ∈ C.S ↔ s ∈ W.S ∧ s ≤ K := fun s => mem_filter
  have CP : ∀ p, p ∈ C.P ↔ p ∈ W.P ∧ p ≤ K := fun p => mem_filter
  have KC : K ∈ C.P := (CP K).2 ⟨KP, le_rfl⟩
  have eC : W.stopInverse w = C.inverse := by
    unfold stopInverse
    congr 1
    subst touch
    rfl
  -- the columns of the whole, from those of the proper mask and the last one
  have decomp : ∀ x y, y ∈ V.P → C.inverse x y
      = V.inverse x y - C.inverse x K * (heatSquare n *ᵥ fun s => V.inverse s y) K := by
    intro x y hy
    set col : Fin (n + 1) → HField := fun s => V.inverse s y with hcol
    set last : Fin (n + 1) → HField := fun s => C.inverse s K with hlast
    set r := (heatSquare n *ᵥ col) K with hr
    obtain ⟨yW, yK⟩ := (VP y).1 hy
    have yC : y ∈ C.P := (CP y).2 ⟨yW, yK.le⟩
    have zero' : (fun s => C.inverse s y) - (col - r • last) = 0 := by
      refine eq_zero_of_paddedInverse hL _ (fun s hs => ?_) (fun p hp => ?_)
      · have a : C.inverse s y = 0 := by_contra fun c => hs (hL.support _ _ c).1
        have b : C.inverse s K = 0 := by_contra fun c => hs (hL.support _ _ c).1
        have d : V.inverse s y = 0 := by
          by_contra c
          obtain ⟨sW, _, sK⟩ := (VS s).1 (hV.support _ _ c).1
          exact hs ((CS s).2 ⟨sW, sK.le⟩)
        rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, hcol, hlast]
        simp only [a, b, d, smul_zero, sub_zero]
      · have c1 : (heatSquare n *ᵥ fun s => C.inverse s y) p = if p = y then 1 else 0 :=
          hL.right p hp y yC
        have c2 : (heatSquare n *ᵥ last) p = if p = K then 1 else 0 := hL.right p hp K KC
        rw [mulVec_sub, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
          c1, c2, smul_eq_mul]
        obtain ⟨pW, pK⟩ := (CP p).1 hp
        rcases eq_or_lt_of_le pK with e | e
        · rw [ite_eq_right (by rw [e]; exact yK.ne'), ite_eq_left e, mul_one, e, ← hr,
            sub_self, sub_zero]
        · have pV : p ∈ V.P := (VP p).2 ⟨pW, e⟩
          have c3 : (heatSquare n *ᵥ col) p = if p = y then 1 else 0 := hV.right p pV y hy
          rw [c3, ite_eq_right e.ne, mul_zero, sub_zero, sub_self]
    have := congrFun zero' x
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [this, hcol, hlast, smul_eq_mul, mul_comm r]
  funext y
  have row : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (y : Fin (n + 1)),
      postRow u L w η y = (∑ x, toep n u⁻¹ w x * L x y) - η * L 0 y := fun _ _ => rfl
  have atK : postRow u C.inverse w η K = 0 := by
    rw [← eC]
    exact zero
  change postRow u (W.stopInverse w) w η y = _
  rw [eC]
  by_cases hy : y ∈ V.P
  · have key : postRow u C.inverse w η y = postRow u V.inverse w η y
        - postRow u C.inverse w η K * (heatSquare n *ᵥ fun s => V.inverse s y) K := by
      rw [row, row, row]
      rw [sum_congr rfl fun x _ => by rw [decomp x y hy], decomp 0 y hy]
      rw [sub_mul, sum_mul]
      simp only [mul_sub, sum_sub_distrib, mul_assoc]
      ring
    rw [key, atK, zero_mul, sub_zero]
  have Vz : postRow u V.inverse w η y = 0 := by
    have z : ∀ x, V.inverse x y = 0 := fun x => by_contra fun c => hy (hV.support _ _ c).2
    rw [row, sum_eq_zero fun x _ => by rw [z, mul_zero], z, mul_zero, sub_zero]
  rw [Vz]
  by_cases yK : y = K
  · rw [yK, atK]
  have z : ∀ x, C.inverse x y = 0 := by
    intro x
    by_contra c
    have yC := (CP y).1 (hL.support _ _ c).2
    exact hy ((VP y).2 ⟨yC.1, lt_of_le_of_ne yC.2 yK⟩)
  rw [row, sum_eq_zero fun x _ => by rw [z, mul_zero], z, mul_zero, sub_zero]

/-- The row left after the border uses the letters below `K` and ends before `K`. -/
theorem row_low_of_border_zero (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S)
    (K : Fin (n + 1)) (first : W.stopFrom 0 = K) (K0 : 0 < K.val) (w : Fin (n + 1))
    (touch : W.stopFrom w = K) (u : PowerSeries HField)
    (hinv : ∀ t ≤ w.val, coeff t u⁻¹ ∈ lettersBefore K.val) (η : HField)
    (zero : W.stopPostRow u w η K = 0) :
    (∀ y, W.stopPostRow u w η y ∈ lettersBefore K.val) ∧
      ∀ y, K ≤ y → W.stopPostRow u w η y = 0 := by
  obtain ⟨V, j, jv, Vstop, VS, VP, V0, e⟩ := row_eq_proper W h0 K first K0 w touch u η zero
  have hV := V.isPaddedInverse
  have low : ∀ x y, V.inverse x y ∈ lettersBefore K.val := by
    intro x y
    by_cases h : V.inverse x y = 0
    · rw [h]
      exact zero_mem _
    obtain ⟨xS, yP⟩ := hV.support _ _ h
    have xj : x ≤ j := by
      have : x.val < K.val := VS x xS
      rw [Fin.le_def]
      omega
    have yj : y ≤ j := by
      have : y.val < K.val := VP y yP
      rw [Fin.le_def]
      omega
    exact lettersBefore_mono (by omega) (inverse_low V j Vstop x y xj yj)
  have z0 : ∀ y, V.inverse 0 y = 0 := fun y => by_contra fun c =>
    V0 (hV.support _ _ c).1
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · rw [e]
    change (∑ x, toep n u⁻¹ w x * V.inverse x y) - η * V.inverse 0 y ∈ _
    rw [z0, mul_zero, sub_zero]
    refine sum_mem fun x _ => mul_mem ?_ (low x y)
    rw [toep, of_apply]
    split_ifs
    · exact hinv _ (Nat.sub_le _ _)
    · exact zero_mem _
  · rw [e]
    have z : ∀ x, V.inverse x y = 0 := fun x => by_contra fun c =>
      not_lt.2 hy (VP y (hV.support _ _ c).2)
    change (∑ x, toep n u⁻¹ w x * V.inverse x y) - η * V.inverse 0 y = 0
    rw [sum_eq_zero fun x _ => by rw [z, mul_zero], z, mul_zero, sub_zero]

/-- **One column more.**  Two bottom rows over the letters below `K` which satisfy `B f = 0`
agree from column `K - z` on. -/
theorem rows_agree_from (H₁ H₂ : Fin (n + 1) → HField) {z K : ℕ} (z0 : 0 < z)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1) (hu : ∀ t < z, coeff t u ∈ lettersBefore z)
    (low₁ : ∀ y, H₁ y ∈ lettersBefore K) (low₂ : ∀ y, H₂ y ∈ lettersBefore K)
    (scalar : ∑ l, (H₂ l - H₁ l) * postForce u z l.val = 0)
    (q : Fin (n + 1)) (hq : K ≤ q.val + z) : H₁ q = H₂ q := by
  have sep := force_separation_from z0 (le_max_left z K) u u0
    (fun k hk => lettersBefore_mono (le_max_left _ _) (hu k hk)) (fun l => H₂ l - H₁ l)
    (fun y => sub_mem (lettersBefore_mono (le_max_right _ _) (low₂ y))
      (lettersBefore_mono (le_max_right _ _) (low₁ y)))
    (by rw [scalar]; exact zero_mem _) q (by omega)
  exact (sub_eq_zero.1 sep).symm

end SkewExistenceAyb.Forces
