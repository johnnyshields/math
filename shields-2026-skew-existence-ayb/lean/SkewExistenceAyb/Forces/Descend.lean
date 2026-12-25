/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.BorderDescent

/-!
# The descent past any whole

A border at the stop `K = stopFrom w` of a mask is removed from the last whole, wherever it
starts: deleting the first input of that whole and the test `K` gives a weak mask with the same
row, provided the row vanishes at column `K`.  The new mask is again a weak mask, so the step
applies to it in turn.

* `lastWhole_mask`: the mask without the last whole's first input and the test `K`.
* `row_remove_whole`: `H(K) = 0` gives the row of that mask.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The mask without the last whole.**  `K` is a stop whose whole has at least two
positions: `K - 1` is not a stop.  Delete the first input of that whole and the test `K`. -/
theorem lastWhole_mask (W : WeakMask n) (K j : Fin (n + 1)) (jK : j.val + 1 = K.val)
    (stop : W.IsStop K) (nontrivial : ¬W.IsStop j) :
    ∃ V : WeakMask n, (∀ s ∈ V.S, s ∈ W.S ∧ s < K) ∧ (∀ p, p ∈ V.P ↔ p ∈ W.P ∧ p < K) ∧
      K ∈ W.P := by
  have jlt : j < K := by
    rw [Fin.lt_def]
    omega
  have lej : ∀ x : Fin (n + 1), x ≤ j ↔ x < K := by
    intro x
    rw [Fin.le_def, Fin.lt_def]
    omega
  have strict : (W.P.filter (· ≤ j)).card < (W.S.filter (· ≤ j)).card :=
    lt_of_le_of_ne (W.weak j) fun c => nontrivial c.symm
  have h2 := card_le_step W.P j K jK
  have h3 := card_le_step W.S j K jK
  have h4 : (W.S.filter (· ≤ K)).card = (W.P.filter (· ≤ K)).card := stop
  have KP : K ∈ W.P := by
    by_contra c
    have : W.P.filter (· ≤ K) = W.P.filter (· ≤ j) := by
      refine filter_congr fun x hx => ?_
      have : x.val ≠ K.val := fun e => c (Fin.ext e ▸ hx)
      simp only [Fin.le_def]
      omega
    have := congrArg card this
    omega
  have Scard : (W.S.filter (· ≤ K)).card = (W.S.filter (· ≤ j)).card := by omega
  -- the first position of the whole
  set T := univ.filter (fun i : Fin (n + 1) => i < K ∧ ∀ t, i ≤ t → t < K → ¬W.IsStop t)
    with hT
  have ne : T.Nonempty := by
    refine ⟨j, mem_filter.2 ⟨mem_univ _, jlt, fun t jt tK => ?_⟩⟩
    have : t = j := le_antisymm ((lej t).2 tK) jt
    rwa [this]
  obtain ⟨k, hk, least⟩ := T.exists_min_image id ne
  obtain ⟨_, kK, free⟩ := mem_filter.1 hk
  have strictly : ∀ t, k ≤ t → t < K →
      (W.P.filter (· ≤ t)).card < (W.S.filter (· ≤ t)).card := fun t kt tK =>
    lt_of_le_of_ne (W.weak t) fun c => free t kt tK c.symm
  have kS : k ∈ W.S := by
    by_contra c
    have s := strictly k le_rfl kK
    rcases Nat.eq_zero_or_pos k.val with k0 | kpos
    · have : W.S.filter (· ≤ k) = ∅ := by
        refine filter_false_of_mem fun x hx h => c ?_
        have : x = k := by
          have h' : x.val ≤ k.val := h
          exact Fin.ext (by omega)
        exact this ▸ hx
      rw [this, card_empty] at s
      omega
    set i : Fin (n + 1) := ⟨k.val - 1, by omega⟩ with hi
    have iv : i.val = k.val - 1 := rfl
    have ik : i < k := by
      rw [Fin.lt_def]
      omega
    have isStop : W.IsStop i := by
      by_contra ns
      have mem : i ∈ T := by
        refine mem_filter.2 ⟨mem_univ _, lt_trans ik kK, fun t it tK => ?_⟩
        rcases eq_or_lt_of_le it with e | e
        · rwa [← e]
        refine free t ?_ tK
        have : i.val < t.val := e
        rw [Fin.le_def]
        omega
      exact not_le.2 ik (least i mem)
    have same : W.S.filter (· ≤ k) = W.S.filter (· ≤ i) := by
      refine filter_congr fun x hx => ?_
      have : x.val ≠ k.val := fun e => c (Fin.ext e ▸ hx)
      simp only [Fin.le_def, iv]
      omega
    have h5 := card_le_step W.P i k (by omega)
    have h6 : (W.S.filter (· ≤ i)).card = (W.P.filter (· ≤ i)).card := isStop
    rw [same] at s
    omega
  have kj : k ≤ j := (lej k).2 kK
  have bal : ((W.S.filter (· ≤ j)).erase k).card = (W.P.filter (· ≤ j)).card := by
    rw [card_erase_of_mem (mem_filter.2 ⟨kS, kj⟩)]
    have := strictly j kj jlt
    omega
  have cut : ∀ (s : Finset (Fin (n + 1))) (i : Fin (n + 1)),
      (s.filter (· ≤ j)).filter (· ≤ i) = s.filter (· ≤ min i j) := by
    intro s i
    rw [filter_filter]
    exact filter_congr fun x _ => by rw [le_min_iff, and_comm]
  let V : WeakMask n :=
    { S := (W.S.filter (· ≤ j)).erase k
      P := W.P.filter (· ≤ j)
      card_eq := bal
      weak := fun i => by
        rw [filter_erase, cut, cut]
        by_cases h : k ≤ min i j
        · rw [card_erase_of_mem (mem_filter.2 ⟨kS, h⟩)]
          have := strictly (min i j) h (lt_of_le_of_lt (min_le_right _ _) jlt)
          omega
        · rw [erase_eq_of_notMem (s := W.S.filter (· ≤ min i j)) (a := k)
            fun c => h (mem_filter.1 c).2]
          exact W.weak _ }
  refine ⟨V, fun s hs => ?_, fun p => ?_, KP⟩
  · have := (mem_filter.1 (mem_erase.1 hs).2)
    exact ⟨this.1, (lej s).1 this.2⟩
  · change p ∈ W.P.filter (· ≤ j) ↔ _
    rw [mem_filter, lej]

/-- **The descent past any whole.**  If the row of `eq:post-row` vanishes at the stop `K` of a
nontrivial whole, it is the row of a weak mask supported below `K`. -/
theorem row_remove_whole (W : WeakMask n) (w K j : Fin (n + 1)) (jK : j.val + 1 = K.val)
    (touch : W.stopFrom w = K) (nontrivial : ¬W.IsStop j) (u : PowerSeries HField)
    (η : HField) (zero : W.stopPostRow u w η K = 0) :
    ∃ V : WeakMask n, (∀ s ∈ V.S, s < K) ∧ (∀ p ∈ V.P, p < K) ∧
      W.stopPostRow u w η = V.stopPostRow u w η := by
  have stop : W.IsStop K := touch ▸ (W.stopFrom_spec w).2
  obtain ⟨V, VS, VP, KP⟩ := lastWhole_mask W K j jK stop nontrivial
  refine ⟨V, fun s hs => (VS s hs).2, fun p hp => ((VP p).1 hp).2, ?_⟩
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
          obtain ⟨sW, sK⟩ := VS s (hV.support _ _ c).1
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
  rw [stopPostRow_eq V]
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

end SkewExistenceAyb.Forces
