/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Short
import SkewExistenceAyb.Forces.ShortRows

/-!
# First-item separation on the bottom pair

If `ψ_0 = 0` then the first wholes of the two bottom masks have the same end, and rows zero of the
two weak inverses agree on every column `y` with `y + z` beyond that end.  No bound on the width
of the wholes is used.

* `inverse_first_ne_zero`: at the first stop `k` of a mask with input `0`, the entry `L_{0k}` is
  nonzero.
* `first_item_separation`: the separation.
* `short_window_rows_eq_of_stops`: the rows of `lem:short-window-row` agree when both touched
  wholes end before column `t`.

This is not equality of the two first items: for `z` at most their width the columns `y ≤ end - z`
of rows zero are not compared.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

private theorem stopFrom_zero_le (W : WeakMask n) (j : Fin (n + 1)) (hj : W.IsStop j) :
    W.stopFrom 0 ≤ j :=
  min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.zero_le _, hj⟩)

private theorem filter_zero (s : Finset (Fin (n + 1))) :
    (s.filter (· ≤ 0)).card = if (0 : Fin (n + 1)) ∈ s then 1 else 0 := by
  have e : s.filter (· ≤ 0) = s.filter (· = 0) :=
    filter_congr fun x _ => Fin.le_zero_iff
  rw [e, filter_eq']
  split_ifs <;> simp

/-- Without the input `0` there is no first whole: the first stop is `0` and row zero vanishes. -/
theorem first_stop_of_not_input (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∉ W.S) :
    W.stopFrom 0 = 0 ∧ W.inverse 0 = 0 := by
  constructor
  · refine le_antisymm (stopFrom_zero_le W 0 ?_) (Fin.zero_le _)
    have := W.weak 0
    rw [filter_zero, filter_zero, ite_eq_right h0] at this
    unfold IsStop
    rw [filter_zero, filter_zero, ite_eq_right h0]
    omega
  · funext y
    exact by_contra fun c => h0 (W.isPaddedInverse.support _ _ c).1

/-- **The end of the first whole is seen by row zero**: `L_{0k} ≠ 0` at the first stop `k`. -/
theorem inverse_first_ne_zero (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S) :
    W.inverse 0 (W.stopFrom 0) ≠ 0 := by
  intro hz
  set k := W.stopFrom 0 with hk
  have stop : W.IsStop k := (W.stopFrom_spec 0).2
  set C := W.cut k stop with hC
  have hL := C.isPaddedInverse
  set r : Fin (n + 1) → HField := C.inverse 0 with hr
  have h0C : (0 : Fin (n + 1)) ∈ C.S := mem_filter.2 ⟨h0, Fin.zero_le _⟩
  -- `r T = e_0` on the inputs
  have left : ∀ s ∈ C.S, (r ᵥ* heatSquare n) s = if (0 : Fin (n + 1)) = s then 1 else 0 :=
    fun s hs => hL.left 0 h0C s hs
  have rk : r k = 0 := by
    change C.inverse 0 k = 0
    rw [W.inverse_cut k stop 0 k (Fin.zero_le _) le_rfl]
    exact hz
  have rzero : r = 0 := by
    rcases Nat.eq_zero_or_pos k.val with k0 | kpos
    · funext y
      by_contra c
      have hy := (hL.support 0 y c).2
      have : y ≤ k := (mem_filter.1 hy).2
      have : y = k := by
        have h1 : y.val ≤ k.val := this
        exact Fin.ext (by omega)
      exact c (this ▸ rk)
    -- the mask without the input `0` and without the tests from `k` on
    have strict : ∀ j : Fin (n + 1), j < k →
        (W.P.filter (· ≤ j)).card < (W.S.filter (· ≤ j)).card := by
      intro j hj
      refine lt_of_le_of_ne (W.weak j) fun c => ?_
      exact not_le.2 hj (stopFrom_zero_le W j c.symm)
    have erase : ∀ j : Fin (n + 1), ((C.S.erase 0).filter (· ≤ j)).card
        = (C.S.filter (· ≤ j)).card - 1 := by
      intro j
      have m : (0 : Fin (n + 1)) ∈ C.S.filter (· ≤ j) := mem_filter.2 ⟨h0C, Fin.zero_le _⟩
      rw [filter_erase, card_erase_of_mem m]
    have cut : ∀ (s : Finset (Fin (n + 1))) (j : Fin (n + 1)),
        (s.filter (· ≤ k)).filter (· ≤ j) = s.filter (· ≤ min j k) := by
      intro s j
      rw [filter_filter]
      exact filter_congr fun x _ => by rw [le_min_iff, and_comm]
    set Q : Finset (Fin (n + 1)) := W.P.filter (· < k) with hQ
    have Qj : ∀ j : Fin (n + 1), j < k → Q.filter (· ≤ j) = W.P.filter (· ≤ j) := by
      intro j hj
      rw [hQ, filter_filter]
      exact filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt h hj, h⟩⟩
    set j : Fin (n + 1) := ⟨k.val - 1, by omega⟩ with hj
    have jk : j < k := by
      rw [Fin.lt_def]
      change k.val - 1 < k.val
      omega
    have Qle : ∀ i : Fin (n + 1), j ≤ i → Q.filter (· ≤ i) = Q := by
      intro i hi
      refine filter_true_of_mem fun x hx => le_trans ?_ hi
      have : x.val < k.val := (mem_filter.1 hx).2
      rw [Fin.le_def]
      change x.val ≤ k.val - 1
      omega
    have Qcard : Q = W.P.filter (· ≤ j) := by
      rw [← Qj j jk, Qle j le_rfl]
    -- at `k` the excess drops by at most one, so it is one just before
    have Scard : (C.S.erase 0).card = Q.card := by
      have h1 := strict j jk
      have h2 := card_le_step W.P j k (by change k.val - 1 + 1 = k.val; omega)
      have h3 := card_le_step W.S j k (by change k.val - 1 + 1 = k.val; omega)
      have h4 : (W.S.filter (· ≤ k)).card = (W.P.filter (· ≤ k)).card := stop
      rw [card_erase_of_mem h0C]
      change (W.S.filter (· ≤ k)).card - 1 = Q.card
      rw [Qcard]
      omega
    let V : WeakMask n :=
      { S := C.S.erase 0
        P := Q
        card_eq := Scard
        weak := fun i => by
          rw [erase]
          change (Q.filter (· ≤ i)).card ≤ ((W.S.filter (· ≤ k)).filter (· ≤ i)).card - 1
          rw [cut]
          rcases lt_or_ge i k with h | h
          · rw [min_eq_left h.le, Qj i h]
            have := strict i h
            omega
          · rw [min_eq_right h, Qle i (le_trans jk.le h)]
            have : (W.S.filter (· ≤ k)).card - 1 = Q.card := by
              rw [← Scard, card_erase_of_mem h0C]
              rfl
            omega }
    have hV := V.isPaddedInverse
    have supp : ∀ y, y ∉ Q → r y = 0 := by
      intro y hy
      by_contra c
      have hyP := (hL.support 0 y c).2
      obtain ⟨yP, yk⟩ := mem_filter.1 hyP
      rcases eq_or_lt_of_le yk with e | e
      · exact c (e ▸ rk)
      · exact hy (mem_filter.2 ⟨yP, e⟩)
    have rT : ∀ s ∈ V.S, (r ᵥ* heatSquare n) s = 0 := by
      intro s hs
      obtain ⟨s0, sC⟩ := mem_erase.1 hs
      rw [left s sC, ite_eq_right s0.symm]
    have e1 : (r ᵥ* heatSquare n) ᵥ* V.inverse = 0 := by
      funext y
      change ∑ s, (r ᵥ* heatSquare n) s * V.inverse s y = 0
      refine sum_eq_zero fun s _ => ?_
      by_cases hs : s ∈ V.S
      · rw [rT s hs, zero_mul]
      · rw [show V.inverse s y = 0 from by_contra fun c => hs (hV.support _ _ c).1, mul_zero]
    funext y
    by_cases hy : y ∈ V.P
    swap
    · exact supp y hy
    have e2 : (r ᵥ* (heatSquare n * V.inverse)) y = r y := by
      change ∑ p, r p * (heatSquare n * V.inverse) p y = r y
      rw [sum_eq_single y]
      · rw [hV.right y hy y hy, ite_eq_left rfl, mul_one]
      · intro p _ hp
        by_cases hpP : p ∈ V.P
        · rw [hV.right p hpP y hy, ite_eq_right hp, mul_zero]
        · rw [supp p hpP, zero_mul]
      · exact fun c => absurd (mem_univ _) c
    rw [← e2, ← vecMul_vecMul, e1]
  have one := left 0 h0C
  rw [rzero, zero_vecMul, ite_eq_left rfl] at one
  exact zero_ne_one one

variable {M : ℕ} (F : ForceData M)

/-- **First-item separation of two masks** against the force of date `z`: if the first entries
of the two solutions agree, the masks agree on the presence of the input `0` and on the end `k`
of the first whole, and rows zero of the weak inverses agree on the columns `y` with
`y + z > k`. -/
theorem masks_separation (A B : WeakMask M) {z : ℕ} (z0 : 0 < z) (u : PowerSeries HField)
    (u0 : coeff 0 u = 1) (hu : ∀ t < z, coeff t u ∈ lettersBefore z)
    (ψ : ((B.inverse - A.inverse) *ᵥ fun l : Fin (M + 1) => postForce u z l.val) 0 = 0) :
    ((0 : Fin (M + 1)) ∈ A.S ↔ (0 : Fin (M + 1)) ∈ B.S) ∧ A.stopFrom 0 = B.stopFrom 0 ∧
      ∀ y : Fin (M + 1), (B.stopFrom 0).val < y.val + z → A.inverse 0 y = B.inverse 0 y := by
  set K := max (A.stopFrom 0) (B.stopFrom 0) with hK
  set b := max z (K.val + 1) with hb
  have low : ∀ W : WeakMask M, W.stopFrom 0 ≤ K → ∀ y, W.inverse 0 y ∈ lettersBefore b := by
    intro W hW y
    have stop := (W.stopFrom_spec 0).2
    rcases le_or_gt y (W.stopFrom 0) with h | h
    · have : (W.stopFrom 0).val ≤ K.val := hW
      exact lettersBefore_mono (by omega) (inverse_low W _ stop 0 y (Fin.zero_le _) h)
    · rw [inverse_eq_zero_of_stop W _ stop 0 y (Fin.zero_le _) h]
      exact zero_mem _
  set R : Fin (M + 1) → HField := fun y => B.inverse 0 y - A.inverse 0 y with hR
  have eq : ∑ l, R l * postForce u z l.val = 0 := ψ
  have sep := force_separation_from z0 (le_max_left _ _ : z ≤ b) u u0
    (fun k hk => lettersBefore_mono (le_max_left _ _) (hu k hk)) R
    (fun y => sub_mem (low B (le_max_right _ _) y) (low A (le_max_left _ _) y))
    (by rw [eq]; exact zero_mem _)
  have agree : ∀ y : Fin (M + 1), K.val < y.val + z → A.inverse 0 y = B.inverse 0 y :=
    fun y hy => (sub_eq_zero.1 (sep y (by omega))).symm
  have atK : A.inverse 0 K = B.inverse 0 K := agree K (by omega)
  have beyond : ∀ W : WeakMask M, W.stopFrom 0 < K → W.inverse 0 K = 0 := fun W h =>
    inverse_eq_zero_of_stop W _ (W.stopFrom_spec 0).2 0 K (Fin.zero_le _) h
  have inputs : (0 : Fin (M + 1)) ∈ A.S ↔ (0 : Fin (M + 1)) ∈ B.S := by
    have key : ∀ X Y : WeakMask M, (0 : Fin (M + 1)) ∈ X.S → X.stopFrom 0 ≤ K →
        Y.stopFrom 0 ≤ K → max (X.stopFrom 0) (Y.stopFrom 0) = K →
        X.inverse 0 K = Y.inverse 0 K → (0 : Fin (M + 1)) ∈ Y.S := by
      intro X Y hX _ _ hm e
      by_contra hY
      obtain ⟨y0, yr⟩ := first_stop_of_not_input Y hY
      rw [y0, max_eq_left (Fin.zero_le _)] at hm
      have := inverse_first_ne_zero X hX
      rw [hm, e, yr] at this
      exact this rfl
    exact ⟨fun h => key A B h (le_max_left _ _) (le_max_right _ _) hK.symm atK,
      fun h => key B A h (le_max_right _ _) (le_max_left _ _) (by rw [max_comm]) atK.symm⟩
  have stops : A.stopFrom 0 = B.stopFrom 0 := by
    by_cases h0 : (0 : Fin (M + 1)) ∈ A.S
    swap
    · rw [(first_stop_of_not_input A h0).1,
        (first_stop_of_not_input B fun c => h0 (inputs.2 c)).1]
    have h0B := inputs.1 h0
    rcases lt_trichotomy (A.stopFrom 0) (B.stopFrom 0) with h | h | h
    · have e : K = B.stopFrom 0 := max_eq_right h.le
      have := inverse_first_ne_zero B h0B
      rw [← e, ← atK, beyond A (e ▸ h)] at this
      exact absurd rfl this
    · exact h
    · have e : K = A.stopFrom 0 := max_eq_left h.le
      have := inverse_first_ne_zero A h0
      rw [← e, atK, beyond B (e ▸ h)] at this
      exact absurd rfl this
  refine ⟨inputs, stops, fun y hy => agree y ?_⟩
  rwa [hK, stops, max_self]

/-- **First-item separation**: `ψ_0 = 0` forces the two bottom masks to agree on the presence of
the input `0` and on the end `k` of the first whole, and rows zero of the weak inverses to agree
on the columns `y` with `y + z > k`. -/
theorem first_item_separation (z0 : 0 < F.z)
    (hu : ∀ t < F.z, coeff t F.unit ∈ lettersBefore F.z) (ψ : psiZero F = 0) :
    ((0 : Fin (M + 1)) ∈ (F.gap F.level).S ↔ (0 : Fin (M + 1)) ∈ F.slab.S) ∧
      (F.gap F.level).stopFrom 0 = F.slab.stopFrom 0 ∧
      ∀ y : Fin (M + 1), (F.slab.stopFrom 0).val < y.val + F.z →
        (F.gap F.level).inverse 0 y = F.slab.inverse 0 y :=
  masks_separation (F.gap F.level) F.slab z0 F.unit F.unit_head hu ψ

/-- **The rows of `lem:short-window-row`** agree when both touched wholes end before column
`t`. -/
theorem short_window_rows_eq_of_stops (T S : WeakMask n) {t : ℕ} (t0 : 0 < t)
    (U₀ : PowerSeries HField) (u0 : coeff 0 U₀ = 1)
    (hu : ∀ k < t, coeff k U₀ ∈ lettersBefore t) (w : Fin (n + 1)) (wt : w.val < t)
    (hT : (T.stopFrom w).val < t) (hS' : (S.stopFrom w).val < t)
    (scalar : ∑ l, (T.stopPostRow U₀ w 0 l - S.stopPostRow U₀ w 0 l) * postForce U₀ t l.val
      = 0) : T.stopPostRow U₀ w 0 = S.stopPostRow U₀ w 0 := by
  have inv := unit_inv_low U₀ u0 hu
  have low : ∀ W : WeakMask n, (W.stopFrom w).val < t →
      ∀ l, W.stopPostRow U₀ w 0 l ∈ lettersBefore t := fun W hW =>
    stopPostRow_low W U₀ w 0 hW (fun k hk => inv k (by omega))
      (zero_mem _)
  exact short_window_rows_eq T S t0 U₀ u0 hu w (low T hT) (low S hS') scalar

end SkewExistenceAyb.Forces
