/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.FirstCoefficient
import SkewExistenceAyb.Boundary.Euler
import SkewExistenceAyb.Boundary.Diagonals

/-!
# The visible pivot

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:pivot`, `eq:pivot`: with `D` the lag,
`m` the least total of a nonzero entry of `X` and `Q` the least first index on that diagonal,
`2 D + 1 ≤ 2 Q + 1 ≤ m ≤ N`, and `Q = D` at `m = N`.  Conditional on `CutWindow`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N D : ℕ}

/-- Coefficient `D` of the logarithmic derivative of a unit series, when two series agree below
`D`. -/
theorem coeff_qS_sub {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hu : ∀ i < D, uA hA i = uA hB i) (a : ℕ+) :
    coeff D (qS hB a) - coeff D (qS hA a) = dh a (uA hB D - uA hA D) := by
  have inv : ∀ (E : Diagram) (hE : IsConnectedSkew E),
      PowerSeries.constantCoeff (uS hE)⁻¹ = 1 := by
    intro E hE
    rw [PowerSeries.constantCoeff_inv, uS, PowerSeries.constantCoeff_mk, uA_zero, inv_one]
  have hlow : ∀ j < D, coeff j (uS hA)⁻¹ = coeff j (uS hB)⁻¹ := by
    intro j hj
    have h1 : toep j (uS hA) = toep j (uS hB) :=
      toep_congr fun n hn => by
        simp only [uS, PowerSeries.coeff_mk]
        exact hu n (by omega)
    have h2 := toep_inv_congr (constantCoeff_uS hA) (constantCoeff_uS hB) h1
    have h3 := congrFun (congrFun h2 (Fin.last j)) 0
    simpa [toep] using h3
  have d0 : ∀ (E : Diagram) (hE : IsConnectedSkew E), dh a (uA hE 0) = 0 := fun E hE => by
    rw [uA_zero, dh_one]
  have key : ∀ (E : Diagram) (hE : IsConnectedSkew E), coeff D (qS hE a)
      = ∑ i ∈ Finset.range (D + 1), dh a (uA hE i) * coeff (D - i) (uS hE)⁻¹ := by
    intro E hE
    rw [qS, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [dS, uS, PowerSeries.coeff_mk]
  rw [key B hB, key A hA, dh_sub, Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    inv, inv, mul_one, mul_one]
  have : ∑ i ∈ Finset.range D, dh a (uA hB i) * coeff (D - i) (uS hB)⁻¹
      = ∑ i ∈ Finset.range D, dh a (uA hA i) * coeff (D - i) (uS hA)⁻¹ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiD := Finset.mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [d0, d0, zero_mul, zero_mul]
    · rw [hu i hiD, hlow (D - i) (by omega)]
  rw [this]
  ring

namespace Coequal

variable {F G : Diagram}

/-- **`eq:pivot`, the position of row `D`.**  Rows of `X` below the lag vanish, and row `D` has
a nonzero entry of total at most `N`. -/
theorem exists_pivot_row (hW : CutWindow) (h : Coequal F G N) (hne : ¬ IsTranslate F G) :
    ∃ D, 0 < D ∧ D < N ∧ (∀ i < D, uA h.left i = uA h.right i) ∧ uA h.left D ≠ uA h.right D ∧
      (∀ i < D, ∀ j ≤ N, ent h.xM i j = 0) ∧ ∃ j, D + j ≤ N ∧ ent h.xM D j ≠ 0 := by
  obtain ⟨D, hD0, hDN, -, -, hu, a, haD, hd, -⟩ :=
    first_difference hW h.left h.right h.span_left h.span_right hne
  have hne' : uA h.left D ≠ uA h.right D := fun c => hd (by rw [c, sub_self, dh_zero])
  -- rows below the lag
  have hrows : ∀ i < D, ∀ j ≤ N, ent h.xM i j = 0 := by
    intro i hi j hj
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [ent_of_lt _ (Nat.succ_pos N) (by omega)]
      exact h.xM_zero_row _
    refine (h.row_eq_zero_iff (by omega) hi0).mpr ?_ j hj
    have hz : ∀ (E : Diagram) (hE : IsConnectedSkew E), coeff i (zlog hE)
        = ∑ p ∈ Finset.range (i + 1), ((p : HField) * uA hE p) * coeff (i - p) (uS hE)⁻¹ := by
      intro E hE
      rw [zlog, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      cases p with
      | zero => simp
      | succ p =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, uS,
          PowerSeries.coeff_mk]
        push_cast; ring
    have hinv : ∀ t ≤ i, coeff t (uS h.right)⁻¹ = coeff t (uS h.left)⁻¹ := by
      intro t ht
      have h1 : toep t (uS h.right) = toep t (uS h.left) :=
        toep_congr fun n hn => by
          simp only [uS, PowerSeries.coeff_mk]
          exact (hu n (by omega)).symm
      have h2 := toep_inv_congr (constantCoeff_uS h.right) (constantCoeff_uS h.left) h1
      have h3 := congrFun (congrFun h2 (Fin.last t)) 0
      simpa [toep] using h3
    rw [hz, hz]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.mp hp
    rw [hu p (by omega), hinv (i - p) (by omega)]
  refine ⟨D, hD0, hDN, hu, hne', hrows, ?_⟩
  -- the letter `h_a` puts an entry of row `D` within total `N`
  have haN : (a : ℕ) < N := by
    by_contra hc
    refine hd ?_
    rw [dh_sub, dh_uA h.right (by rw [h.span_right]; omega),
      dh_uA h.left (by rw [h.span_left]; omega), sub_self]
  have hlog := h.log_row a haN.le hDN.le
  rw [coeff_qS_sub h.left h.right hu] at hlog
  rw [hlog] at hd
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have := Finset.mem_range.mp hj
  exact ⟨j, by omega, left_ne_zero_of_mul hjne⟩

/-- **`eq:pivot`.**  With `D` the lag, `m` the least total and `Q` the least first index on it:
`2 D + 1 ≤ 2 Q + 1 ≤ m ≤ N`, and `Q = D` when `m = N`. -/
theorem pivot (hW : CutWindow) (h : Coequal F G N) (hne : ¬ IsTranslate F G) :
    ∃ D m Q, 0 < D ∧ (∀ i < D, uA h.left i = uA h.right i) ∧ uA h.left D ≠ uA h.right D ∧
      VanishesBelow (ent h.xM) N m ∧ Q ≤ m ∧ ent h.xM Q (m - Q) ≠ 0 ∧
      (∀ i < Q, ent h.xM i (m - i) = 0) ∧
      D ≤ Q ∧ 2 * Q + 1 ≤ m ∧ m ≤ N ∧ (m = N → Q = D) := by
  classical
  obtain ⟨D, hD0, hDN, hu, hune, hrows, j, hj, hjne⟩ := h.exists_pivot_row hW hne
  have hex : ∃ m, ∃ i, i ≤ N ∧ i ≤ m ∧ m - i ≤ N ∧ ent h.xM i (m - i) ≠ 0 :=
    ⟨D + j, D, hDN.le, by omega, by omega, by rwa [Nat.add_sub_cancel_left]⟩
  set m := Nat.find hex with hm
  have hmle : m ≤ D + j := Nat.find_min' hex
    ⟨D, hDN.le, by omega, by omega, by rwa [Nat.add_sub_cancel_left]⟩
  have hQex : ∃ i, i ≤ N ∧ i ≤ m ∧ m - i ≤ N ∧ ent h.xM i (m - i) ≠ 0 := Nat.find_spec hex
  set Q := Nat.find hQex with hQ
  obtain ⟨hQN, hQm, hQm', hQne⟩ := Nat.find_spec hQex
  have hvan : VanishesBelow (ent h.xM) N m := by
    intro i k hi hk hik
    by_contra hc
    exact Nat.find_min hex hik ⟨i, hi, by omega, by omega, by rwa [Nat.add_sub_cancel_left]⟩
  have hQmin : ∀ i < Q, ent h.xM i (m - i) = 0 := by
    intro i hi
    by_contra hc
    have hbig : m - i ≤ N := by
      by_contra hc'
      exact hc (by
        unfold ent
        rw [dite_eq_right fun c => hc' (by omega)])
    exact Nat.find_min hQex hi ⟨by omega, by omega, hbig, hc⟩
  have hDQ : D ≤ Q := by
    by_contra hc
    exact hQne (hrows Q (by omega) _ hQm')
  have hsym : ent h.xM (m - Q) Q ≠ 0 := by
    rw [h.ent_skew, neg_ne_zero]; exact hQne
  have hQlt : 2 * Q + 1 ≤ m := by
    have h1 : Q ≤ m - Q := by
      by_contra hc
      have := hQmin (m - Q) (by omega)
      rw [Nat.sub_sub_self hQm] at this
      exact hsym this
    have h2 : Q ≠ m - Q := by
      intro e
      have h0 : ent h.xM Q Q = 0 := by
        have hs := h.ent_skew Q Q
        have h2 : (2 : HField) * ent h.xM Q Q = 0 := by rw [two_mul]; nth_rewrite 2 [hs]; ring
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      exact hQne (by rw [← e]; exact h0)
    omega
  refine ⟨D, m, Q, hD0, hu, hune, hvan, hQm, hQne, hQmin, hDQ, hQlt, by omega, fun hmN => ?_⟩
  refine le_antisymm (Nat.find_min' hQex ?_) hDQ
  have e : m - D = j := by omega
  exact ⟨hDN.le, by omega, by omega, by rw [e]; exact hjne⟩

/-- **`eq:pivot`, the letter bound** `m ≤ N + D - a`: every letter `h_a` occurring in the first
input difference has `m + a ≤ N + D`, `m` any total below which `X` vanishes and which is
attained. -/
theorem pivot_add_letter_le (h : Coequal F G N) {D m : ℕ} (hD : D < N)
    (hu : ∀ i < D, uA h.left i = uA h.right i) (vX : VanishesBelow (ent h.xM) N m) (a : ℕ+)
    (ha : dh a (uA h.right D - uA h.left D) ≠ 0) : m + a ≤ N + D := by
  have haN : (a : ℕ) < N := by
    by_contra hc
    refine ha ?_
    rw [dh_sub, dh_uA h.right (by rw [h.span_right]; omega),
      dh_uA h.left (by rw [h.span_left]; omega), sub_self]
  have hlog := h.log_row a haN.le hD.le
  rw [coeff_qS_sub h.left h.right hu] at hlog
  rw [hlog] at ha
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have := Finset.mem_range.mp hj
  have hne := left_ne_zero_of_mul hjne
  by_contra hc
  exact hne (vX D j hD.le (by omega) (by omega))

end Coequal

end SkewExistenceAyb
