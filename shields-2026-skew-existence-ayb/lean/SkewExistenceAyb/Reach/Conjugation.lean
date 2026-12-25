/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.ReachMatch

/-!
# The conjugation on a matched item at a bounded reach

Formalizes `eq:short-conjugation` of `shields-2026-skew-existence-ayb.tex`
(`subsec:proper-alignment`) for the entries of `[X]` (`Matched.short_conjugation` is the form on
the raw rows): when `[X]` has reach at most `e` and `[a, a + l]` is a matched
positive item, the rows `< l - e` and columns `> e` of the item block are those of the initial
rows of `[X]` conjugated by the row border `ν`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N a l e : ℕ}

namespace Coequal

variable {F G : Diagram}

/-- `[X]_{ij} = X_{i, N - j}`. -/
noncomputable def rx (h : Coequal F G N) (i j : ℕ) : HField := ent h.xM i (N - j)

theorem rx_top (h : Coequal F G N) (i : ℕ) {j : ℕ} (hj : N ≤ j) : h.rx i j = 0 := by
  unfold rx
  rw [Nat.sub_eq_zero_of_le hj]
  by_cases hi : i < N + 1
  · rw [ent_of_lt _ hi (Nat.succ_pos N)]
    exact h.xM_zero_col _
  · exact dite_eq_right fun c => hi c.1

theorem rx_zero_row (h : Coequal F G N) (j : ℕ) : h.rx 0 j = 0 := by
  unfold rx
  rw [ent_of_lt _ (Nat.succ_pos N) (by omega)]
  exact h.xM_zero_row _

theorem rx_of_reach {h : Coequal F G N} (r : h.ReachLE e) {i j : ℕ} (hij : i + e < j) :
    h.rx i j = 0 := by
  rcases Nat.lt_or_ge j N with c | c
  · exact r.entry hij c.le
  · exact h.rx_top i c

/-- **`eq:log-row` under a bounded reach**: the raw row `i` at column `s` is
`∑_t [X]_{i, s+t} W[t]`, over any range covering the support. -/
theorem qdiff_eq_sum (h : Coequal F G N) (r : h.ReachLE e) {i : ℕ} (hi : i ≤ N) (s : ℕ+)
    (hs : (s : ℕ) ≤ N) {n : ℕ} (hn : i + e < s + n) :
    coeff i (qS h.right s) - coeff i (qS h.left s)
      = ∑ t ∈ Finset.range n, h.rx i (s + t) * coeff t (wS h.left) := by
  have base : coeff i (qS h.right s) - coeff i (qS h.left s)
      = ∑ t ∈ Finset.range (N - (s : ℕ) + 1), h.rx i (s + t) * coeff t (wS h.left) := by
    rw [h.log_row s hs hi, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    rw [rx, show N - (s + t) = N - (s : ℕ) + 1 - 1 - t by omega,
      show N - (s : ℕ) - (N - (s : ℕ) + 1 - 1 - t) = t by omega]
  have vanish : ∀ t, N ≤ s + t ∨ i + e < s + t →
      h.rx i (s + t) * coeff t (wS h.left) = 0 := by
    rintro t (c | c)
    · rw [h.rx_top i c, zero_mul]
    · rw [rx_of_reach r c, zero_mul]
  rw [base]
  rcases Nat.le_total (N - (s : ℕ) + 1) n with c | c
  · refine Finset.sum_subset (Finset.range_mono c) fun t _ ht => vanish t (Or.inl ?_)
    rw [Finset.mem_range] at ht; omega
  · refine (Finset.sum_subset (Finset.range_mono c) fun t _ ht => vanish t (Or.inr ?_)).symm
    rw [Finset.mem_range] at ht; omega

end Coequal

private theorem constantCoeff_wS_one {A : Diagram} (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (wS hA) = 1 := by
  rw [wS, map_mul, uS, uS, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero,
    uA_zero, mul_one]

/-- `∑_{t<n} f(s+t) g[t]`. -/
private noncomputable def corr (n : ℕ) (f : ℕ → HField) (g : PowerSeries HField) (s : ℕ) : HField :=
  ∑ t ∈ Finset.range n, f (s + t) * coeff t g

/-- Two correlations compose to the correlation with the product. -/
private theorem corr_corr {n : ℕ} (f : ℕ → HField) (g g' : PowerSeries HField) {s B : ℕ}
    (hf : ∀ t, B < t → f t = 0) (hn : B < s + n) :
    corr n (corr n f g) g' s = corr n f (g' * g) s := by
  unfold corr
  have inner : ∀ t ∈ Finset.range n,
      (∑ u ∈ Finset.range n, f (s + t + u) * coeff u g) * coeff t g'
        = ∑ u ∈ Finset.range (n - t), f (s + (t + u)) * (coeff t g' * coeff u g) := by
    intro t ht
    rw [Finset.sum_mul]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.sub_le _ _)) (fun u hu => ?_)
      (fun u _ => by rw [Nat.add_assoc]; ring)
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hu
    rw [hf (s + t + u) (by omega), zero_mul, zero_mul]
  rw [Finset.sum_congr rfl inner,
    ← Finset.sum_range_diag_flip n (fun t u => f (s + (t + u)) * (coeff t g' * coeff u g))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.mem_range.mp ht
  rw [show t + (m - t) = m by omega]

/-- A correlation with a unit is injective on functions of bounded support. -/
private theorem corr_injective {n : ℕ} (hn : 0 < n) (f : ℕ → HField) (w : PowerSeries HField)
    (hw : PowerSeries.constantCoeff w = 1) {s B : ℕ} (hf : ∀ t, B < t → f t = 0)
    (h : ∀ t, s ≤ t → corr n f w t = 0) : ∀ t, s ≤ t → f t = 0 := by
  have key : ∀ k t, B < t + k → s ≤ t → f t = 0 := by
    intro k
    induction k with
    | zero => exact fun t ht _ => hf t (by omega)
    | succ k ih =>
      intro t ht hst
      have e := h t hst
      rw [corr, Finset.sum_eq_single 0] at e
      · rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, mul_one, Nat.add_zero] at e
      · intro u _ hu
        rw [ih (t + u) (by omega) (by omega), zero_mul]
      · exact fun c => absurd (Finset.mem_range.mpr hn) c
  intro t ht
  exact key (B + 1) t (by omega) ht

namespace Matched

variable {F G D D' : Diagram} {h : Coequal F G N}

/-- **The initial rows of `[X]` against the interior comparison**: for `i < l - e` and columns
`s > e`, `[X]_{is} = ∑_t [X_D]_{i, s+t} (ν μ)[t]`. -/
theorem initial_eq (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e) {i s : ℕ}
    (hi : i + e < l) (hs : e < s) :
    h.rx i s = ∑ t ∈ Finset.range (N + 1),
      M.coequal.rx i (s + t) * coeff t (M.left.nu h.left * M.left.mu h.left) := by
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have rD := M.reach_interior r
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [h.rx_zero_row]
    exact (Finset.sum_eq_zero fun t _ => by rw [M.coequal.rx_zero_row, zero_mul]).symm
  set q := M.left.nu h.left * M.left.mu h.left with hq
  set w := wS h.left with hw
  set wD := wS M.coequal.left with hwD
  have qw : w * q = wD := by
    have e : q = wD * w⁻¹ := by
      rw [hq, hwD, hw, ItemOf.nu, ItemOf.mu, wS, wS, PowerSeries.mul_inv_rev]
      change _ = uS M.left.connected * uS (isConnectedSkew_rotate M.left.connected) * _
      ring
    rw [e, mul_left_comm, PowerSeries.mul_inv_cancel w (constantCoeff_wS _), mul_one]
  set x : ℕ → HField := fun c => h.rx i c with hx
  set xD : ℕ → HField := fun c => M.coequal.rx i c with hxD
  set y : ℕ → HField := corr (N + 1) xD q with hy
  have xbig : ∀ t, i + e < t → x t = 0 := fun t ht => Coequal.rx_of_reach r ht
  have xDbig : ∀ t, i + e < t → xD t = 0 := fun t ht => Coequal.rx_of_reach rD ht
  have ybig : ∀ t, i + e < t → y t = 0 := fun t ht =>
    Finset.sum_eq_zero fun u _ => by rw [xDbig (t + u) (by omega), zero_mul]
  have zero : ∀ t, e < t → x t - y t = 0 := by
    refine fun t ht => corr_injective (n := N + 1) (Nat.succ_pos N) (fun t => x t - y t) w
      (constantCoeff_wS_one _) (s := e + 1) (B := i + e)
      (fun t ht => by rw [xbig t ht, ybig t ht, sub_self]) (fun t ht => ?_) t ht
    have split : corr (N + 1) (fun t => x t - y t) w t
        = corr (N + 1) x w t - corr (N + 1) y w t := by
      unfold corr
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have yw : corr (N + 1) y w t = corr (N + 1) xD wD t := by
      rw [hy, corr_corr xD q w (B := i + e) xDbig (by omega), qw]
    rw [split, yw, sub_eq_zero]
    rcases Nat.lt_or_ge l t with c | c
    · -- both sides vanish beyond the width
      have l1 : corr (N + 1) x w t = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [xbig (t + u) (by omega), zero_mul]
      have l2 : corr (N + 1) xD wD t = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [xDbig (t + u) (by omega), zero_mul]
      rw [l1, l2]
    set s' : ℕ+ := ⟨t, by omega⟩ with hs'
    have e1 := h.qdiff_eq_sum r (i := i) (by omega) s' (show t ≤ N by omega) (n := N + 1)
      (show i + e < t + (N + 1) by omega)
    have e2 := M.coequal.qdiff_eq_sum rD (i := i) (by omega) s' c (n := N + 1)
      (show i + e < t + (N + 1) by omega)
    exact e1.symm.trans ((M.reach_raw r hi0 hi s').symm.trans e2)
  exact sub_eq_zero.mp (zero s hs)

/-- **The item block**: for `i < l - e` and columns `c > e` of the item,
`[X]_{a+i, a+c} = ∑_{p ≤ i} ν[i - p] ∑_t μ[t] [X_D]_{p, c+t}`. -/
theorem block_eq (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e) {i c : ℕ}
    (hi : i + e < l) (hc : e < c) (hcl : c ≤ l) :
    h.rx (a + i) (a + c) = ∑ p ∈ Finset.range (i + 1), coeff (i - p) (M.left.nu h.left)
      * ∑ t ∈ Finset.range (N + 1), M.coequal.rx p (c + t) * coeff t (M.left.mu h.left) := by
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have rD := M.reach_interior r
  have hd := M.diff (x := i) (y := l - c) (by omega) (Nat.sub_le _ _)
    (fun k hk => M.reach_nu r k (by omega)) (fun k hk => M.reach_mu r k (by omega))
  rw [show a + l - (l - c) = a + c by omega] at hd
  rw [Coequal.rx, hd]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_range.mp hp
  have e : ∑ t ∈ Finset.range (l - c + 1),
        M.coequal.rx p (c + t) * coeff t (M.left.mu h.left)
      = ∑ t ∈ Finset.range (N + 1),
        M.coequal.rx p (c + t) * coeff t (M.left.mu h.left) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ ht => ?_
    rw [Finset.mem_range] at ht
    rw [M.coequal.rx_top p (by omega), zero_mul]
  rw [← e, Finset.mul_sum, ← Finset.sum_range_reflect
    (fun t => coeff (i - p) (M.left.nu h.left)
      * (M.coequal.rx p (c + t) * coeff t (M.left.mu h.left)))]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Finset.mem_range.mp hq
  rw [show l - c + 1 - 1 - q = l - c - q by omega, Coequal.rx,
    show l - (c + (l - c - q)) = q by omega]
  ring

/-- **`eq:short-conjugation` for `[X]`.**  With `f_u(i) = [X]_{i, i+e-u}`: for `j > 0` and
`j + w < l - e`,
`∑_{s ≤ w} ν[s] (f_{w-s}(a+j+w) - f_{w-s}(j+w-s)) = 0`. -/
theorem kernel_conjugation (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e) {j w : ℕ}
    (hj : 0 < j) (hw : j + w + e < l) :
    ∑ s ∈ Finset.range (w + 1), coeff s (M.left.nu h.left)
      * (h.rx (a + j + w) (a + j + e + s) - h.rx (j + w - s) (j + e)) = 0 := by
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have rD := M.reach_interior r
  set ν := M.left.nu h.left with hν
  set μ := M.left.mu h.left with hμ
  set xD : ℕ → ℕ → HField := fun p c => M.coequal.rx p c with hxD
  set i := j + w with hi
  have lhs : ∑ s ∈ Finset.range (w + 1), coeff s ν * h.rx (a + j + w) (a + j + e + s)
      = ∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * h.rx p (j + e) := by
    have step : ∀ p ∈ Finset.range (i + 1),
        ∑ s ∈ Finset.range (w + 1), coeff s ν * corr (N + 1) (xD p) μ (j + e + s)
          = h.rx p (j + e) := by
      intro p hp
      have hp' := Finset.mem_range.mp hp
      have big : ∀ t, p + e < t → xD p t = 0 := fun t ht => Coequal.rx_of_reach rD ht
      have ext : ∑ s ∈ Finset.range (w + 1), coeff s ν * corr (N + 1) (xD p) μ (j + e + s)
          = corr (N + 1) (corr (N + 1) (xD p) μ) ν (j + e) := by
        rw [corr]
        rw [Finset.sum_subset (Finset.range_mono (show w + 1 ≤ N + 1 by omega))]
        · exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        · intro s _ hs
          rw [Finset.mem_range] at hs
          have : corr (N + 1) (xD p) μ (j + e + s) = 0 :=
            Finset.sum_eq_zero fun t _ => by rw [big _ (by omega), zero_mul]
          rw [this, mul_zero]
      rw [ext, corr_corr (xD p) μ ν (B := p + e) big (by omega),
        M.initial_eq r (i := p) (s := j + e) (by omega) (by omega)]
      rfl
    have expand : ∀ s ∈ Finset.range (w + 1), coeff s ν * h.rx (a + j + w) (a + j + e + s)
        = ∑ p ∈ Finset.range (i + 1),
            coeff (i - p) ν * (coeff s ν * corr (N + 1) (xD p) μ (j + e + s)) := by
      intro s hs
      have := Finset.mem_range.mp hs
      rw [show a + j + e + s = a + (j + e + s) by omega, show a + j + w = a + i by omega,
        M.block_eq r (i := i) (c := j + e + s) hw (by omega) (by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by
        rw [corr]; ring
    rw [Finset.sum_congr rfl expand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mul_sum, step p hp]
  have rhs : ∑ s ∈ Finset.range (w + 1), coeff s ν * h.rx (i - s) (j + e)
      = ∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * h.rx p (j + e) := by
    rw [← Finset.sum_range_reflect (fun p => coeff (i - p) ν * h.rx p (j + e)) (i + 1)]
    have e1 : ∑ s ∈ Finset.range (w + 1), coeff s ν * h.rx (i - s) (j + e)
        = ∑ s ∈ Finset.range (i + 1), coeff s ν * h.rx (i - s) (j + e) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hs => ?_
      rw [Finset.mem_range] at hs
      rw [Coequal.rx_of_reach r (show i - s + e < j + e by omega), mul_zero]
    rw [e1]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.mp hs
    rw [show i + 1 - 1 - s = i - s by omega, show i - (i - s) = s by omega]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [lhs, rhs, sub_self]

/-- The leading list is carried by the item start: `f_0(a + j) = f_0(j)` for `0 < j < l - e`. -/
theorem lead_shift (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e) {j : ℕ}
    (hj : 0 < j) (hjl : j + e < l) : h.rx (a + j) (a + j + e) = h.rx j (j + e) := by
  have := M.kernel_conjugation r (j := j) (w := 0) hj (by omega)
  rw [Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (constantCoeff_nu M.left h.left).1, one_mul, sub_eq_zero] at this
  simpa using this

end Matched

end SkewExistenceAyb
