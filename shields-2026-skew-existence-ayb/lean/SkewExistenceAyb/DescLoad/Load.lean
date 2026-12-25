/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ForceInputs.CommonPrefix
import SkewExistenceAyb.Forces.Facts

/-!
# `eq:descending-load` of `subsec:stopped-pressures`

The expected continuation of a successive ending is the line `eq:ending-line` read past the date.
Multiplying by the denominator, the difference of the two inputs at offset `R_i + l` is the
descending load, which uses no letter of index `R_i + l` or higher.  So the two gaps have a common
weak beginning.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
  SkewExistenceAyb.ForceInputs
open PowerSeries (coeff X C)

/-- **`eq:descending-load`.**  If `v ≡ u ∑_{h=j}^i γ_h z^{R_i - R_h}` through offset `R_i + l`,
with `γ_i = 1` and `R_h + l ≤ R_i` for `h < i`, then
`v[R_i + l] - u[R_i + l] = ∑_{h < i} γ_h u[R_h + l]`. -/
theorem descending_load (u v : PowerSeries HField) (γ : ℕ → HField) (R : ℕ → ℕ) {j i l : ℕ}
    (ji : j ≤ i) (top : γ i = 1) (gap : ∀ h ∈ Ico j i, R h + l ≤ R i)
    (line : X ^ (R i + l + 1) ∣ v - u * ∑ h ∈ Icc j i, C (γ h) * X ^ (R i - R h)) :
    coeff (R i + l) v - coeff (R i + l) u = ∑ h ∈ Ico j i, γ h * coeff (R h + l) u := by
  have e := PowerSeries.X_pow_dvd_iff.1 line (R i + l) (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at e
  have last : u * (C (γ i) * X ^ (R i - R i)) = u := by
    rw [top, map_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  rw [e, ← Finset.sum_Ico_add_eq_sum_Icc ji, mul_add, map_add, last, add_sub_cancel_right,
    mul_sum, map_sum]
  refine sum_congr rfl fun h hh => ?_
  have := gap h hh
  have shift : u * (C (γ h) * X ^ (R i - R h)) = C (γ h) * (X ^ (R i - R h) * u) := by ring
  rw [shift, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (show R i - R h ≤ R i + l by omega),
    show R i + l - (R i - R h) = R h + l by omega]

/-- **The descending load uses only letters through `R_i`**, hence none of index `R_i + l`. -/
theorem descending_load_mem (u v : PowerSeries HField) (γ : ℕ → HField) (R : ℕ → ℕ) {j i l : ℕ}
    (ji : j ≤ i) (l0 : 0 < l) (top : γ i = 1) (gap : ∀ h ∈ Ico j i, R h + l ≤ R i)
    (line : X ^ (R i + l + 1) ∣ v - u * ∑ h ∈ Icc j i, C (γ h) * X ^ (R i - R h))
    (ratio : ∀ h ∈ Ico j i, γ h ∈ lettersBefore (R i + 1))
    (low : ∀ t ≤ R i, coeff t u ∈ lettersBefore (R i + 1)) :
    coeff (R i + l) v - coeff (R i + l) u ∈ lettersBefore (R i + l) := by
  rw [descending_load u v γ R ji top gap line]
  refine lettersBefore_mono (show R i + 1 ≤ R i + l by omega) (sum_mem fun h hh => ?_)
  exact mul_mem (ratio h hh) (low _ (gap h hh))

/-- **The ratios are read on the two capped masks**: with `u`, `v` low through `R_i`, the line
`eq:ending-line` makes every `γ_h` low. -/
theorem ratio_low (u v : PowerSeries HField) (γ : ℕ → HField) (R : ℕ → ℕ) {j i : ℕ}
    (mono : StrictMonoOn R (Set.Icc j i)) (u0 : coeff 0 u = 1)
    (hu : ∀ t ≤ R i, coeff t u ∈ lettersBefore (R i + 1))
    (hv : ∀ t ≤ R i, coeff t v ∈ lettersBefore (R i + 1))
    (line : X ^ (R i + 1) ∣ v - u * ∑ h ∈ Icc j i, C (γ h) * X ^ (R i - R h))
    (h : ℕ) (hh : h ∈ Icc j i) : γ h ∈ lettersBefore (R i + 1) := by
  have le : ∀ x ∈ Icc j i, R x ≤ R i := fun x hx => by
    rw [mem_Icc] at hx
    exact mono.monotoneOn hx ⟨by omega, le_rfl⟩ hx.2
  refine ratio_low_of_line (Icc j i) γ (fun x => R x + 1) (R i + 1)
    (fun x hx => Nat.succ_le_succ (le x hx)) (fun x _ => Nat.succ_pos _)
    (fun x hx y hy e => ?_) u v u0 (fun t ht => hu t (by omega)) (fun t ht => hv t (by omega))
    ?_ h hh
  · rw [coe_Icc] at hx hy
    exact mono.injOn hx hy (Nat.succ_injective e)
  · simp only [Nat.add_sub_add_right]
    exact line

/-- **The gaps have a common weak beginning** (`subsec:stopped-pressures`).  `V`, `U` are the
inputs of two masks of excess one, equal through `R_i` with a cut there.  If `V` satisfies the
expected continuation `V ≡ U ∑_h γ_h z^{R_i - R_h}` through offset `R_i + m`, and `R_h + m ≤ R_i`
for `h < i`, then the two masks agree through a common weak stop at or past `R_i + m`. -/
theorem gap_common_prefix {n : ℕ} {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))}
    (t₁ : S₁.card = P₁.card + 1) (t₂ : S₂.card = P₂.card + 1)
    (V U : PowerSeries HField) (hV : vec n V ∈ homog S₁ P₁) (hU : vec n U ∈ homog S₂ P₂)
    (V0 : coeff 0 V = 1) (U0 : coeff 0 U = 1)
    (γ : ℕ → HField) (R : ℕ → ℕ) {j i m : ℕ} (ji : j ≤ i) (top : γ i = 1)
    (mono : StrictMonoOn R (Set.Icc j i)) (gap : ∀ h ∈ Ico j i, R h + m ≤ R i)
    (mn : R i + m ≤ n)
    (line : X ^ (R i + m + 1) ∣ V - U * ∑ h ∈ Icc j i, C (γ h) * X ^ (R i - R h))
    (lowU : ∀ t ≤ R i, coeff t U ∈ lettersBefore (R i + 1))
    (lowV : ∀ t ≤ R i, coeff t V ∈ lettersBefore (R i + 1))
    (cut : (S₁.filter fun x => x.val < R i + 1).card
      = (P₁.filter fun x => x.val < R i + 1).card + 1)
    (below : ∀ x : Fin (n + 1), x.val < R i + 1 → (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂))
    (m0 : 0 < m) :
    ∃ e : Fin (n + 1), R i + m ≤ e.val ∧
      (∀ x ≤ e, (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂)) ∧
      (S₁.filter (· ≤ e)).card = (P₁.filter (· ≤ e)).card + 1 := by
  have short : ∀ k ≤ m, X ^ (R i + k + 1) ∣ V - U * ∑ h ∈ Icc j i, C (γ h) * X ^ (R i - R h) :=
    fun k hk => (pow_dvd_pow X (by omega)).trans line
  have ratio := ratio_low U V γ R mono U0 lowU lowV (short 0 (Nat.zero_le _))
  refine common_prefix t₁ t₂ hV hU V0 U0 (Nat.succ_pos (R i)) (by omega) mn cut below
    fun l l1 l2 _ => ?_
  obtain ⟨k, hk⟩ : ∃ k, l.val = R i + k := ⟨l.val - R i, by omega⟩
  have := descending_load_mem U V γ R (l := k) ji (by omega) top
    (fun h hh => by have := gap h hh; omega) (short k (by omega))
    (fun h hh => ratio h (Ico_subset_Icc_self hh)) lowU
  unfold vec
  rw [hk]
  exact this

/-- **The next line through a common continuation** (`subsec:stopped-pressures`): the descent of
`eq:ending-line` at any precision `p` past the date.  Subtracting `u`, shifting by
`R_{i+1} - R_i` and dividing by the first difference keeps `p` offsets. -/
theorem line_descend {K : Type*} [Field K] (u v : PowerSeries K) (c : ℕ → K) (R : ℕ → ℕ)
    (j i p : ℕ) (ji : j ≤ i) (ci : c i ≠ 0) (ci1 : c (i + 1) ≠ 0)
    (mono : ∀ h ∈ Icc j i, R h ≤ R i) (lt : R i < R (i + 1))
    (line : X ^ (R (i + 1) + p) ∣ v - u * ∑ h ∈ Icc j (i + 1),
      C (c h / c (i + 1)) * X ^ (R (i + 1) - R h)) :
    ∃ w : PowerSeries K,
      v - u = C (c i / c (i + 1)) * X ^ (R (i + 1) - R i) * w ∧
      X ^ (R i + p) ∣ w - u * ∑ h ∈ Icc j i, C (c h / c i) * X ^ (R i - R h) := by
  obtain ⟨q, hq⟩ := line
  set Si := ∑ h ∈ Icc j i, C (c h / c i) * X ^ (R i - R h) with hSi
  set s := R (i + 1) - R i with hs
  have split : ∑ h ∈ Icc j (i + 1), C (c h / c (i + 1)) * X ^ (R (i + 1) - R h)
      = 1 + C (c i / c (i + 1)) * X ^ s * Si := by
    rw [sum_Icc_succ_top (by omega), div_self ci1, map_one, Nat.sub_self, pow_zero, mul_one,
      add_comm, hSi, mul_sum]
    congr 1
    refine sum_congr rfl fun h hh => ?_
    have := mono h hh
    have e : R (i + 1) - R h = s + (R i - R h) := by omega
    have e' : c h / c (i + 1) = c i / c (i + 1) * (c h / c i) := by field_simp
    rw [e, e', map_mul, pow_add]
    ring
  have inv : C (c i / c (i + 1)) * C (c (i + 1) / c i) = 1 := by
    rw [← map_mul, div_mul_div_cancel₀ ci1, div_self ci, map_one]
  refine ⟨u * Si + C (c (i + 1) / c i) * X ^ (R i + p) * q, ?_, ?_⟩
  · have e : R (i + 1) + p = s + (R i + p) := by omega
    have hv : v = u * (1 + C (c i / c (i + 1)) * X ^ s * Si) + X ^ s * X ^ (R i + p) * q := by
      rw [← pow_add, ← e, ← split, ← hq]
      ring
    rw [hv]
    linear_combination (-(X ^ s * X ^ (R i + p) * q)) * inv
  · rw [add_sub_cancel_left]
    exact Dvd.intro_left (C (c (i + 1) / c i) * q) (by ring)

/-- A witness with nonzero load: `R = (0, 1)`, `u = 1 + z`, `v = u (1 + z)`, `l = 1`. -/
example : coeff 2 ((1 + X) * (1 + X) : PowerSeries HField) - coeff 2 (1 + X : PowerSeries HField)
    = ∑ h ∈ Ico 0 1, (1 : HField) * coeff (h + 1) (1 + X : PowerSeries HField) := by
  refine descending_load (1 + X) ((1 + X) * (1 + X)) (fun _ => 1) (fun h => h) (j := 0) (i := 1)
    (l := 1) (Nat.zero_le _) rfl (fun h hh => ?_) ?_
  · rw [mem_Ico] at hh
    omega
  · rw [show Icc 0 1 = {0, 1} by decide, sum_pair Nat.zero_ne_one]
    simp [add_comm (X : PowerSeries HField)]

end SkewExistenceAyb.DescLoad
