/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LastColumn.Data
import SkewExistenceAyb.Forces.Gap
import SkewExistenceAyb.History.Incoming

/-!
# `eq:incoming-functional` on the kernel of a diagram

A column of the individual kernel `[C_A]_{·,j}` is, up to the left unit, the solution of the proper
square of `A` under the load `z^j / v`, `v = U_{A*}` (`eq:individual`).  At two placements `s₁`,
`s₂` with equal boundary sets on a block before `s` cut off on both sides, and on a window of total
excess one after `s`, the entries `[C_A]_{s+k, s-p}` agree: `eq:incoming-functional` of
`app:forces`, with `s₁ = A_i`, `s₂ = b` and `X = A_i + k`.
-/

namespace SkewExistenceAyb.ForceInputs

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N : ℕ}

/-- The right unit `v = U_{A*}`. -/
noncomputable def rightUnit (hA : IsConnectedSkew A) : PowerSeries HField :=
  uS (isConnectedSkew_rotate hA)

/-- The solution of the proper square of `A` under the load `z^j / v`. -/
noncomputable def colSol (hA : IsConnectedSkew A) (hN : span A = N) (j : ℕ) :
    Fin (N + 1) → HField :=
  lM hA hN *ᵥ vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ j)

/-- **`eq:individual`, by columns**: `[C_A]_{i j} = -(M_{1/U} y_j)_i`. -/
theorem kernelEntry_eq (hA : IsConnectedSkew A) (hN : span A = N) {i j : ℕ} (hi : i ≤ N)
    (hj : j ≤ N) :
    kernelEntry hA hN i j
      = -(toep N (uS hA)⁻¹ *ᵥ colSol hA hN j) ⟨i, by omega⟩ := by
  have rev : Fin.rev (⟨N - j, by omega⟩ : Fin (N + 1)) = ⟨j, by omega⟩ :=
    Fin.ext (by rw [Fin.val_rev]; simp only; omega)
  have col : (fun k => toep N (rightUnit hA)⁻¹ k ⟨j, by omega⟩)
      = vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ j) :=
    funext fun k => toep_apply_col _ k _
  rw [kernelEntry, ent_of_lt _ (by omega) (by omega), cM_eq, neg_apply, submatrix_apply, rev,
    id_eq, Matrix.mul_assoc]
  unfold colSol
  rw [← col]
  rfl

theorem colSol_support (hA : IsConnectedSkew A) (hN : span A = N) (j : ℕ) (x : Fin (N + 1))
    (hx : x.val ∉ boundaryY A) : colSol hA hN j x = 0 := by
  change (∑ q, lM hA hN x q * vec N _ q) = 0
  exact sum_eq_zero fun q _ => by
    rw [(isProperInv_lM hA hN).row_eq_zero (fun h => hx h.1), zero_mul]

/-- The tests of the proper square: `(H y_j)_x = [z^x] z^j / v`. -/
theorem colSol_test (hA : IsConnectedSkew A) (hN : span A = N) (j : ℕ) (x : Fin (N + 1))
    (hx : x.val ∈ boundaryX A) (hxN : x.val ≠ N) :
    (toep N hS *ᵥ colSol hA hN j) x = coeff x.val ((rightUnit hA)⁻¹ * PowerSeries.X ^ j) := by
  have h := isProperInv_lM hA hN
  unfold colSol
  rw [mulVec_mulVec]
  change (∑ q, (toep N hS * lM hA hN) x q * vec N _ q) = _
  rw [sum_eq_single x]
  · rw [h.right x x hx hxN hx hxN, one_apply_eq, one_mul]
    rfl
  · intro q _ hq
    by_cases t : q.val ∈ boundaryX A ∧ q.val ≠ N
    · rw [h.right x q hx hxN t.1 t.2, one_apply_ne hq.symm, zero_mul]
    · have : (toep N hS * lM hA hN) x q = 0 := by
        rw [mul_apply]
        exact sum_eq_zero fun y _ => by rw [h.col_eq_zero t, mul_zero]
      rw [this, zero_mul]
  · simp

/-- Below a cut under the load nothing is solved. -/
theorem colSol_eq_zero_of_cut (hA : IsConnectedSkew A) (hN : span A = N) {c j : ℕ}
    (cut : IsCut A c) (cj : c < j) (x : Fin (N + 1)) (hx : x.val ≤ c) :
    colSol hA hN j x = 0 := by
  change (∑ q, lM hA hN x q * vec N _ q) = 0
  refine sum_eq_zero fun q _ => ?_
  by_cases h : c < q.val
  · rw [lM_eq_zero_of_cut hA hN cut hx h, zero_mul]
  · have : vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ j) q = 0 := by
      rw [vec, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega)]
    rw [this, mul_zero]

/-- **The solution on a block cut off on both sides** is the weak solution of the block. -/
theorem colSol_block (hA : IsConnectedSkew A) (hN : span A = N) {t n p : ℕ} (t0 : 0 < t)
    (cut₀ : IsCut A (t - 1)) (cut₁ : IsCut A (t + n)) (tN : t + n < N)
    (pn : p ≤ n + 1) (k : Fin (n + 1)) :
    colSol hA hN (t + n + 1 - p) ⟨t + k.val, by have := k.isLt; omega⟩
      = ((gapMask hA t0 cut₀ cut₁).inverse *ᵥ
          fun y => coeff y.val ((rightUnit hA)⁻¹ * PowerSeries.X ^ (n + 1 - p))) k := by
  set e : Fin (n + 1) → Fin (N + 1) := fun y => ⟨t + y.val, by have := y.isLt; omega⟩ with he
  have ev : ∀ y, (e y).val = t + y.val := fun _ => rfl
  have einj : Function.Injective e := fun a b c => by
    have := congrArg Fin.val c
    rw [ev, ev] at this
    exact Fin.ext (by omega)
  change (∑ q, lM hA hN (e k) q * vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ (t + n + 1 - p)) q)
    = ∑ y, (gapMask hA t0 cut₀ cut₁).inverse k y
        * coeff y.val ((rightUnit hA)⁻¹ * PowerSeries.X ^ (n + 1 - p))
  symm
  refine sum_of_injOn e einj.injOn (fun _ _ => mem_coe.2 (mem_univ _)) (fun q _ hq => ?_)
    (fun y _ => ?_)
  · by_cases low : q.val < t
    · have : vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ (t + n + 1 - p)) q = 0 := by
        rw [vec, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega)]
      rw [this, mul_zero]
    by_cases high : t + n < q.val
    · rw [lM_eq_zero_of_cut hA hN cut₁ (by rw [ev]; have := k.isLt; omega) high, zero_mul]
    have lt : q.val - t < n + 1 := by omega
    exact absurd ⟨⟨q.val - t, lt⟩, mem_coe.2 (mem_univ _), Fin.ext (by rw [ev]; simp only; omega)⟩
      hq
  · have load : vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ (t + n + 1 - p)) (e y)
        = coeff y.val ((rightUnit hA)⁻¹ * PowerSeries.X ^ (n + 1 - p)) := by
      rw [vec, ev, show t + n + 1 - p = (n + 1 - p) + t by omega, pow_add, ← mul_assoc,
        add_comm t, PowerSeries.coeff_mul_X_pow]
    rw [load, gapMask_inverse hA hN t0 cut₀ cut₁ tN]

/-- Equal boundary sets give equal weak inverses. -/
theorem inverse_congr {n : ℕ} {W W' : WeakMask n} (hS' : W.S = W'.S) (hP : W.P = W'.P) :
    W.inverse = W'.inverse :=
  W'.eq_inverse (hS' ▸ hP ▸ W.isPaddedInverse)

/-- A Toeplitz row at `s + k`, split at `s`. -/
theorem toep_split (f : PowerSeries HField) (z : ℕ → HField) {s m : ℕ} (sm : s + m ≤ N)
    (k : Fin (m + 1)) :
    (toep N f *ᵥ fun t : Fin (N + 1) => z t.val) ⟨s + k.val, by have := k.isLt; omega⟩
      = (∑ r ∈ Icc 1 s, coeff (k.val + r) f * z (s - r))
        + (toep m f *ᵥ fun t : Fin (m + 1) => z (s + t.val)) k := by
  have row : ∀ (M : ℕ) (w : ℕ → HField) (i : Fin (M + 1)),
      (toep M f *ᵥ fun t : Fin (M + 1) => w t.val) i
        = ∑ q ∈ range (i.val + 1), coeff (i.val - q) f * w q := by
    intro M w i
    have h : ∑ j : Fin (M + 1), (if j.val ≤ i.val then coeff (i.val - j.val) f else 0) * w j.val
        = ∑ j ∈ range (i.val + 1), coeff (i.val - j) f * w j := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j => (if j ≤ i.val then coeff (i.val - j) f else 0) * w j)]
      rw [← sum_subset (range_mono (show i.val + 1 ≤ M + 1 by have := i.isLt; omega))
        fun j _ hj => by
          rw [ite_eq_right (by rw [mem_range] at hj; omega), zero_mul]]
      exact sum_congr rfl fun j hj => by
        rw [ite_eq_left (by rw [mem_range] at hj; omega)]
    rw [← h]
    rfl
  rw [row N z, row m (fun q => z (s + q)) k]
  change ∑ q ∈ range (s + k.val + 1), coeff (s + k.val - q) f * z q = _
  rw [add_assoc s, sum_range_add]
  congr 1
  · refine sum_nbij' (fun q => s - q) (fun r => s - r) (fun q hq => ?_) (fun r hr => ?_)
      (fun q hq => ?_) (fun r hr => ?_) (fun q hq => ?_)
    · rw [mem_range] at hq
      exact mem_Icc.2 (by omega)
    · rw [mem_Icc] at hr
      exact mem_range.2 (by omega)
    · rw [mem_range] at hq
      omega
    · rw [mem_Icc] at hr
      omega
    · rw [mem_range] at hq
      rw [show s - (s - q) = q by omega, show k.val + (s - q) = s + k.val - q by omega]
  · exact sum_congr rfl fun q _ => by rw [Nat.add_sub_add_left]

/-- The left unit solves the window that carries the initial boundary sets. -/
theorem initial_mem_homog (hA : IsConnectedSkew A) {s m : ℕ} (mN : m < span A)
    (inS : gapS A s m = gapS A 0 m) (inP : gapP A s m = gapP A 0 m) :
    vec m (uS hA) ∈ homog (gapS A s m) (gapP A s m) := by
  rw [inS, inP]
  refine mem_homog.2 ⟨fun x hx => ?_, fun q hq => ?_⟩
  · rw [vec, uS, PowerSeries.coeff_mk]
    refine (isInput_uA hA).support _ fun h => hx ?_
    exact mem_filter.2 ⟨mem_univ _, by rwa [zero_add]⟩
  · rw [heatSquare_eq_toep, toep_mulVec_vec, vec, coeff_hS_mul_uS]
    have := (mem_filter.1 hq).2
    rw [zero_add] at this
    exact vA_test hA this (lt_of_le_of_lt (Nat.le_of_lt_succ q.isLt) mN).ne

/-- **`eq:incoming-functional`.**  `A` is connected of span `N`.  For `ε = 1, 2` the block
`[t_ε, t_ε + n]` is cut off on both sides, `s_ε = t_ε + n + 1`, the two blocks carry the same
boundary sets, and so do the two windows `[s_ε, s_ε + m]`; the window sets have total excess one and
nonnegative excess on every initial segment, and `V` of the window contains the left unit.  Then
`[C_A]_{s₁+k, s₁-p} = [C_A]_{s₂+k, s₂-p}` for `0 < k ≤ m`, `0 < p ≤ n + 1`. -/
theorem incoming_functional (hA : IsConnectedSkew A) (hN : span A = N) {t₁ t₂ n m p : ℕ}
    (t₁0 : 0 < t₁) (t₂0 : 0 < t₂) (cut₁₀ : IsCut A (t₁ - 1)) (cut₁₁ : IsCut A (t₁ + n))
    (cut₂₀ : IsCut A (t₂ - 1)) (cut₂₁ : IsCut A (t₂ + n))
    (blockS : gapS A t₁ n = gapS A t₂ n) (blockP : gapP A t₁ n = gapP A t₂ n)
    (windowS : gapS A (t₁ + n + 1) m = gapS A (t₂ + n + 1) m)
    (windowP : gapP A (t₁ + n + 1) m = gapP A (t₂ + n + 1) m)
    (total : (gapS A (t₁ + n + 1) m).card = (gapP A (t₁ + n + 1) m).card + 1)
    (weak : ∀ k, ((gapP A (t₁ + n + 1) m).filter (· ≤ k)).card
      ≤ ((gapS A (t₁ + n + 1) m).filter (· ≤ k)).card)
    (unit : vec m (uS hA) ∈ homog (gapS A (t₁ + n + 1) m) (gapP A (t₁ + n + 1) m))
    (end₁ : t₁ + n + 1 + m < N) (end₂ : t₂ + n + 1 + m < N) (p0 : 0 < p) (pn : p ≤ n + 1)
    (k : Fin (m + 1)) (k0 : k ≠ 0) :
    kernelEntry hA hN (t₁ + n + 1 + k.val) (t₁ + n + 1 - p)
      = kernelEntry hA hN (t₂ + n + 1 + k.val) (t₂ + n + 1 - p) := by
  have kl := k.isLt
  -- the solutions as sequences
  set z : ℕ → ℕ → HField := fun t q =>
    if h : q < N + 1 then colSol hA hN (t + n + 1 - p) ⟨q, h⟩ else 0 with hz
  have zv : ∀ t q (h : q < N + 1), colSol hA hN (t + n + 1 - p) ⟨q, h⟩ = z t q := fun t q h => by
    simp only [hz]
    rw [dite_eq_left h]
  have zf : ∀ t, colSol hA hN (t + n + 1 - p) = fun i : Fin (N + 1) => z t i.val :=
    fun t => funext fun i => zv t i.val i.isLt
  -- the negative parts
  have zero : ∀ t, 0 < t → IsCut A (t - 1) → t < N → ∀ q, q < t → z t q = 0 :=
    fun t t0 cut tN q qt => by
      rw [← zv t q (by omega)]
      exact colSol_eq_zero_of_cut hA hN cut (by omega) _ (show q ≤ t - 1 by omega)
  have neg : ∀ r, 1 ≤ r → r ≤ n + 1 → z t₁ (t₁ + n + 1 - r) = z t₂ (t₂ + n + 1 - r) := by
    intro r r1 rn
    have h1 := colSol_block hA hN t₁0 cut₁₀ cut₁₁ (by omega) pn ⟨n + 1 - r, by omega⟩
    have h2 := colSol_block hA hN t₂0 cut₂₀ cut₂₁ (by omega) pn ⟨n + 1 - r, by omega⟩
    rw [inverse_congr (W := gapMask hA t₁0 cut₁₀ cut₁₁) (W' := gapMask hA t₂0 cut₂₀ cut₂₁)
      blockS blockP, ← h2, zv, zv] at h1
    simpa only [show t₁ + (n + 1 - r) = t₁ + n + 1 - r by omega,
      show t₂ + (n + 1 - r) = t₂ + n + 1 - r by omega] using h1
  have past : ∀ (f : PowerSeries HField) (j : ℕ) (t), 0 < t → IsCut A (t - 1) → t < N →
      (∑ r ∈ Icc 1 (t + n + 1), coeff (j + r) f * z t (t + n + 1 - r))
        = ∑ r ∈ Icc 1 (n + 1), coeff (j + r) f * z t (t + n + 1 - r) := by
    intro f j t t0 cut tN
    refine (sum_subset (Icc_subset_Icc le_rfl (by omega)) fun r hr hr' => ?_).symm
    rw [mem_Icc] at hr hr'
    rw [zero t t0 cut tN _ (by omega), mul_zero]
  have pasteq : ∀ (f : PowerSeries HField) (j : ℕ),
      (∑ r ∈ Icc 1 (t₁ + n + 1), coeff (j + r) f * z t₁ (t₁ + n + 1 - r))
        = ∑ r ∈ Icc 1 (t₂ + n + 1), coeff (j + r) f * z t₂ (t₂ + n + 1 - r) := by
    intro f j
    rw [past f j t₁ t₁0 cut₁₀ (by omega), past f j t₂ t₂0 cut₂₀ (by omega)]
    refine sum_congr rfl fun r hr => ?_
    have := mem_Icc.1 hr
    rw [neg r this.1 this.2]
  -- the windows
  set w : ℕ → Fin (m + 1) → HField := fun t q => z t (t + n + 1 + q.val) with hw
  have supp : ∀ t, t + n + 1 + m < N → ∀ x, x ∉ gapS A (t + n + 1) m → w t x = 0 := by
    intro t h x hx
    have := x.isLt
    simp only [hw]
    rw [← zv t _ (by omega)]
    exact colSol_support hA hN _ _ fun c => hx (mem_filter.2 ⟨mem_univ _, c⟩)
  have load : ∀ t, p ≤ t + n + 1 → t + n + 1 + m < N → ∀ q ∈ gapP A (t + n + 1) m,
      (heatSquare m *ᵥ w t) q = coeff (q.val + p) (rightUnit hA)⁻¹
        - ∑ r ∈ Icc 1 (t + n + 1), coeff (q.val + r) hS * z t (t + n + 1 - r) := by
    intro t pt h q hq
    have ql := q.isLt
    have test := colSol_test hA hN (t + n + 1 - p) ⟨t + n + 1 + q.val, by omega⟩
      (mem_filter.1 hq).2 (show t + n + 1 + q.val ≠ N by omega)
    rw [zf t, toep_split _ _ (show t + n + 1 + m ≤ N by omega) q, ← heatSquare_eq_toep] at test
    have value : coeff (t + n + 1 + q.val) ((rightUnit hA)⁻¹ * PowerSeries.X ^ (t + n + 1 - p))
        = coeff (q.val + p) (rightUnit hA)⁻¹ := by
      rw [show t + n + 1 + q.val = (q.val + p) + (t + n + 1 - p) by omega,
        PowerSeries.coeff_mul_X_pow]
    rw [value] at test
    rw [← test, add_sub_cancel_left]
  have loads : ∀ q ∈ gapP A (t₁ + n + 1) m,
      (heatSquare m *ᵥ w t₁) q = (heatSquare m *ᵥ w t₂) q := by
    intro q hq
    rw [load t₁ (by omega) end₁ q hq, load t₂ (by omega) end₂ q (windowP ▸ hq), pasteq]
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have key := History.incoming_of_same_load total weak (uS hA) u0 unit (w t₁) (w t₂)
    (supp t₁ end₁) (windowS ▸ supp t₂ end₂) loads k k0
  rw [kernelEntry_eq hA hN (by omega) (by omega), kernelEntry_eq hA hN (by omega) (by omega),
    zf t₁, zf t₂, neg_inj,
    toep_split _ _ (show t₁ + n + 1 + m ≤ N by omega) k,
    toep_split _ _ (show t₂ + n + 1 + m ≤ N by omega) k, pasteq, key]

end SkewExistenceAyb.ForceInputs
