-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyConv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyConv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyConv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyNative
import SkewRibbonRecognition.Completion.SelfEmptyKernel
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The kernel as a coefficient of `H P_n P_m`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer"
(`rt:self-empty-kernel`): with `P_n = 1 - ∑_{c ∈ C, j < n} g_{c,j} z^{c + jr}` and
`H = ∑ h_k z^k`, the coefficient `[z^E] H P_n P_m` is the double convolution of the native
solutions (`coeff_expand`), and equals `[z^E] Q (P_n + P_m - P)` when `E < (n + m) r` and
`H P = Q` to degree `E` (`coeff_eq_kerC`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset PowerSeries

variable {F : Type} [Field F]

/-- The series `H = ∑ h_k z^k`. -/
noncomputable def hSeries (h : ℕ → F) : PowerSeries F := PowerSeries.mk h

/-- The cut denominator `P_n = 1 - ∑_{c ∈ C, j < n} g_{c,j} z^{c + jr}`. -/
noncomputable def chPs (r : ℕ) (C : Finset ℕ) (g : ℕ → ℕ → F) (n : ℕ) : PowerSeries F :=
  1 - ∑ c ∈ C, ∑ j ∈ range n, PowerSeries.C (g c j) * PowerSeries.X ^ (c + j * r)

theorem coeff_H_mul_term (h : ℕ → F) (a : F) (k E : ℕ) :
    coeff E (hSeries h * (PowerSeries.C a * PowerSeries.X ^ k)) =
      if k ≤ E then a * h (E - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  by_cases hk : k ≤ E
  · simp [hk, hSeries, mul_comm]
  · simp [hk]

theorem coeff_mul_term (G : PowerSeries F) (a : F) (k E : ℕ) :
    coeff E (G * (PowerSeries.C a * PowerSeries.X ^ k)) = if k ≤ E then a * coeff (E - k) G else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  by_cases hk : k ≤ E
  · simp [hk]
  · simp [hk]

/-- The sum `S_n = ∑_{c ∈ C, j < n} g_{c,j} z^{c + jr}`. -/
noncomputable def chS (r : ℕ) (C : Finset ℕ) (g : ℕ → ℕ → F) (n : ℕ) : PowerSeries F :=
  ∑ c ∈ C, ∑ j ∈ range n, PowerSeries.C (g c j) * PowerSeries.X ^ (c + j * r)

theorem coeff_mul_chS (G : PowerSeries F) (r : ℕ) (C : Finset ℕ) (g : ℕ → ℕ → F) (n E : ℕ) :
    coeff E (G * chS r C g n) =
      ∑ c ∈ C, ∑ j ∈ range n,
        if c + j * r ≤ E then g c j * coeff (E - (c + j * r)) G else 0 := by
  unfold chS
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul_term]

theorem coeff_H_S (r : ℕ) (C : Finset ℕ) (g : ℕ → ℕ → F) (h : ℕ → F) (n E : ℕ) :
    coeff E (hSeries h * chS r C g n) =
      ∑ c ∈ C, ∑ j ∈ range n, if c + j * r ≤ E then g c j * h (E - (c + j * r)) else 0 := by
  unfold chS
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_H_mul_term]

/-- **The coefficient `[z^E] H P_n P_m` as a double convolution.** -/
theorem coeff_expand (r : ℕ) (C : Finset ℕ) (g : ℕ → ℕ → F) (h : ℕ → F) (n m E : ℕ) :
    coeff E (hSeries h * chPs r C g n * chPs r C g m) =
      h E - (∑ c ∈ C, ∑ j ∈ range n, if c + j * r ≤ E then g c j * h (E - (c + j * r)) else 0) -
        (∑ c ∈ C, ∑ l ∈ range m, if c + l * r ≤ E then g c l * h (E - (c + l * r)) else 0) +
        ∑ c' ∈ C, ∑ l ∈ range m, if c' + l * r ≤ E then
          g c' l * ∑ c ∈ C, ∑ j ∈ range n,
            (if c + j * r ≤ E - (c' + l * r) then
              g c j * h (E - (c' + l * r) - (c + j * r)) else 0) else 0 := by
  have key : hSeries h * chPs r C g n * chPs r C g m =
      hSeries h - hSeries h * chS r C g n - hSeries h * chS r C g m +
        hSeries h * chS r C g n * chS r C g m := by
    unfold chPs chS; ring
  rw [key, map_add, map_sub, map_sub, coeff_H_S, coeff_H_S]
  have hh : coeff E (hSeries h) = h E := by simp [hSeries]
  rw [hh]
  congr 1
  rw [coeff_mul_chS]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_H_S]

/-! ### The chart series `Q` and `qSeries` -/

section algebra

variable [Algebra ℚ F]

/-- `Φ_0 = 1`, `Φ_j = φ_j`. -/
def chartPhi (φ : ℕ → F) : ℕ → F := fun j => if j = 0 then 1 else φ j

theorem qSeries_eq_chartQ {r : ℕ} (hr : 0 < r) {D : Finset ℕ} (hD : ∀ d ∈ D, 0 < d ∧ d < r)
    (φ : ℕ → F) (q : ℕ → ℕ → F) {e : ℕ} (he : 1 ≤ e) :
    qSeries r D (chartPhi φ) q e = chartQ r D φ q e := by
  unfold qSeries phiPart qPart chartQ
  by_cases hd : r ∣ e
  · rw [if_pos hd, if_pos hd]
    have h0 : ∑ d ∈ D, (if d ≤ e ∧ r ∣ e - d then q d ((e - d) / r) else 0) = 0 :=
      Finset.sum_eq_zero fun d hd' => by
        rw [if_neg]
        rintro ⟨hde, hdv⟩
        obtain ⟨hd0, hdr⟩ := hD d hd'
        have : r ∣ d := by
          have := (Nat.dvd_sub hd hdv)
          rwa [Nat.sub_sub_self hde] at this
        exact absurd (Nat.le_of_dvd hd0 this) (by omega)
    rw [h0, add_zero]
    obtain ⟨t, rfl⟩ := hd
    have : t ≠ 0 := by rintro rfl; omega
    simp [chartPhi, this, Nat.mul_div_cancel_left t hr]
  · rw [if_neg hd, if_neg hd, zero_add]
    refine Finset.sum_congr rfl fun d hd' => ?_
    obtain ⟨hd0, hdr⟩ := hD d hd'
    by_cases hmod : e % r = d
    · have hde : d ≤ e := by rw [← hmod]; exact Nat.mod_le _ _
      have hdv : r ∣ e - d := by
        refine ⟨e / r, ?_⟩
        have := Nat.mod_add_div e r
        have h4 := Nat.mul_comm r (e / r)
        omega
      rw [if_pos ⟨hde, hdv⟩, if_pos hmod]
      congr 1
      have := Nat.mod_add_div e r
      have h4 := Nat.mul_comm r (e / r)
      have h3 : e - d = r * (e / r) := by omega
      rw [h3, Nat.mul_div_cancel_left _ hr]
    · rw [if_neg hmod, if_neg]
      rintro ⟨hde, ⟨t, ht⟩⟩
      apply hmod
      have : e = d + r * t := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdr]


theorem coeff_H_chPs (r : ℕ) (C : Finset ℕ) (g : ℕ → ℕ → F) (h : ℕ → F) (L e : ℕ) :
    coeff e (hSeries h * chPs r C g L) =
      h e - ∑ c ∈ C, ∑ j ∈ range L, if c + j * r ≤ e then g c j * h (e - (c + j * r)) else 0 := by
  have : hSeries h * chPs r C g L = hSeries h - hSeries h * chS r C g L := by
    unfold chPs chS; ring
  rw [this, map_sub, coeff_H_S]
  simp [hSeries]

theorem coeff_H_chPs_eq_chartR {r : ℕ} (hr : 0 < r) (C : Finset ℕ) (g : ℕ → ℕ → F) (h : ℕ → F)
    {L e : ℕ} (hL : e / r + 1 ≤ L) :
    coeff e (hSeries h * chPs r C g L) = chartR r C h g e := by
  rw [coeff_H_chPs]
  unfold chartR
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr hL) fun j hj hj' => ?_
  have h1 := Finset.mem_range.mp hj
  have h2 : ¬ j < e / r + 1 := fun h => hj' (Finset.mem_range.mpr h)
  have : e < j * r := by
    have := Nat.lt_succ_iff.mpr (le_refl (e / r))
    have h3 : e < (e / r + 1) * r := by
      have := Nat.lt_mul_div_succ e hr
      rw [Nat.mul_comm] at this; exact this
    have h4 : (e / r + 1) * r ≤ j * r := Nat.mul_le_mul_right r (by omega)
    omega
  rw [if_neg (by omega)]

theorem X_dvd_chPs_sub {r : ℕ} {C : Finset ℕ} (hC : ∀ c ∈ C, 0 < c) (g : ℕ → ℕ → F) {n L : ℕ}
    (hnL : n ≤ L) :
    (PowerSeries.X : PowerSeries F) ^ (n * r + 1) ∣ chPs r C g n - chPs r C g L := by
  obtain ⟨k, rfl⟩ : ∃ k, L = n + k := ⟨L - n, by omega⟩
  have : chPs r C g n - chPs r C g (n + k) = ∑ c ∈ C, ∑ x ∈ range k,
      PowerSeries.C (g c (n + x)) * PowerSeries.X ^ (c + (n + x) * r) := by
    unfold chPs
    simp only [Finset.sum_range_add, Finset.sum_add_distrib]
    ring
  rw [this]
  refine Finset.dvd_sum fun c hc => Finset.dvd_sum fun x _ => ?_
  have hc0 := hC c hc
  refine Dvd.dvd.mul_left ?_ _
  refine pow_dvd_pow _ ?_
  have : (n + x) * r ≥ n * r := Nat.mul_le_mul_right r (by omega)
  omega

theorem sum_range_ite_lt {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n K : ℕ} (hn : n ≤ K) :
    ∑ j ∈ range K, (if j < n then f j else 0) = ∑ j ∈ range n, f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem chPs_combo (r : ℕ) (C : Finset ℕ) (g : ℕ → ℕ → F) {n m K : ℕ} (hn : n ≤ K) (hm : m ≤ K) :
    chPs r C g n + chPs r C g m - chPs r C g K = 1 +
      ∑ c ∈ C, ∑ j ∈ range K, PowerSeries.C (g c j * ((1 : F) - (if j < n then 1 else 0) -
        (if j < m then 1 else 0))) * PowerSeries.X ^ (c + j * r) := by
  have hn' := fun c => sum_range_ite_lt (fun j => PowerSeries.C (g c j) *
    (PowerSeries.X : PowerSeries F) ^ (c + j * r)) hn
  have hm' := fun c => sum_range_ite_lt (fun j => PowerSeries.C (g c j) *
    (PowerSeries.X : PowerSeries F) ^ (c + j * r)) hm
  unfold chPs
  have : ∀ c ∈ C, ∑ j ∈ range K, PowerSeries.C (g c j * ((1 : F) - (if j < n then 1 else 0) -
        (if j < m then 1 else 0))) * (PowerSeries.X : PowerSeries F) ^ (c + j * r) =
      ∑ j ∈ range K, PowerSeries.C (g c j) * (PowerSeries.X : PowerSeries F) ^ (c + j * r) -
        ∑ j ∈ range n, PowerSeries.C (g c j) * (PowerSeries.X : PowerSeries F) ^ (c + j * r) -
        ∑ j ∈ range m, PowerSeries.C (g c j) * (PowerSeries.X : PowerSeries F) ^ (c + j * r) := by
    intro c _
    rw [← hn' c, ← hm' c, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j < n <;> by_cases h2 : j < m <;> simp [h1, h2, map_sub, mul_sub, sub_mul]
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_sub_distrib]
  ring


theorem coeff_HP_eq_qSeries {r L : ℕ} (hr : 0 < r) {C D : Finset ℕ} (hC : ∀ c ∈ C, 0 < c)
    (hD : ∀ d ∈ D, 0 < d ∧ d < r) {h φ : ℕ → F} {g q : ℕ → ℕ → F}
    (hrec : ChartRecurrence r L C D h φ g q) (h0 : h 0 = 1) {K e : ℕ}
    (heK : e < K * r) (hKL : K ≤ L + 1) :
    coeff e (hSeries h * chPs r C g K) = qSeries r D (chartPhi φ) q e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [coeff_H_chPs]
    have hz : ∑ c ∈ C, ∑ j ∈ range K, (if c + j * r ≤ 0 then g c j * h (0 - (c + j * r)) else 0)
        = 0 :=
      Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun j _ => by
        rw [if_neg]; have := hC c hc; omega
    rw [hz, sub_zero, h0]
    unfold qSeries phiPart qPart
    have : ∑ d ∈ D, (if d ≤ 0 ∧ r ∣ 0 - d then q d ((0 - d) / r) else 0) = 0 :=
      Finset.sum_eq_zero fun d hd => by rw [if_neg]; have := hD d hd; omega
    rw [this]; simp [chartPhi]
  · have hKe : e / r + 1 ≤ K := by
      have : e / r < K := (Nat.div_lt_iff_lt_mul hr).mpr heK
      omega
    rw [coeff_H_chPs_eq_chartR hr C g h hKe, qSeries_eq_chartQ hr hD φ q he]
    have hb : e ≤ r * (L + 1) - 1 := by
      have : K * r ≤ (L + 1) * r := Nat.mul_le_mul_right r hKL
      have : (L + 1) * r = r * (L + 1) := Nat.mul_comm _ _
      omega
    have := hrec e he hb
    unfold chartR
    linear_combination this

/-- **`[z^E] H P_n P_m = [z^E] Q (P_n + P_m - P)`**, that is the kernel `C_{nm}` of the chart. -/
theorem coeff_eq_kerC {r w L n m : ℕ} (hr : 0 < r) (hw0 : 0 < w) (hw : w < r)
    {C D : Finset ℕ} (hC : ∀ c ∈ C, 0 < c) (hD : ∀ d ∈ D, 0 < d ∧ d < r) {h φ : ℕ → F}
    {g q : ℕ → ℕ → F} (hrec : ChartRecurrence r L C D h φ g q) (h0 : h 0 = 1)
    (hnm : n + m ≤ L + 1) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    coeff ((n + m) * r - w) (hSeries h * chPs r C g n * chPs r C g m) =
      kerC r w D C (chartPhi φ) q g n m := by
  set K := n + m with hK
  set E := K * r - w with hE
  have hKr : K * r ≥ 2 * r := Nat.mul_le_mul_right r (by omega)
  have hEK : E < K * r := by omega
  set Pf := chPs r C g K with hPf
  have hHP : ∀ e ≤ E, coeff e (hSeries h * Pf) = qSeries r D (chartPhi φ) q e :=
    fun e he => coeff_HP_eq_qSeries hr hC hD hrec h0 (by omega) hnm
  have key : hSeries h * chPs r C g n * chPs r C g m =
      hSeries h * Pf * (chPs r C g n + chPs r C g m - Pf) +
        hSeries h * ((chPs r C g n - Pf) * (chPs r C g m - Pf)) := by ring
  have htail : coeff E (hSeries h * ((chPs r C g n - Pf) * (chPs r C g m - Pf))) = 0 := by
    have h1 := X_dvd_chPs_sub hC g (n := n) (L := K) (r := r) (by omega)
    have h2 := X_dvd_chPs_sub hC g (n := m) (L := K) (r := r) (by omega)
    have h3 := mul_dvd_mul h1 h2
    rw [← pow_add] at h3
    have h4 := Dvd.dvd.mul_left h3 (hSeries h)
    rw [PowerSeries.X_pow_dvd_iff] at h4
    exact h4 E (by
      have : K * r = n * r + m * r := by rw [hK]; ring
      omega)
  rw [key, map_add, htail, add_zero, chPs_combo r C g (by omega) (by omega), mul_add, mul_one,
    map_add, hHP E le_rfl]
  unfold kerC
  congr 1
  rw [Finset.mul_sum, map_sum]
  unfold gTerm
  have hr' : range (n + m + 1) = insert K (range K) := by
    rw [hK, Finset.range_add_one]
  rw [hr']
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_insert Finset.notMem_range_self]
  have hlast : (if c + K * r ≤ E then ((1 : F) - (if K < n then 1 else 0) - (if K < m then 1 else 0)) *
      g c K * qSeries r D (chartPhi φ) q (E - (c + K * r)) else 0) = 0 := by
    rw [if_neg]; have := hC c hc; omega
  rw [hlast, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_mul_term]
  by_cases hle : c + j * r ≤ E
  · rw [if_pos hle, if_pos hle, hHP _ (by omega)]
    ring
  · rw [if_neg hle, if_neg hle]


end algebra

end SkewRibbonRecognition
