-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosCoeff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosCoeff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosCoeff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosRestore
import SkewRibbonRecognition.Completion.SelfEmptyConv
import SkewRibbonRecognition.Completion.PosKernel

/-!
# The coefficient of `H P_n P_m` for a positive finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": `P = z^t - ∑ g_{c,l} z^{c+lr}` and its cuts `P_n = [P]_{< n r + v}`.  The double
convolution `posCV` of `pos_restore_ports` is the coefficient `[z^E] H P_n P_m`
(`posCV_eq_coeff`), and, at `E = (n + m) r + τ` with `τ < v` and `H P = Q` to degree `E`, equals
the kernel `C_{nm} = [z^E] Q (P_n + P_m - P)` of `PosKernel` (`posCV_eq_kerCP`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset PowerSeries

section posCoeff

variable {F : Type} [Field F] [Algebra ℚ F]

theorem coeff_H_Xt (h : ℕ → F) (t e : ℕ) :
    coeff e (hSeries h * (PowerSeries.X : PowerSeries F) ^ t) = Hl h ((e : ℤ) - t) := by
  rw [coeff_mul_X_pow']
  by_cases hte : t ≤ e
  · rw [if_pos hte]
    simp only [Hl, hSeries, coeff_mk]
    rw [if_neg (by omega)]
    congr 1; omega
  · rw [if_neg hte]
    simp only [Hl]; rw [if_pos (by omega)]

theorem coeff_H_chS (r : ℕ) (C : Finset ℕ) (a : ℕ → ℕ → F) (h : ℕ → F) (K e : ℕ) :
    coeff e (hSeries h * chS r C a K) =
      ∑ c ∈ C, ∑ l ∈ range K, a c l * Hl h ((e : ℤ) - c - l * r) := by
  rw [coeff_H_S]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hk : c + l * r ≤ e
  · rw [if_pos hk]
    simp only [Hl]; rw [if_neg (by omega)]
    congr 2; omega
  · rw [if_neg hk]
    simp only [Hl]; rw [if_pos (by omega), mul_zero]

/-- **The coefficient `[z^E] H P_a P_b` of two cut series** `P_a = z^t - S_a`. -/
theorem coeff_pos_expand (r t : ℕ) (C : Finset ℕ) (a b : ℕ → ℕ → F) (h : ℕ → F) (K E : ℕ) :
    coeff E (hSeries h * ((PowerSeries.X : PowerSeries F) ^ t - chS r C a K) *
        ((PowerSeries.X : PowerSeries F) ^ t - chS r C b K)) =
      Hl h ((E : ℤ) - 2 * t) -
        (∑ c ∈ C, ∑ l ∈ range K, a c l * Hl h ((E : ℤ) - t - c - l * r)) -
        (∑ c ∈ C, ∑ l ∈ range K, b c l * Hl h ((E : ℤ) - t - c - l * r)) +
        ∑ c' ∈ C, ∑ l' ∈ range K, b c' l' * ∑ c ∈ C, ∑ l ∈ range K,
          a c l * Hl h ((E : ℤ) - (c' + l' * r) - (c + l * r)) := by
  have key : hSeries h * ((PowerSeries.X : PowerSeries F) ^ t - chS r C a K) *
        ((PowerSeries.X : PowerSeries F) ^ t - chS r C b K) =
      hSeries h * (PowerSeries.X : PowerSeries F) ^ t * (PowerSeries.X : PowerSeries F) ^ t -
        hSeries h * (PowerSeries.X : PowerSeries F) ^ t * chS r C a K -
        hSeries h * (PowerSeries.X : PowerSeries F) ^ t * chS r C b K +
        hSeries h * chS r C a K * chS r C b K := by ring
  rw [key, map_add, map_sub, map_sub]
  have e0 : coeff E (hSeries h * (PowerSeries.X : PowerSeries F) ^ t *
      (PowerSeries.X : PowerSeries F) ^ t) = Hl h ((E : ℤ) - 2 * t) := by
    rw [coeff_mul_X_pow']
    by_cases hte : t ≤ E
    · rw [if_pos hte, coeff_H_Xt]; congr 1; push_cast [Nat.cast_sub hte]; ring
    · rw [if_neg hte]
      simp only [Hl]; rw [if_pos (by omega)]
  have e1 : ∀ w : ℕ → ℕ → F, coeff E (hSeries h * (PowerSeries.X : PowerSeries F) ^ t * chS r C w K) =
      ∑ c ∈ C, ∑ l ∈ range K, w c l * Hl h ((E : ℤ) - t - c - l * r) := by
    intro w
    rw [coeff_mul_chS]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hk : c + l * r ≤ E
    · rw [if_pos hk, coeff_H_Xt]
      congr 2; push_cast [Nat.cast_sub hk]; ring
    · rw [if_neg hk]
      have : (E : ℤ) - t - c - l * r < 0 := by
        have : ((c + l * r : ℕ) : ℤ) > E := by exact_mod_cast (by omega : c + l * r > E)
        push_cast at this
        have : (0 : ℤ) ≤ t := by positivity
        omega
      rw [Hl_neg h this, mul_zero]
  have e3 : coeff E (hSeries h * chS r C a K * chS r C b K) =
      ∑ c' ∈ C, ∑ l' ∈ range K, b c' l' * ∑ c ∈ C, ∑ l ∈ range K,
        a c l * Hl h ((E : ℤ) - (c' + l' * r) - (c + l * r)) := by
    rw [coeff_mul_chS]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun l' _ => ?_
    by_cases hk : c' + l' * r ≤ E
    · rw [if_pos hk, coeff_H_chS]
      congr 1
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
      congr 2; push_cast [Nat.cast_sub hk]; ring
    · rw [if_neg hk]
      have hneg : ((E : ℤ)) - (c' + l' * r) < 0 := by
        have : ((c' + l' * r : ℕ) : ℤ) > E := by exact_mod_cast (by omega : c' + l' * r > E)
        push_cast at this
        omega
      rw [Finset.sum_eq_zero, mul_zero]
      intro c _
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Hl_neg h (by
        have : (0 : ℤ) ≤ c := by positivity
        have : (0 : ℤ) ≤ (l : ℤ) * r := by positivity
        omega), mul_zero]
  rw [e0, e1, e1, e3]

/-- The weights `[c + l r ≤ n r + v] g_{c,l}` of the cut `P_n`. -/
def cutW (r v : ℕ) (g : ℕ → ℕ → F) (n : ℕ) : ℕ → ℕ → F :=
  fun c l => if (c : ℤ) + l * r ≤ (r : ℤ) * n + v then g c l else 0

/-- **`posCV` is the coefficient `[z^E] H P_n P_m`.** -/
theorem posCV_eq_coeff (r v t : ℕ) (C0 : Finset ℕ) (h : ℕ → F) (g : ℕ → ℕ → F) (K E n m : ℕ) :
    posCV r v t C0 h g K (E : ℤ) n m =
      coeff E (hSeries h * ((PowerSeries.X : PowerSeries F) ^ t - chS r C0 (cutW r v g n) K) *
        ((PowerSeries.X : PowerSeries F) ^ t - chS r C0 (cutW r v g m) K)) := by
  rw [coeff_pos_expand]
  have fA : ∀ n' : ℕ, (∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * n' + v then
      g c l * Hl h ((E : ℤ) - t - c - l * r) else 0) =
      ∑ c ∈ C0, ∑ l ∈ range K, cutW r v g n' c l * Hl h ((E : ℤ) - t - c - l * r) := by
    intro n'
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hc : (c : ℤ) + l * r ≤ (r : ℤ) * n' + v
    · simp only [cutW, if_pos hc]
    · simp only [cutW, if_neg hc, zero_mul]
  have fL : (∑ c ∈ C0, ∑ l ∈ range K, ∑ c' ∈ C0, ∑ l' ∈ range K,
      if (c : ℤ) + l * r ≤ (r : ℤ) * n + v ∧ (c' : ℤ) + l' * r ≤ (r : ℤ) * m + v then
        g c l * g c' l' * Hl h ((E : ℤ) - (c + l * r) - (c' + l' * r)) else 0) =
      ∑ c' ∈ C0, ∑ l' ∈ range K, cutW r v g m c' l' * ∑ c ∈ C0, ∑ l ∈ range K,
        cutW r v g n c l * Hl h ((E : ℤ) - (c' + l' * r) - (c + l * r)) := by
    rw [sum_swap4 (f := fun (c l c' l' : ℕ) => if (c : ℤ) + l * r ≤ (r : ℤ) * n + v ∧
        (c' : ℤ) + l' * r ≤ (r : ℤ) * m + v then
        g c l * g c' l' * Hl h ((E : ℤ) - (c + l * r) - (c' + l' * r)) else 0)]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hm : (c' : ℤ) + l' * r ≤ (r : ℤ) * m + v <;>
      by_cases hn : (c : ℤ) + l * r ≤ (r : ℤ) * n + v <;>
      simp only [cutW, hm, hn, and_self, and_true, and_false, if_true, if_false, zero_mul,
        mul_zero, not_false_eq_true]
    rw [show (E : ℤ) - (c' + l' * r) - (c + l * r) = (E : ℤ) - (c + l * r) - (c' + l' * r) by ring]
    ring
  unfold posCV
  rw [fA n, fA m, fL]

theorem qSz_neg {r : ℕ} {B0 : Finset ℕ} {q : ℕ → ℕ → F} {e : ℤ} (he : e < 0) :
    qSz r B0 q e = 0 := by
  unfold qSz
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [if_neg]
  rintro ⟨-, h0, -⟩
  have : (0 : ℤ) ≤ d := by positivity
  omega

theorem cutW_eq_inP {r v : ℕ} {C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) (hv : v < r) (hvC : v ∉ C0)
    (g : ℕ → ℕ → F) (n : ℕ) {c : ℕ} (hc : c ∈ C0) (l : ℕ) :
    cutW r v g n c l = inP (S := F) v n c l * g c l := by
  have hcr := hC c hc
  have hcv : c ≠ v := fun h => hvC (h ▸ hc)
  unfold cutW inP
  by_cases hl : l < n ∨ (l = n ∧ c < v)
  · rw [if_pos hl, one_mul, if_pos]
    rcases hl with hl | ⟨rfl, hcv'⟩
    · have : (l + 1) * r ≤ n * r := Nat.mul_le_mul_right r hl
      have h2 : ((l + 1) * r : ℕ) ≤ n * r := this
      have : (c : ℤ) + l * r < n * r := by
        have : ((l + 1) * r : ℤ) ≤ n * r := by exact_mod_cast h2
        push_cast at this
        have : (c : ℤ) < r := by exact_mod_cast hcr
        nlinarith
      have : (0 : ℤ) ≤ v := by positivity
      nlinarith
    · have : (c : ℤ) < v := by exact_mod_cast hcv'
      nlinarith
  · rw [if_neg hl, zero_mul, if_neg]
    push_neg at hl ⊢
    by_cases hln : l ≤ n
    · have : l = n := by omega
      have hcv2 : v < c := by
        have := hl.2 (by omega); omega
      subst this
      have : (v : ℤ) < c := by exact_mod_cast hcv2
      nlinarith
    · have : (n + 1) * r ≤ l * r := Nat.mul_le_mul_right r (by omega)
      have : ((n + 1) * r : ℤ) ≤ l * r := by exact_mod_cast this
      push_cast at this
      have : (v : ℤ) < r := by exact_mod_cast hv
      have : (0 : ℤ) ≤ c := by positivity
      nlinarith

theorem coeff_HPf (r t : ℕ) (C0 : Finset ℕ) (h : ℕ → F) (g : ℕ → ℕ → F) (K k : ℕ) :
    coeff k (hSeries h * ((PowerSeries.X : PowerSeries F) ^ t - chS r C0 g K)) =
      posZ r t C0 h g K (k : ℤ) := by
  rw [mul_sub, map_sub, coeff_H_Xt, coeff_H_chS]
  rfl

theorem X_dvd_chS_sub {r v : ℕ} {C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) (hv : v < r) (hvC : v ∉ C0)
    (g : ℕ → ℕ → F) (n K : ℕ) :
    (PowerSeries.X : PowerSeries F) ^ (n * r + v + 1) ∣
      chS r C0 g K - chS r C0 (cutW r v g n) K := by
  have : chS r C0 g K - chS r C0 (cutW r v g n) K =
      ∑ c ∈ C0, ∑ l ∈ range K, PowerSeries.C (g c l - cutW r v g n c l) *
        (PowerSeries.X : PowerSeries F) ^ (c + l * r) := by
    unfold chS
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sub, sub_mul]
  rw [this]
  refine Finset.dvd_sum fun c hc => Finset.dvd_sum fun l _ => ?_
  by_cases hcut : (c : ℤ) + l * r ≤ (r : ℤ) * n + v
  · have : g c l - cutW r v g n c l = 0 := by simp [cutW, hcut]
    rw [this, map_zero, zero_mul]
    exact dvd_zero _
  · refine Dvd.dvd.mul_left ?_ _
    refine pow_dvd_pow _ ?_
    have : (n * r + v + 1 : ℤ) ≤ c + l * r := by push_neg at hcut; nlinarith
    have : n * r + v + 1 ≤ c + l * r := by exact_mod_cast this
    exact this

/-- **`[z^E] H P_n P_m = [z^E] Q (P_n + P_m - P)`**, `E = (n + m) r + τ`, `τ < v`: `posCV` is the
kernel `C_{nm}` of `PosKernel`, when `H P = Q` to degree `E`. -/
theorem posCV_eq_kerCP {r v t : ℕ} {τ : ℤ} (hr : 0 < r) (hv : v < r) (hτ : τ < v)
    {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) (hvC : v ∉ C0) {h : ℕ → F} {g q : ℕ → ℕ → F}
    {K n m : ℕ} (hK : n + m + 2 ≤ K) (hE : 0 ≤ ((n + m : ℕ) : ℤ) * r + τ)
    (hchart : ∀ N : ℕ, (N : ℤ) ≤ ((n + m : ℕ) : ℤ) * r + τ →
      posZ r t C0 h g K (N : ℤ) = qSz r B0 q (N : ℤ)) :
    posCV r v t C0 h g K (((n + m : ℕ) : ℤ) * r + τ) n m = kerCP r v t τ B0 C0 q g n m := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℕ, (E0 : ℤ) = ((n + m : ℕ) : ℤ) * r + τ := ⟨_, Int.toNat_of_nonneg hE⟩
  rw [← hE0, posCV_eq_coeff]
  set Pf : PowerSeries F := (PowerSeries.X : PowerSeries F) ^ t - chS r C0 g K with hPf
  set Pn : PowerSeries F := (PowerSeries.X : PowerSeries F) ^ t - chS r C0 (cutW r v g n) K
    with hPn
  set Pm : PowerSeries F := (PowerSeries.X : PowerSeries F) ^ t - chS r C0 (cutW r v g m) K
    with hPm
  have key : hSeries h * Pn * Pm = hSeries h * Pf * (Pn + Pm - Pf) +
      hSeries h * ((Pn - Pf) * (Pm - Pf)) := by ring
  have hEnm : E0 < (n + m) * r + 2 * v + 2 := by
    have : (E0 : ℤ) < ((n + m) * r + 2 * v + 2 : ℕ) := by
      push_cast; rw [hE0]; push_cast; have : (0 : ℤ) ≤ v := by positivity
      omega
    exact_mod_cast this
  have htail : coeff E0 (hSeries h * ((Pn - Pf) * (Pm - Pf))) = 0 := by
    have h1 := X_dvd_chS_sub hC hv hvC g n K (r := r)
    have h2 := X_dvd_chS_sub hC hv hvC g m K (r := r)
    have e1 : Pn - Pf = chS r C0 g K - chS r C0 (cutW r v g n) K := by rw [hPn, hPf]; ring
    have e2 : Pm - Pf = chS r C0 g K - chS r C0 (cutW r v g m) K := by rw [hPm, hPf]; ring
    rw [e1, e2]
    have h3 := mul_dvd_mul h1 h2
    rw [← pow_add] at h3
    have h4 := Dvd.dvd.mul_left h3 (hSeries h)
    rw [PowerSeries.X_pow_dvd_iff] at h4
    exact h4 E0 (by
      have : n * r + v + 1 + (m * r + v + 1) = (n + m) * r + 2 * v + 2 := by ring
      omega)
  rw [key, map_add, htail, add_zero]
  -- the main term
  have hW : Pn + Pm - Pf = (PowerSeries.X : PowerSeries F) ^ t -
      chS r C0 (fun c l => cutW r v g n c l + cutW r v g m c l - g c l) K := by
    rw [hPn, hPm, hPf]; unfold chS
    simp only [map_sub, map_add, add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hW, mul_sub, map_sub, coeff_mul_X_pow', coeff_mul_chS]
  unfold kerCP
  have hHP : ∀ k : ℕ, k ≤ E0 → coeff k (hSeries h * Pf) = qSz r B0 q (k : ℤ) := by
    intro k hk
    rw [hPf, coeff_HPf]
    exact hchart k (by rw [← hE0]; exact_mod_cast hk)
  congr 1
  · by_cases hte : t ≤ E0
    · rw [if_pos hte, hHP _ (by omega)]
      congr 1; rw [← hE0]; push_cast [Nat.cast_sub hte]; ring
    · rw [if_neg hte, qSz_neg]
      rw [← hE0]; omega
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hcr := hC c hc
    rw [sum_range_eq_of_vanish (n := K) (d := n + m + 2) _ hK (by
      intro l hl
      rw [if_neg]
      have h1 : (n + m + 2) * r ≤ l * r := Nat.mul_le_mul_right r hl
      have h2 : ((n + m + 2) * r : ℤ) ≤ l * r := by exact_mod_cast h1
      have h3 : (0 : ℤ) ≤ c := by positivity
      have h4 : ¬ (c + l * r ≤ E0) := by
        intro hcon
        have : (c : ℤ) + l * r ≤ E0 := by exact_mod_cast hcon
        rw [hE0] at this
        push_cast at this h2
        have : (v : ℤ) < r := by exact_mod_cast hv
        nlinarith
      exact h4)]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [cutW_eq_inP hC hv hvC g n hc, cutW_eq_inP hC hv hvC g m hc]
    by_cases hk : c + l * r ≤ E0
    · rw [if_pos hk, hHP _ (by omega)]
      have : ((E0 - (c + l * r) : ℕ) : ℤ) = ((n + m : ℕ) : ℤ) * r + τ - c - l * r := by
        rw [Nat.cast_sub hk, hE0]; push_cast; ring
      rw [this]; ring
    · rw [if_neg hk, qSz_neg]
      · ring
      · have : (E0 : ℤ) < c + l * r := by exact_mod_cast (by omega : E0 < c + l * r)
        rw [hE0] at this; push_cast at this ⊢; omega

theorem posCV_neg (r v t : ℕ) (C0 : Finset ℕ) (h : ℕ → F) (g : ℕ → ℕ → F) (K : ℕ) {E : ℤ}
    (hE : E < 0) (n m : ℕ) : posCV r v t C0 h g K E n m = 0 := by
  unfold posCV
  have hz : ∀ (c l : ℕ), Hl h (E - t - c - l * r) = 0 := fun c l => by
    refine Hl_neg h ?_
    have : (0 : ℤ) ≤ t := by positivity
    have : (0 : ℤ) ≤ c := by positivity
    have : (0 : ℤ) ≤ (l : ℤ) * r := by positivity
    omega
  rw [Hl_neg h (by have : (0 : ℤ) ≤ t := by positivity
                   omega)]
  simp only [hz, mul_zero, ite_self, Finset.sum_const_zero, zero_sub, sub_zero, add_zero, neg_zero]
  have : ∀ (c l c' l' : ℕ), Hl h (E - (c + l * r) - (c' + l' * r)) = 0 := fun c l c' l' => by
    refine Hl_neg h ?_
    have : (0 : ℤ) ≤ c := by positivity
    have : (0 : ℤ) ≤ (l : ℤ) * r := by positivity
    have : (0 : ℤ) ≤ c' := by positivity
    have : (0 : ℤ) ≤ (l' : ℤ) * r := by positivity
    omega
  simp [this]

theorem kerCP_neg {r v t : ℕ} {τ : ℤ} {B0 C0 : Finset ℕ} {q g : ℕ → ℕ → F} {n m : ℕ}
    (hE : ((n + m : ℕ) : ℤ) * r + τ < 0) : kerCP r v t τ B0 C0 q g n m = 0 := by
  unfold kerCP
  rw [qSz_neg (by have : (0 : ℤ) ≤ t := by positivity
                  omega)]
  simp only [zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun l _ => ?_
  rw [qSz_neg (by
    have : (0 : ℤ) ≤ c := by positivity
    have : (0 : ℤ) ≤ (l : ℤ) * r := by positivity
    omega), mul_zero]

end posCoeff

end SkewRibbonRecognition
