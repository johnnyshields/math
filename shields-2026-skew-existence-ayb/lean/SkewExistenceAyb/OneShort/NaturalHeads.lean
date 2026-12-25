/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Later
import SkewExistenceAyb.Coefficient.Gauss
import SkewExistenceAyb.Signal2.Units
import SkewExistenceAyb.Prefix.Inputs

/-!
# Two actual activations

`shields-2026-skew-existence-ayb.tex`, `subsec:natural-heads`, at `H = N - m < l`.

* `carrier_leading_only`: the normalized carrier through total `N` is its leading layer.
* `three_periods`: an interior active position gives `2 Q + 3 p ≤ m`.
* `head_power_trivial`: two heads whose signals are distinct positive powers of one series force
  the series to be `1`.

The construction of the two heads and of their signals from the board is not formalized here.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Signal2 SkewGluing SkewRestorationClock SkewRestorationClock.Words Function
open PowerSeries (coeff)

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N} {W : ℤ → HField}
  {φ : PowerSeries HField}

/-- **The carrier consists of its leading layer** (`subsec:natural-heads`): for `H < l`, the
normalized entry at total at most `N` is the leading entry on the total `m` and zero off it. -/
theorem carrier_leading_only (data : Entry h m n Q t D q₀) (L : LeadingData h m n p l W)
    (G : Gridded h m n l D q₀ l φ) (narrow : N - m < l) {i j : ℕ} (tot : i + j ≤ N) :
    substXY φ (ent h.xM) i j = if i + j = m then ent h.xM i j else 0 := by
  have mN : m ≤ N := data.mN
  have low : ∀ a b, a ≤ i → b ≤ j → a + b < m → ent h.xM a b = 0 := fun a b _ _ c =>
    data.vX a b (by omega) (by omega) c
  split_ifs with e
  · have pow : ∀ k, powC φ k k = 1 := powC_self G.zero G.one
    rw [substXY, Finset.sum_eq_single i, Finset.sum_eq_single j, pow, pow, one_mul, one_mul]
    · intro b hb ne
      have := Finset.mem_range.1 hb
      rw [low i b le_rfl (by omega) (by omega), mul_zero]
    · exact fun c => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) c
    · intro a ha ne
      have := Finset.mem_range.1 ha
      refine Finset.sum_eq_zero fun b hb => ?_
      have := Finset.mem_range.1 hb
      rw [low a b (by omega) (by omega) (by omega), mul_zero]
    · exact fun c => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) c
  · rcases lt_or_gt_of_ne e with lt | gt
    · refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have := Finset.mem_range.1 ha
      have := Finset.mem_range.1 hb
      rw [low a b (by omega) (by omega) (by omega), mul_zero]
    · by_contra c
      obtain ⟨li, lj⟩ := G.grid i j tot c
      have lm : l ∣ m := L.l_dvd.trans L.p_dvd
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.dvd_add li lj) lm)
      omega

/-- **An interior reflected pair** (`subsec:natural-heads`): with an active position strictly
between `Q` and `m - Q`, `2 Q + 3 p ≤ m`, hence `5 p ≤ m`. -/
theorem three_periods (data : Entry h m n Q t D q₀) (L : LeadingData h m n p l W) {i : ℕ}
    (lo : Q < i) (hi : i < m - Q) (active : ent h.xM i (m - i) ≠ 0) :
    2 * Q + 3 * p ≤ m ∧ 5 * p ≤ m := by
  have hQm : 2 * Q + 1 ≤ m := data.double
  have mem : ∀ a : ℕ, a ≤ m → ent h.xM a (m - a) ≠ 0 → p ∣ a := by
    intro a am ne
    have s : (a : ℤ) ∈ support (intList (diagList (ent h.xM) m)) := by
      rw [mem_support, intList, ite_eq_left (Int.natCast_nonneg a), Int.toNat_natCast, diagList,
        ite_eq_left am]
      exact ne
    have := AddSubgroup.subset_closure s
    rw [L.gen, SetLike.mem_coe, Int.mem_zmultiples_iff] at this
    exact_mod_cast this
  have mirror : ∀ a, a ≤ m → ent h.xM a (m - a) ≠ 0 → ent h.xM (m - a) (m - (m - a)) ≠ 0 := by
    intro a am ne
    rw [show m - (m - a) = a by omega, h.ent_skew]
    exact neg_ne_zero.mpr ne
  have pQ : p ∣ Q := mem Q (by omega) data.activeX
  have Q0 : 0 < Q := by
    have := data.lag_pos
    have := data.lag_le
    omega
  have pQle : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have pi : p ∣ i := mem i (by omega) active
  have pmi : p ∣ m - i := mem (m - i) (by omega) (mirror i (by omega) active)
  have half : 2 * i ≠ m := fun c => by
    have e : m - i = i := by omega
    rw [e] at active
    have s := h.ent_skew i i
    have two : (2 : HField) * ent h.xM i i = 0 := by linear_combination s
    exact active ((mul_eq_zero.1 two).resolve_left two_ne_zero)
  have gap : ∀ a b, Q < a → a < b → p ∣ a → p ∣ b → a + b = m → 2 * Q + 3 * p ≤ m := by
    intro a b Qa ab pa pb e
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub pa pQ)
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub pb pa)
    omega
  have three : 2 * Q + 3 * p ≤ m := by
    rcases lt_or_gt_of_ne half with c | c
    · exact gap i (m - i) lo (by omega) pi pmi (by omega)
    · exact gap (m - i) i (by omega) (by omega) pmi pi (by omega)
  exact ⟨three, by omega⟩

/-- The coefficients of `T ^ j` through the first positive order `s` of `T - 1`. -/
private theorem one_add_pow (E : PowerSeries HField) (j : ℕ) :
    ∃ R, (1 + E) ^ j = 1 + (j : PowerSeries HField) * E + E ^ 2 * R := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨R, e⟩ := ih
    refine ⟨(j : PowerSeries HField) + R * (1 + E), ?_⟩
    rw [pow_succ, e]
    push_cast
    ring

/-- The first difference of two connected words, of any spans, at a date below both, is a unit
at every prime (`lem:first-coefficient` after padding both words to one span). -/
theorem gaussUnit_first_difference_of_lt {A C : Diagram} (hA : IsConnectedSkew A)
    (hC : IsConnectedSkew C) {s : ℕ} (sA : s < span A) (sC : s < span C)
    (low : ∀ i < s, uA hA i = uA hC i) (ne : uA hA s ≠ uA hC s) :
    GaussUnit (uA hC s - uA hA s) := by
  have pA := SkewRestorationClock.Words.span_pos hA
  have pC := SkewRestorationClock.Words.span_pos hC
  obtain ⟨J, hJ, Js, Ju⟩ := exists_pad hA (L := span A + span C) (by omega)
  obtain ⟨K, hK, Ks, Ku⟩ := exists_pad hC (L := span A + span C) (by omega)
  have low' : ∀ i < s, uA hJ i = uA hK i := fun i hi => by
    rw [Ju i (by omega), Ku i (by omega), low i hi]
  have ne' : uA hJ s ≠ uA hK s := by rwa [Ju s sA, Ku s sC]
  have := gaussUnit_first_difference hJ hK (Js.trans Ks.symm) low' ne'
  rwa [Ju s sA, Ku s sC] at this

/-- **The two powers** (`subsec:natural-heads`, after `eq:head-power`): let `F` have input `U`
through `t`, and two connected words have inputs `T^j U` and `T^k U` through `t`, with `j`, `k`
distinct positive and `T(0) = U(0) = 1`.  Then `T = 1` through `t`. -/
theorem head_power_trivial {F G₁ G₂ : Diagram} (hF : IsConnectedSkew F)
    (hG₁ : IsConnectedSkew G₁) (hG₂ : IsConnectedSkew G₂) (T U : PowerSeries HField)
    (T0 : coeff 0 T = 1) (U0 : coeff 0 U = 1) {j k t : ℕ} (j0 : 0 < j) (k0 : 0 < k)
    (jk : j ≠ k) (sF : t < span F) (s₁ : t < span G₁) (s₂ : t < span G₂)
    (first : ∀ i ≤ t, uA hF i = coeff i U)
    (power₁ : ∀ i ≤ t, uA hG₁ i = coeff i (T ^ j * U))
    (power₂ : ∀ i ≤ t, uA hG₂ i = coeff i (T ^ k * U)) :
    ∀ s, 0 < s → s ≤ t → coeff s T = 0 := by
  classical
  intro s0 s0pos s0t
  by_contra ne0
  have ex : ∃ s, 0 < s ∧ coeff s T ≠ 0 := ⟨s0, s0pos, ne0⟩
  set s := Nat.find ex with hs
  obtain ⟨spos, sne⟩ := Nat.find_spec ex
  have st : s ≤ t := (Nat.find_min' ex ⟨s0pos, ne0⟩).trans s0t
  have order : PowerSeries.X ^ s ∣ T - 1 := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, PowerSeries.coeff_one]
    split_ifs with c
    · rw [c, T0, sub_self]
    · have := Nat.find_min ex hi
      push Not at this
      rw [this (by omega), sub_zero]
  obtain ⟨R, hR⟩ := order
  have R0 : coeff 0 R = coeff s T := by
    have := congrArg (coeff s) hR
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at this
    exact this.symm
  -- the first coefficients of the two inputs
  have expand : ∀ (a i : ℕ), i ≤ s →
      coeff i (T ^ a * U) = coeff i U + if i = s then (a : HField) * coeff s T else 0 := by
    intro a i hi
    obtain ⟨S, e⟩ := one_add_pow (PowerSeries.X ^ s * R) a
    have T1 : T = 1 + PowerSeries.X ^ s * R := by rw [← hR]; ring
    have : T ^ a * U = U + PowerSeries.X ^ s * ((a : PowerSeries HField) * R * U)
        + PowerSeries.X ^ (2 * s) * (R ^ 2 * S * U) := by
      conv_lhs => rw [T1, e]
      rw [two_mul, pow_add]
      ring
    rw [this, map_add, map_add, PowerSeries.coeff_X_pow_mul' _ (2 * s),
      ite_eq_right (show ¬2 * s ≤ i by omega), add_zero, PowerSeries.coeff_X_pow_mul']
    congr 1
    by_cases c : i = s
    · rw [ite_eq_left c, ite_eq_left (by omega), show i - s = 0 by omega,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_natCast,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply R,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply U, R0, U0, mul_one]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  have unit : ∀ {C : Diagram} (hC : IsConnectedSkew C), t < span C → ∀ a : ℕ, 0 < a →
      (∀ i ≤ t, uA hC i = coeff i (T ^ a * U)) → GaussUnit ((a : HField) * coeff s T) := by
    intro C hC sC a a0 pC
    have low : ∀ i < s, uA hF i = uA hC i := fun i hi => by
      rw [first i (by omega), pC i (by omega), expand a i hi.le, ite_eq_right (by omega), add_zero]
    have diff : uA hC s - uA hF s = (a : HField) * coeff s T := by
      rw [first s st, pC s st, expand a s le_rfl, ite_eq_left rfl, add_sub_cancel_left]
    have ne : uA hF s ≠ uA hC s := fun c => by
      rw [c, sub_self] at diff
      exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) sne diff.symm
    exact diff ▸ gaussUnit_first_difference_of_lt hF hC (by omega) (by omega) low ne
  have u₁ := unit hG₁ s₁ j j0 power₁
  have u₂ := unit hG₂ s₂ k k0 power₂
  have := eq_zero_of_weights (fun _ => u₁) (fun _ => u₂) k0 j0 jk.symm (by ring)
  exact mul_ne_zero (Nat.cast_ne_zero.2 j0.ne') sne this.1

/-- The hypotheses of `head_power_trivial` hold at `T = 1` on any connected word. -/
theorem head_power_trivial_witness {A : Diagram} (hA : IsConnectedSkew A) (a t : ℕ) :
    ∀ i ≤ t, uA hA i = coeff i ((1 : PowerSeries HField) ^ a * uS hA) := fun i _ => by
  rw [one_pow, one_mul, uS, PowerSeries.coeff_mk]

end SkewExistenceAyb.OneShort
