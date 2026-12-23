-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/TwoKindCrossing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/TwoKindCrossing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/TwoKindCrossing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedPulseEntry
import SkewRibbonRecognition.Comparison.DenWaves

/-!
# The two-wave live crossing for numerator and denominator pulses

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, the two-wave equation
`ph:two`): "The second equation contains both pulse assignments and the variation of the inverse
against the old crossing.  The high variation is exactly `u^{M-b}` times the complete fine
variation, by `dD⁻¹ = -D⁻¹ (dD) D⁻¹`."

A pulse has a kind `κ`: `true` for a numerator pulse `∂P = z^e`, `false` for a denominator pulse
`∂G = z^e`.  Its response is `F_{P_i} = Λ_{i - δ}` or `F_{G_j} = Θ_{j - δ}` (`kindF`).  Either kind
moves the response series `H = P G⁻¹` by `u`-shift of a fixed series (`serDer_kind`): `z^e G⁻¹` for
a numerator pulse and `-z^e H G⁻¹` for a denominator pulse; so a high wave of cutoff `b` moves the
left record and the residual `Θ` by exactly `u^{M - b}` times the fine variation at the same input
(`serDer_leftRecord_wave`, `serDer_thetaSeries_wave`).

* `numer_piece`: a numerator pulse meets its fixed row, read against the variation of the row
  record under the other pulse: the fine variation of `F_{n, P_i}`.
* `den_piece`: an omitted denominator column, read against the variation of the residual under the
  other pulse: the fine variation of `F_{n, G_j}`.
* `actual_pulse_crossing_two_kind`: the two-wave live crossing for any two pulse kinds,
  `ev ∂' ∂ (W K_Q U)_{j,k} = -([a ≤ k] ∂₀' F_{n, i} + [a' ≤ k] ∂₀ F_{n, i'})`,
  `n = j - k + a + a' - M`.
* `actual_keyed_two_wave_kind`: the keyed two-wave current for any two pulse kinds.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Series

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- A derivation shifting a series onto a fixed series shifts its alphabet. -/
theorem der_alphabet_of_serDer (d : Derivation ℚ K K) (H S : K⟦X⟧) (e : ℕ)
    (h : serDer d H = X ^ e * S) (m : ℤ) : d (alphabet H m) = alphabet S (m - e) := by
  unfold alphabet
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm, ← coeff_serDer, h, coeff_X_pow_mul']
    by_cases he : e ≤ m.toNat
    · rw [ite_eq_left he, ite_eq_left (by omega), show (m - e).toNat = m.toNat - e by omega]
    · rw [ite_eq_right he, ite_eq_right (by omega)]
  · rw [ite_eq_right hm, ite_eq_right (by omega), map_zero]

/-- The variation of `G⁻¹` under a denominator pulse. -/
theorem serDer_inv_den (d : Derivation ℚ K K) (G Ginv : K⟦X⟧) (e : ℕ) (hGinv : Ginv * G = 1)
    (hG : ∀ m, d (coeff m G) = if m = e then 1 else 0) :
    serDer d Ginv = -(X ^ e * (Ginv * Ginv)) := by
  have hsG : serDer d G = X ^ e := by ext n; rw [coeff_serDer, hG, coeff_X_pow]
  have h1 : serDer d (Ginv * G) = 0 := by rw [hGinv, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hsG, smul_eq_mul, smul_eq_mul] at h1
  calc serDer d Ginv = (Ginv * G) * serDer d Ginv := by rw [hGinv, one_mul]
    _ = Ginv * (G * serDer d Ginv) := by ring
    _ = Ginv * (-(Ginv * X ^ e)) := by rw [eq_neg_of_add_eq_zero_right h1]
    _ = _ := by ring

/-- The fixed series a pulse of kind `κ` shifts `H = P G⁻¹` onto: `G⁻¹` for a numerator pulse and
`-H G⁻¹` for a denominator pulse. -/
noncomputable def kindS (κ : Bool) (P Ginv : K⟦X⟧) : K⟦X⟧ :=
  if κ then Ginv else -(P * Ginv * Ginv)

/-- **A pulse of either kind shifts the response series.** -/
theorem serDer_kind (d : Derivation ℚ K K) (κ : Bool) (P G Ginv : K⟦X⟧) (e : ℕ)
    (hGinv : Ginv * G = 1)
    (hP : ∀ m, d (coeff m P) = if m = e then (if κ then 1 else 0) else 0)
    (hG : ∀ m, d (coeff m G) = if m = e then (if κ then 0 else 1) else 0) :
    serDer d (P * Ginv) = X ^ e * kindS κ P Ginv := by
  cases κ
  · have hsP : serDer d P = 0 := by ext m'; simp [hP]
    have hG' : ∀ m, d (coeff m G) = if m = e then 1 else 0 := fun m => by simpa using hG m
    rw [Derivation.leibniz, serDer_inv_den d G Ginv e hGinv hG', hsP, smul_zero, add_zero,
      smul_eq_mul, kindS]
    simp only [Bool.false_eq_true, ite_false]
    ring
  · have hG' : ∀ m, d (coeff m G) = 0 := fun m => by simp [hG]
    have hsG : serDer d G = 0 := by ext m'; simp [hG']
    have hGi := serDer_inv_of_serDer_eq_zero d G Ginv hGinv hsG
    have hsP : serDer d P = X ^ e := by ext n; rw [coeff_serDer, hP, coeff_X_pow]; simp
    rw [Derivation.leibniz, hGi, hsP, smul_zero, zero_add, smul_eq_mul, mul_comm, kindS]
    simp

theorem der_coeffZ (d : Derivation ℚ K K) (n : ℤ) (f : K⟦X⟧) :
    d (coeffZ n f) = coeffZ n (serDer d f) := by
  unfold coeffZ; split_ifs
  · exact map_zero d
  · rw [coeff_serDer]

theorem coeffZ_X_pow_mul_nat {R : Type*} [CommRing R] (q : ℕ) (n : ℤ) (f : R⟦X⟧) :
    coeffZ n (X ^ q * f) = coeffZ (n - q) f := by
  have h := coeffZ_X_pow_mul (q : ℤ) (by omega) n f
  rw [Int.toNat_natCast] at h
  rw [h]
  unfold coeffZ
  by_cases hq : (q : ℤ) ≤ n
  · rw [ite_eq_left hq, ite_eq_right (by omega)]
  · rw [ite_eq_right hq, ite_eq_left (by omega)]

variable {k : ℕ}

/-- **The high wave moves the residual by `u^c` times the fine variation.** -/
theorem serDer_thetaSeries_wave (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i s : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r) (hsC : ∀ c', s - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (x : ℤ) (hx1 : s - x - i < r)
    (hx2 : ∀ b, B₀ b - x - i < r) :
    serDer d (thetaSeries h r s B₀ C₀ x) = X ^ c * serDer d₀ (thetaSeries h r s B₀ C₀ x) := by
  have hR : ∀ y, y - i < r → serDer d (respSeries h r y) = X ^ c * serDer d₀ (respSeries h r y) :=
    fun y hy => by
      rw [serDer_respSeries_pulse d h g r c i hg hd y hy,
        serDer_respSeries_pulse d₀ h g r 0 i hg (fun m => by rw [hd₀]; simp) y hy, pow_zero,
        one_mul]
  have hR' : ∀ b, serDer d (respSeries h r (B₀ b - x))
      = X ^ c * serDer d₀ (respSeries h r (B₀ b - x)) := fun b => hR _ (hx2 b)
  have hL : ∀ b, serDer d (leftRecord h r s B₀ C₀ b)
      = X ^ c * serDer d₀ (leftRecord h r s B₀ C₀ b) := fun b => by
    have := congrFun (serDer_leftRecord_wave d d₀ h g r c i s hg hd hd₀ B₀ C₀ hBC hsC hD) b
    simpa using this
  unfold thetaSeries
  simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, hR _ hx1, hR', hL, mul_sub,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The high-wave variation of a row-record entry, read through the fine variation, for any
shifted alphabet. -/
theorem der_rowRecord_entry_gen (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c i : ℕ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i)) (s : ℕ) (B₀ C₀ : Fin k → ℕ) (hB : ∀ b, B₀ b < r)
    (hsr : s < r)
    (hDu : IsUnit (fixedBlock h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det) (b : Fin k)
    (n₀ J : ℕ) :
    d (if n₀ ≤ J then coeff (J - n₀) (leftRecord h r s
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) b) else 0)
      = if n₀ + c ≤ J then d₀ (coeff (J - n₀ - c) (leftRecord h r s
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) b)) else 0 := by
  by_cases h1 : n₀ ≤ J
  · rw [ite_eq_left h1, coeff_serDer_leftRecord_wave d d₀ _ _ r c i s hg hd hd₀ _ _
      (fun b c' => by have := hB b; omega) (fun c' => by omega) hDu]
    by_cases h2 : c ≤ J - n₀
    · rw [ite_eq_left h2, ite_eq_left (by omega), Nat.sub_sub]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_right (by omega), map_zero]

end Series

section Side

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}

/-- One numerator side of the two-wave crossing for any shifted alphabet. -/
theorem wave_side_gen (ev : Kc →+* K) (dd dd₀ : Derivation ℚ Kc Kc) (h g : ℤ → Kc)
    (M r s : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hsr : s < r)
    (hBinj : Function.Injective B₀) (hsB : ∀ b, B₀ b ≠ s) (jxj kk : ℕ) (δ : ℤ)
    (a i a' i' : ℕ) (hi0 : 0 ≤ (i : ℤ) - δ) (hg : ∀ m, m < 0 → g m = 0)
    (hd : ∀ m, dd (h m) = g (m - (((M - a' : ℕ) : ℤ) * r + i')))
    (hd₀ : ∀ m, dd₀ (h m) = g (m - i'))
    (hDu : IsUnit (fixedBlock h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det) (n : ℤ)
    (hn : n = (jxj : ℤ) + a + a' - M - kk) (ha'M : a' ≤ M) :
    (if a ≤ kk then ∑ b, if (B₀ b : ℤ) = ((i : ℤ) - δ) % r then
        ev (dd (if (((i : ℤ) - δ) / r + kk - a).toNat ≤ jxj then
          coeff (jxj - (((i : ℤ) - δ) / r + kk - a).toNat) (leftRecord h r s
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) b) else 0)) else 0 else 0)
      = if a ≤ kk then ev (coeffZ n (serDer dd₀ (ordinaryFP h r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i))) else 0 := by
  classical
  by_cases hak : a ≤ kk
  swap
  · rw [ite_eq_right hak, ite_eq_right hak]
  rw [ite_eq_left hak, ite_eq_left hak]
  have hr : (0 : ℤ) < r := by omega
  have hrec := fun (n₀ : ℕ) (b : Fin k') =>
    der_rowRecord_entry_gen dd dd₀ h g r (M - a') i' hg hd hd₀ s B₀ C₀ hB hsr hDu b n₀ jxj
  simp only [hrec]
  set L := leftRecord h r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  set z : ℤ := (i : ℤ) - δ
  set q := z / r
  set β := z % r
  have hq0 : 0 ≤ q := Int.ediv_nonneg hi0 (by omega)
  have hFP : ordinaryFP h r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i
      = X ^ q.toNat * lambdaBase h r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β := by
    rw [ordinaryFP, lambdaSeries, ite_eq_right (by omega)]
  rw [hFP, serDer_X_pow_mul, coeffZ_X_pow_mul q hq0]
  by_cases hβs : β = s
  · have hlb : lambdaBase h r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β = -1 := by
      simp only [lambdaBase, ite_eq_left hβs]
    rw [hlb, map_neg, Derivation.map_one_eq_zero, neg_zero, map_zero, ite_self, map_zero]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => hsB b (by omega)
  have hlb : lambdaBase h r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β
      = ∑ b, if (B₀ b : ℤ) = β then L b else 0 := by
    simp only [lambdaBase, ite_eq_right hβs]
    exact rowRecordAt_eq_sum _ r s _ _ (fun x y h => hBinj (by exact_mod_cast h)) β
  rw [hlb]
  by_cases hqn : q ≤ n
  · rw [ite_eq_left hqn, map_sum (serDer dd₀), map_sum (coeff _), map_sum ev]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (B₀ b : ℤ) = β
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left (by omega), coeff_serDer]
      rw [show jxj - (q + kk - a).toNat - (M - a') = (n - q).toNat by omega]
    · rw [ite_eq_right hb, ite_eq_right hb, map_zero, map_zero, map_zero]
  · rw [ite_eq_right hqn, map_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (B₀ b : ℤ) = β
    · rw [ite_eq_left hb, ite_eq_right (by omega), map_zero]
    · rw [ite_eq_right hb]

end Side

section Actual

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*} [Fintype m] [DecidableEq m]

/-- The response to an input of kind `κ`: `F_{P_i} = Λ_{i - δ}` or `F_{G_j} = Θ_{j - δ}`. -/
noncomputable def kindF {R : Type*} [CommRing R] (κ : Bool) (h : ℤ → R) (r : ℕ) (s δ : ℤ)
    (B₀ C₀ : Fin k' → ℤ) (i : ℤ) : R⟦X⟧ :=
  if κ then ordinaryFP h r s δ B₀ C₀ i else ordinaryFG h r s δ B₀ C₀ i

/-- The admissibility of an input of kind `κ` on the actual source: a numerator input lies in the
two rows above the shift and is not a wrapped fixed row; a denominator input is an available outside
column above the width whose phase is a native column. -/
def KindInput (κ : Bool) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) (δ : ℤ) (i : ℕ) : Prop :=
  0 ≤ (i : ℤ) - δ ∧
    if κ then (i : ℤ) - δ < 2 * r ∧ ∀ b, (i : ℤ) - δ ≠ r + B₀ b
    else v < i ∧ ∃ c, i = C₀ c ∨ (i = r + C₀ c ∧ C₀ c ≤ v)

omit [DecidableEq m] in
/-- The column of a denominator pulse below its cutoff is a source column. -/
theorem den_col_mem (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (ky : m → ℕ) (k₀ : m) (a jp : ℕ) (haM : a ≤ M) (hk : ¬ a ≤ ky k₀)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v)) :
    ky k₀ * r + ((M - a) * r + jp) ∈ srcCols (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) := by
  rw [mem_srcCols]
  obtain ⟨c, hc | ⟨hc, hcv⟩⟩ := hjc
  · refine ⟨.inr ⟨(⟨ky k₀ + (M - a), by omega⟩, c), Or.inl (by simp; omega)⟩, ?_⟩
    simp only [colVal, Sum.elim_inr]
    rw [hc]; ring
  · refine ⟨.inr ⟨(⟨ky k₀ + (M - a) + 1, by omega⟩, c), ?_⟩, ?_⟩
    · rcases Nat.lt_or_ge (ky k₀ + (M - a) + 1) M with h | h
      · exact Or.inl h
      · exact Or.inr ((hlo c).mpr hcv)
    · simp only [colVal, Sum.elim_inr]
      rw [hc]; ring

omit [DecidableEq m] in
/-- The column of a denominator pulse at or beyond its cutoff is omitted. -/
theorem den_col_not_mem (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hC : ∀ c, C₀ c < r) (ht : t < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ M) (k₀ : m) (a jp : ℕ)
    (haM : a ≤ M) (hjv : v < jp) (hk : a ≤ ky k₀) :
    ky k₀ * r + ((M - a) * r + jp) ∉ srcCols (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) := by
  rw [mem_srcCols]
  have h2 : M * r ≤ ky k₀ * r + (M - a) * r := by
    rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  rintro ⟨z, hz⟩
  rcases z with k | q
  · simp only [colVal, Sum.elim_inl] at hz
    have h1 : ky k * r + r ≤ M * r := by
      have := Nat.mul_le_mul_right r (hky k); rwa [add_mul, one_mul] at this
    omega
  · simp only [colVal, Sum.elim_inr] at hz
    have hc := hC q.1.2
    rcases Nat.lt_or_ge q.1.1.val M with hq | hq
    · have h1 : q.1.1.val * r + r ≤ M * r := by
        have := Nat.mul_le_mul_right r (show q.1.1.val + 1 ≤ M by omega)
        rwa [add_mul, one_mul] at this
      omega
    · have hqM : q.1.1.val = M := by have := q.1.1.isLt; omega
      have hret := q.2
      simp only [Retained, hqM, lt_self_iff_false, false_or] at hret
      have := (hlo q.1.2).mp hret
      rw [hqM] at hz
      omega

/-- **The numerator side.**  A numerator pulse of cutoff `a` at the input `i` meets its fixed row;
read against the variation of the row record under a high wave of cutoff `a'` at the input `i'`,
which moves the alphabet by the shifted series `g`, it gives the fine variation of `F_{n, P_i}`. -/
theorem numer_piece (ev : Kc →+* K) (dd dd₀ : Derivation ℚ Kc Kc) (H : Kc⟦X⟧) (g : ℤ → Kc)
    (M r v s : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M)
    (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M)
    (haM' : a' ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b) (hg : ∀ m, m < 0 → g m = 0)
    (hd : ∀ m, dd (alphabet H m) = g (m - (((M - a' : ℕ) : ℤ) * r + i')))
    (hd₀ : ∀ m, dd₀ (alphabet H m) = g (m - i'))
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (j k₀ : m) :
    ∑ p : FixIdx M v B₀, ev (dd (((Matrix.of fun j (q : FixIdx M v B₀) =>
          hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)) *
        (Matrix.of fun (p q : FixIdx M v B₀) =>
          hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p))
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i) then ev 1 else 0)
      = if a ≤ ky k₀ then ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k₀) (serDer dd₀
          (ordinaryFP (alphabet H) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)))
        else 0 := by
  classical
  have hX : ∀ p : FixIdx M v B₀,
      ((Matrix.of fun j (q : FixIdx M v B₀) => hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2))
        * (Matrix.of fun (p q : FixIdx M v B₀) =>
            hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p
      = if p.1.1.val ≤ jx j then coeff (jx j - p.1.1.val) (leftRecord (alphabet H) r s
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) p.1.2) else 0 := by
    intro p
    have := actual_rowRecord H M r v s B₀ C₀ hB hC hs hvr hlo hDu hD ⟨jx j, by
      have := hjx j; omega⟩ p
    refine Eq.trans rfl (this.trans ?_)
    simp only [Fin.le_def]
  simp only [hX]
  set L := leftRecord (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  have hmul : ∀ (x : Kc) (c : Prop) [Decidable c], ev x * (if c then ev 1 else 0)
      = if c then ev x else 0 := fun x c _ => by split_ifs <;> simp
  simp only [hmul]
  rw [met_row_sum (K := K) M r v B₀ hB hBinj ky hky Q δ hQ a i ha haM hi0 hi2 hwrap k₀
    (fun n b => ev (dd (if n ≤ jx j then coeff (jx j - n) (L b) else 0)))]
  exact wave_side_gen ev dd dd₀ (alphabet H) g M r s B₀ C₀ hB (by omega) hBinj hsB (jx j) (ky k₀) δ
    a i a' i' hi0 hg hd hd₀ hDu _ rfl haM'

/-- **The denominator side.**  A denominator pulse of cutoff `a` at the input `j` lies beyond the
source exactly for `a ≤ k`; read against the variation of the residual of its omitted column under
a high wave of cutoff `a'` at the input `i'`, it gives the fine variation of `F_{n, G_j}`. -/
theorem den_piece (ev : Kc →+* K) (dd dd₀ : Derivation ℚ Kc Kc) (H : Kc⟦X⟧) (g : ℤ → Kc)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (ht : t < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a jp a' i' : ℕ)
    (haM : a ≤ M) (haM' : a' ≤ M) (hj0 : 0 ≤ (jp : ℤ) - δ) (hjv : v < jp)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v)) (hg : ∀ m, m < 0 → g m = 0)
    (hd : ∀ m, dd (alphabet H m) = g (m - (((M - a' : ℕ) : ℤ) * r + i')))
    (hd₀ : ∀ m, dd₀ (alphabet H m) = g (m - i'))
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (j k₀ : m) :
    (if ky k₀ * r + ((M - a) * r + jp) ∈ srcCols (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) then 0 else ev 1 * ev (dd
      (hEntry H (Q + (jx j * r + s)) (ky k₀ * r + ((M - a) * r + jp))
        - ∑ p : FixIdx M v B₀, ((Matrix.of fun j (q : FixIdx M v B₀) =>
            hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)) *
          (Matrix.of fun (p q : FixIdx M v B₀) =>
            hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p
          * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a) * r + jp)))))
      = if a ≤ ky k₀ then ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k₀) (serDer dd₀
          (ordinaryFG (alphabet H) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) jp)))
        else 0 := by
  classical
  by_cases hk : a ≤ ky k₀
  · rw [ite_eq_right_iff.mpr (fun h => absurd h
      (den_col_not_mem M r v t B₀ C₀ hC ht hlo ky hky k₀ a jp haM hjv hk)), ite_eq_left hk,
      map_one, one_mul]
    have key : hEntry H (Q + (jx j * r + s)) (ky k₀ * r + ((M - a) * r + jp))
        - ∑ p : FixIdx M v B₀, ((Matrix.of fun j (q : FixIdx M v B₀) =>
            hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)) *
          (Matrix.of fun (p q : FixIdx M v B₀) =>
            hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p
          * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a) * r + jp))
        = coeffZ ((jx j : ℤ) + a - ky k₀) (ordinaryFG (alphabet H) r s δ (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) jp) :=
      actual_omitted_residual H M r v s B₀ C₀ hB hC hs hvr hlo hDu hD (jx j) (ky k₀) (hjx j) Q δ
        hQ a jp haM hk hj0
    rw [key, der_coeffZ]
    have hth := serDer_thetaSeries_wave dd dd₀ (alphabet H) g r (M - a') (i' : ℤ) (s : ℤ) hg hd
      hd₀ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
      (fun b c' => by have := hB b; omega) (fun c' => by omega) hDu ((jp : ℤ) - δ)
      (by omega) (fun b => by have := hB b; omega)
    unfold ordinaryFG
    rw [hth, coeffZ_X_pow_mul_nat]
    congr 2
    push_cast [show ((M - a' : ℕ) : ℤ) = M - a' by omega]
    ring
  · rw [ite_eq_left (den_col_mem M r v t B₀ C₀ hlo ky k₀ a jp haM hk hjc), ite_eq_right hk]

/-- **The two-wave live crossing for any two pulse kinds on the actual ordinary source.**  At the
base point `ev`, a pulse `∂` of kind `κ` and cutoff `a` at the input `i` and a pulse `∂'` of kind
`κ'` and cutoff `a'` at the input `i'` vary the entry `(j, k₀)` of the compression by
`-([a ≤ k] ∂₀' F_{n, i} + [a' ≤ k] ∂₀ F_{n, i'})`, `n = j - k + a + a' - M`, where `∂₀`, `∂₀'` are
the fine derivations at the inputs `i`, `i'` of the same kinds and `F = kindF`. -/
theorem actual_pulse_crossing_two_kind [Finite m] (ev : Kc →+* K)
    (d d' d₀ d₀' : Derivation ℚ Kc Kc) (κ κ' : Bool)
    (P G Ginv : Kc⟦X⟧) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r)
    (hC : ∀ c, C₀ c < r) (hs : s ≤ v) (hvr : v < r) (ht : t < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (hin : KindInput κ M r v B₀ C₀ δ i) (hin' : KindInput κ' M r v B₀ C₀ δ i')
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then (if κ then 1 else 0) else 0)
    (hG : ∀ n, d (coeff n G) = if n = (M - a) * r + i then (if κ then 0 else 1) else 0)
    (hP' : ∀ n, d' (coeff n P) = if n = (M - a') * r + i' then (if κ' then 1 else 0) else 0)
    (hG' : ∀ n, d' (coeff n G) = if n = (M - a') * r + i' then (if κ' then 0 else 1) else 0)
    (hP₀ : ∀ n, d₀ (coeff n P) = if n = i then (if κ then 1 else 0) else 0)
    (hG₀ : ∀ n, d₀ (coeff n G) = if n = i then (if κ then 0 else 1) else 0)
    (hP₀' : ∀ n, d₀' (coeff n P) = if n = i' then (if κ' then 1 else 0) else 0)
    (hG₀' : ∀ n, d₀' (coeff n G) = if n = i' then (if κ' then 0 else 1) else 0)
    (hGinv : Ginv * G = 1)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) (G * (P * Ginv)) = 0)
    (hY : ∀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det) (j : m) :
    ev (d' (d (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k₀)))
      = -((if a ≤ ky k₀ then
            ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k₀) (serDer d₀' (kindF κ
              (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)))
          else 0)
        + (if a' ≤ ky k₀ then
            ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k₀) (serDer d₀ (kindF κ'
              (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i')))
          else 0)) := by
  classical
  have := Fintype.ofFinite m
  set H := P * Ginv with hH
  have hconst : ∀ (D : Derivation ℚ Kc Kc) (x : Bool) (y z : Kc), D y = 0 → D z = 0 →
      D (if x then y else z) = 0 := fun D x y z hy hz => by cases x <;> simpa
  have hpe := pulse_entry_two_gen ev d d' P G Ginv ((M - a) * r + i) ((M - a) * r + i)
    ((M - a') * r + i') ((M - a') * r + i') (if κ then 1 else 0) (if κ then 0 else 1)
    (if κ' then 1 else 0) (if κ' then 0 else 1) hP hG hP' hG'
    (hconst d' κ 1 0 (Derivation.map_one_eq_zero _) (map_zero _))
    (hconst d' κ 0 1 (map_zero _) (Derivation.map_one_eq_zero _)) hGinv
    (fun j => jx j * r + s) (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2)
    (fun k => ky k * r + t) (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) hinj Q
    (ky k₀ * r) k₀ hcoarse hYsrc hnull hY hneutral hD j
  refine (Eq.trans ?_ hpe).trans ?_
  · rfl
  -- the shifted alphabets
  have hsD := serDer_kind d κ P G Ginv _ hGinv hP hG
  have hsD' := serDer_kind d' κ' P G Ginv _ hGinv hP' hG'
  have hsD₀ := serDer_kind d₀ κ P G Ginv _ hGinv hP₀ hG₀
  have hsD₀' := serDer_kind d₀' κ' P G Ginv _ hGinv hP₀' hG₀'
  have hcast : ∀ a'' i'' : ℕ, (((M - a'') * r + i'' : ℕ) : ℤ) = ((M - a'' : ℕ) : ℤ) * r + i'' :=
    fun _ _ => by push_cast; ring
  have hal : ∀ (D : Derivation ℚ Kc Kc) (κ'' : Bool) (a'' i'' : ℕ),
      serDer D H = X ^ ((M - a'') * r + i'') * kindS κ'' P Ginv →
      ∀ m', D (alphabet H m')
        = alphabet (kindS κ'' P Ginv) (m' - (((M - a'' : ℕ) : ℤ) * r + i'')) :=
    fun D κ'' a'' i'' h m' => by rw [der_alphabet_of_serDer D H _ _ h, hcast]
  have hal₀ : ∀ (D : Derivation ℚ Kc Kc) (κ'' : Bool) (i'' : ℕ),
      serDer D H = X ^ i'' * kindS κ'' P Ginv →
      ∀ m', D (alphabet H m') = alphabet (kindS κ'' P Ginv) (m' - i'') :=
    fun D κ'' i'' h m' => der_alphabet_of_serDer D H _ _ h m'
  have hg : ∀ κ'' : Bool, ∀ m', m' < 0 → alphabet (kindS κ'' P Ginv) m' = 0 :=
    fun _ _ hm => alphabet_neg _ hm
  -- the four pieces
  have hA : (∑ p : FixIdx M v B₀, ev (d' (((Matrix.of fun j (q : FixIdx M v B₀) =>
          hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)) *
        (Matrix.of fun (p q : FixIdx M v B₀) =>
          hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p))
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i)
            then ev (if κ then 1 else 0) else 0))
      + (if ky k₀ * r + ((M - a) * r + i) ∈ srcCols (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) then 0
        else ev (if κ then 0 else 1) * ev (d'
          (hEntry H (Q + (jx j * r + s)) (ky k₀ * r + ((M - a) * r + i))
            - ∑ p : FixIdx M v B₀, ((Matrix.of fun j (q : FixIdx M v B₀) =>
                hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)) *
              (Matrix.of fun (p q : FixIdx M v B₀) =>
                hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p
              * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a) * r + i)))))
      = if a ≤ ky k₀ then
          ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k₀) (serDer d₀' (kindF κ
            (alphabet H) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)))
        else 0 := by
    obtain ⟨hi0, hin⟩ := hin
    cases κ
    · simp only [Bool.false_eq_true, ite_false, map_zero, ite_self, mul_zero, Finset.sum_const_zero,
        zero_add, kindF] at hin ⊢
      exact den_piece ev d' d₀' H _ M r v s t B₀ C₀ hB hC hs hvr ht hlo jx ky hjx hky Q δ hQ a i a'
        i'
        haM haM' hi0 hin.1 hin.2 (hg κ') (hal d' κ' a' i' hsD') (hal₀ d₀' κ' i' hsD₀') hDu hD j k₀
    · simp only [ite_true, map_zero, zero_mul, kindF] at hin ⊢
      simp only [ite_self, add_zero]
      exact numer_piece ev d' d₀' H _ M r v s B₀ C₀ hB hC hs hvr hlo hBinj hsB jx ky hjx hky Q δ hQ
        a i a' i' ha haM haM' hi0 hin.1 hin.2 (hg κ') (hal d' κ' a' i' hsD')
        (hal₀ d₀' κ' i' hsD₀') hDu hD j k₀
  have hB' : (∑ p : FixIdx M v B₀, ev (d (((Matrix.of fun j (q : FixIdx M v B₀) =>
          hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)) *
        (Matrix.of fun (p q : FixIdx M v B₀) =>
          hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p))
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a') * r + i')
            then ev (if κ' then 1 else 0) else 0))
      + (if ky k₀ * r + ((M - a') * r + i') ∈ srcCols (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) then 0
        else ev (if κ' then 0 else 1) * ev (d
          (hEntry H (Q + (jx j * r + s)) (ky k₀ * r + ((M - a') * r + i'))
            - ∑ p : FixIdx M v B₀, ((Matrix.of fun j (q : FixIdx M v B₀) =>
                hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)) *
              (Matrix.of fun (p q : FixIdx M v B₀) =>
                hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p
              * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a') * r + i')))))
      = if a' ≤ ky k₀ then
          ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k₀) (serDer d₀ (kindF κ'
            (alphabet H) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i')))
        else 0 := by
    obtain ⟨hi0, hin'⟩ := hin'
    rw [show (jx j : ℤ) + a + a' - M - ky k₀ = (jx j : ℤ) + a' + a - M - ky k₀ by ring]
    cases κ'
    · simp only [Bool.false_eq_true, ite_false, map_zero, ite_self, mul_zero, Finset.sum_const_zero,
        zero_add, kindF] at hin' ⊢
      exact den_piece ev d d₀ H _ M r v s t B₀ C₀ hB hC hs hvr ht hlo jx ky hjx hky Q δ hQ a' i' a i
        haM' haM hi0 hin'.1 hin'.2 (hg κ) (hal d κ a i hsD) (hal₀ d₀ κ i hsD₀) hDu hD j k₀
    · simp only [ite_true, map_zero, zero_mul, kindF] at hin' ⊢
      simp only [ite_self, add_zero]
      exact numer_piece ev d d₀ H _ M r v s B₀ C₀ hB hC hs hvr hlo hBinj hsB jx ky hjx hky Q δ hQ
        a' i' a i ha' haM' haM hi0 hin'.1 hin'.2 (hg κ) (hal d κ a i hsD)
        (hal₀ d₀ κ i hsD₀) hDu hD j k₀
  rw [← hA, ← hB']
  ring

/-- **The keyed two-wave current for any two pulse kinds on the actual ordinary source.** -/
theorem actual_keyed_two_wave_kind [Finite m] (ev : Kc →+* K)
    (d d' d₀ d₀' : Derivation ℚ Kc Kc) (κ κ' : Bool)
    (P G Ginv : Kc⟦X⟧) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r)
    (hC : ∀ c, C₀ c < r) (hs : s ≤ v) (hvr : v < r) (ht : t < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (hin : KindInput κ M r v B₀ C₀ δ i) (hin' : KindInput κ' M r v B₀ C₀ δ i')
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then (if κ then 1 else 0) else 0)
    (hG : ∀ n, d (coeff n G) = if n = (M - a) * r + i then (if κ then 0 else 1) else 0)
    (hP' : ∀ n, d' (coeff n P) = if n = (M - a') * r + i' then (if κ' then 1 else 0) else 0)
    (hG' : ∀ n, d' (coeff n G) = if n = (M - a') * r + i' then (if κ' then 0 else 1) else 0)
    (hP₀ : ∀ n, d₀ (coeff n P) = if n = i then (if κ then 1 else 0) else 0)
    (hG₀ : ∀ n, d₀ (coeff n G) = if n = i then (if κ then 0 else 1) else 0)
    (hP₀' : ∀ n, d₀' (coeff n P) = if n = i' then (if κ' then 1 else 0) else 0)
    (hG₀' : ∀ n, d₀' (coeff n G) = if n = i' then (if κ' then 0 else 1) else 0)
    (hGinv : Ginv * G = 1)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ k₀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) (G * (P * Ginv)) = 0)
    (hY : ∀ k₀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det)
    (A : m → m → Kc) (hcur : ∑ j, ∑ k, A j k
      * actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k = 0)
    (hA : ∀ j k, d (A j k) = 0) (hA' : ∀ j k, d' (A j k) = 0) :
    ∑ j, ∑ k, ev (A j k) *
      ((if a ≤ ky k then
          ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (serDer d₀' (kindF κ
            (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)))
        else 0)
      + (if a' ≤ ky k then
          ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (serDer d₀ (kindF κ'
            (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i')))
        else 0)) = 0 := by
  have h := two_wave_current ev d d' Finset.univ Finset.univ A
    (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q) hcur hA hA'
  have hcross := fun j k => actual_pulse_crossing_two_kind ev d d' d₀ d₀' κ κ' P G Ginv M r v s t
    B₀ C₀ hB hC hs hvr ht hlo hBinj hsB jx ky hjx hky Q δ hQ a i a' i' ha haM ha' haM' hin hin' hP
    hG hP' hG' hP₀ hG₀ hP₀' hG₀' hGinv hinj k (hcoarse k) (hYsrc k) (hnull k) (hY k) (hneutral k)
    hDu hD j
  simp only [hcross, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

end Actual

end SkewRibbonRecognition.Comparison
