-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/WaveCrossing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/WaveCrossing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/WaveCrossing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ActualCrossing
import SkewRibbonRecognition.Comparison.TwoPulseCrossing
import SkewRibbonRecognition.Comparison.ChainRule
import SkewRibbonRecognition.Endpoints.FirstGradeStatement

/-!
# The two-wave live crossing on the actual ordinary source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, the two-wave equation
`ph:two`): "the second equation contains both pulse assignments and the variation of the inverse
against the old crossing.  The high variation is exactly `u^{M-b}` times the complete fine
variation, by `dD⁻¹ = -D⁻¹ (dD) D⁻¹`."

A high wave of cutoff `b` at the input `i'` sits at `z^{(M - b) r + i'}`; the fine coordinate at
the same input sits at `z^{i'}`.  Both are numerator pulses read against the same inverse
alphabet `G⁻¹`, so the variation of the left record `L = ℋ_{s - C₀} D⁻¹` under the high wave is
`u^{M - b}` times its variation under the fine coordinate (`serDer_leftRecord_wave`).  On the
actual ordinary source this turns the two-wave crossing `pulse_entry_two` into
`-([k ≥ a] ∂_{i'} F_{n,i} + [k ≥ b] ∂_i F_{n,i'})` at `n = j - k + a + b - M`, with `∂_i` the fine
derivation and `F_{P_i} = Λ_{i - δ}` (`actual_pulse_crossing_two`).

* `der_alphabet_pulse`: a numerator pulse `z^e` shifts the alphabet of `P G⁻¹` onto that of `G⁻¹`.
* `serDer_X_pow_mul`: a derivation of the coefficients commutes with `u^q`.
* `serDer_leftRecord_wave`, `coeff_serDer_leftRecord_wave`: the high-wave identification.
* `rowRecordAt_eq_sum`: the row record at a phase, as a sum over the injective row list.
* `coeffZ_X_pow_mul`: the integer-indexed coefficient of `u^q f`.
* `met_row_sum`: a pulse of cutoff `a` read against the fixed rows meets the single row of block
  `q + k - a` and phase `β`, and none below the cutoff (the wrapped row is excluded by `hwrap`).
* `actual_pulse_crossing_two`: the two-wave live crossing at the base point.
* `der_aeval_eq_zero`, `der_gradeDiff_eq_zero`: a derivation killing the coarse letters kills
  every polynomial in them, in particular the grade-`μ` keyed array of `ph:first-grade`: the
  pulse leaves the keyed array unmoved, the hypothesis `hA` of `one_wave_current` and
  `two_wave_current`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Series

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- **A numerator pulse on the alphabet.**  A derivation sending the numerator to `z^e` and
annihilating the denominator shifts the alphabet of `H = P G⁻¹` onto the alphabet of `G⁻¹`:
`∂ h_m = g_{m - e}`. -/
theorem der_alphabet_pulse (d : Derivation ℚ K K) (P G Ginv : K⟦X⟧) (e : ℕ)
    (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0) (hG : ∀ m, d (coeff m G) = 0)
    (hGinv : Ginv * G = 1) (m : ℤ) :
    d (alphabet (P * Ginv) m) = alphabet Ginv (m - e) := by
  have hsG : serDer d G = 0 := by ext m'; simp [hG]
  have hGi := serDer_inv_of_serDer_eq_zero d G Ginv hGinv hsG
  have hGi' : ∀ m', d (coeff m' Ginv) = 0 := fun m' => by
    rw [← coeff_serDer, hGi, map_zero]
  unfold alphabet
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm, pulse_coeff d P Ginv e hP hGi']
    by_cases he : e ≤ m.toNat
    · rw [ite_eq_left he, ite_eq_left (by omega), show (m - e).toNat = m.toNat - e by omega]
    · rw [ite_eq_right he, ite_eq_right (by omega)]
  · rw [ite_eq_right hm, ite_eq_right (by omega), map_zero]

/-- A derivation of the coefficients commutes with `u^q`. -/
theorem serDer_X_pow_mul (d : Derivation ℚ K K) (q : ℕ) (f : K⟦X⟧) :
    serDer d (X ^ q * f) = X ^ q * serDer d f := by
  have h : serDer d ((X : K⟦X⟧) ^ q) = 0 := by
    ext n; rw [coeff_serDer, coeff_X_pow]; split_ifs <;> simp
  rw [Derivation.leibniz, h, smul_zero, add_zero, smul_eq_mul]

variable {k : ℕ}

/-- **The high wave is `u^c` times the fine variation.**  If the high wave sends the alphabet to
`g` shifted by `c r + i` and the fine coordinate sends it to `g` shifted by `i`, the variation of
the left record under the high wave is `u^c` times its fine variation. -/
theorem serDer_leftRecord_wave (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i s : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r) (hsC : ∀ c', s - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) :
    (fun b => serDer d (leftRecord h r s B₀ C₀ b))
      = (X : K⟦X⟧) ^ c • fun b => serDer d₀ (leftRecord h r s B₀ C₀ b) := by
  rw [serDer_leftRecord_pulse d h g r c i s hg hd B₀ C₀ hBC hsC hD,
    serDer_leftRecord_pulse d₀ h g r 0 i s hg (fun m => by rw [hd₀]; simp) B₀ C₀ hBC hsC hD,
    pow_zero, one_smul]

/-- The coefficient form of `serDer_leftRecord_wave`. -/
theorem coeff_serDer_leftRecord_wave (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i s : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r) (hsC : ∀ c', s - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) (n : ℕ) :
    d (coeff n (leftRecord h r s B₀ C₀ b))
      = if c ≤ n then d₀ (coeff (n - c) (leftRecord h r s B₀ C₀ b)) else 0 := by
  have := congrFun (serDer_leftRecord_wave d d₀ h g r c i s hg hd hd₀ B₀ C₀ hBC hsC hD) b
  have hc := congrArg (coeff n) this
  simp only [coeff_serDer, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul'] at hc
  exact hc

omit [Algebra ℚ K] in
/-- The row record at a phase is the sum of the left record over the rows of that phase. -/
theorem rowRecordAt_eq_sum (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hBinj : Function.Injective B₀) (β : ℤ) :
    rowRecordAt h r s B₀ C₀ β = ∑ b, if B₀ b = β then leftRecord h r s B₀ C₀ b else 0 := by
  classical
  unfold rowRecordAt
  by_cases hex : ∃ b, B₀ b = β
  · rw [dite_eq_left hex, Finset.sum_eq_single hex.choose]
    · rw [ite_eq_left hex.choose_spec]
    · intro b _ hb
      exact ite_eq_right fun h' => hb (hBinj (h'.trans hex.choose_spec.symm))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [dite_eq_right hex]
    exact (Finset.sum_eq_zero fun b _ => ite_eq_right fun h' => hex ⟨b, h'⟩).symm

end Series

/-- The integer-indexed coefficient of `u^q f`. -/
theorem coeffZ_X_pow_mul {K : Type*} [CommRing K] (q : ℤ) (hq : 0 ≤ q) (n : ℤ) (f : K⟦X⟧) :
    coeffZ n (X ^ q.toNat * f) = if q ≤ n then coeff (n - q).toNat f else 0 := by
  unfold coeffZ
  by_cases hn : n < 0
  · rw [ite_eq_left hn, ite_eq_right (by omega)]
  · rw [ite_eq_right hn, coeff_X_pow_mul']
    by_cases hqn : q ≤ n
    · rw [ite_eq_left (by omega), ite_eq_left hqn,
        show n.toNat - q.toNat = (n - q).toNat by omega]
    · rw [ite_eq_right (by omega), ite_eq_right hqn]

section Met

variable {K : Type*} [AddCommMonoid K] {k' : ℕ} {m : Type*}

/-- **A pulse meets one fixed row.**  A numerator pulse of cutoff `a` at the input `i`, read
against the fixed rows `j' r + B₀ b` of the actual source raised by `Q = M r + δ`, meets the row of
block `q + k - a` and phase `β`, where `i - δ = q r + β`, and only for `a ≤ k`: below the cutoff
the only candidate is the wrapped row at `k = a - 1`, excluded by `hwrap`. -/
theorem met_row_sum (M r v : ℕ) (B₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r)
    (hBinj : Function.Injective B₀) (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ)
    (hi2 : (i : ℤ) - δ < 2 * r) (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b) (k₀ : m)
    (Y : ℕ → Fin k' → K) :
    ∑ p : FixIdx M v B₀, (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i)
        then Y p.1.1.val p.1.2 else 0)
      = if a ≤ ky k₀ then
          ∑ b, if (B₀ b : ℤ) = ((i : ℤ) - δ) % r then
            Y (((i : ℤ) - δ) / r + ky k₀ - a).toNat b else 0
        else 0 := by
  classical
  have hr : (0 : ℤ) < r := by omega
  set z : ℤ := (i : ℤ) - δ
  set q := z / r
  set β := z % r
  have hz : z = q * r + β := by have := Int.mul_ediv_add_emod z r; linarith [mul_comm (r : ℤ) q]
  have hβ0 : 0 ≤ β := Int.emod_nonneg _ (by omega)
  have hβr : β < r := Int.emod_lt_of_pos _ hr
  have hq0 : 0 ≤ q := Int.ediv_nonneg hi0 (by omega)
  have hq1 : q ≤ 1 := by
    by_contra hh
    have : 2 * (r : ℤ) ≤ q * r := by nlinarith
    omega
  have hMa : ((M - a : ℕ) : ℤ) = M - a := by omega
  have hfixIff : ∀ p : FixIdx M v B₀,
      (Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i))
        ↔ ((p.1.1.val : ℤ) + a - ky k₀ = q ∧ (B₀ p.1.2 : ℤ) = β) := by
    intro p
    have hb := hB p.1.2
    rw [← mul_add_eq_iff hr (by omega) (by omega) hβ0 hβr, ← hz]
    constructor
    · intro h
      have h' := congrArg (fun n : ℕ => (n : ℤ)) h
      push_cast [hMa] at h'
      rw [hQ] at h'
      nlinarith
    · intro h
      have : ((Q + (p.1.1.val * r + B₀ p.1.2) : ℕ) : ℤ)
          = ((ky k₀ * r + ((M - a) * r + i) : ℕ) : ℤ) := by
        push_cast [hMa]; rw [hQ]; nlinarith
      exact_mod_cast this
  simp only [hfixIff]
  by_cases hak : a ≤ ky k₀
  · rw [ite_eq_left hak]
    by_cases hex : ∃ b, (B₀ b : ℤ) = β
    · obtain ⟨b, hb⟩ := hex
      have hj' : (q + ky k₀ - a).toNat < M := by have := hky k₀; omega
      let p₀ : FixIdx M v B₀ := ⟨(⟨(q + ky k₀ - a).toNat, by omega⟩, b), Or.inl hj'⟩
      have hp₀ : ((p₀.1.1.val : ℤ) + a - ky k₀ = q ∧ (B₀ p₀.1.2 : ℤ) = β) := by
        simp only [p₀]; omega
      rw [Finset.sum_eq_single p₀, ite_eq_left hp₀, Finset.sum_eq_single b, ite_eq_left hb]
      · intro b' _ hb'
        exact ite_eq_right fun h' => hb' (hBinj (by omega))
      · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro p _ hp
        refine ite_eq_right ?_
        rintro ⟨h1, h2⟩
        apply hp
        have hb' : p.1.2 = b := hBinj (by omega)
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext; simp only [p₀]; omega
        · exact hb'
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero fun p _ => ite_eq_right fun h => hex ⟨p.1.2, h.2⟩,
        Finset.sum_eq_zero fun b _ => ite_eq_right fun h => hex ⟨b, h⟩]
  · rw [ite_eq_right hak]
    refine Finset.sum_eq_zero fun p _ => ite_eq_right ?_
    rintro ⟨h1, h2⟩
    have hq1' : q = 1 := by omega
    exact hwrap p.1.2 (by rw [hz, hq1', ← h2]; ring)

end Met

section Crossing

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*} [Fintype m] [DecidableEq m]

/-- The high-wave variation of a row-record entry, read through the fine variation. -/
theorem der_rowRecord_entry (d d₀ : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧) (r c : ℕ) (i : ℕ)
    (hP : ∀ n, d (coeff n P) = if n = c * r + i then 1 else 0) (hG : ∀ n, d (coeff n G) = 0)
    (hP₀ : ∀ n, d₀ (coeff n P) = if n = i then 1 else 0) (hG₀ : ∀ n, d₀ (coeff n G) = 0)
    (hGinv : Ginv * G = 1) (s : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hsr : s < r)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det) (b : Fin k') (n₀ J : ℕ) :
    d (if n₀ ≤ J then coeff (J - n₀) (leftRecord (alphabet (P * Ginv)) r s
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) b) else 0)
      = if n₀ + c ≤ J then d₀ (coeff (J - n₀ - c) (leftRecord (alphabet (P * Ginv)) r s
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) b)) else 0 := by
  have hg : ∀ m : ℤ, m < 0 → alphabet Ginv m = 0 := fun m hm => alphabet_neg Ginv hm
  have hd : ∀ m, d (alphabet (P * Ginv) m) = alphabet Ginv (m - ((c : ℤ) * r + i)) := fun m => by
    rw [der_alphabet_pulse d P G Ginv (c * r + i) hP hG hGinv]; push_cast; rfl
  have hd₀ : ∀ m, d₀ (alphabet (P * Ginv) m) = alphabet Ginv (m - i) := fun m =>
    der_alphabet_pulse d₀ P G Ginv i hP₀ hG₀ hGinv m
  by_cases h1 : n₀ ≤ J
  · rw [ite_eq_left h1, coeff_serDer_leftRecord_wave d d₀ _ _ r c i s hg hd hd₀ _ _
      (fun b c' => by have := hB b; omega) (fun c' => by omega) hDu]
    by_cases h2 : c ≤ J - n₀
    · rw [ite_eq_left h2, ite_eq_left (by omega), Nat.sub_sub]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_right (by omega), map_zero]

/-- One side of the two-wave crossing: the fixed row met by the pulse `(a, i)`, varied by the
pulse `(a', i')`, is the fine variation of the response `F_{n, i}` at `n = j - k + a + a' - M`. -/
theorem wave_side (ev : Kc →+* K) (dd dd₀ : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧)
    (M r s : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hsr : s < r)
    (hBinj : Function.Injective B₀) (hsB : ∀ b, B₀ b ≠ s) (jxj kk : ℕ) (δ : ℤ)
    (a i a' i' : ℕ) (hi0 : 0 ≤ (i : ℤ) - δ)
    (hPd : ∀ n, dd (coeff n P) = if n = (M - a') * r + i' then 1 else 0)
    (hGd : ∀ n, dd (coeff n G) = 0)
    (hPd₀ : ∀ n, dd₀ (coeff n P) = if n = i' then 1 else 0) (hGd₀ : ∀ n, dd₀ (coeff n G) = 0)
    (hGinv : Ginv * G = 1)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det) (n : ℤ) (hn : n = (jxj : ℤ) + a + a' - M - kk) (ha'M : a' ≤ M) :
    (if a ≤ kk then ∑ b, if (B₀ b : ℤ) = ((i : ℤ) - δ) % r then
        ev (dd (if (((i : ℤ) - δ) / r + kk - a).toNat ≤ jxj then
          coeff (jxj - (((i : ℤ) - δ) / r + kk - a).toNat) (leftRecord (alphabet (P * Ginv)) r s
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) b) else 0)) else 0 else 0)
      = if a ≤ kk then ev (coeffZ n (serDer dd₀ (ordinaryFP (alphabet (P * Ginv)) r s δ
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i))) else 0 := by
  classical
  by_cases hak : a ≤ kk
  swap
  · rw [ite_eq_right hak, ite_eq_right hak]
  rw [ite_eq_left hak, ite_eq_left hak]
  have hr : (0 : ℤ) < r := by omega
  have hrec := fun (n₀ : ℕ) (b : Fin k') =>
    der_rowRecord_entry dd dd₀ P G Ginv r (M - a') i' hPd hGd hPd₀ hGd₀ hGinv s B₀ C₀ hB hsr hDu
      b n₀ jxj
  simp only [hrec]
  set L := leftRecord (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  set z : ℤ := (i : ℤ) - δ
  set q := z / r
  set β := z % r
  have hq0 : 0 ≤ q := Int.ediv_nonneg hi0 (by omega)
  have hFP : ordinaryFP (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i
      = X ^ q.toNat * lambdaBase (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) β := by
    rw [ordinaryFP, lambdaSeries, ite_eq_right (by omega)]
  rw [hFP, serDer_X_pow_mul, coeffZ_X_pow_mul q hq0]
  by_cases hβs : β = s
  · have hlb : lambdaBase (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β
        = -1 := by simp only [lambdaBase, ite_eq_left hβs]
    rw [hlb, map_neg, Derivation.map_one_eq_zero, neg_zero, map_zero, ite_self, map_zero]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => hsB b (by omega)
  have hlb : lambdaBase (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β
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

omit [Fintype m] in
/-- **The two-wave live crossing on the actual ordinary source.**  At the base point `ev`, two
numerator pulses, `∂` of cutoff `a` at the input `i` and `∂'` of cutoff `a'` at the input `i'`,
vary the entry `(j, k₀)` of the compression of the actual source by
`-([a ≤ k] ∂₀' F_{n, i} + [a' ≤ k] ∂₀ F_{n, i'})`, `n = j - k + a + a' - M`, where `∂₀`, `∂₀'` are
the fine numerator derivations at the inputs `i`, `i'` and `F_{n,i} = [u^n] Λ_{i - δ}`
(`ordinaryFP`).  The hypotheses are those of `actual_pulse_crossing` for both pulses. -/
theorem actual_pulse_crossing_two [Finite m] (ev : Kc →+* K) (d d' d₀ d₀' : Derivation ℚ Kc Kc)
    (P G Ginv : Kc⟦X⟧) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r)
    (hC : ∀ c, C₀ c < r) (hs : s ≤ v) (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ)
    (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hi0' : 0 ≤ (i' : ℤ) - δ) (hi2' : (i' : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b) (hwrap' : ∀ b, (i' : ℤ) - δ ≠ r + B₀ b)
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then 1 else 0)
    (hP' : ∀ n, d' (coeff n P) = if n = (M - a') * r + i' then 1 else 0)
    (hP₀ : ∀ n, d₀ (coeff n P) = if n = i then 1 else 0)
    (hP₀' : ∀ n, d₀' (coeff n P) = if n = i' then 1 else 0)
    (hG : ∀ n, d (coeff n G) = 0) (hG' : ∀ n, d' (coeff n G) = 0)
    (hG₀ : ∀ n, d₀ (coeff n G) = 0) (hG₀' : ∀ n, d₀' (coeff n G) = 0) (hGinv : Ginv * G = 1)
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
    ev (d' (d (compress (Matrix.of fun j (q : FixIdx M v B₀) =>
          hEntry (P * Ginv) (jx j * r + s) (q.1.1.val * r + C₀ q.1.2))
        (Matrix.of fun (p : FixIdx M v B₀) k =>
          hEntry (P * Ginv) (p.1.1.val * r + B₀ p.1.2) (ky k * r + t))
        (actualFixed (P * Ginv) M r v B₀ C₀)⁻¹
        (Matrix.of fun j k => hEntry (P * Ginv) (Q + (jx j * r + s)) (ky k * r + t))
        (Matrix.of fun j (q : FixIdx M v B₀) =>
          hEntry (P * Ginv) (Q + (jx j * r + s)) (q.1.1.val * r + C₀ q.1.2))
        (Matrix.of fun (p : FixIdx M v B₀) k =>
          hEntry (P * Ginv) (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k * r + t))
        (Matrix.of fun (p q : FixIdx M v B₀) =>
          hEntry (P * Ginv) (Q + (p.1.1.val * r + B₀ p.1.2)) (q.1.1.val * r + C₀ q.1.2))
        j k₀)))
      = -((if a ≤ ky k₀ then
            ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k₀) (serDer d₀' (ordinaryFP
              (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)))
          else 0)
        + (if a' ≤ ky k₀ then
            ev (coeffZ ((jx j : ℤ) + a + a' - M - ky k₀) (serDer d₀ (ordinaryFP
              (alphabet (P * Ginv)) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i')))
          else 0)) := by
  classical
  have := Fintype.ofFinite m
  have hr : (0 : ℤ) < r := by omega
  have hpe := pulse_entry_two ev d d' P G Ginv ((M - a) * r + i) ((M - a') * r + i') hP hP' hG hG'
    hGinv (fun j => jx j * r + s) (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2)
    (fun k => ky k * r + t) (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) hinj Q
    (ky k₀ * r) k₀ hcoarse hYsrc hnull hY hneutral hD j
  refine (Eq.trans ?_ hpe).trans ?_
  · rfl
  set H := P * Ginv
  -- the row record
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
  have hsr : s < r := by omega
  have hrec : ∀ (d d₀ : Derivation ℚ Kc Kc) (c i : ℕ),
      (∀ n, d (coeff n P) = if n = c * r + i then 1 else 0) → (∀ n, d (coeff n G) = 0) →
      (∀ n, d₀ (coeff n P) = if n = i then 1 else 0) → (∀ n, d₀ (coeff n G) = 0) →
      ∀ (n₀ : ℕ) (b : Fin k'), d (if n₀ ≤ jx j then coeff (jx j - n₀) (L b) else 0)
        = if n₀ + c ≤ jx j then d₀ (coeff (jx j - n₀ - c) (L b)) else 0 :=
    fun d d₀ c i hPd hGd hPd₀ hGd₀ n₀ b =>
      der_rowRecord_entry d d₀ P G Ginv r c i hPd hGd hPd₀ hGd₀ hGinv s B₀ C₀ hB hsr hDu b n₀
        (jx j)
  -- reorganize each sum through `met_row_sum`
  have hmul : ∀ (x : Kc) (c : Prop) [Decidable c], ev x * (if c then 1 else 0)
      = if c then ev x else 0 := fun x c _ => by split_ifs <;> simp
  simp only [hmul, Finset.sum_add_distrib]
  have hsum1 := met_row_sum (K := K) M r v B₀ hB hBinj ky hky Q δ hQ a i ha haM hi0 hi2 hwrap k₀
    (fun n b => ev (d' (if n ≤ jx j then coeff (jx j - n) (L b) else 0)))
  have hsum2 := met_row_sum (K := K) M r v B₀ hB hBinj ky hky Q δ hQ a' i' ha' haM' hi0' hi2'
    hwrap' k₀ (fun n b => ev (d (if n ≤ jx j then coeff (jx j - n) (L b) else 0)))
  rw [hsum1, hsum2]
  congr 2
  · exact wave_side ev d' d₀' P G Ginv M r s B₀ C₀ hB hsr hBinj hsB (jx j) (ky k₀) δ a i a' i'
      hi0 hP' hG' hP₀' hG₀' hGinv hDu _ rfl haM'
  · exact wave_side ev d d₀ P G Ginv M r s B₀ C₀ hB hsr hBinj hsB (jx j) (ky k₀) δ a' i' a i
      hi0' hP hG hP₀ hG₀ hGinv hDu _ (by omega) haM

end Crossing

section Keyed

open MvPolynomial

/-- A derivation killing every letter kills every polynomial in the letters. -/
theorem der_aeval_eq_zero {ι A : Type*} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    (f : ι → A) (hf : ∀ i, D (f i) = 0) (p : MvPolynomial ι ℚ) : D (aeval f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hf, smul_zero, smul_zero, add_zero]

/-- **The pulse leaves the keyed array unmoved.**  The grade-`μ` keyed array of `ph:first-grade`
is a polynomial in the coherent letters `ρ, x_1, x_2, …`; evaluated at chart coordinates that an
outside derivation kills (the returned coefficients), it is killed too.  This is the hypothesis
`hA` of `one_wave_current` and `two_wave_current`. -/
theorem der_gradeDiff_eq_zero {A : Type*} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    (f : Option ℕ+ → A) (hf : ∀ i, D (f i) = 0) {n n' : ℕ} (μ : ℕ) (V : SkewGluing.Profile n)
    (V' : SkewGluing.Profile n') (j k : ℤ) : D (aeval f (Endpoints.gradeDiff μ V V' j k)) = 0 :=
  der_aeval_eq_zero D f hf _

end Keyed

end SkewRibbonRecognition.Comparison
