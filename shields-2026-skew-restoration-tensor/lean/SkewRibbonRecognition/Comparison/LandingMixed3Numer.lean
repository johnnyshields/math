-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed3Numer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed3Numer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed3Numer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed3Cross
import SkewRibbonRecognition.Comparison.WaveCrossing
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet

/-!
# The live one-wave crossing of a numerator pulse at a mixed finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `ph:finite-block` (`ph:one`) at a
mixed finer: "a numerator pulse of cutoff `a` meets row `(k - a) r + i - δ`.  Its exact prefix is
`k ≥ a`".  On the square baseline, the row `(j, σ)` of the inverse of the actual baseline matrix
is `X_{(j', b)} = [j' ≤ j] [u^{j - j'}] ℓ_b` (`mixed_rowRecord`), and the pulse meets the single
fixed row of block `q + k - a` and phase `β`, `i - δ = q r + β`.

* `mixedRowX`: the row of the inverse of the actual baseline at the coarse block `jj`.
* `mixed_numer_one`: at a base point where every raised value of the column record vanishes, the
  first variation of `∑_p X_p π_p` under the numerator pulse `z^{(M - a) r + i}` is
  `[a ≤ k] F_{jj - k + a, i}` with `F_{P_i} = ℓ_{i - δ}` (`mixedFP`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {Kc K : Type*} [Field Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*}

theorem coeffZ_zero_series {R : Type*} [CommRing R] (n : ℤ) :
    coeffZ n (0 : R⟦X⟧) = 0 := by
  unfold coeffZ; split_ifs <;> simp

/-- The row of the inverse of the actual mixed baseline at the coarse block `jj`:
`X_{(j', b)} = [j' ≤ jj] [u^{jj - j'}] ℓ_b`. -/
noncomputable def mixedRowX (h : ℤ → Kc) (r M v : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (jj : ℕ) (p : FixIdx M v B₀) : Kc :=
  if p.1.1.val ≤ jj then coeff (jj - p.1.1.val)
    (mixedEll h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2) else 0

omit [Algebra ℚ Kc] in
/-- **The numerator pulse meets one row of the mixed baseline.**  The row `X` against the single
raised row met by the numerator pulse of cutoff `a` at the input `i` is `[a ≤ k] F_{jj - k + a, i}`,
`F_{P_i} = ℓ_{i - δ}`. -/
theorem mixed_numer_meets (ev : Kc →+* K) (h : ℤ → Kc) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (hB : ∀ b, B₀ b < r) (hBinj : Function.Injective B₀) (ky : m → ℕ)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b) (k₀ : m) (jj : ℕ) :
    ∑ p : FixIdx M v B₀, ev (mixedRowX h r M v B₀ C₀ σ jj p)
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i) then 1 else 0)
      = if a ≤ ky k₀ then
          ev (coeffZ ((jj : ℤ) + a - ky k₀) (mixedFP h r (fun b => (B₀ b : ℤ))
            (fun c => (C₀ c : ℤ)) σ δ i)) else 0 := by
  classical
  have hr : (0 : ℤ) < r := by omega
  have hmet := met_row_sum (K := K) M r v B₀ hB hBinj ky hky Q δ hQ a i ha haM hi0 hi2 hwrap k₀
    (fun n b => ev (if n ≤ jj then coeff (jj - n)
      (mixedEll h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b) else 0))
  have e1 : ∀ p : FixIdx M v B₀, ev (mixedRowX h r M v B₀ C₀ σ jj p)
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i) then 1 else 0)
      = if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i) then
          ev (if p.1.1.val ≤ jj then coeff (jj - p.1.1.val)
            (mixedEll h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2) else 0) else 0 :=
    fun p => by unfold mixedRowX; split_ifs <;> simp
  simp only [e1]
  rw [hmet]
  by_cases hak : a ≤ ky k₀
  · rw [ite_eq_left hak, ite_eq_left hak]
    set z : ℤ := (i : ℤ) - δ with hzdef
    set q := z / r
    set β := z % r
    by_cases hzr : z < r
    · have hq : q = 0 := Int.ediv_eq_zero_of_lt hi0 hzr
      have hβ : β = z := Int.emod_eq_of_lt hi0 hzr
      rw [hq, hβ]
      unfold mixedFP
      by_cases hex : ∃ b, (B₀ b : ℤ) = i - δ
      · obtain ⟨b₀, hb₀⟩ := hex
        have hch : (⟨b₀, hb₀⟩ : ∃ b, (B₀ b : ℤ) = i - δ).choose = b₀ :=
          hBinj (by have := (⟨b₀, hb₀⟩ : ∃ b, (B₀ b : ℤ) = i - δ).choose_spec; omega)
        have hb₀' : (B₀ b₀ : ℤ) = z := hb₀
        rw [dite_eq_left ⟨b₀, hb₀⟩, hch, Finset.sum_eq_single b₀]
        · unfold coeffZ
          by_cases hn : (jj : ℤ) + a - ky k₀ < 0
          · rw [ite_eq_left hn, map_zero, ite_eq_left hb₀', ite_eq_right (by omega)]
            simp
          · rw [ite_eq_right hn, ite_eq_left hb₀', ite_eq_left (by omega)]
            have e : jj - (0 + (ky k₀ : ℤ) - a).toNat = ((jj : ℤ) + a - ky k₀).toNat := by omega
            rw [e]
        · intro b _ hb
          exact ite_eq_right fun h' => absurd (hBinj (by omega)) hb
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [dite_eq_right hex, coeffZ_zero_series, map_zero]
        refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => ?_
        exact absurd ⟨b, hb⟩ hex
    · have hq : q = 1 := by
        have : 1 ≤ z / r := by
          apply (Int.le_ediv_iff_mul_le hr).mpr; omega
        have : z / r < 2 := by
          apply (Int.ediv_lt_iff_lt_mul hr).mpr; omega
        omega
      have hβ : β = z - r := by
        have h : z % r = z - r * (z / r) := Int.emod_def z r
        have h2 : z / r = 1 := hq
        rw [h2] at h
        linarith
      unfold mixedFP
      have hex : ¬ ∃ b, (B₀ b : ℤ) = i - δ := by
        rintro ⟨b, hb⟩; have := hB b; omega
      rw [dite_eq_right hex, coeffZ_zero_series, map_zero]
      refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => ?_
      exact absurd (by omega) (hwrap b)
  · rw [ite_eq_right hak, ite_eq_right hak]


/-- **The mixed one-wave crossing of a numerator pulse.**  At a base point where the neutral
numerator vanishes on the rows the baseline raises into, the first variation of the mixed entry
`∑_p X_p π_p` at the coarse block `jj` and the coarse column `ky k₀` under the numerator pulse
`z^{(M - a) r + i}` is `[a ≤ k] F_{jj - k + a, i}`. -/
theorem mixed_numer_one [DecidableEq m] [Fintype m] (ev : Kc →+* K) (d : Derivation ℚ Kc Kc)
    (P G H : Kc⟦X⟧) (hGH : G * H = P) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hB : ∀ b, B₀ b < r) (hBinj : Function.Injective B₀) (ky : m → ℕ)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b)
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then 1 else 0)
    (hG : ∀ n, d (coeff n G) = 0) (k₀ : m) (yc : m → ℕ)
    (yf : FixIdx M v B₀ → ℕ) (hinj : Function.Injective (colVal yc yf))
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = ky k₀ * r + n')
    (hneutral : ∀ N, ky k₀ * r ≤ N → ev (coeff (N - ky k₀ * r) P) = 0) (jj : ℕ) :
    ev (d (∑ p : FixIdx M v B₀, mixedRowX (alphabet H) r M v B₀ C₀ σ jj p *
        rawRaised H G (ky k₀ * r) yc yf k₀ (Q + (p.1.1.val * r + B₀ p.1.2))))
      = if a ≤ ky k₀ then
          ev (coeffZ ((jj : ℤ) + a - ky k₀) (mixedFP (alphabet H) r (fun b => (B₀ b : ℤ))
            (fun c => (C₀ c : ℤ)) σ δ i)) else 0 := by
  classical
  rw [mixed_pulse_one_gen ev d P G H hGH ((M - a) * r + i) 0 1 0 hP
    (fun n => by rw [hG n]; simp) yc yf hinj (ky k₀ * r) k₀ hcoarse hY hneutral
    (mixedRowX (alphabet H) r M v B₀ C₀ σ jj) (fun p => p.1.1.val * r + B₀ p.1.2) Q]
  rw [← mixed_numer_meets ev (alphabet H) M r v B₀ C₀ σ hB hBinj ky hky Q δ hQ a i ha haM hi0 hi2
    hwrap k₀ jj]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_zero, zero_mul, ite_self, sub_zero, map_one]

end SkewRibbonRecognition.Comparison
