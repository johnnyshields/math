-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosExtract.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosExtract.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosExtract.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosKernel

/-!
# The reader extractions of a positive finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": from the one-variable relation of `pos_extract_unit`,

* at the direct reader `d ≡ τ - t`, `d ∉ B₀`, the antidiagonal sum `A_K = ∑_{i+j=K} c_{ij}`
  vanishes (`pos_extract_direct_gen`);
* at a pair `d + c ≡ τ`, `c ∈ C₀`, `d ≢ τ - t`, one has `g_{c,0} A_K = - e_{K-M} Z_c`
  (`pos_extract_pair_gen`), the relation `rt:self-reader-correction`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section extract

variable {S : Type*} [CommRing S]

theorem int_eq_of_dvd_sub {r : ℕ} (hr : 0 < r) {a b : ℤ} (ha : 0 ≤ a) (ha' : a < r) (hb : 0 ≤ b)
    (hb' : b < r) (h : (r : ℤ) ∣ a - b) : a = b := by
  obtain ⟨m, hm⟩ := h
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith
    · nlinarith
  subst this
  linarith

/-- The antidiagonal sum `A_K = ∑_{i+j=K} c_{ij}`. -/
def antiSum (M : ℕ) (c : ℕ → ℕ → S) (K : ℕ) : S :=
  ∑ i ∈ range M, ∑ j ∈ range M, if i + j = K then c i j else 0

variable {r v t : ℕ} {τ : ℤ} {B0 C0 : Finset ℕ} {Z : ℕ → S} {M : ℕ} {c : ℕ → ℕ → S} {e : ℕ → S}

/-- **The antidiagonal index of one equation.**  With `d + c₀ = τ - ε r` (so that the equation
`(M - i) r + (M - j) r + τ - c₀ = d + ℓ r` reads `i + j = K`) and `ℓ = 2 M - K + ε`. -/
theorem pos_index_iff (hr : 0 < r) {i j K ℓ : ℕ} {ε : ℤ} {c₀ d : ℕ} (hi : i < M) (hj : j < M)
    (hε : (τ : ℤ) - c₀ - d = ε * r) (hℓ : (ℓ : ℤ) = 2 * M - K + ε) :
    ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - c₀ = d + ℓ * r) ↔ i + j = K := by
  have h1 : ((((M - i) + (M - j) : ℕ) : ℤ)) = 2 * M - i - j := by
    push_cast [Nat.cast_sub hi.le, Nat.cast_sub hj.le]; ring
  rw [h1]
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  constructor
  · intro h
    have : ((2 * M - i - j + ε - ℓ : ℤ)) * r = 0 := by linear_combination h - hε
    have h0 := (mul_eq_zero.1 this).resolve_right hr'.ne'
    omega
  · intro h
    have : (i : ℤ) + j = K := by exact_mod_cast h
    have : ((2 * M - i - j + ε - ℓ : ℤ)) = 0 := by omega
    linear_combination hε + (this) * r

/-- **Extraction at the direct reader** `d ≡ τ - t`, `d ∉ B₀`: the antidiagonal sum vanishes. -/
theorem pos_extract_direct_gen (hr : 0 < r) (hvr : v < r) (htv : t < v)
    (hC0r : ∀ c' ∈ C0, c' < r) (htC : t ∉ C0) (hZ : ∀ k ∈ range v, Z k ≠ 0 → k ∈ C0)
    {F0 : Finset ℕ} {s L : ℕ} (hL : 2 * M + 1 ≤ L) (q0 g0 : ℕ → ℕ → S)
    (h : ∀ q g : ℕ → ℕ → S, (∀ d ℓ, PosFixed F0 s L d ℓ → q d ℓ = q0 d ℓ) →
      (∀ c ℓ, (ℓ = 0 ∨ L < ℓ) → g c ℓ = g0 c ℓ) →
      relP r v t τ B0 C0 Z M c e q g = 0)
    {d : ℕ} (hd : d < r) (hB : d ∉ B0) (hds : d ≠ s) {ε : ℤ} (hε : (τ : ℤ) - t - d = ε * r) (hε1 : -1 ≤ ε) (hε2 : ε ≤ 1)
    {K : ℕ} (hK : K + 2 ≤ 2 * M) : antiSum M c K = 0 := by
  classical
  have hℓ0 : (0 : ℤ) ≤ 2 * M - K + ε := by omega
  set ℓ : ℕ := ((2 * M - K + ε : ℤ)).toNat with hℓdef
  have hℓz : (ℓ : ℤ) = 2 * M - K + ε := Int.toNat_of_nonneg hℓ0
  have hstar := pos_extract_unit (Z := Z) (c := c) (e := e) hr hL q0 g0 h hd hB hds
    (Or.inl (by omega : 1 ≤ ℓ)) (by omega)
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hL : ∑ i ∈ range M, ∑ j ∈ range M, c i j *
        ((if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - t = d + ℓ * r) then 1 else 0) -
          ∑ c' ∈ C0, g0 c' 0 *
            (if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - c' = d + ℓ * r) then 1 else 0)) =
      antiSum M c K := by
    unfold antiSum
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have hzero : ∑ c' ∈ C0, g0 c' 0 *
        (if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - c' = d + ℓ * r) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun c' hc' => ?_
      rw [if_neg, mul_zero]
      intro hcond
      have hX : ((((M - i) + (M - j) : ℕ) : ℤ)) = 2 * M - i - j := by
        push_cast [Nat.cast_sub hi.le, Nat.cast_sub hj.le]; ring
      rw [hX] at hcond
      have hdv : (r : ℤ) ∣ (t : ℤ) - c' := ⟨ℓ - (2 * M - i - j) - ε, by linear_combination hcond - hε⟩
      have := int_eq_of_dvd_sub hr (by positivity) (by exact_mod_cast (by omega : t < r))
        (by positivity) (by exact_mod_cast hC0r c' hc') hdv
      exact htC (by have : t = c' := by exact_mod_cast this
                    rw [this]; exact hc')
    rw [hzero, sub_zero]
    by_cases hij : i + j = K
    · rw [if_pos ((pos_index_iff hr hi hj hε hℓz).2 hij), if_pos hij, mul_one]
    · rw [if_neg (fun hh => hij ((pos_index_iff hr hi hj hε hℓz).1 hh)), if_neg hij, mul_zero]
  have hR : ∑ i ∈ range M, e i * ∑ k ∈ range v,
        Z k * (if (((M - i : ℕ) : ℤ) * r + τ - k = d + ℓ * r) then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [Finset.sum_eq_zero, mul_zero]
    intro k hk
    by_cases hcond : (((M - i : ℕ) : ℤ) * r + τ - k = d + ℓ * r)
    · have hX : (((M - i : ℕ) : ℤ)) = M - i := by push_cast [Nat.cast_sub hi.le]; ring
      rw [hX] at hcond
      have hdv : (r : ℤ) ∣ (t : ℤ) - k := ⟨ℓ - (M - i) - ε, by linear_combination hcond - hε⟩
      have hkr : k < r := by have := Finset.mem_range.1 hk; omega
      have := int_eq_of_dvd_sub hr (by positivity) (by exact_mod_cast (by omega : t < r))
        (by positivity) (by exact_mod_cast hkr) hdv
      have hkt : t = k := by exact_mod_cast this
      subst hkt
      have : Z t = 0 := by
        by_contra hne
        exact htC (hZ t hk hne)
      rw [this, zero_mul]
    · rw [if_neg hcond, mul_zero]
  rw [hL, hR] at hstar
  exact hstar

/-- **Extraction at a pair** `d + c₀ ≡ τ`, `c₀ ∈ C₀`, `d ∉ B₀`, `d ≢ τ - t`: the relation
`g_{c₀,0} A_K = - e_{K-M} Z_{c₀}` (`Z_{c₀} = 0` for a private column, `c₀ ≥ v`). -/
theorem pos_extract_pair_gen (hr : 0 < r) (hvr : v < r) (hC0r : ∀ c' ∈ C0, c' < r)
    {F0 : Finset ℕ} {s L : ℕ} (hL : 2 * M + 1 ≤ L) (q0 g0 : ℕ → ℕ → S)
    (h : ∀ q g : ℕ → ℕ → S, (∀ d ℓ, PosFixed F0 s L d ℓ → q d ℓ = q0 d ℓ) →
      (∀ c ℓ, (ℓ = 0 ∨ L < ℓ) → g c ℓ = g0 c ℓ) →
      relP r v t τ B0 C0 Z M c e q g = 0)
    {c₀ : ℕ} (hc0 : c₀ ∈ C0) {d : ℕ} (hd : d < r) (hB : d ∉ B0) (hds : d ≠ s)
    (hdt : ¬ (r : ℤ) ∣ (τ : ℤ) - t - d) {ε : ℤ} (hε : (τ : ℤ) - c₀ - d = ε * r)
    {K : ℕ} (hε2 : ε ≤ 1) (hℓ0 : (0 : ℤ) ≤ 2 * M - K + ε) (hℓ : 1 ≤ (2 * M - K + ε : ℤ) ∨ d ∈ F0) :
    g0 c₀ 0 * antiSum M c K =
      -(if c₀ < v then (∑ i ∈ range M, if i + M = K then e i else 0) * Z c₀ else 0) := by
  classical
  obtain ⟨ℓ, hℓz⟩ : ∃ ℓ : ℕ, (ℓ : ℤ) = 2 * M - K + ε := ⟨_, Int.toNat_of_nonneg hℓ0⟩
  have hstar := pos_extract_unit (Z := Z) (c := c) (e := e) (ℓ := ℓ) hr hL q0 g0 h hd hB hds (by
    rcases hℓ with h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr h1) (by omega)
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hL : ∑ i ∈ range M, ∑ j ∈ range M, c i j *
        ((if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - t = d + ℓ * r) then 1 else 0) -
          ∑ c' ∈ C0, g0 c' 0 *
            (if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - c' = d + ℓ * r) then 1 else 0)) =
      -(g0 c₀ 0 * antiSum M c K) := by
    unfold antiSum
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have hX : ((((M - i) + (M - j) : ℕ) : ℤ)) = 2 * M - i - j := by
      push_cast [Nat.cast_sub hi.le, Nat.cast_sub hj.le]; ring
    have ht0 : (if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - t = d + ℓ * r) then (1 : S) else 0)
        = 0 := by
      rw [if_neg]
      intro hcond
      rw [hX] at hcond
      exact hdt ⟨ℓ - (2 * M - i - j), by linear_combination hcond⟩
    have hsum : ∑ c' ∈ C0, g0 c' 0 *
        (if ((((M - i) + (M - j) : ℕ) : ℤ) * r + τ - c' = d + ℓ * r) then (1 : S) else 0) =
        g0 c₀ 0 * (if i + j = K then 1 else 0) := by
      rw [Finset.sum_eq_single c₀]
      · congr 1
        by_cases hij : i + j = K
        · rw [if_pos ((pos_index_iff hr hi hj hε hℓz).2 hij), if_pos hij]
        · rw [if_neg (fun hh => hij ((pos_index_iff hr hi hj hε hℓz).1 hh)), if_neg hij]
      · intro c' hc' hne
        rw [if_neg, mul_zero]
        intro hcond
        rw [hX] at hcond
        have := int_eq_of_dvd_sub hr (a := (c₀ : ℤ)) (b := (c' : ℤ)) (by positivity)
          (by exact_mod_cast hC0r c₀ hc0) (by positivity) (by exact_mod_cast hC0r c' hc')
          ⟨ℓ - (2 * M - i - j) - ε, by linear_combination hcond - hε⟩
        exact hne (by exact_mod_cast this.symm)
      · intro hn; exact absurd hc0 hn
    rw [ht0, hsum]
    by_cases hij : i + j = K
    · rw [if_pos hij, if_pos hij]; ring
    · rw [if_neg hij, if_neg hij]; ring
  have hR : ∑ i ∈ range M, e i * ∑ k ∈ range v,
        Z k * (if (((M - i : ℕ) : ℤ) * r + τ - k = d + ℓ * r) then 1 else 0) =
      (if c₀ < v then (∑ i ∈ range M, if i + M = K then e i else 0) * Z c₀ else 0) := by
    have hinner : ∀ i ∈ range M, e i * ∑ k ∈ range v,
        Z k * (if (((M - i : ℕ) : ℤ) * r + τ - k = d + ℓ * r) then 1 else 0) =
        if c₀ < v then (if i + M = K then e i else 0) * Z c₀ else 0 := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      have hX : (((M - i : ℕ) : ℤ)) = M - i := by push_cast [Nat.cast_sub hi.le]; ring
      by_cases hcv : c₀ < v
      · rw [if_pos hcv, Finset.sum_eq_single c₀]
        · by_cases hiK : i + M = K
          · have : (((M - i : ℕ) : ℤ) * r + τ - c₀ = d + ℓ * r) := by
              rw [hX]
              have : (ℓ : ℤ) = M - i + ε := by rw [hℓz]; omega
              rw [this]; linear_combination hε
            rw [if_pos this, if_pos hiK]; ring
          · have : ¬ (((M - i : ℕ) : ℤ) * r + τ - c₀ = d + ℓ * r) := by
              intro hh
              rw [hX] at hh
              have h2 : ((M : ℤ) - i + ε - ℓ) * r = 0 := by linear_combination hh - hε
              have h3 := (mul_eq_zero.1 h2).resolve_right hr'.ne'
              apply hiK
              omega
            rw [if_neg this, if_neg hiK]; ring
        · intro k hk hne
          rw [if_neg, mul_zero]
          intro hcond
          rw [hX] at hcond
          have hkr : k < r := by have := Finset.mem_range.1 hk; omega
          have := int_eq_of_dvd_sub hr (a := (c₀ : ℤ)) (b := (k : ℤ)) (by positivity)
            (by exact_mod_cast hC0r c₀ hc0) (by positivity) (by exact_mod_cast hkr)
            ⟨ℓ - (M - i) - ε, by linear_combination hcond - hε⟩
          exact hne (by exact_mod_cast this.symm)
        · intro hn; exact absurd (Finset.mem_range.2 hcv) hn
      · rw [if_neg hcv]
        rw [Finset.sum_eq_zero, mul_zero]
        intro k hk
        rw [if_neg, mul_zero]
        intro hcond
        rw [hX] at hcond
        have hkr : k < r := by have := Finset.mem_range.1 hk; omega
        have := int_eq_of_dvd_sub hr (a := (c₀ : ℤ)) (b := (k : ℤ)) (by positivity)
          (by exact_mod_cast hC0r c₀ hc0) (by positivity) (by exact_mod_cast hkr)
          ⟨ℓ - (M - i) - ε, by linear_combination hcond - hε⟩
        exact hcv (by have : k = c₀ := by exact_mod_cast this.symm
                      rw [← this]; exact Finset.mem_range.1 hk)
    rw [Finset.sum_congr rfl hinner]
    by_cases hcv : c₀ < v
    · simp only [if_pos hcv]; rw [Finset.sum_mul]
    · simp [hcv]
  rw [hL, hR] at hstar
  rw [← neg_neg (g0 c₀ 0 * antiSum M c K), hstar]

end extract

end SkewRibbonRecognition
