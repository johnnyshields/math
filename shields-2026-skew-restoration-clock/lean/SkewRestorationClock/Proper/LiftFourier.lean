/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Proper.RedMeanLists
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The lift group: Fourier coefficients of the residue-class lift functions

Framework for the lift-frequency decomposition used in the analysis of the blue increment of
`lem:red-supply` (`eq:blue-increment`).  A `p`-periodic list `f` with `p = n q` restricts, for each
residue `r` modulo `q`, to the lift function `x ↦ f(r + x q)` on `ℤ/n`.  Over a field with a primitive
`n`-th root of unity `ζ` it has the character expansion with coefficients `lcoef`.

* `geom_orth`: `Σ_{m<n} ζ^{m t} = n` if `n ∣ t`, `0` otherwise;
* `lcoef_inversion`: `f(r + x q) = Σ_{m<n} lcoef(m) ζ^{m x}` for a `p`-periodic `f`;
* `lcoef_zero`: the frequency-`0` coefficient is the residue mean `Proper.mbar`;
* `coeff_unique`, `coeff_unique2`: a vanishing character sum has vanishing coefficients;
* `pair_coeff_zero`: a vanishing sum of products of lift functions has vanishing frequency-pair sums.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

variable {K : Type*} [Field K] [CharZero K]

/-- The `m`-th lift-Fourier coefficient of `f` at the residue `r` modulo `q` (`n` lifts). -/
noncomputable def lcoef (ζ : K) (n q : ℕ) (f : ℤ → K) (r : ℤ) (m : ℕ) : K :=
  (1 / (n : K)) * ∑ x ∈ Finset.range n, f (r + (x : ℤ) * q) * ζ ^ (m * (n - x))

theorem geom_orth {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (t : ℕ) :
    ∑ m ∈ Finset.range n, ζ ^ (m * t) = if n ∣ t then (n : K) else 0 := by
  split_ifs with h
  · have : ζ ^ t = 1 := (hζ.pow_eq_one_iff_dvd t).2 h
    simp only [pow_mul', this, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : ζ ^ t ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd t).1 h')
    have : ∑ m ∈ Finset.range n, (ζ ^ t) ^ m = 0 := by
      rw [geom_sum_eq hne]
      have : (ζ ^ t) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [this]; simp
    simpa [pow_mul'] using this

/-- **Inversion**: a `p`-periodic list is the character sum of its lift-Fourier coefficients. -/
theorem lcoef_inversion {n q : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (f : ℤ → K)
    (r : ℤ) {x : ℕ} (hx : x < n) :
    ∑ m ∈ Finset.range n, lcoef ζ n q f r m * ζ ^ (m * x) = f (r + (x : ℤ) * q) := by
  unfold lcoef
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have e : ∀ m : ℕ, (1 / (n : K)) * (∑ x' ∈ Finset.range n, f (r + (x' : ℤ) * q) *
      ζ ^ (m * (n - x'))) * ζ ^ (m * x) =
      (1 / (n : K)) * ∑ x' ∈ Finset.range n, f (r + (x' : ℤ) * q) * ζ ^ (m * (n - x' + x)) := by
    intro m
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x' hx' => ?_
    rw [mul_assoc, ← pow_add, ← mul_add]
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ x' ∈ Finset.range n, ∑ m ∈ Finset.range n, f (r + (x' : ℤ) * q) * ζ ^ (m * (n - x' + x)) =
      if x' = x then (n : K) * f (r + (x' : ℤ) * q) else 0 := by
    intro x' hx'
    have hx'n := Finset.mem_range.1 hx'
    rw [← Finset.mul_sum, geom_orth hn hζ]
    by_cases h : x' = x
    · subst h
      have : n ∣ n - x' + x' := by rw [Nat.sub_add_cancel hx'n.le]
      simp [this, mul_comm]
    · have : ¬ n ∣ n - x' + x := by
        intro hd
        obtain ⟨c, hc⟩ := hd
        rcases c with _ | _ | c
        · omega
        · omega
        · have : n * (c + 1 + 1) ≥ n * 2 := Nat.mul_le_mul_left _ (by omega)
          omega
      simp [this, h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range n) x]
  simp [Finset.mem_range, hx]
  field_simp

theorem lcoef_zero {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (f : ℤ → K) (r : ℤ) :
    lcoef (1 : K) n q f r 0 = mbar (n * q) q f r := by
  unfold lcoef mbar
  simp only [zero_mul, pow_zero, mul_one]
  rw [Nat.mul_div_cancel _ hq]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  rw [Nat.cast_mul]
  field_simp

/-- **Uniqueness**: a character sum over `ℤ/n` that vanishes at every lift has vanishing
coefficients. -/
theorem coeff_unique {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : ℕ → K)
    (h : ∀ x < n, ∑ m ∈ Finset.range n, c m * ζ ^ (m * x) = 0) : ∀ m < n, c m = 0 := by
  intro m hm
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : ∑ x ∈ Finset.range n, (∑ m' ∈ Finset.range n, c m' * ζ ^ (m' * x)) * ζ ^ (x * (n - m)) =
      0 := Finset.sum_eq_zero fun x hx => by rw [h x (Finset.mem_range.1 hx), zero_mul]
  have h2 : ∀ x ∈ Finset.range n, (∑ m' ∈ Finset.range n, c m' * ζ ^ (m' * x)) * ζ ^ (x * (n - m)) =
      ∑ m' ∈ Finset.range n, c m' * ζ ^ (x * (m' + n - m)) := by
    intro x _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [mul_assoc, ← pow_add]
    congr 2
    rw [mul_comm m' x, ← mul_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl h2, Finset.sum_comm] at h1
  have h3 : ∀ m' ∈ Finset.range n, ∑ x ∈ Finset.range n, c m' * ζ ^ (x * (m' + n - m)) =
      if m' = m then (n : K) * c m' else 0 := by
    intro m' hm'
    have hm'n := Finset.mem_range.1 hm'
    rw [← Finset.mul_sum, geom_orth hn hζ (m' + n - m)]
    by_cases hmm : m' = m
    · subst hmm
      have hd : n ∣ m' + n - m' := by simp
      simp [hd, mul_comm]
    · have : ¬ n ∣ m' + n - m := by
        intro hd
        obtain ⟨k, hk⟩ := hd
        rcases k with _ | _ | k
        · omega
        · omega
        · have : n * (k + 1 + 1) ≥ n * 2 := Nat.mul_le_mul_left _ (by omega)
          omega
      simp [this, hmm]
  rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq' (Finset.range n) m] at h1
  simp only [Finset.mem_range, hm, if_true] at h1
  exact (mul_eq_zero.1 h1).resolve_left hn0

/-- **Two-variable uniqueness**: an identity `Σ c(m₁,m₂) ζ^{m₁ x + m₂ y} = 0` valid at all lifts `(x, y)` of
the two free lift variables splits into one equation per frequency pair. -/
theorem coeff_unique2 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : ℕ → ℕ → K)
    (h : ∀ x < n, ∀ y < n,
      ∑ m₁ ∈ Finset.range n, ∑ m₂ ∈ Finset.range n, c m₁ m₂ * ζ ^ (m₁ * x + m₂ * y) = 0) :
    ∀ m₁ < n, ∀ m₂ < n, c m₁ m₂ = 0 := by
  have h1 : ∀ y < n, ∀ m₁ < n, ∑ m₂ ∈ Finset.range n, c m₁ m₂ * ζ ^ (m₂ * y) = 0 := by
    intro y hy
    refine coeff_unique hn hζ (fun m₁ => ∑ m₂ ∈ Finset.range n, c m₁ m₂ * ζ ^ (m₂ * y)) ?_
    intro x hx
    rw [← h x hx y hy]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [mul_assoc, ← pow_add, add_comm (m₂ * y)]
  intro m₁ hm₁
  exact coeff_unique hn hζ (fun m₂ => c m₁ m₂) (fun y hy => h1 y hy m₁ hm₁) 

/-- **Product bookkeeping**: if a finite family of products `f_s(r_s + x q) · g_s(r'_s + y q)` of lift
functions sums to zero at every pair of lifts `(x, y)`, then for every frequency pair
`(m₁, m₂)` the sum of the products of the lift-Fourier coefficients vanishes. -/
theorem pair_coeff_zero {n q : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) {ι : Type*}
    (S : Finset ι) (f g : ι → ℤ → K) (r r' : ι → ℤ)
    (h : ∀ x < n, ∀ y < n,
      ∑ s ∈ S, f s (r s + (x : ℤ) * q) * g s (r' s + (y : ℤ) * q) = 0) :
    ∀ m₁ < n, ∀ m₂ < n,
      ∑ s ∈ S, lcoef ζ n q (f s) (r s) m₁ * lcoef ζ n q (g s) (r' s) m₂ = 0 := by
  refine coeff_unique2 hn hζ
    (fun m₁ m₂ => ∑ s ∈ S, lcoef ζ n q (f s) (r s) m₁ * lcoef ζ n q (g s) (r' s) m₂) ?_
  intro x hx y hy
  rw [← h x hx y hy]
  have key : ∀ s, f s (r s + (x : ℤ) * q) * g s (r' s + (y : ℤ) * q)
      = ∑ m₁ ∈ Finset.range n, ∑ m₂ ∈ Finset.range n,
        lcoef ζ n q (f s) (r s) m₁ * lcoef ζ n q (g s) (r' s) m₂ * ζ ^ (m₁ * x + m₂ * y) := by
    intro s
    rw [← lcoef_inversion hn hζ (f s) (r s) hx, ← lcoef_inversion hn hζ (g s) (r' s) hy,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    rw [pow_add]; ring
  rw [Finset.sum_congr rfl fun s _ => key s]
  simp only [Finset.sum_mul]
  refine Eq.symm ((Finset.sum_comm (s := S) (t := Finset.range n)).trans ?_)
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  exact Finset.sum_comm (s := S) (t := Finset.range n)

end SkewRestorationClock.Proper
