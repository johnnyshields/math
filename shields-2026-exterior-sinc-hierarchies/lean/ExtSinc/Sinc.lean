/-
# The sinc edge profile

Formalizes the elementary special function that governs the microscopic edge of
`../shields-2026-exterior-sinc-hierarchies.tex`:

* Abstract, §1 and §2 `sec:main` (`thm:main-hierarchy` (iv)), and §5 `sec:edge`
  (`thm:double-pole`, `eq:local-sinc`): the limit ratio
  `D_{n,k}(p_r − λ/n²)/D_{n,k}(p_r) → Real.sinc(π √(λ/𝒞_r))`, with
  `sinc z = sin z / z`, `sinc 0 = 1`.
* §2 `sec:main` (`eq` in (iv)) and §7 `thm:hierarchy` (`eq:staircase-shifted-edge`):
  the fixed-root law `p_r − ρ^{(k)}_{n,j} = j² 𝒞_r/(n+β_r)² + O_j(n^{-4})`.
  Its leading order says the `j`-th positive zero of the limiting profile
  `λ ↦ Real.sinc(π √(λ/𝒞))` sits at `λ = j² 𝒞` — proved here as `edge_zero_iff`.

Only the definition `sinc` and Mathlib's real trigonometry are used; the module
is sorry-free and axiom-clean.
-/
import Mathlib

namespace ExtSinc

/-! ### `sinc` comes from Mathlib

`Real.sinc` is `Mathlib/Analysis/SpecialFunctions/Trigonometric/Sinc.lean`, with
the paper's own convention (`sinc 0 = 1`) and with `sinc_zero`, `sinc_of_ne_zero`,
`sinc_neg` and `continuous_sinc` already proved.  Those are used directly; only
the zero-set lemma below is added. -/

/-- Away from the origin, `sinc x = 0 ↔ sin x = 0`: the zeros of `sinc` are the
nonzero zeros of `sin`.  The pinned Mathlib revision has no `iff` in this
form. -/
theorem sinc_eq_zero_iff {x : ℝ} (hx : x ≠ 0) : Real.sinc x = 0 ↔ Real.sin x = 0 := by
  rw [Real.sinc_of_ne_zero hx, div_eq_zero_iff, or_iff_left hx]

/-! ### The edge profile and its zero lattice

The paper's microscopic limit is `λ ↦ Real.sinc(π √(λ/𝒞))` (`eq:staircase-sinc`).
Its positive zeros are the roots `λ = j²𝒞` (`j ≥ 1`) that the fixed-root law
`eq:staircase-shifted-edge` tracks: `p_r − ρ^{(k)}_{n,j} ≈ j²𝒞_r/n²`. -/

/-- Paper §2 `sec:main` / §7 `eq:staircase-sinc` — the argument
`π √(λ/𝒞)` of the limiting edge profile. -/
noncomputable def edgeArg (C lam : ℝ) : ℝ := Real.pi * Real.sqrt (lam / C)

/-- At a lattice point the edge argument is an integer multiple of `π`:
`π √(j²𝒞/𝒞) = π j`.  Both directions of the zero lattice run through this. -/
private theorem edgeArg_sq (C : ℝ) (hC : 0 < C) (j : ℕ) :
    edgeArg C ((j : ℝ) ^ 2 * C) = Real.pi * (j : ℝ) := by
  unfold edgeArg
  rw [mul_div_assoc, div_self hC.ne', mul_one, Real.sqrt_sq (by positivity)]

/-- **Paper §7 `eq:staircase-shifted-edge` (leading order).**  For `𝒞 > 0` and
each `j ≥ 1`, `λ = j²𝒞` is a zero of the limiting edge profile
`λ ↦ Real.sinc(π √(λ/𝒞))`. -/
theorem edge_zero_at (C : ℝ) (hC : 0 < C) (j : ℕ) (hj : 1 ≤ j) :
    Real.sinc (edgeArg C ((j : ℝ) ^ 2 * C)) = 0 := by
  rw [edgeArg_sq C hC j,
    Real.sinc_of_ne_zero (mul_pos Real.pi_pos (Nat.cast_pos.mpr hj)).ne',
    mul_comm Real.pi (j : ℝ), Real.sin_nat_mul_pi, zero_div]

/-- **Paper §7 `eq:staircase-shifted-edge` (leading order), sharp form.**  For
`𝒞 > 0` and `λ > 0`, the limiting edge profile `Real.sinc(π √(λ/𝒞))` vanishes exactly
at `λ = j²𝒞` for a positive integer `j`.  So the positive zeros of the
microscopic sinc law form precisely the lattice `{j²𝒞 : j ≥ 1}`. -/
theorem edge_zero_iff (C : ℝ) (hC : 0 < C) (lam : ℝ) (hlam : 0 < lam) :
    Real.sinc (edgeArg C lam) = 0 ↔ ∃ j : ℕ, 1 ≤ j ∧ lam = (j : ℝ) ^ 2 * C := by
  have hLC : 0 < lam / C := div_pos hlam hC
  have hsqrt_pos : 0 < Real.sqrt (lam / C) := Real.sqrt_pos.mpr hLC
  have hu_ne : edgeArg C lam ≠ 0 := by
    unfold edgeArg; exact (mul_pos Real.pi_pos hsqrt_pos).ne'
  rw [sinc_eq_zero_iff hu_ne, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    -- From `↑n·π = π·√(λ/C)` cancel π to get `↑n = √(λ/C)`.
    have hn' : (n : ℝ) * Real.pi = Real.sqrt (lam / C) * Real.pi := by
      unfold edgeArg at hn; rw [mul_comm Real.pi] at hn; exact hn
    have hsqrt_eq : (n : ℝ) = Real.sqrt (lam / C) :=
      mul_right_cancel₀ Real.pi_ne_zero hn'
    have hnpos : 0 < (n : ℝ) := hsqrt_eq ▸ hsqrt_pos
    have hn0 : 0 < n := by exact_mod_cast hnpos
    refine ⟨n.toNat, by omega, ?_⟩
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      have := Int.toNat_of_nonneg hn0.le
      exact_mod_cast this
    rw [hcast]
    have hsq : (n : ℝ) ^ 2 = lam / C := by rw [hsqrt_eq, Real.sq_sqrt hLC.le]
    field_simp [hC.ne'] at hsq
    linarith [hsq]
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(j : ℤ), by rw [edgeArg_sq C hC j]; push_cast; ring⟩

end ExtSinc
