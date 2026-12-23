import NewtonBoundary.Coalescence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The `m = 2` Mittag-Leffler profile

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §3 «Finite Newton-face
classification of local profiles» (`sec:profiles`), `thm:ML-spectrum` (`eq:Phi-m`), in the
one case the paper singles out as explicit.  The paper has no appendix B and no `app:ML`
label; its appendices are `app:Newton-proof` and `app:notation`.

`Φ_m(λ) = Γ(m) E_{m,m}(-λ)` is the Mittag-Leffler profile of the transverse face
`z^m + κλ`.  For `m ≥ 3` the paper takes reality and simplicity of its zeros from
Popov--Sedletskii; `m = 2` falls outside that theorem, `ρ = 1/2` being excluded, and is
instead the explicit

    Φ_2(λ) = sinc √λ ,

which is what is proved here.  Summing `Γ(2) E_{2,2}(-λ)` termwise gives
`Σ_j (-λ)^j / (2j+1)!`, and the odd part of the sine series gives the same coefficients
after `(√λ)^{2j+1} = λ^j √λ`.

`Phi2_zero_iff` then transports the zero set: combined with `sinc_eq_zero_iff` of
`Coalescence`, the positive zeros of `Φ_2` are exactly `π²j²`, `j ≥ 1`.  That is the
`σ = 0` case of `eq:two-factor-roots` and the `m = 2` entry of the paper's stratum list,
where the Mittag-Leffler profile degenerates to the sinc profile.

**Scope.** `Φ_m` for `m ≥ 3` is not formalized: it needs `E_{α,β}`, which Mathlib does
not have, and the zero asymptotic `eq:ML-zero-asymptotic` rests on a Rouché argument
plus the cited enumeration.  Those are checked numerically by
`scripts/verify_sec12_ml_zero_asymptotic.py` and
`scripts/verify_appB_ml_index_matching.py`.

Sorry-free.
-/

namespace NewtonBoundary

/-- `Φ_2(λ) = Γ(2) E_{2,2}(-λ)`, summed as its entire series `Σ_j (-λ)^j / (2j+1)!`. -/
noncomputable def Phi2 (lam : ℝ) : ℝ := ∑' n : ℕ, (-lam) ^ n / (Nat.factorial (2 * n + 1))

/-- The series converges to `sin √λ / √λ`. -/
theorem hasSum_Phi2 {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun n : ℕ => (-lam) ^ n / (Nat.factorial (2 * n + 1)))
      (Real.sin (Real.sqrt lam) / Real.sqrt lam) := by
  have hs : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam)
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
  have hbase := Real.hasSum_sin (Real.sqrt lam)
  have hrw : ∀ n : ℕ,
      (-1 : ℝ) ^ n * Real.sqrt lam ^ (2 * n + 1) / (Nat.factorial (2 * n + 1))
        = Real.sqrt lam * ((-lam) ^ n / (Nat.factorial (2 * n + 1))) := by
    intro n
    have hp : Real.sqrt lam ^ (2 * n + 1) = lam ^ n * Real.sqrt lam := by
      rw [pow_succ, pow_mul, hsq]
    rw [hp, neg_pow, ← hsq]
    ring
  simp_rw [hrw] at hbase
  have hb : Real.sin (Real.sqrt lam)
      = Real.sqrt lam * (Real.sin (Real.sqrt lam) / Real.sqrt lam) := by
    field_simp
  rw [hb] at hbase
  exact (hasSum_mul_left_iff hs).mp hbase

/-- The paper's explicit `m = 2` profile: `Φ_2(λ) = sinc √λ`. -/
theorem Phi2_eq_sinc {lam : ℝ} (hlam : 0 < lam) : Phi2 lam = Real.sinc (Real.sqrt lam) := by
  have hs : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam)
  rw [Phi2, (hasSum_Phi2 hlam).tsum_eq, Real.sinc_of_ne_zero hs]

/-- The positive zeros of `Φ_2` are exactly `π²j²`, `j ≥ 1` — the `σ = 0` case of
`eq:two-factor-roots`, where the Mittag-Leffler profile is the sinc profile. -/
theorem Phi2_zero_iff {lam : ℝ} (hlam : 0 < lam) :
    Phi2 lam = 0 ↔ ∃ j : ℕ, 1 ≤ j ∧ lam = Real.pi ^ 2 * (j : ℝ) ^ 2 := by
  have hs : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam)
  have hnn : (0:ℝ) ≤ lam := le_of_lt hlam
  rw [Phi2_eq_sinc hlam, sinc_eq_zero_iff]
  constructor
  · rintro ⟨-, hsin⟩
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hpos : (0:ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hnpos : (0:ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have hn0 : (0:ℤ) < n := by exact_mod_cast hnpos
    refine ⟨n.toNat, by omega, ?_⟩
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt hn0)]
    rw [hcast, ← Real.sq_sqrt hnn, ← hn]
    ring
  · rintro ⟨j, hj1, hju⟩
    have hjr : (1:ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hpj : (0:ℝ) < Real.pi * (j : ℝ) := by positivity
    have hsr : Real.sqrt lam = Real.pi * (j : ℝ) := by
      rw [hju]
      rw [show Real.pi ^ 2 * (j:ℝ) ^ 2 = (Real.pi * (j:ℝ)) ^ 2 by ring,
          Real.sqrt_sq (le_of_lt hpj)]
    refine ⟨hs, ?_⟩
    rw [hsr, mul_comm]
    exact Real.sin_nat_mul_pi j

end NewtonBoundary
