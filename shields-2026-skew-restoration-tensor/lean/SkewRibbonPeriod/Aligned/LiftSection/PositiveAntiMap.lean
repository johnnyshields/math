-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveAntiMap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveAntiMap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveAntiMap.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveCalibration

/-!
# The composition map of an antitransposed ordinary mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`eq:phi`).

For an ordinary mark, `Φ_{η^{AT}} = ι ∘ Φ_η` as algebra maps of `Λ`, with `ι`
the Schur involution.  There is no conjugation by `ι`: antitransposition acts on the images of the
generators `h_j` and leaves the source coordinates alone.  Consequently antitransposition does not
exchange `h`-coordinates and `e`-coordinates: `ψ ∘ Φ_{η^{AT}}(h_j)` is `(ψ ∘ ι) ∘ Φ_η(h_j)`, and
the comparison with `φ₀` below the period changes from `h_m` to `e_m`.

**Differs from the paper's route.** The `h ↔ e` exchange needs a transposition of the mark, not an
antitransposition.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial

/-- **`Φ_{η^{AT}} = ι ∘ Φ_η`** for an ordinary mark. -/
theorem compositionMap_anti_ord {η : MarkedInner} (hord : ¬ η.case.IsMixed) :
    compositionMap η.anti = (schurInvolution : Lambda →ₐ[ℚ] Lambda).comp (compositionMap η) := by
  apply MvPolynomial.algHom_ext
  intro j
  have hj : 1 ≤ (j : ℕ) := j.pos
  have hord' : ¬ η.anti.case.IsMixed := by
    rw [MarkedInner.anti_case, AttachCase.isMixed_anti]; exact hord
  have hne : (rowCells 0 ((j : ℕ) : ℤ)).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [mem_rowCells]; simp
  have e1 := compositionMap_hPos η.anti hj
  have e2 := compositionMap_hPos η hj
  rw [← hPos_pnat j]
  simp only [AlgHom.comp_apply]
  rw [e1, e2, map_mul, map_pow, ← cellSchur_antitranspose,
    ← MarkedInner.antitranspose_compose hord hne]
  unfold normalizerRow
  rw [MarkedInner.cellSchur_W_anti]

variable {K : Type*} [Field K] [Algebra ℚ K]

omit [Algebra ℚ K] in
/-- **`h`-calibration of `η^{AT}` is `h`-calibration of `η` with the comparison below the period
moved to `e`-coordinates**: `ψ` calibrates `η^{AT}` iff `ψ ∘ ι` sends `Φ_η(h_j)` to `ξ^j Y_j` and
sends `ι(h_m)` to `φ₀(h_m)` below the period. -/
theorem calibratedH_anti_iff {η : MarkedInner} (hord : ¬ η.case.IsMixed) (φ₀ : Lambda →+* K)
    (ξ : K) (Y : PowerSeries K) :
    CalibratedH η.anti φ₀ ξ Y ↔
      ∃ ψ : Lambda →+* K, (∀ m : ℕ, m < η.period.toNat → ψ (schurInvolution (hh m)) = φ₀ (hh m)) ∧
        ∀ j : ℕ+, ψ (compositionMap η (X j)) = ξ ^ (j : ℕ) * PowerSeries.coeff (j : ℕ) Y := by
  have hι : ∀ x : Lambda, schurInvolution (schurInvolution x) = x := schurInvolution_involutive
  have hc := compositionMap_anti_ord hord
  have hcj : ∀ j : ℕ+, compositionMap η.anti (X j) = schurInvolution (compositionMap η (X j)) :=
    fun j => by rw [hc]; rfl
  unfold CalibratedH
  rw [MarkedInner.period_anti]
  constructor
  · rintro ⟨ψ, h1, h2⟩
    refine ⟨ψ.comp (schurInvolution : Lambda →ₐ[ℚ] Lambda).toRingHom, fun m hm => ?_, fun j => ?_⟩
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hι]
      exact h1 m hm
    · have := h2 j
      rw [hcj] at this
      simpa using this
  · rintro ⟨ψ, h1, h2⟩
    refine ⟨ψ.comp (schurInvolution : Lambda →ₐ[ℚ] Lambda).toRingHom, fun m hm => ?_, fun j => ?_⟩
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact h1 m hm
    · rw [hcj]
      simpa [hι] using h2 j

end SkewRibbonPeriod
