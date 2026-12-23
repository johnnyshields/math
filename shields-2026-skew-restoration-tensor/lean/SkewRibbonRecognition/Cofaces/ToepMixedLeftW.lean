-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedLeftW.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedLeftW.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedLeftW.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedToep
import SkewRibbonRecognition.Cofaces.ToepMixedLeftZ

/-!
# The Toeplitz vector of the mixed left row is the contact row of the inverse baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` and
`ph:mixed-native`: the vector `w (q r + b) = -ℓ b (2 - q)` built from the coefficients of the mixed
left row `ℓ = e_σᵀ D(u)⁻¹` through `u²` equals minus the `α`-row of the inverse of the baseline
`JT(P.ξ, cB)` of the two-copy diagram `Z`, read at the rows of `Z`.

* `mixed_W_eq_neg_inv`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem toeplitzRows_eq_mixRows :
    toeplitzRows ω.period (ordBp ω) (ordBp ω ∪ ordBm ω) = mixRows ω := by
  ext x
  unfold toeplitzRows mixRows
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases hy with h | h
      · exact Or.inr (Or.inl ⟨y, Or.inr h, rfl⟩)
      · exact Or.inr (Or.inl ⟨y, Or.inl h, rfl⟩)
    · exact Or.inl ⟨y, hy, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy | hy, rfl⟩ | h | h)
    · exact Or.inr ⟨y, hy, rfl⟩
    · exact Or.inl (Or.inr ⟨y, Or.inr hy, rfl⟩)
    · exact Or.inl (Or.inr ⟨y, Or.inl hy, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inl (Or.inl h))

theorem mem_toeplitzCols_of_mem_mixCols {y : ℤ} (hy : y ∈ mixCols ω s t) :
    y ∈ toeplitzCols ω.period (ordCp ω t ∪ ordCm ω) (ordCp ω t) := by
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨-, hYt, -, -⟩ := mixed_slots hl hc hph
  obtain ⟨hYs, -, -, -⟩ := mixed_slots hl hc hph
  have hsC : s ∈ ordCp ω t := mem_ordCp.mpr ⟨⟨by omega, hsv⟩, hYs, by omega⟩
  have hCp : ∀ x, x ∈ mixCp ω s t → x ∈ ordCp ω t := fun x hx => by
    have := mem_mixCp.mp hx
    exact mem_ordCp.mpr ⟨this.1, this.2.1, this.2.2.2⟩
  unfold toeplitzCols
  rw [mem_mixCols hl hc hph] at hy
  simp only [Finset.mem_union, Finset.mem_image]
  rcases hy with (h | h) | (h | h | h) | (h | h | h)
  · exact Or.inr ⟨s, hsC, by linarith⟩
  · exact Or.inr ⟨_, hCp _ h, by ring⟩
  · exact Or.inl (Or.inr ⟨_, Or.inr h, by ring⟩)
  · exact Or.inl (Or.inr ⟨s, Or.inl hsC, by linarith⟩)
  · exact Or.inl (Or.inr ⟨_, Or.inl (hCp _ h), by ring⟩)
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inl (Or.inl (by rw [h]; exact hsC)))
  · exact Or.inl (Or.inl (Or.inl (hCp _ h)))

/-- **The Toeplitz vector of the mixed left row is minus the contact row of the inverse
baseline.** -/
theorem mixed_W_eq_neg_inv {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (hB : Function.Injective B₀)
    (hCi : Function.Injective C₀) (hBr : Finset.univ.image B₀ = ordBp ω ∪ ordBm ω)
    (hCr : Finset.univ.image C₀ = ordCp ω t ∪ ordCm ω) (hσ : C₀ σ = s)
    (hlo : ∀ b, B₀ b ≤ ω.width ↔ C₀ b ≤ ω.width) (hσlow : B₀ σ ≤ ω.width)
    (hdet : (jtG hΛ B₀ C₀).det ≠ 0) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧
      ∀ i : Fin (n + 1), toeplitzW (mixedEllAt hΛ ω.period.toNat B₀ C₀ σ) ω.period (P.xi i) =
        -((jtLab (letterOf Endpoints.fracLetters) P.xi cB)⁻¹ α i) := by
  classical
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, hinj, hunit, -⟩ := coframes_twoCopy_dΛ hl hc hph hP
  refine ⟨hX, hY, cB, α, hcB, hxi, hα, fun i => ?_⟩
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hvr : (ω.width : ℤ) < ω.period := by
    have := hl.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hsys := mixed_toep_system hΛ (fun m hm => hΛ_of_neg hm) hvr (by omega) B₀ C₀ σ hB hCi hBr hCr hσ hlo hσlow hdet
  set M := jtLab (letterOf Endpoints.fracLetters) P.xi cB with hM
  set f : Fin (n + 1) → FractionRing Lambda :=
    fun i => toeplitzW (mixedEllAt hΛ ω.period.toNat B₀ C₀ σ) ω.period (P.xi i) with hf
  have hvec : f ᵥ* M = -(Pi.single α 1) := by
    funext k
    have hk := hsys (cB k) (mem_toeplitzCols_of_mem_mixCols hl hc hph
      (by rw [hcB]; exact decEnum_mem _ _ k))
    rw [toeplitzRows_eq_mixRows hl hc hph, ← sum_decEnum (mixRows ω) hX, ← hxi] at hk
    simp only [Matrix.vecMul, dotProduct, hM, jtLab, Matrix.of_apply, hf, letterOf_fracΛ]
    rw [hk]
    by_cases hkα : k = α
    · subst hkα; simp [hα]
    · have : cB k ≠ 2 * ω.period + s := fun e => hkα (hinj (by rw [e, hα]))
      simp [this, hkα]
  have hMu : IsUnit M.det := hunit
  have h1 : f = (-(Pi.single α 1 : Fin (n + 1) → FractionRing Lambda)) ᵥ* M⁻¹ := by
    rw [← hvec, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hMu, Matrix.vecMul_one]
  have := congrFun h1 i
  simp only [hf] at this
  rw [this]
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

end Z

end SkewRibbonRecognition
