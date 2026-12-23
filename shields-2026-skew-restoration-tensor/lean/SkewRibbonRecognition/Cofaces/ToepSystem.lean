-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepSystem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepSystem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepSystem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepTwoCopy

/-!
# The Toeplitz system of the left record, on the ordinary two-copy values

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: for any listings
`B₀`, `C₀` of the native row set `B₊ ⊔ B₋` and column set `C₊ ⊔ C₋`, the vector
`w (q r + b) = -ℓ b (2 - q)` solves `w D₂ = -c` on the columns
`C₀ ⊔ (r + C₀) ⊔ (2r + C₊)`.

* `toep_system`: the value-indexed system.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} {s t : ℤ}

section System

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

/-- **The Toeplitz system of the left record.** -/
theorem toep_system {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBp μ ∪ ordBm μ) (hCr : Finset.univ.image C₀ = ordCp μ t ∪ ordCm μ) :
    ∀ y ∈ toeplitzCols μ.period (ordCp μ t ∪ ordCm μ) (ordCp μ t),
      ∑ x ∈ toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ),
        toeplitzW (toepEll μ s B₀ C₀) μ.period x * letterOf Endpoints.fracLetters (x - y) =
          -letterOf Endpoints.fracLetters (2 * μ.period + s - y) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hCs : ∀ c, c ∈ ordCp μ t ∪ ordCm μ ↔ ∃ j, C₀ j = c := fun c => by
    rw [← hCr]; simp
  have hker : KerTriv (letterOf Endpoints.fracLetters) (Finset.univ.image B₀)
      (ordCp μ t ∪ ordCm μ) := hBr ▸ ordKerTriv hμ hW hca hph
  have hdet := det_valueMatrix_ne_zero (letterOf Endpoints.fracLetters) B₀ C₀ hB _ hCs hker
  have hu := isUnit_det_fixedBlock (letterOf Endpoints.fracLetters) μ.period.toNat B₀ C₀ hdet
  refine toeplitz_left_solve (letterOf Endpoints.fracLetters)
    (fun k hk => letterOf_of_neg _ hk) μ.period s (ordBp μ) (ordBp μ ∪ ordBm μ)
    (ordCp μ t ∪ ordCm μ) (ordCp μ t) ?_ ?_ Finset.subset_union_left Finset.subset_union_left
    (toepEll μ s B₀ C₀) ?_ ?_
  · intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · rw [mem_ordBp] at h; omega
    · rw [mem_ordBm] at h; omega
  · intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · rw [mem_ordCp] at h; omega
    · rw [mem_ordCm] at h; omega
  · intro n hn c hc
    obtain ⟨j, rfl⟩ := (hCs c).mp hc
    have := rowRecordAt_coeff_equation (letterOf Endpoints.fracLetters) μ.period.toNat s B₀ C₀
      hB hu n j
    rw [hBr] at this
    simpa only [toepEll, hrz] using this
  · intro b hb hbp
    have hbm : b ∈ ordBm μ := by
      rcases Finset.mem_union.mp hb with h | h
      · exact absurd h hbp
      · exact h
    refine rowRecordAt_coeff_zero_private (letterOf Endpoints.fracLetters) μ.period.toNat s B₀ C₀
      hB hu (ordBp μ) (ordBm μ) (ordCm μ) hBr ?_ (fun c hc => (hCs c).mp (Finset.mem_union_right _ hc))
      ?_ ?_ (ordKerTriv_m hμ hW hca hph) b hbm
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_ordBp] at hx; rw [mem_ordBm] at hx'; omega
    · intro b' hb' c hc
      rw [mem_ordBp] at hb'; rw [mem_ordCm] at hc
      exact letterOf_of_neg _ (by omega)
    · intro c hc
      rw [mem_ordCm] at hc
      exact letterOf_of_neg _ (by omega)

end System

end SkewRibbonRecognition
