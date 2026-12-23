-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepCoframe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.EmptyToepBlocks
import SkewRibbonRecognition.Cofaces.ToepAlphabet
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer
import SkewRibbonRecognition.Cofaces.CofaceSolveUnique

/-!
# The left coframe of `Z` at an empty finer, from the left record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer
(`v = s = t = 0`, no marks, both normalizers one): the vector `W (q r + b) = -ℓ b (2 - q)` on the
rows `I ⊔ (r + I)` with `W (2r) = 1` solves the column equations of `Z`, so the right coframe of
the rotation of `Z` at the column `2r - b` is `-ℓ b 2`.

* `empty_toep_system`: the value-indexed Toeplitz system for the rows `I ⊔ (r + I)`.
* `empty_toep_left_coframe`: `mixedGt (rotate Z) (2r - b) = -[u²] rowRecordAt b`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe Matrix

variable {μ : MarkedInner}

theorem hΛ_eq_letterOf (m : ℤ) : hΛ m = letterOf Endpoints.fracLetters m := by
  unfold hΛ letterOf Endpoints.fracLetters Comparison.lambdaLetters SkewGluing.hh
  split_ifs <;> simp

section System

variable (hμ : μ.IsLegal) (hW : μ.W = ∅)
include hμ hW

/-- **The Toeplitz system of the left record at an empty finer.** -/
theorem empty_toep_system (h : ℤ → FractionRing Lambda)
    (hag : ∀ m, m < 2 * μ.period → h m = hΛ m)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBm μ) (hCr : Finset.univ.image C₀ = ordCm μ) :
    ∀ y ∈ toeplitzCols μ.period (ordCm μ) ∅,
      ∑ x ∈ toeplitzRows μ.period ∅ (ordBm μ),
        toeplitzW (toepEllH h μ 0 B₀ C₀) μ.period x * hΛ (x - y) = -hΛ (2 * μ.period - y) := by
  classical
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hneg : ∀ k, k < 0 → h k = 0 := fun k hk => by
    rw [hag k (by omega), hΛ_eq_letterOf]; exact letterOf_of_neg _ hk
  have hCs : ∀ c, c ∈ ordCm μ ↔ ∃ j, C₀ j = c := fun c => by
    rw [← hCr]; simp
  have hbd : ∀ b ∈ ordBm μ, ∀ c ∈ ordCm μ,
      h (b - c) = letterOf Endpoints.fracLetters (b - c) := fun b hb c hc => by
    rw [hag _ (by rw [mem_ordBm] at hb; rw [mem_ordCm] at hc; omega), hΛ_eq_letterOf]
  have hker : KerTriv h (Finset.univ.image B₀) (ordCm μ) := by
    rw [hBr]; exact kerTriv_congr hbd (empty_kerTriv hμ hW)
  have hdet := det_valueMatrix_ne_zero h B₀ C₀ hB _ hCs hker
  have hu := isUnit_det_fixedBlock h μ.period.toNat B₀ C₀ hdet
  have key : ∀ y ∈ toeplitzCols μ.period (ordCm μ) ∅,
      ∑ x ∈ toeplitzRows μ.period ∅ (ordBm μ),
        toeplitzW (toepEllH h μ 0 B₀ C₀) μ.period x * h (x - y) =
          -h (2 * μ.period + 0 - y) := by
    refine toeplitz_left_solve h hneg μ.period 0 ∅ (ordBm μ) (ordCm μ) ∅ ?_ ?_
      (Finset.empty_subset _) (Finset.empty_subset _) (toepEllH h μ 0 B₀ C₀) ?_ ?_
    · intro b hb; rw [mem_ordBm] at hb; omega
    · intro c hc; rw [mem_ordCm] at hc; omega
    · intro n hn c hc
      obtain ⟨j, rfl⟩ := (hCs c).mp hc
      have := rowRecordAt_coeff_equation h μ.period.toNat 0 B₀ C₀ hB hu n j
      rw [hBr] at this
      simpa only [toepEllH, hrz] using this
    · intro b hb _
      refine rowRecordAt_coeff_zero_private h μ.period.toNat 0 B₀ C₀ hB hu ∅ (ordBm μ)
        (ordCm μ) (by rw [hBr]; simp) (Finset.disjoint_empty_left _)
        (fun c hc => (hCs c).mp hc) (fun b hb => by simp at hb) ?_
        (kerTriv_congr hbd (empty_kerTriv hμ hW)) b hb
      intro c hc; rw [mem_ordCm] at hc
      exact hneg _ (by omega)
  intro y hy
  have hy0 : 1 ≤ y := by
    simp only [toeplitzCols, Finset.mem_union, Finset.mem_image, Finset.image_empty,
      Finset.notMem_empty, or_false] at hy
    rcases hy with h | ⟨b, hb, rfl⟩
    · rw [mem_ordCm] at h; omega
    · rw [mem_ordCm] at hb; omega
  have hrow : ∀ x ∈ toeplitzRows μ.period ∅ (ordBm μ), x < 2 * μ.period := by
    intro x hx
    simp only [toeplitzRows, Finset.mem_union, Finset.mem_image, Finset.image_empty,
      Finset.notMem_empty, or_false] at hx
    rcases hx with h | ⟨b, hb, rfl⟩
    · rw [mem_ordBm] at h; omega
    · rw [mem_ordBm] at hb; omega
  have := key y hy
  rw [Finset.sum_congr rfl fun x hx => by
    rw [hag (x - y) (by have := hrow x hx; omega), ]] at this
  rw [add_zero, hag (2 * μ.period - y) (by omega)] at this
  exact this

end System

end SkewRibbonRecognition
