-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpFixedSolve.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpFixedSolve.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpFixedSolve.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpCounts

/-!
# The fixed-word solution of the extended system of the amplified chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` (the `D₂` solve):
the fixed rows of the dense chart of `Z` through degree `2r + v`, with the denominator normalized at
a column `n` of `J`, are `ampRows μ s = fixedRowsA μ s ⊔ (2r + B)` and the unknown columns
`ampCols μ t n = fixedColsA μ n ⊔ (2r + C)`.  `fixed_solution_amp` solves them over any field of
letters with nonvanishing interlaced Jacobi-Trudi determinants.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison
open scoped Matrix

/-- The rows of the extended system. -/
noncomputable def ampRows (μ : MarkedInner) (s : ℤ) : Finset ℤ :=
  fixedRowsA μ s ∪ (ampBp μ).image (2 * μ.period + ·)

/-- The unknown columns of the extended system, normalized at `n`. -/
noncomputable def ampCols (μ : MarkedInner) (t n : ℤ) : Finset ℤ :=
  fixedColsA μ n ∪ (ampCp μ t).image (2 * μ.period + ·)

section Solve

variable {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t)

include hl hW hca hph

theorem amp_bounds :
    (∀ x ∈ fixedRowsA μ s, 0 ≤ x ∧ x < 2 * μ.period) ∧
    (∀ n, ∀ x ∈ fixedColsA μ n, 0 ≤ x ∧ x < 2 * μ.period) ∧
    (∀ x ∈ ampBp μ, 1 ≤ x) ∧ (∀ x ∈ ampCp μ t, 0 ≤ x) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ (span μ.E : ℤ) ∧ Xw μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  refine ⟨fun x hx => ?_, fun n x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hx' := Finset.mem_of_mem_erase hx
    rcases Finset.mem_union.mp hx' with h | h
    · have := (hX x).mp h; omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have := (Finset.mem_filter.mp hy).2; omega
  · rcases Finset.mem_union.mp hx with h | h
    · have := (hY x).mp (Finset.mem_of_mem_erase h); omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have := (Finset.mem_filter.mp hy).2; omega
  · have := (hX x).mp (Finset.mem_filter.mp hx).1; omega
  · have := (hY x).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1; omega

theorem amp_system_counts {n : ℤ} (hn : n ∈ betaY μ.E) :
    (ampCols μ t n).card = (ampRows μ s).card ∧
      ∀ θ, cnt (ampCols μ t n) θ ≤ cnt (ampRows μ s) θ := by
  obtain ⟨hR, hC, hB, hCp⟩ := amp_bounds hl hW hca hph
  obtain ⟨hc1, hc2⟩ := fixed_countsA hl hW hca hph hn
  obtain ⟨hw1, hw2⟩ := amp_window_counts hl hW hca hph
  have hdR : Disjoint (fixedRowsA μ s) ((ampBp μ).image (2 * μ.period + ·)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := (hR _ hx).2; have := hB y hy; omega
  have hdC : Disjoint (fixedColsA μ n) ((ampCp μ t).image (2 * μ.period + ·)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := (hC n _ hx).2; have := hCp y hy; omega
  have hcr : ∀ θ, cnt (ampRows μ s) θ = cnt (fixedRowsA μ s) θ + cnt (ampBp μ) (θ - 2 * μ.period) :=
    fun θ => by unfold ampRows; rw [cnt_union hdR, cnt_shift]
  have hcc : ∀ θ, cnt (ampCols μ t n) θ =
      cnt (fixedColsA μ n) θ + cnt (ampCp μ t) (θ - 2 * μ.period) :=
    fun θ => by unfold ampCols; rw [cnt_union hdC, cnt_shift]
  refine ⟨?_, fun θ => ?_⟩
  · have e1 : ∀ S : Finset ℤ, ∀ T : Finset ℤ, Disjoint S T →
        (S ∪ T).card = S.card + T.card := fun S T h => Finset.card_union_of_disjoint h
    unfold ampRows ampCols
    rw [e1 _ _ hdR, e1 _ _ hdC, Finset.card_image_of_injective _ (add_right_injective _),
      Finset.card_image_of_injective _ (add_right_injective _), hc1, hw1]
  · rw [hcr, hcc]
    exact Nat.add_le_add (hc2 θ) (hw2 _)

end Solve

section Solve2

variable {K : Type*} [Field K] (hk : ℤ → K)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hdetK hl hW hca hph

theorem fixed_solution_amp {n : ℤ} (hn : n ∈ betaY μ.E) :
    ∃ g : ℤ → K, (∀ y, y ∉ ampCols μ t n → g y = 0) ∧
      (∀ x ∈ ampRows μ s, hk (x - n) + ∑ y ∈ ampCols μ t n, g y * hk (x - y) = 0) ∧
      (n ≠ 0 → g 0 ≠ 0) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  obtain ⟨hR, hC, hB, hCp⟩ := amp_bounds hl hW hca hph
  have h0Y : (0 : ℤ) ∈ betaY μ.E :=
    (mem_betaY_iff_Yw hJ 0).mpr ⟨le_rfl, by have := hsp; omega, Yw_zero _⟩
  refine fixed_solution_abs hk hdetK (ampRows μ s) (ampCols μ t) (betaY μ.E)
    (fun m hm => amp_system_counts hl hW hca hph hm) h0Y ?_ ?_ ?_ hn
  · intro m hm hm0
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hm0, hm⟩))
  · intro m hm hm0
    have hY' := (mem_betaY_iff_Yw hJ m).mp hm
    have hpP : ∀ y, (∃ z, (z ∈ betaY μ.E ∧ ((μ.width : ℤ) < z ∧ z < μ.period)) ∧ μ.period + z = y) →
        y ≠ m ∧ y ≠ 0 := by
      rintro y ⟨z, ⟨hzY, hzv, hzr⟩, rfl⟩
      have := hY'.2.1; have := hsp; have := hvr; omega
    have hpI : ∀ y, (∃ z, z ∈ ampCp μ t ∧ 2 * μ.period + z = y) → y ≠ m ∧ y ≠ 0 := by
      rintro y ⟨z, hz, rfl⟩
      have := hCp z hz; have := hY'.2.1; have := hsp; have := hvr; omega
    unfold ampCols
    ext y
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, fixedColsA, privY,
      Finset.mem_filter]
    constructor
    · rintro ⟨hy, (⟨hy0, hyY⟩ | hP) | hI⟩
      · exact ⟨hy0, Or.inl (Or.inl ⟨hy, hyY⟩)⟩
      · exact ⟨(hpP y hP).2, Or.inl (Or.inr hP)⟩
      · exact ⟨(hpI y hI).2, Or.inr hI⟩
    · rintro ⟨hy, (⟨hyn, hyY⟩ | hP) | hI⟩
      · exact ⟨hyn, Or.inl (Or.inl ⟨hy, hyY⟩)⟩
      · exact ⟨(hpP y hP).1, Or.inl (Or.inr hP)⟩
      · exact ⟨(hpI y hI).1, Or.inr hI⟩
  · intro m hm
    unfold ampCols fixedColsA
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, privY, Finset.mem_filter,
      not_or]
    refine ⟨⟨fun h => h.1 rfl, ?_⟩, ?_⟩
    · rintro ⟨z, ⟨hzY, hzv, hzr⟩, hzn⟩
      have := ((mem_betaY_iff_Yw hJ m).mp hm).2.1
      have := hsp
      omega
    · rintro ⟨z, hz, hzn⟩
      have := hCp z hz
      have := ((mem_betaY_iff_Yw hJ m).mp hm).2.1
      have := hsp
      have := hvr
      omega

end Solve2

end SkewRibbonRecognition
