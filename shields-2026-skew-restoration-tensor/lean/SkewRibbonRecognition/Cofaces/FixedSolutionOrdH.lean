-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FixedSolutionOrdH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FixedSolutionOrdH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FixedSolutionOrdH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FixedSystemOrdH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.LandingSupportGen

/-!
# The fixed-word solution of an ordinary finer over an arbitrary field of letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:ordinary-flags`): the fixed-word solve
for the denominator of the ordinary chart below `2r`, as `fixed_solution_gen` is for the mixed
chart.  Over any field `K` with a letter sequence `hk` whose interlaced Jacobi-Trudi determinants
are nonzero, `fixed_solution_ordH` gives values `g_y` on the unknown columns `fixedColsA μ n` with
`h_{x - n} + ∑_y g_y h_{x - y} = 0` at every fixed row `x ∈ fixedRowsA μ s`, and `g_0 ≠ 0` when
`n ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison
open scoped Matrix

section Ord

variable {K : Type*} [Field K] (hk : ℤ → K)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
include hdetK

theorem fixed_solution_ordH (μ : MarkedInner) (hl : μ.IsLegal) (hca : μ.case = .a)
    {s t n : ℤ} (hph : μ.HasPhases s t) (hn : n ∈ betaY μ.E) :
    ∃ g : ℤ → K, (∀ y, y ∉ fixedColsA μ n → g y = 0) ∧
      (∀ x ∈ fixedRowsA μ s, hk (x - n) + ∑ y ∈ fixedColsA μ n, g y * hk (x - y) = 0) ∧
      (n ≠ 0 → g 0 ≠ 0) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -⟩ := ordWordsH hl hca hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hcard, hcount⟩ := fixed_countsAH hl hca hph hn
  set ξ := decEnum (fixedRowsA μ s) rfl with hξdef
  set ζ := decEnum (fixedColsA μ n) hcard
  have hξ : StrictAnti ξ := decEnum_strictAnti (fixedRowsA μ s) rfl
  have hζ : StrictAnti ζ := decEnum_strictAnti (fixedColsA μ n) hcard
  have hle : ∀ i, ζ i ≤ ξ i := decEnum_le_of_count rfl hcard hcount
  have hdet := hdetK hξ hζ hle
  have hR : ∀ y, y ∈ fixedRowsA μ s ↔ ∃ i, ξ i = y := fun y =>
    ⟨fun h => exists_decEnum _ rfl h, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ rfl i⟩
  have hζmem : ∀ j, ζ j ∈ fixedColsA μ n := fun j => decEnum_mem _ hcard j
  have hsumζ : ∀ (F : ℤ → K), ∑ j, F (ζ j) = ∑ y ∈ fixedColsA μ n, F y :=
    fun F => sum_decEnum _ hcard F
  clear_value ξ ζ
  set b : Fin _ → K := fun i => hk (ξ i - n)
  set w := -((jtK hk ξ ζ)⁻¹ *ᵥ b) with hwdef
  have hsolve : jtK hk ξ ζ *ᵥ w = -b := by
    rw [hwdef, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  obtain ⟨g, hgζ, hg0⟩ : ∃ g : ℤ → K, (∀ j, g (ζ j) = w j) ∧
      ∀ y, y ∉ fixedColsA μ n → g y = 0 := by
    refine ⟨fun y => if h : ∃ j, ζ j = y then w h.choose else 0, fun j => ?_, fun y hy => ?_⟩
    · have hex : ∃ j', ζ j' = ζ j := ⟨j, rfl⟩
      simp only [dite_eq_left hex]
      rw [hζ.injective hex.choose_spec]
    · exact dite_eq_right fun ⟨j, hj⟩ => hy (hj ▸ hζmem j)
  have hrow : ∀ x ∈ fixedRowsA μ s, hk (x - n) + ∑ y ∈ fixedColsA μ n, g y * hk (x - y) = 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hR x).mp hx
    rw [← hsumζ (fun y => g y * hk (ξ i - y))]
    have e := congrFun hsolve i
    simp only [Matrix.mulVec, dotProduct, jtK,
      Matrix.of_apply, Pi.neg_apply, b] at e
    simp only [hgζ]
    change hk (ξ i - n) + ∑ j, w j * hk (ξ i - ζ j) = 0
    rw [show ∑ j, w j * hk (ξ i - ζ j) =
        ∑ j, hk (ξ i - ζ j) * w j from
      Finset.sum_congr rfl fun j _ => mul_comm _ _]
    linear_combination e
  refine ⟨g, hg0, hrow, fun hn0 hgz => ?_⟩
  -- the system normalized at `0`
  have h0Y : (0 : ℤ) ∈ betaY μ.E := (mem_betaY_iff_Yw hJ 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩
  obtain ⟨hcard0, hcount0⟩ := fixed_countsAH hl hca hph h0Y
  have hle0 : ∀ i, decEnum (fixedColsA μ 0) hcard0 i ≤ ξ i := by
    rw [hξdef]; exact decEnum_le_of_count rfl hcard0 hcount0
  set ζ0 := decEnum (fixedColsA μ 0) hcard0
  have hζ0 : StrictAnti ζ0 := decEnum_strictAnti _ hcard0
  have hdet0 := hdetK hξ hζ0 hle0
  have hsum0 : ∀ (F : ℤ → K), ∑ j, F (ζ0 j) = ∑ y ∈ fixedColsA μ 0, F y :=
    fun F => sum_decEnum _ hcard0 F
  obtain ⟨j₀, hj₀⟩ : ∃ j, ζ0 j = n := exists_decEnum _ hcard0 (show n ∈ fixedColsA μ 0 from
    Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn0, hn⟩))
  clear_value ζ0
  have hnY' := (mem_betaY_iff_Yw hJ n).mp hn
  have hnC0 : n ∈ fixedColsA μ 0 := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hn0, hn⟩)
  have hcols : (fixedColsA μ 0).erase n = (fixedColsA μ n).erase 0 := by
    ext y
    simp only [fixedColsA, Finset.mem_erase, Finset.mem_union, Finset.mem_image, privY,
      Finset.mem_filter]
    constructor
    · rintro ⟨hyn, ⟨hy0, hyY⟩ | ⟨z, hz, rfl⟩⟩
      · exact ⟨hy0, Or.inl ⟨hyn, hyY⟩⟩
      · exact ⟨by have := hz.2; omega, Or.inr ⟨z, hz, rfl⟩⟩
    · rintro ⟨hy0, ⟨hyn, hyY⟩ | ⟨z, hz, rfl⟩⟩
      · exact ⟨hyn, Or.inl ⟨hy0, hyY⟩⟩
      · exact ⟨by have := hz.2; omega, Or.inr ⟨z, hz, rfl⟩⟩
  have hnC : n ∉ fixedColsA μ n := by
    simp only [fixedColsA, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
      privY, Finset.mem_filter, not_or]
    refine ⟨fun h => h.1 rfl, ?_⟩
    rintro ⟨z, hz, hzn⟩; have := hz.2; omega
  obtain ⟨W, hWn, hWo⟩ : ∃ W : ℤ → K, W n = 1 ∧ ∀ y, y ≠ n → W y = g y :=
    ⟨fun y => if y = n then 1 else g y, by simp, fun y hy => by simp [hy]⟩
  have hnull : jtK hk ξ ζ0 *ᵥ (fun j => W (ζ0 j)) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, jtK,
      Matrix.of_apply, Pi.zero_apply]
    change ∑ j, hk (ξ i - ζ0 j) * W (ζ0 j) = 0
    rw [hsum0 (fun y => hk (ξ i - y) * W y),
      ← Finset.add_sum_erase _ _ hnC0, hcols]
    have hrw := hrow (ξ i) ((hR _).mpr ⟨i, rfl⟩)
    have h0C : (0 : ℤ) ∈ fixedColsA μ n ∨ (0 : ℤ) ∉ fixedColsA μ n := em _
    have hsum : ∑ y ∈ fixedColsA μ n, g y * hk (ξ i - y) =
        ∑ y ∈ (fixedColsA μ n).erase 0, g y * hk (ξ i - y) := by
      rcases h0C with h0 | h0
      · rw [← Finset.add_sum_erase _ _ h0, hgz, zero_mul, zero_add]
      · rw [Finset.erase_eq_of_notMem h0]
    rw [hsum] at hrw
    have hW : ∀ y ∈ (fixedColsA μ n).erase 0,
        hk (ξ i - y) * W y = g y * hk (ξ i - y) :=
      fun y hy => by
        have hyn : y ≠ n := fun h => by subst h; exact hnC (Finset.mem_of_mem_erase hy)
        rw [hWo y hyn]; ring
    rw [Finset.sum_congr rfl hW, hWn, mul_one]
    exact hrw
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet0 hnull
  have h1 : W (ζ0 j₀) = 0 := congrFun hz j₀
  rw [hj₀, hWn] at h1
  exact one_ne_zero h1

end Ord

end SkewRibbonRecognition
