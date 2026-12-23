-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepBlocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepBlocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepBlocks.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.EmptyToepFlags

/-!
# The private block of an empty finer is interlaced and kernel-free

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer: the
rows `I = X_J ∩ (0, r)` and columns `C = Y_J ∩ (0, r)` have the same cardinality and interlace,
so `JT(I, C)` is invertible over the letters of `Λ`, and the value matrix on `I × C` has no
left kernel.

* `empty_card_ordCm`, `empty_count_ordCm_le`: the count and the interlacing.
* `empty_kerTriv`: `KerTriv (letterOf fracLetters) (ordBm μ) (ordCm μ)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe

variable {μ : MarkedInner}

section Counts

variable (hμ : μ.IsLegal) (hW : μ.W = ∅)
include hμ hW

theorem empty_window (θ : ℤ) (hθ : 0 < θ) (hθr : θ ≤ μ.period) :
    ∑ k ∈ Finset.Icc θ (μ.period - 1), Yw μ.E k - ∑ k ∈ Finset.Icc θ (μ.period - 1), Xw μ.E k ≤ 0 ∧
      (θ = 1 → ∑ k ∈ Finset.Icc θ (μ.period - 1), Yw μ.E k -
        ∑ k ∈ Finset.Icc θ (μ.period - 1), Xw μ.E k = 0) := by
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  have hXr : Xw μ.E μ.period = 1 := by
    have := Xw_span (P := μ.E) (by omega); rwa [hsp] at this
  have hYr : Yw μ.E μ.period = 0 := by
    have := Yw_span (P := μ.E) (by omega); rwa [hsp] at this
  have hHr : hwd μ.E μ.period = 0 := by
    have := hwd_span hJ; rwa [hsp] at this
  have hH1 : hwd μ.E (μ.period - 1) = 1 := by
    have := hwd_succ μ.E (k := μ.period - 1) (by omega)
    rw [show μ.period - 1 + 1 = μ.period by ring, hHr, hXr, hYr] at this
    linarith
  rw [← Finset.sum_sub_distrib]
  have h2 := hwd_sub μ.E (k₁ := θ - 1) (k₂ := μ.period - 1) (by omega) (by omega)
  rw [hH1, show θ - 1 + 1 = θ by ring] at h2
  refine ⟨?_, fun h => ?_⟩
  · have := hwd_pos hJ (k := θ - 1) (by omega) (by omega)
    linarith
  · subst h
    rw [show (1 : ℤ) - 1 = 0 by ring, hwd_zero] at h2
    linarith

theorem empty_count_ordBm (θ : ℤ) (hθ : 0 < θ) :
    (((ordBm μ).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (μ.period - 1), Xw μ.E k := by
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Xw_bit hJ (by omega) (by omega)]
  congr 2
  ext k; simp only [ordBm, hw0, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega

theorem empty_count_ordCm (θ : ℤ) (hθ : 0 < θ) :
    (((ordCm μ).filter (θ ≤ ·)).card : ℤ) = ∑ k ∈ Finset.Icc θ (μ.period - 1), Yw μ.E k := by
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  rw [← card_filter_word _ _ _ fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Yw_bit hJ (by omega) (by omega)]
  congr 2
  ext k; simp only [ordCm, hw0, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega

theorem empty_card_ordCm : (ordCm μ).card = (ordBm μ).card := by
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  have h1 := empty_count_ordCm hμ hW 1 one_pos
  have h2 := empty_count_ordBm hμ hW 1 one_pos
  have h3 := (empty_window hμ hW 1 one_pos hr).2 rfl
  rw [Finset.filter_true_of_mem fun x hx => by
    simp only [ordCm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega] at h1
  rw [Finset.filter_true_of_mem fun x hx => by
    simp only [ordBm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega] at h2
  omega

theorem empty_count_ordCm_le (θ : ℤ) :
    ((ordCm μ).filter (θ ≤ ·)).card ≤ ((ordBm μ).filter (θ ≤ ·)).card := by
  obtain ⟨hca, hw0, hph, hsp, hr⟩ := empty_words hμ hW
  by_cases h0 : θ ≤ 0
  · rw [Finset.filter_true_of_mem fun x hx => by
      simp only [ordCm, hw0, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega,
      Finset.filter_true_of_mem fun x hx => by
      simp only [ordBm, hw0, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega]
    exact (empty_card_ordCm hμ hW).le
  by_cases hv : μ.period - 1 < θ
  · rw [Finset.filter_false_of_mem fun x hx => by
      simp only [ordCm, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢; omega]
    exact Nat.zero_le _
  have h1 := empty_count_ordCm hμ hW θ (by omega)
  have h2 := empty_count_ordBm hμ hW θ (by omega)
  have h3 := (empty_window hμ hW θ (by omega) (by omega)).1
  omega

/-- **The private block of an empty finer is invertible over the letters of `Λ`.** -/
theorem empty_det_ne_zero :
    (Matrix.of fun i j : Fin (ordBm μ).card => letterOf Endpoints.fracLetters
      (decList (ordBm μ) _ i - decList (ordCm μ) (ordBm μ).card j)).det ≠ 0 := by
  have hCm := empty_card_ordCm hμ hW
  have iB := decEnum_le_of_count rfl hCm (empty_count_ordCm_le hμ hW)
  refine det_letterMatrix_ne_zero (decList_strictAnti _ rfl) (decList_strictAnti _ hCm)
    fun i => ?_
  rw [decList_eq _ rfl, decList_eq _ hCm]; exact iB i

theorem empty_kerTriv :
    KerTriv (letterOf Endpoints.fracLetters) (ordBm μ) (ordCm μ) :=
  kerTriv_of_decList _ _ _ rfl (empty_card_ordCm hμ hW)
    (isUnit_iff_ne_zero.mpr (empty_det_ne_zero hμ hW))

end Counts

end SkewRibbonRecognition
