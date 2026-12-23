-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CapFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CapFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CapFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.ContentWindow
import SkewRibbonRecognition.Endpoints.BitsBetas
import SkewRibbonRecognition.Endpoints.SplicePartA
import SkewGluing.Decoder.Words

/-!
# The beta lists of a content window

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

A content window `C = W|_{[lo, hi]}` of a connected diagram with singleton extreme diagonals has the
boundary words of `W` on the window, so its row and column beta lists are those of `W` shifted by
`lo`, together with the end flags: the top row flag is the span, and the column flag zero is present.
For the caps this gives `X_B = {δ} ∪ (X_W ∩ (0, δ))`, `Y_B = Y_W ∩ [0, δ)`,
`X_D = (X_W ∩ (w, v]) - w` and `Y_D = {0} ∪ ((Y_W ∩ (w, v)) - w)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewRibbonRecognition.Comparison

variable {W : Diagram} {lo hi : ℤ}

theorem minContent_window (hD : IsConnectedSkew W) (hlo : lo ∈ contents W) (hhi : hi ∈ contents W)
    (hle : lo ≤ hi) (hl1 : diagLo W lo = diagHi W lo) (hh1 : diagLo W hi = diagHi W hi) :
    minContent (window W lo hi) = lo := by
  have hlo' : lo ∈ contents (window W lo hi) := (mem_contents_window lo).mpr ⟨hlo, le_rfl, hle⟩
  apply minContent_eq_of hlo'
  intro k hk
  exact ((mem_contents_window k).mp hk).2.1

/-- On a window, the word `B` at relative position `k` is the word of the diagram at `lo + k`. -/
theorem bitB_window (hlo : lo ∈ contents W) {k : ℤ} (hk1 : lo + 1 ≤ k) (hk2 : k ≤ hi)
    (hkc : k ∈ contents W) (hkc' : k - 1 ∈ contents W) :
    bitB (window W lo hi) k = bitB W k := by
  have a1 : k ∈ contents (window W lo hi) := (mem_contents_window k).mpr ⟨hkc, by omega, hk2⟩
  have a2 : k - 1 ∈ contents (window W lo hi) :=
    (mem_contents_window (k - 1)).mpr ⟨hkc', by omega, by omega⟩
  unfold bitB
  rw [diagHi_window a1, diagHi_window a2]

theorem bitA_window (hlo : lo ∈ contents W) {k : ℤ} (hk1 : lo + 1 ≤ k) (hk2 : k ≤ hi)
    (hkc : k ∈ contents W) (hkc' : k - 1 ∈ contents W) :
    bitA (window W lo hi) k = bitA W k := by
  have a1 : k ∈ contents (window W lo hi) := (mem_contents_window k).mpr ⟨hkc, by omega, hk2⟩
  have a2 : k - 1 ∈ contents (window W lo hi) :=
    (mem_contents_window (k - 1)).mpr ⟨hkc', by omega, by omega⟩
  unfold bitA
  rw [diagLo_window a1, diagLo_window a2]

section Cap

variable (hW : IsConnectedSkew W) (h0 : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi < (span W : ℤ))
  (hl : heightAt W lo = 1) (hh : heightAt W hi = 1)
include hW h0 hle hhi hl hh

private theorem window_data :
    IsConnectedSkew (normalize W) ∧ minContent (normalize W) = 0 ∧
      contents (normalize W) = Finset.Icc 0 ((span W : ℤ) - 1) ∧
      diagLo (normalize W) lo = diagHi (normalize W) lo ∧
      diagLo (normalize W) hi = diagHi (normalize W) hi := by
  have hN := isConnectedSkew_normalize hW
  have hmin : minContent (normalize W) = 0 := by
    have h1 := content_sw hN.2.1
    rw [MarkedInner.sw_normalize_eq hW] at h1
    simpa [content] using h1.symm
  have hmax := MarkedInner.maxContent_normalize hW
  have hc := (isConnectedSkew_iff_diagonal.mp hN).contents_eq
  refine ⟨hN, hmin, by rw [hc, hmin, hmax], ?_, ?_⟩
  · unfold heightAt height at hl; omega
  · unfold heightAt height at hh; omega

/-- The word `B` of the cap `W|_{[lo, hi]}` is that of `W`, shifted by `lo`. -/
theorem wordB_contentWindow {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ hi - lo) :
    SkewGluing.wordB (contentWindow W lo hi) k = SkewGluing.wordB W (lo + k) := by
  obtain ⟨hN, hmin, hcN, hl1, hh1⟩ := window_data hW h0 hle hhi hl hh
  have hlo : lo ∈ contents (normalize W) := by rw [hcN, Finset.mem_Icc]; omega
  have hhi' : hi ∈ contents (normalize W) := by rw [hcN, Finset.mem_Icc]; omega
  have hwc := isConnectedSkew_window hN hlo hhi' hle hl1 hh1
  have hspw := span_window hN hlo hhi' hle hl1 hh1
  have hmw := minContent_window hN hlo hhi' hle hl1 hh1
  have hsp := span_pos hW
  -- the cap is a translate of the window
  have e1 : SkewGluing.wordB (contentWindow W lo hi) k = SkewGluing.wordB (window (normalize W) lo hi) k :=
    wordB_translate hwc _ hk1 (by omega)
  have e2 : SkewGluing.wordB (window (normalize W) lo hi) k =
      bitB (window (normalize W) lo hi) (lo + k) := by
    unfold SkewGluing.wordB; rw [hmw]
  have hkc : lo + k ∈ contents (normalize W) := by rw [hcN, Finset.mem_Icc]; omega
  have hkc' : lo + k - 1 ∈ contents (normalize W) := by rw [hcN, Finset.mem_Icc]; omega
  have e3 := bitB_window (hi := hi) hlo (k := lo + k) (by omega) (by omega) hkc hkc'
  have e4 : bitB (normalize W) (lo + k) = SkewGluing.wordB (normalize W) (lo + k) := by
    unfold SkewGluing.wordB; rw [hmin, zero_add]
  have e5 : SkewGluing.wordB (normalize W) (lo + k) = SkewGluing.wordB W (lo + k) :=
    wordB_translate hW _ (by omega) (by omega)
  rw [e1, e2, e3, e4, e5]

theorem wordA_contentWindow {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ hi - lo) :
    SkewGluing.wordA (contentWindow W lo hi) k = SkewGluing.wordA W (lo + k) := by
  obtain ⟨hN, hmin, hcN, hl1, hh1⟩ := window_data hW h0 hle hhi hl hh
  have hlo : lo ∈ contents (normalize W) := by rw [hcN, Finset.mem_Icc]; omega
  have hhi' : hi ∈ contents (normalize W) := by rw [hcN, Finset.mem_Icc]; omega
  have hwc := isConnectedSkew_window hN hlo hhi' hle hl1 hh1
  have hspw := span_window hN hlo hhi' hle hl1 hh1
  have hmw := minContent_window hN hlo hhi' hle hl1 hh1
  have hsp := span_pos hW
  have e1 : SkewGluing.wordA (contentWindow W lo hi) k = SkewGluing.wordA (window (normalize W) lo hi) k :=
    wordA_translate hwc _ hk1 (by omega)
  have e2 : SkewGluing.wordA (window (normalize W) lo hi) k =
      bitA (window (normalize W) lo hi) (lo + k) := by
    unfold SkewGluing.wordA; rw [hmw]
  have hkc : lo + k ∈ contents (normalize W) := by rw [hcN, Finset.mem_Icc]; omega
  have hkc' : lo + k - 1 ∈ contents (normalize W) := by rw [hcN, Finset.mem_Icc]; omega
  have e3 := bitA_window (hi := hi) hlo (k := lo + k) (by omega) (by omega) hkc hkc'
  have e4 : bitA (normalize W) (lo + k) = SkewGluing.wordA (normalize W) (lo + k) := by
    unfold SkewGluing.wordA; rw [hmin, zero_add]
  have e5 : SkewGluing.wordA (normalize W) (lo + k) = SkewGluing.wordA W (lo + k) :=
    wordA_translate hW _ (by omega) (by omega)
  rw [e1, e2, e3, e4, e5]

/-- **The row beta list of a cap.**  For `1 ≤ k ≤ hi - lo`, `k ∈ X_C ↔ lo + k ∈ X_W`. -/
theorem betaX_contentWindow {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ hi - lo) :
    k ∈ betaX (contentWindow W lo hi) ↔ lo + k ∈ betaX W := by
  have hC := (contentWindow_connected hW h0 hle hhi hl hh)
  have a := wordB_eq_betaX hC.1 hk1 (by rw [hC.2]; omega)
  have b := wordB_eq_betaX hW (k := lo + k) (by omega) (by omega)
  have c := wordB_contentWindow hW h0 hle hhi hl hh hk1 hk2
  rw [a, b] at c
  by_cases h1 : k ∈ betaX (contentWindow W lo hi) <;> by_cases h2 : lo + k ∈ betaX W <;>
    simp_all

/-- **The column beta list of a cap.**  For `1 ≤ k ≤ hi - lo`, `k ∈ Y_C ↔ lo + k ∈ Y_W`. -/
theorem betaY_contentWindow {k : ℤ} (hk1 : 1 ≤ k) (hk2 : k ≤ hi - lo) :
    k ∈ betaY (contentWindow W lo hi) ↔ lo + k ∈ betaY W := by
  have hC := (contentWindow_connected hW h0 hle hhi hl hh)
  have a := wordA_eq_betaY hC.1 hk1 (by rw [hC.2]; omega)
  have b := wordA_eq_betaY hW (k := lo + k) (by omega) (by omega)
  have c := wordA_contentWindow hW h0 hle hhi hl hh hk1 hk2
  rw [a, b] at c
  by_cases h1 : k ∈ betaY (contentWindow W lo hi) <;> by_cases h2 : lo + k ∈ betaY W <;>
    simp_all

end Cap

end SkewRibbonRecognition.Endpoints
