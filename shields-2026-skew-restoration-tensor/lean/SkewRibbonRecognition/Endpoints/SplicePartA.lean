-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SplicePartA.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SplicePartA.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SplicePartA.lean (dependency closure of the cell admission)
import SkewGluing.Decoder.Words
import SkewRibbonRecognition.Endpoints.ContentWindow
import SkewRibbonRecognition.Endpoints.EndpointIncidence

/-!
# The structural half of the endpoint splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The caps `B = W|_{[0, δ-1]}` and `D = W|_{[w, v-1]}` are connected diagrams of span `δ`: their
extreme diagonals are the singleton end diagonals of `W` and the two pinch diagonals of
`ph:pinches`.  The splices `S = D ◁ J` and `T = J ◁ B` of connected profiles are connected, and
this needs no hypothesis because every profile is connected.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence SkewCoframeRigidity

/-- Every profile has connected beta diagram. -/
theorem betaDiagramOf_connected {n : ℕ} (P : Profile n) : (betaDiagramOf P).Connected := by
  refine ⟨Nat.succ_pos n, fun i hi => ?_⟩
  have := P.zeta_le_xi_succ ⟨i.val, by omega⟩
  simpa [betaDiagramOf, Fin.ext_iff] using this

theorem spliceS_connected (L : LandingData) : (spliceS L).Connected := by
  unfold spliceS profileSplice spliceOfProfiles
  exact splice_connected _ _ _ _ (betaDiagramOf_connected _) (betaDiagramOf_connected _)

theorem spliceT_connected (L : LandingData) : (spliceT L).Connected := by
  unfold spliceT profileSplice spliceOfProfiles
  exact splice_connected _ _ _ _ (betaDiagramOf_connected _) (betaDiagramOf_connected _)

/-- A connected diagram has height one on its first diagonal. -/
theorem heightAt_zero {W : Diagram} (hW : IsConnectedSkew W) : heightAt W 0 = 1 := by
  have hN := isConnectedSkew_iff_diagonal.mp (isConnectedSkew_normalize hW)
  have hmin : minContent (normalize W) = 0 := by
    have h1 := content_sw (isConnectedSkew_normalize hW).2.1
    rw [MarkedInner.sw_normalize_eq hW] at h1
    simpa [content] using h1.symm
  have hmax := MarkedInner.maxContent_normalize hW
  have hc := hN.contents_eq
  have hk : (0 : ℤ) ∈ contents (normalize W) := by
    rw [hc, Finset.mem_Icc]; have := span_pos hW; omega
  have hnb : (0 : ℤ) - 1 ∉ contents (normalize W) := by
    rw [hc, Finset.mem_Icc]; omega
  have := hN.2.2.2.2 0 hk (Or.inl hnb)
  unfold heightAt height; omega

/-- A connected diagram has height one on its last diagonal. -/
theorem heightAt_last {W : Diagram} (hW : IsConnectedSkew W) :
    heightAt W ((span W : ℤ) - 1) = 1 := by
  have hN := isConnectedSkew_iff_diagonal.mp (isConnectedSkew_normalize hW)
  have hmin : minContent (normalize W) = 0 := by
    have h1 := content_sw (isConnectedSkew_normalize hW).2.1
    rw [MarkedInner.sw_normalize_eq hW] at h1
    simpa [content] using h1.symm
  have hmax := MarkedInner.maxContent_normalize hW
  have hc := hN.contents_eq
  have hsp := span_eq_of_isConnectedSkew hW
  have hsp1 := span_pos hW
  have hk : (span W : ℤ) - 1 ∈ contents (normalize W) := by
    rw [hc, Finset.mem_Icc]; omega
  have hnb : (span W : ℤ) - 1 + 1 ∉ contents (normalize W) := by
    rw [hc, Finset.mem_Icc]; omega
  have := hN.2.2.2.2 _ hk (Or.inr hnb)
  unfold heightAt height; omega

variable (L : LandingData)

/-- The cap `B` is a connected diagram of span `δ`. -/
theorem capB_connected {s t : ℤ} (hW : IsConnectedSkew L.μ.W) (hwv : (L.w : ℤ) < L.μ.width)
    (hspan : (span L.μ.W : ℤ) = L.μ.width) (hp : Pinches L s t) :
    IsConnectedSkew (capB L) ∧ (span (capB L) : ℤ) = L.δ := by
  unfold capB
  by_cases h0 : L.w = 0
  · simp only [h0, ite_true]
    refine ⟨hW, ?_⟩
    unfold LandingData.δ; rw [hspan, h0]; simp
  · simp only [h0, ite_false]
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    have := contentWindow_connected hW (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
      (heightAt_zero hW) hp.2.2.2
    exact ⟨this.1, by rw [this.2]; ring⟩

/-- The cap `D` is a connected diagram of span `δ`. -/
theorem capD_connected {s t : ℤ} (hW : IsConnectedSkew L.μ.W) (hwv : (L.w : ℤ) < L.μ.width)
    (hspan : (span L.μ.W : ℤ) = L.μ.width) (hp : Pinches L s t) :
    IsConnectedSkew (capD L) ∧ (span (capD L) : ℤ) = L.δ := by
  unfold capD
  by_cases h0 : L.w = 0
  · simp only [h0, ite_true]
    refine ⟨hW, ?_⟩
    unfold LandingData.δ; rw [hspan, h0]; simp
  · simp only [h0, ite_false]
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    have hl := heightAt_last hW
    rw [hspan] at hl
    have := contentWindow_connected hW (lo := L.w) (hi := (L.μ.width : ℤ) - 1) (by omega)
      (by omega) (by omega) hp.2.2.1 hl
    exact ⟨this.1, by rw [this.2]; omega⟩

end SkewRibbonRecognition.Endpoints
