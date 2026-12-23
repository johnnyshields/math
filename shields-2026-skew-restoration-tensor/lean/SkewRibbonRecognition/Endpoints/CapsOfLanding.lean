-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CapsOfLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CapsOfLanding.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CapsOfLanding.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CapFlags
import SkewRibbonRecognition.Endpoints.CapRelations
import SkewRibbonRecognition.Endpoints.SpliceWords
import SkewCoframeRigidity.FixedCap.SpliceIdentity

/-!
# The caps of a landing are caps of the finer window

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

For a positive original upper width `0 < w < v` with the two pinches of `ph:pinches`, the beta
diagram of the cap `B = W|_{[0, δ-1]}` is a cap of that of `W`, and that of `D = W|_{[w, v-1]}` is a
left cap shifted by `w`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison

variable (L : LandingData) {s t : ℤ}

section

variable (hW : IsConnectedSkew L.μ.W) (hspan : (span L.μ.W : ℤ) = L.μ.width)
  (hw0 : 0 < L.w) (hwv : (L.w : ℤ) < L.μ.width) (hp : Pinches L s t)
include hW hspan hw0 hwv hp

theorem capB_isCapOf :
    IsCapOf (betaDiagramOf (cellProfile L.μ.W).2) (betaDiagramOf (cellProfile (capB L)).2) := by
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hb : capB L = contentWindow L.μ.W 0 (L.δ - 1) := by
    simp [capB, Nat.pos_iff_ne_zero.mp hw0]
  have hlast : heightAt L.μ.W (L.δ - 1) = 1 := hp.2.2.2
  have hC := contentWindow_connected hW (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
    (heightAt_zero hW) hlast
  have htop : (cellProfile (capB L)).2.xi 0 = L.δ := by
    rw [xi_zero_cellProfile (by rw [hb]; exact hC.1), hb, hC.2]; ring
  have htopW : (cellProfile L.μ.W).2.xi 0 = L.μ.width := by rw [xi_zero_cellProfile hW, hspan]
  refine isCapOf_of_flags _ _ (by rw [htop, htopW]; omega) (fun k h1 h2 => ?_) (fun k h1 h2 => ?_)
  · have := betaX_contentWindow hW (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
      (heightAt_zero hW) hlast (k := k) h1 (by rw [htop] at h2; omega)
    rw [← hb, mem_betaX_iff, mem_betaX_iff] at this
    simpa using this
  · have := betaY_contentWindow hW (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
      (heightAt_zero hW) hlast (k := k) h1 (by rw [htop] at h2; omega)
    rw [← hb, mem_betaY_iff, mem_betaY_iff] at this
    simpa using this

theorem capD_isLeftCapOf :
    IsLeftCapOf (betaDiagramOf (cellProfile L.μ.W).2) (betaDiagramOf (cellProfile (capD L)).2)
      (L.w : ℤ) := by
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hb : capD L = contentWindow L.μ.W (L.w : ℤ) ((L.μ.width : ℤ) - 1) := by
    simp [capD, Nat.pos_iff_ne_zero.mp hw0]
  have hl : heightAt L.μ.W (L.w : ℤ) = 1 := hp.2.2.1
  have hh : heightAt L.μ.W ((L.μ.width : ℤ) - 1) = 1 := by
    have := heightAt_last hW; rwa [hspan] at this
  have hC := contentWindow_connected hW (lo := (L.w : ℤ)) (hi := (L.μ.width : ℤ) - 1)
    (by omega) (by omega) (by omega) hl hh
  have htop : (cellProfile (capD L)).2.xi 0 = L.δ := by
    rw [xi_zero_cellProfile (by rw [hb]; exact hC.1), hb, hC.2]; omega
  have htopW : (cellProfile L.μ.W).2.xi 0 = L.μ.width := by rw [xi_zero_cellProfile hW, hspan]
  refine isLeftCapOf_of_flags _ _ (L.w : ℤ) (by omega) (by rw [htop, htopW]; omega)
    (fun k h1 h2 => ?_) (fun k h1 h2 => ?_)
  · have := betaX_contentWindow hW (lo := (L.w : ℤ)) (hi := (L.μ.width : ℤ) - 1) (by omega)
      (by omega) (by omega) hl hh (k := k) h1 (by rw [htop] at h2; omega)
    rw [← hb, mem_betaX_iff, mem_betaX_iff] at this
    simpa [add_comm] using this
  · have := betaY_contentWindow hW (lo := (L.w : ℤ)) (hi := (L.μ.width : ℤ) - 1) (by omega)
      (by omega) (by omega) hl hh (k := k) h1 (by rw [htop] at h2; omega)
    rw [← hb, mem_betaY_iff, mem_betaY_iff] at this
    simpa [add_comm] using this


variable {L' : Type*} [Field L'] (h : ℕ → L')

theorem capB_xi_zero : (cellProfile (capB L)).2.xi 0 = L.δ := by
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hb : capB L = contentWindow L.μ.W 0 (L.δ - 1) := by
    simp [capB, Nat.pos_iff_ne_zero.mp hw0]
  have hlast : heightAt L.μ.W (L.δ - 1) = 1 := hp.2.2.2
  have hC := contentWindow_connected hW (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
    (heightAt_zero hW) hlast
  rw [xi_zero_cellProfile (by rw [hb]; exact hC.1), hb, hC.2]; ring

theorem capD_xi_zero : (cellProfile (capD L)).2.xi 0 = L.δ := by
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hb : capD L = contentWindow L.μ.W (L.w : ℤ) ((L.μ.width : ℤ) - 1) := by
    simp [capD, Nat.pos_iff_ne_zero.mp hw0]
  have hl : heightAt L.μ.W (L.w : ℤ) = 1 := hp.2.2.1
  have hh : heightAt L.μ.W ((L.μ.width : ℤ) - 1) = 1 := by
    have := heightAt_last hW; rwa [hspan] at this
  have hC := contentWindow_connected hW (lo := (L.w : ℤ)) (hi := (L.μ.width : ℤ) - 1)
    (by omega) (by omega) (by omega) hl hh
  rw [xi_zero_cellProfile (by rw [hb]; exact hC.1), hb, hC.2]; omega

/-- **`G_B = (G_W)_{<δ}`** on the landing. -/
theorem capB_coframe_coeff
    (hWu : IsUnit (properMatrixOf h (betaDiagramOf (cellProfile L.μ.W).2)).det)
    (hBu : IsUnit (properMatrixOf h (betaDiagramOf (cellProfile (capB L)).2)).det) (n : ℕ) :
    (coframeOf h (betaDiagramOf (cellProfile (capB L)).2)).coeff n =
      if n < L.δ.toNat then (coframeOf h (betaDiagramOf (cellProfile L.μ.W).2)).coeff n else 0 := by
  have := coframeOf_cap_coeff h (capB_isCapOf L hW hspan hw0 hwv hp) hWu hBu n
  have e := capB_xi_zero L hW hspan hw0 hwv hp
  simpa [betaDiagramOf, e] using this

/-- **`C_D = (C_W)_{<δ}`** on the landing. -/
theorem capD_coframe_coeff
    (hWu : IsUnit (properMatrixOf h (betaDiagramOf (cellProfile L.μ.W).2)).det)
    (hDu : IsUnit (properMatrixOf h (betaDiagramOf (cellProfile (capD L)).2)).det) (n : ℕ) :
    (leftCoframeOf h (betaDiagramOf (cellProfile (capD L)).2)).coeff n =
      if n < L.δ.toNat then
        (leftCoframeOf h (betaDiagramOf (cellProfile L.μ.W).2)).coeff n else 0 := by
  have := leftCoframeOf_cap_coeff h (capD_isLeftCapOf L hW hspan hw0 hwv hp) hWu hDu n
  have e := capD_xi_zero L hW hspan hw0 hwv hp
  simpa [betaDiagramOf, e] using this

end

end SkewRibbonRecognition.Endpoints
