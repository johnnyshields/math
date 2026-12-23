-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/EndpointIncidence.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/EndpointIncidence.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/EndpointIncidence.lean (dependency closure of the cell admission)
import SkewGluing.Decoder.Native
import SkewRibbonRecognition.Endpoints.EndpointHeights
import SkewRibbonRecognition.Comparison.EndpointData

/-!
# The endpoint incidence formulas on the landing data

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:pinches`).

The first and last `r` diagonals of the source `E = V ∘_μ J` are those of `J`, so the heights of
`E` at the upper's private diagonals `w` and `Q - 1` are heights of `J` on a lower and an upper
marked diagonal.  `endpoint_incidence` states the two endpoint formulas of `ph:pinches` for a
finer with nonempty lower copy and middle phases `s`, `t`, and `pinches_of_landing` finishes
`ph:pinches` from the singleton source heights.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewGluing.MarkedInner SkewRibbonRecognition.Comparison

variable {ω : MarkedInner} {D : Diagram}

/-- The height of the composite on one of the first `q` diagonals is that of `E`. -/
theorem height_compose_first (hω : ω.IsLegal) (hD : IsConnectedSkew D) {j : ℤ} (h0 : 0 ≤ j)
    (h1 : j ≤ ω.period - 1) :
    height (ω.compose D) (minContent (ω.compose D) + j) = height ω.E (minContent ω.E + j) := by
  have := hω.diag_compose_first hD h0 h1
  unfold height
  omega

/-- The height of the composite on one of the last `q` diagonals is that of `E`. -/
theorem height_compose_last (hω : ω.IsLegal) (hD : IsConnectedSkew D) {k : ℤ}
    (hk1 : ((span D : ℤ) - 1) * ω.period + ω.width ≤ k)
    (hk2 : k ≤ (span (ω.compose D) : ℤ) - 1) :
    height (ω.compose D) (minContent (ω.compose D) + k) =
      height ω.E (minContent ω.E + (k - ((span D : ℤ) - 1) * ω.period)) := by
  have hq := hω.period_pos
  have hDne := hD.2.1
  have hsD := span_eq_of_isConnectedSkew hD
  have hmin := hω.minContent_compose hD
  have hN := span_compose hD hω
  have hcE := hω.1.contents_eq
  have hw : (0 : ℤ) ≤ ω.width := by positivity
  have hco : content (ω.origin D (ne D)) = maxContent D * ω.period := by
    rw [content_origin, content_ne hDne]
  have win := fun y (hy : minContent ω.E + maxContent D * ω.period + ω.width ≤ content y) =>
    hω.mem_compose_last hD hy
  have m2 : minContent (ω.compose D) + k - content (ω.origin D (ne D)) ∈ contents ω.E := by
    rw [hco, hcE, Finset.mem_Icc, hmin]
    constructor <;> nlinarith
  have d2 := diag_of_window_last win (k := minContent (ω.compose D) + k)
    (by rw [hmin]; nlinarith) m2
  have e2 : minContent (ω.compose D) + k - content (ω.origin D (ne D)) =
      minContent ω.E + (k - ((span D : ℤ) - 1) * ω.period) := by
    rw [hco, hmin]; nlinarith
  rw [e2] at d2
  unfold height
  omega

/-- The two endpoint incidence formulas of `ph:pinches`, for a finer with nonempty lower copy and
middle phases `s`, `t`, and an upper width `0 ≤ w < v`. -/
theorem endpoint_incidence (L : LandingData) {s t : ℤ} (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases s t) (hw : (L.w : ℤ) < L.μ.widthZ) : EndpointIncidence L s t := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hq := hl.width_lt_period
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hWspan : (span L.μ.W : ℤ) = L.μ.widthZ := rfl
  have hmW := hl.minContent_W
  have hN := span_compose L.connV L.legal
  have hM : (1 : ℤ) ≤ span L.V := by
    have := span_eq_of_isConnectedSkew L.connV
    have := minContent_le (maxContent_mem L.connV.2.1)
    omega
  have hEc : IsConnectedSkew L.E := by
    unfold LandingData.E; exact L.legal.isConnectedSkew_compose L.connV
  have hS : L.S = (span L.V : ℤ) * L.μ.period + L.μ.width := by
    unfold LandingData.S LandingData.E; exact hN
  have hwq : (L.w : ℤ) ≤ L.μ.period - 1 := by omega
  refine ⟨?_, ?_⟩
  · -- the first window
    have h1 := heightAt_eq hEc (k := (L.w : ℤ)) (by positivity) (by
      have : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width := hN
      unfold LandingData.E at *
      nlinarith [L.legal.period_pos])
    have h2 := height_compose_first L.legal L.connV (j := (L.w : ℤ)) (by positivity) hwq
    have h3 := height_E_lower hl hph (a := (L.w : ℤ)) (by positivity) (by omega)
    have h4 := heightAt_eq hWc (k := (L.w : ℤ)) (by positivity) (by omega)
    rw [hmW] at h4
    unfold LandingData.E at h1 ⊢
    rw [h1, h2, h3, h4]
  · -- the last window
    have hQ : L.Q - 1 = (span L.V : ℤ) * L.μ.period + L.μ.width - L.w - 1 := by
      unfold LandingData.Q; rw [hS]
    have hQ0 : 0 ≤ L.Q - 1 := by nlinarith [L.legal.period_pos]
    have hQS : L.Q - 1 < (span L.E : ℤ) := by
      have : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width := hN
      omega
    have h1 := heightAt_eq hEc hQ0 hQS
    have hk1 : ((span L.V : ℤ) - 1) * L.μ.period + L.μ.width ≤ L.Q - 1 := by
      rw [hQ]; nlinarith
    have h2 := height_compose_last L.legal L.connV hk1 (by omega)
    have e : L.Q - 1 - ((span L.V : ℤ) - 1) * L.μ.period = (L.δ - 1) + L.μ.period := by
      rw [hQ]; unfold LandingData.δ; ring
    rw [e] at h2
    have h3 := height_E_upper hl hph (a := L.δ - 1) (by unfold LandingData.δ; omega)
      (by unfold LandingData.δ; omega)
    have h4 := height_upper hl (a := L.δ - 1) (by unfold LandingData.δ; omega)
      (by unfold LandingData.δ; omega)
    have h5 := heightAt_eq hWc (k := L.δ - 1) (by unfold LandingData.δ; omega)
      (by unfold LandingData.δ; omega)
    rw [hmW] at h5
    have hmin : minContent L.E = minContent (L.μ.compose L.V) := rfl
    unfold LandingData.E at h1 ⊢
    rw [h1, h2, h3, h4, h5]
    have : (L.δ - 1 < t) ↔ (L.δ ≤ t) := by omega
    simp only [this]

/-- `ph:pinches` on the landing data of a finer with nonempty lower copy: the singleton source
heights at the upper's private diagonals `w` and `Q - 1` are the only inputs. -/
theorem pinches_of_landing (L : LandingData) {s t : ℤ} (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases s t) (hw : (L.w : ℤ) < L.μ.widthZ)
    (hE1 : heightAt L.E (L.w : ℤ) = 1) (hE2 : heightAt L.E (L.Q - 1) = 1) : Pinches L s t := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hWspan : (span L.μ.W : ℤ) = L.μ.widthZ := rfl
  exact pinches_of_incidence L s t (endpoint_incidence L hW hph hw) hE1 hE2 hWc
    (by omega) (by unfold LandingData.δ; omega) (by unfold LandingData.δ; omega)

/-- The private diagonals `w` and `Q - 1` of a legal mark `η` of the source are singletons, so the
source has height one there. -/
theorem singleton_heights (L : LandingData) (η : MarkedInner) (hη : η.IsLegal)
    (hE : η.E = L.E) (hw : (η.width : ℤ) = L.w) :
    heightAt L.E (L.w : ℤ) = 1 ∧ heightAt L.E (L.Q - 1) = 1 := by
  have hEc : IsConnectedSkew L.E := by
    unfold LandingData.E; exact L.legal.isConnectedSkew_compose L.connV
  have hEη : IsConnectedSkew η.E := by rw [hE]; exact hEc
  have hq := hη.period_pos
  have hwz : η.widthZ = (η.width : ℤ) := rfl
  have hspan : (span η.E : ℤ) = η.period + η.width := by
    by_cases hW : η.W = ∅
    · have h : η.IsLegalEmpty := ⟨hη, hW⟩
      have h0 := h.width_zero
      rw [h.span_eq]; omega
    · have h : η.IsLegalNonempty := ⟨hη, Finset.nonempty_iff_ne_empty.mpr hW⟩
      exact h.span_eq
  have hQ : L.Q = η.period := by
    unfold LandingData.Q LandingData.S
    rw [← hE]; omega
  have h1 := lo_w_eq_hi_w_of_legal hη
  have h2 := lo_pred_period_eq_hi_of_legal hη
  rw [← hE]
  constructor
  · rw [show (L.w : ℤ) = η.widthZ by omega, heightAt_eq hEη (by unfold widthZ; omega) (by omega)]
    unfold height; unfold lo hi at h1; omega
  · rw [hQ, heightAt_eq hEη (by omega) (by omega)]
    unfold height; unfold lo hi at h2
    omega

/-- `ph:pinches` for a legal upper mark `η` of the source `E`, of width `w`, over a finer with
nonempty lower copy: the four assertions with no further input. -/
theorem pinches_of_mark (L : LandingData) {s t : ℤ} (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases s t) (hw : (L.w : ℤ) < L.μ.widthZ) (η : MarkedInner) (hη : η.IsLegal)
    (hE : η.E = L.E) (hηw : (η.width : ℤ) = L.w) : Pinches L s t :=
  pinches_of_landing L hW hph hw (singleton_heights L η hη hE hηw).1
    (singleton_heights L η hη hE hηw).2

/-- `ph:pinches` for the original upper mark of a landing, over a finer with nonempty lower copy. -/
theorem pinches_of_original (L : LandingData) {s t : ℤ} (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases s t) (hw : (L.w : ℤ) < L.μ.widthZ) (O : OriginalMark L) :
    Pinches L s t :=
  pinches_of_mark L hW hph hw O.ω O.legal O.inner (by rw [O.width_eq])

end SkewRibbonRecognition.Endpoints
