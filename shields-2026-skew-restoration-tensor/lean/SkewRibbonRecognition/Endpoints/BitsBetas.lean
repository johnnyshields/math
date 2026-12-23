-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/BitsBetas.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/BitsBetas.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/BitsBetas.lean (dependency closure of the cell admission)
import SkewClassInflation.InflateBridge
import SkewRibbonRecognition.Comparison.EndpointData

/-!
# Boundary words and beta lists of a connected diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

On the internal positions `1 ≤ k < N`, the bit `B_k = h_{k-1} - h_k` of a connected diagram `D` is
the indicator of `k` in the row beta list `X_D`, and `A_k = ℓ_{k-1} - ℓ_k` is the indicator of `k` in
the column beta list `Y_D`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewRibbonRecognition.Comparison

theorem mem_betaX_iff {D : Diagram} {k : ℤ} : k ∈ betaX D ↔ ∃ i, (cellProfile D).2.xi i = k := by
  unfold betaX; simp

theorem mem_betaY_iff {D : Diagram} {k : ℤ} : k ∈ betaY D ↔ ∃ i, (cellProfile D).2.zeta i = k := by
  unfold betaY; simp

/-- The cell diagram of the converted profile is the cell diagram of the original. -/
theorem profileCells_ofGluing {n : ℕ} (P : SkewGluing.Profile n) :
    SkewClassInflation.profileCells (SkewClassInflation.ofGluingProfile P) = P.cells := rfl

open Classical in
/-- **The word `B` is the indicator of the row beta list.** -/
theorem wordB_eq_betaX {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < (span D : ℤ)) : SkewGluing.wordB D k = if k ∈ betaX D then 1 else 0 := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  set P := (cellProfile D).2 with hP
  have hsd : span D = span P.cells := by
    have := span_translate (D := P.cells) v
    rwa [← hv] at this
  have hspc : (span P.cells : ℤ) = P.xi 0 := Profile.span_cells P
  have hcells : IsConnectedSkew P.cells := P.isConnectedSkew_cells
  have h := wordB_translate hcells v (k := k) h1 (by omega)
  rw [← hv] at h
  rw [h]
  have hk0 : k < P.xi 0 := by omega
  have h3 := SkewClassInflation.Profile.bitB_profileCells
    (SkewClassInflation.ofGluingProfile P) h1 hk0
  have hmin : minContent P.cells = 0 :=
    SkewClassInflation.Profile.minContent_profileCells (SkewClassInflation.ofGluingProfile P)
  unfold SkewGluing.wordB
  rw [hmin, zero_add]
  have h4 : bitB P.cells k = SkewClassInflation.Profile.wordB (SkewClassInflation.ofGluingProfile P) k :=
    h3
  rw [h4]
  unfold SkewClassInflation.Profile.wordB
  have hiff : (∃ i, (SkewClassInflation.ofGluingProfile P).xi i = k) ↔ k ∈ betaX D := by
    rw [mem_betaX_iff]; exact Iff.rfl
  simp only [hiff]

open Classical in
/-- **The word `A` is the indicator of the column beta list.** -/
theorem wordA_eq_betaY {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < (span D : ℤ)) : SkewGluing.wordA D k = if k ∈ betaY D then 1 else 0 := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  set P := (cellProfile D).2 with hP
  have hsd : span D = span P.cells := by
    have := span_translate (D := P.cells) v
    rwa [← hv] at this
  have hspc : (span P.cells : ℤ) = P.xi 0 := Profile.span_cells P
  have hcells : IsConnectedSkew P.cells := P.isConnectedSkew_cells
  have h := wordA_translate hcells v (k := k) h1 (by omega)
  rw [← hv] at h
  rw [h]
  have hk0 : k < P.xi 0 := by omega
  have h3 := SkewClassInflation.Profile.bitA_profileCells
    (SkewClassInflation.ofGluingProfile P) h1 hk0
  have hmin : minContent P.cells = 0 :=
    SkewClassInflation.Profile.minContent_profileCells (SkewClassInflation.ofGluingProfile P)
  unfold SkewGluing.wordA
  rw [hmin, zero_add]
  have h4 : bitA P.cells k = SkewClassInflation.Profile.wordA (SkewClassInflation.ofGluingProfile P) k :=
    h3
  rw [h4]
  unfold SkewClassInflation.Profile.wordA
  have hiff : (∃ i, (SkewClassInflation.ofGluingProfile P).zeta i = k) ↔ k ∈ betaY D := by
    rw [mem_betaY_iff]; exact Iff.rfl
  simp only [hiff]

end SkewRibbonRecognition.Endpoints
