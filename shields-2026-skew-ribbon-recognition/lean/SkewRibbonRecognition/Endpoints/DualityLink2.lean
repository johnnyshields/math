/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Endpoints.DualityLink
import SkewRibbonRecognition.Endpoints.SplicePartA

/-!
# The two slot heights of the finer's lower copy

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`).

With contacts `s = v`, `t = 0` of the finer, the extreme diagonals of its connected lower copy
have height one (`finer_extreme_heights`), and the heights of the two slots are read off the mark's
phases: `h_W(w - 1) = 1 + [s' < w]` and `h_W(δ) = 1 + [0 < t']` (`slot_heights`).  The duality
`s' = w ↔ t' = 0` is therefore the single equality `h_W(w - 1) = h_W(δ)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewGluing.MarkedInner SkewRibbonRecognition.Comparison

/-- The extreme diagonals of the finer's lower copy are single cells. -/
theorem finer_extreme_heights (L : LandingData) (hW : L.μ.W.Nonempty) :
    heightAt L.μ.W 0 = 1 ∧ heightAt L.μ.W (L.μ.widthZ - 1) = 1 := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hWspan : (span L.μ.W : ℤ) = L.μ.widthZ := rfl
  exact ⟨heightAt_zero hWc, by rw [← hWspan]; exact heightAt_last hWc⟩

/-- The slot heights in terms of the mark's phases. -/
theorem slot_heights (L : LandingData) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases L.μ.widthZ 0) (hw : (L.w : ℤ) < L.μ.widthZ) (ω : MarkedInner)
    (hω : ω.IsLegalNonempty) (hE : ω.E = L.E) (hωw : (ω.width : ℤ) = L.w) {s' t' : ℤ}
    (hph' : ω.IsPhases s' t') (hw0 : 0 < L.w) :
    heightAt L.μ.W ((L.w : ℤ) - 1) = 1 + (if s' = ω.widthZ then 0 else 1) ∧
      heightAt L.μ.W L.δ = 1 + (if t' = 0 then 0 else 1) := by
  have hwz : ω.widthZ = L.w := hωw
  obtain ⟨p0, p1⟩ := finer_extreme_heights L hW
  have k0 := mark_window_height L hW hph hw ω hω hE hωw hph' (a := 0) le_rfl (by omega)
  have k1 := mark_window_height L hW hph hw ω hω hE hωw hph' (a := (L.w : ℤ) - 1) (by omega)
    (by omega)
  have e : L.δ + ((L.w : ℤ) - 1) = L.μ.widthZ - 1 := by
    have : L.δ = L.μ.widthZ - L.w := rfl
    omega
  rw [e] at k1
  simp only [add_zero] at k0
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hph'
  have hδ : L.δ = L.μ.widthZ - L.w := rfl
  have i0 : ¬ L.μ.widthZ ≤ 0 := by omega
  have i1 : ¬ L.μ.widthZ ≤ (L.w : ℤ) - 1 := by omega
  have i2 : ¬ (L.w : ℤ) - 1 < 0 := by omega
  have i3 : ¬ ((L.w : ℤ) - 1 + L.δ) < 0 := by
    omega
  have i4 : ¬ s' ≤ 0 := by omega
  have i5 : ¬ L.δ + 0 < 0 := by omega
  have i6 : ¬ L.δ < 0 := by omega
  simp only [i0, i1, i2, i4, i5, i6, ite_false, p0, p1] at k0 k1
  refine ⟨?_, ?_⟩
  · by_cases hs : s' = ω.widthZ
    · have : ¬ s' ≤ (L.w : ℤ) - 1 := by omega
      simp only [this, hs, ite_false, ite_true] at k1 ⊢
      omega
    · have : s' ≤ (L.w : ℤ) - 1 := by omega
      simp only [this, hs, ite_false, ite_true] at k1 ⊢
      omega
  · by_cases ht : t' = 0
    · have : ¬ 0 < t' := by omega
      simp only [this, ht, ite_false, ite_true] at k0 ⊢
      omega
    · have : 0 < t' := by omega
      simp only [this, ht, ite_false, ite_true] at k0 ⊢
      omega

/-- The duality is exactly equality of the two slot heights. -/
theorem mark_phase_duality_iff (L : LandingData) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases L.μ.widthZ 0) (hw : (L.w : ℤ) < L.μ.widthZ) (ω : MarkedInner)
    (hω : ω.IsLegalNonempty) (hE : ω.E = L.E) (hωw : (ω.width : ℤ) = L.w) {s' t' : ℤ}
    (hph' : ω.IsPhases s' t') (hw0 : 0 < L.w) :
    (s' = ω.widthZ ↔ t' = 0) ↔ heightAt L.μ.W ((L.w : ℤ) - 1) = heightAt L.μ.W L.δ := by
  obtain ⟨a, b⟩ := slot_heights L hW hph hw ω hω hE hωw hph' hw0
  rw [a, b]
  split_ifs <;> simp_all

/-- With the slot heights equal, the duality holds with no further input. -/
theorem mark_phase_duality' (L : LandingData) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases L.μ.widthZ 0) (hw : (L.w : ℤ) < L.μ.widthZ) (ω : MarkedInner)
    (hω : ω.IsLegalNonempty) (hE : ω.E = L.E) (hωw : (ω.width : ℤ) = L.w) {s' t' : ℤ}
    (hph' : ω.IsPhases s' t') (hw0 : 0 < L.w)
    (p1 : heightAt L.μ.W ((L.w : ℤ) - 1) = heightAt L.μ.W L.δ) : s' = ω.widthZ ↔ t' = 0 :=
  (mark_phase_duality_iff L hW hph hw ω hω hE hωw hph' hw0).mpr p1

end SkewRibbonRecognition.Endpoints
