-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionLabelInj.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionLabelInj.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionLabelInj.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionRowVertex

/-!
# The labels of the native-plus-port list are distinct

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): the native labels have residue in `B₊ ∪ B₋` modulo `r`, a port label `r x + s` has
residue `s ∈ [0, v] ∖ B₊`, so the row labels of the native-plus-port list are pairwise distinct
(`native_port_label_injective`) when the port values are distinct.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section labelInj

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ}

theorem chain_label_residue (hr : 0 < r) (hv : v < r) (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v)
    (hm : ∀ x ∈ Bm, v < x ∧ x ≤ r - 1) {n : ℕ} {z : ℤ}
    (hz : z ∈ chainUnion (nativeBlock r Bp Bm) n) :
    ∃ j : ℤ, ∃ b, (b ∈ Bp ∨ b ∈ Bm) ∧ z = r * j + b := by
  obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hz
  unfold nativeBlock shiftSet at ha
  split_ifs at ha with h
  · obtain ⟨b, hb, hbz⟩ := Finset.mem_image.1 ha
    exact ⟨((a / 2 : ℕ) : ℤ), b, Or.inl hb, by rw [← hbz]; ring⟩
  · obtain ⟨b, hb, hbz⟩ := Finset.mem_image.1 ha
    exact ⟨((a / 2 : ℕ) : ℤ), b, Or.inr hb, by rw [← hbz]; ring⟩

/-- **The row labels of the native-plus-port list are distinct.** -/
theorem native_port_label_injective (hr : 0 < r) (hv : v < r) (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v)
    (hm : ∀ x ∈ Bm, v < x ∧ x ≤ r - 1) {n k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) n).card = k) {m : Type*} (xs : m → ℕ)
    (hxs : Function.Injective xs) {s : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsB : s ∉ Bp) :
    Function.Injective (Sum.elim (fun i => (chainUnion (nativeBlock r Bp Bm) n).orderEmbOfFin hI i)
      (fun x => r * (xs x : ℤ) + s)) := by
  have cross : ∀ (i : Fin k) (x : m),
      (chainUnion (nativeBlock r Bp Bm) n).orderEmbOfFin hI i ≠ r * (xs x : ℤ) + s := by
    intro i x h
    obtain ⟨j, b, hb, hz⟩ := chain_label_residue hr hv hp hm
      (Finset.orderEmbOfFin_mem (chainUnion (nativeBlock r Bp Bm) n) hI i)
    have hb' : 0 ≤ b ∧ b < r := by
      rcases hb with hb | hb
      · have := hp b hb; omega
      · have := hm b hb; omega
    have hjx : j = xs x := by
      have h1 : r * (j - xs x) = s - b := by linarith
      have h2 : j - xs x < 1 := by
        by_contra hcon
        have : r * (j - xs x) ≥ r * 1 := Int.mul_le_mul_of_nonneg_left (by omega) hr.le
        omega
      have h3 : j - xs x > -1 := by
        by_contra hcon
        have : r * (j - xs x) ≤ r * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) hr.le
        omega
      omega
    have hbs : b = s := by rw [hjx] at hz; omega
    rcases hb with hb | hb
    · exact hsB (hbs ▸ hb)
    · have := hm b hb; omega
  intro a b hab
  rcases a with i | x <;> rcases b with j | y
  · simp only [Sum.elim_inl] at hab
    exact congrArg Sum.inl
      ((Finset.orderEmbOfFin (chainUnion (nativeBlock r Bp Bm) n) hI).injective hab)
  · exact absurd hab (cross i y)
  · exact absurd hab.symm (cross j x)
  · simp only [Sum.elim_inr] at hab
    have h' : r * (xs x : ℤ) = r * xs y := by linarith
    exact congrArg Sum.inr (hxs (by exact_mod_cast mul_left_cancel₀ hr.ne' h'))

end labelInj

end SkewRibbonRecognition
