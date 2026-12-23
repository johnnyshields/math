-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeSplit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSubBlock
import SkewRibbonRecognition.Completion.SourceReductionBridgeESets
import SkewRibbonRecognition.Completion.SourceReductionWeightPot

/-!
# The marked and the private sublists of a native list

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The actual source
blocks and endpoint records"): the vertices of the native list `I_M` with even potential are the
union of the marked blocks `r j + B₊`, those with odd potential the union of the private blocks
`r j + B₋`.  In terms of the sorted list, the image of the positions of even (odd) potential is
the chain of the marked (private) blocks alone (`image_marked`, `image_private`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section split

variable {r v : ℤ} {Sp Sm : Finset ℤ} (hr : 0 < r) (hv : v < r) (hv0 : 0 ≤ v)
  (hp : ∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Sm, v < x ∧ x ≤ r - 1)

include hr hv hp in
theorem pot_qr_marked {q : ℕ} {b : ℤ} (hb : b ∈ Sp) : pot r v (q * r + b) = 2 * q := by
  obtain ⟨h0, h1⟩ := hp b hb
  unfold pot
  obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := q * r + b) (b := r) (r := b) (q := q) hr).2
    ⟨by ring, h0, by omega⟩
  rw [e1, e2, if_pos h1]; ring

include hr hv hv0 hm in
theorem pot_qr_private {q : ℕ} {b : ℤ} (hb : b ∈ Sm) : pot r v (q * r + b) = 2 * q + 1 := by
  obtain ⟨h0, h1⟩ := hm b hb
  unfold pot
  obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := q * r + b) (b := r) (r := b) (q := q) hr).2
    ⟨by ring, by omega, by omega⟩
  rw [e1, e2, if_neg (by omega)]

variable (M : ℕ) {k : ℕ} (hL : (chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).card = k)

include hr hv hv0 hp hm in
/-- **The marked positions of a native list.** -/
theorem image_marked :
    ((univ.filter fun a : Fin k =>
        pot r v ((chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin hL a) % 2 = 0).image
      ((chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin hL)) =
      chainUnion (nativeBlock r Sp ∅) (2 * M + 1) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hx := (chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin_mem hL a
    rcases (mem_chainUnion_native r Sp Sm M _).1 hx with h | ⟨q, hq, b, hb, hxe⟩
    · exact (mem_chainUnion_native r Sp ∅ M _).2 (Or.inl h)
    · exfalso
      rw [hxe, pot_qr_private hr hv hv0 hm hb] at ha
      omega
  · intro hx
    have hx' : x ∈ chainUnion (nativeBlock r Sp Sm) (2 * M + 1) := by
      rcases (mem_chainUnion_native r Sp ∅ M _).1 hx with h | ⟨q, hq, b, hb, hxe⟩
      · exact (mem_chainUnion_native r Sp Sm M _).2 (Or.inl h)
      · simp at hb
    obtain ⟨a, rfl⟩ : ∃ a, (chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin hL a = x := by
      have := (chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).range_orderEmbOfFin hL
      have hmem : x ∈ Set.range ((chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin hL) := by
        rw [this]; exact hx'
      exact hmem
    refine ⟨a, ?_, rfl⟩
    rcases (mem_chainUnion_native r Sp ∅ M _).1 hx with ⟨q, hq, b, hb, hxe⟩ | ⟨q, hq, b, hb, hxe⟩
    · rw [hxe, pot_qr_marked hr hv hp hb]; omega
    · simp at hb

include hr hv hv0 hp hm in
/-- **The private positions of a native list.** -/
theorem image_private :
    ((univ.filter fun a : Fin k =>
        ¬ (pot r v ((chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin hL a) % 2 = 0)).image
      ((chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin hL)) =
      chainUnion (nativeBlock r ∅ Sm) (2 * M + 1) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hx := (chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin_mem hL a
    rcases (mem_chainUnion_native r Sp Sm M _).1 hx with ⟨q, hq, b, hb, hxe⟩ | h
    · exfalso
      rw [hxe, pot_qr_marked hr hv hp hb] at ha
      omega
    · exact (mem_chainUnion_native r ∅ Sm M _).2 (Or.inr h)
  · intro hx
    have hx' : x ∈ chainUnion (nativeBlock r Sp Sm) (2 * M + 1) := by
      rcases (mem_chainUnion_native r ∅ Sm M _).1 hx with ⟨q, hq, b, hb, hxe⟩ | h
      · simp at hb
      · exact (mem_chainUnion_native r Sp Sm M _).2 (Or.inr h)
    obtain ⟨a, rfl⟩ : ∃ a, (chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin hL a = x := by
      have := (chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).range_orderEmbOfFin hL
      have hmem : x ∈ Set.range ((chainUnion (nativeBlock r Sp Sm) (2 * M + 1)).orderEmbOfFin hL) := by
        rw [this]; exact hx'
      exact hmem
    refine ⟨a, ?_, rfl⟩
    rcases (mem_chainUnion_native r ∅ Sm M _).1 hx with ⟨q, hq, b, hb, hxe⟩ | ⟨q, hq, b, hb, hxe⟩
    · simp at hb
    · rw [hxe, pot_qr_private hr hv hv0 hm hb]; omega

end split

end SkewRibbonRecognition
