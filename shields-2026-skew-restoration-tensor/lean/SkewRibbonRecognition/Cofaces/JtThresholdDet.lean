-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/JtThresholdDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/JtThresholdDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/JtThresholdDet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.JtSplitMem
import SkewRibbonRecognition.Cofaces.FixedBoardAgree

/-!
# The Jacobi-Trudi determinant of two finite sets factors at a threshold

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:source-chart`: for
finite sets of rows `A` and columns `B` of the same size with equally many entries at least `θ`,
the board of their decreasing enumerations is block triangular at the entries below `θ`, and its
determinant is the product of the determinants of the boards of the high parts and of the low
parts.

* `det_jtG_threshold`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

variable {K : Type*} [Field K]

/-- **The determinant of a board of two finite sets factors at a threshold with equal counts.** -/
theorem det_jtG_threshold (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (A B : Finset ℤ) {k : ℕ}
    (hA : A.card = k) (hB : B.card = k) (θ : ℤ) (c m : ℕ) (hk : k = c + m)
    (hc : (A.filter (θ ≤ ·)).card = c) (hc' : (B.filter (θ ≤ ·)).card = c)
    (hm : (A.filter (fun x => ¬ θ ≤ x)).card = m) (hm' : (B.filter (fun x => ¬ θ ≤ x)).card = m) :
    (jtG h (decEnum A hA) (decEnum B hB)).det =
      (jtG h (decEnum (A.filter (θ ≤ ·)) hc) (decEnum (B.filter (θ ≤ ·)) hc')).det *
        (jtG h (decEnum (A.filter (fun x => ¬ θ ≤ x)) hm)
          (decEnum (B.filter (fun x => ¬ θ ≤ x)) hm')).det := by
  classical
  subst hk
  set ξ := decEnum A hA with hξ
  set ζ := decEnum B hB with hζ
  have hξhi : ∀ i : Fin c, θ ≤ ξ (Fin.castAdd m i) := fun i =>
    (decEnum_lt_card_iff A hA θ _).mpr (by simp [hc])
  have hζhi : ∀ i : Fin c, θ ≤ ζ (Fin.castAdd m i) := fun i =>
    (decEnum_lt_card_iff B hB θ _).mpr (by simp [hc'])
  have hξlo : ∀ i : Fin m, ¬ θ ≤ ξ (Fin.natAdd c i) := fun i h1 => by
    have := (decEnum_lt_card_iff A hA θ _).mp h1
    simp [hc] at this
  have hζlo : ∀ i : Fin m, ¬ θ ≤ ζ (Fin.natAdd c i) := fun i h1 => by
    have := (decEnum_lt_card_iff B hB θ _).mp h1
    simp [hc'] at this
  have hcut : ∀ (i : Fin m) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd m j) := fun i j => by
    have := hξlo i; have := hζhi j; omega
  rw [det_jtG_cut h hneg hcut]
  have e1 : (fun i : Fin c => ξ (Fin.castAdd m i)) = decEnum (A.filter (θ ≤ ·)) hc :=
    decEnum_eq_of_strictAnti _ hc _ (fun i j hij => decEnum_strictAnti A hA
      (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij)))
      (fun i => Finset.mem_filter.mpr ⟨decEnum_mem A hA _, hξhi i⟩)
  have e2 : (fun i : Fin c => ζ (Fin.castAdd m i)) = decEnum (B.filter (θ ≤ ·)) hc' :=
    decEnum_eq_of_strictAnti _ hc' _ (fun i j hij => decEnum_strictAnti B hB
      (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij)))
      (fun i => Finset.mem_filter.mpr ⟨decEnum_mem B hB _, hζhi i⟩)
  have e3 : (fun i : Fin m => ξ (Fin.natAdd c i)) =
      decEnum (A.filter (fun x => ¬ θ ≤ x)) hm :=
    decEnum_eq_of_strictAnti _ hm _ (fun i j hij => decEnum_strictAnti A hA
      (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij)))
      (fun i => Finset.mem_filter.mpr ⟨decEnum_mem A hA _, hξlo i⟩)
  have e4 : (fun i : Fin m => ζ (Fin.natAdd c i)) =
      decEnum (B.filter (fun x => ¬ θ ≤ x)) hm' :=
    decEnum_eq_of_strictAnti _ hm' _ (fun i j hij => decEnum_strictAnti B hB
      (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij)))
      (fun i => Finset.mem_filter.mpr ⟨decEnum_mem B hB _, hζlo i⟩)
  rw [e1, e2]
  unfold lowerBlockG
  rw [e3, e4]

end SkewRibbonRecognition
