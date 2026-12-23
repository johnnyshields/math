/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Alignment of row ports from a zero balance

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" (`sec:boundary`, `ge:zero-port`), the residue count in `eq:zero-balance`.

On the residues modulo `f`, let `F_S`, `F_T` be the filled native row words of two charts through
one full marked inner, with source and target port sets `P`, `Q`.  If their comparison under the
shift `u` is `F_T(z + u) - F_S(z) = - 1_{P \ (Q - u)}(z)`, the filled words have equal total, and
`P` and `Q` have the same size, then `P = Q - u`: the ports align (`ports_align`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

/-- **Zero balance forces aligned ports.** -/
theorem ports_align {f : ℕ} [NeZero f] (u : ZMod f) (FS FT : ZMod f → ℤ) (P Q : Finset (ZMod f))
    (hdiff : ∀ z, FT (z + u) - FS z = -(if z ∈ P \ Q.image (fun q => q - u) then 1 else 0))
    (hsum : ∑ z, FT z = ∑ z, FS z) (hcard : P.card = Q.card) :
    P = Q.image (fun q => q - u) := by
  have hshift : ∑ z, FT (z + u) = ∑ z, FT z :=
    Fintype.sum_equiv (Equiv.addRight u) _ _ fun _ => rfl
  have hbal : ∑ z, (FT (z + u) - FS z) = 0 := by
    rw [Finset.sum_sub_distrib, hshift, hsum, sub_self]
  simp only [hdiff, Finset.sum_neg_distrib, Finset.sum_boole] at hbal
  have hempty : P \ Q.image (fun q => q - u) = ∅ := by
    have : ((P \ Q.image (fun q => q - u)).card : ℤ) = 0 := by
      have h := hbal
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
      linarith
    exact Finset.card_eq_zero.1 (by exact_mod_cast this)
  have hsub : P ⊆ Q.image (fun q => q - u) := Finset.sdiff_eq_empty_iff_subset.1 hempty
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ (sub_left_injective)]
  exact hcard.ge

end SkewRibbonRecognition
