-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPotPos.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPotPos.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPotPos.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagRow

/-!
# The potential of the native rows and columns, position by position

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): the native lists `I_M` and `C_M` have blocks of the same sizes in the same order, so the
`a`-th row and the `a`-th column lie in the same block.  In terms of the potential this reads
`pot (I_a) = pot (C_a)` for every position `a` (`pot_orderEmb_eq`); in particular the marked
rows and the marked columns occupy the same positions, which is what makes the native matrix block
diagonal for a single predicate on positions.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

/-- Two monotone sequences on `Fin k` with the same counting functions are equal. -/
theorem monotone_eq_of_count {k : ℕ} (f g : Fin k → ℤ) (hf : Monotone f) (hg : Monotone g)
    (h : ∀ j, (univ.filter fun a => f a ≤ j).card = (univ.filter fun a => g a ≤ j).card) :
    f = g := by
  have key : ∀ (f g : Fin k → ℤ), Monotone f → Monotone g →
      (∀ j, (univ.filter fun a => f a ≤ j).card = (univ.filter fun a => g a ≤ j).card) →
      ∀ a, ¬ f a < g a := by
    intro f g hf hg h a hlt
    have h1 : (Finset.Iic a) ⊆ univ.filter fun b => f b ≤ f a := by
      intro b hb
      simp only [Finset.mem_Iic] at hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hf hb
    have h2 : (univ.filter fun b => g b ≤ f a) ⊆ Finset.Iio a := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_Iio]
      by_contra hba
      push Not at hba
      have := hg hba
      omega
    have c1 := Finset.card_le_card h1
    have c2 := Finset.card_le_card h2
    rw [Fin.card_Iic] at c1
    rw [Fin.card_Iio] at c2
    have := h (f a)
    omega
  funext a
  have := key f g hf hg h a
  have := key g f hg hf (fun j => (h j).symm) a
  omega

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ}

/-- **The `a`-th native row and the `a`-th native column have the same potential.** -/
theorem pot_orderEmb_eq (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r) (n : ℕ) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) n).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) n).card = k) (a : Fin k) :
    pot r v ((chainUnion (nativeBlock r Bp Bm) n).orderEmbOfFin hI a) =
      pot r v ((chainUnion (nativeBlock r Cp Cm) n).orderEmbOfFin hC a) := by
  have := monotone_eq_of_count
    (fun a => pot r v ((chainUnion (nativeBlock r Bp Bm) n).orderEmbOfFin hI a))
    (fun a => pot r v ((chainUnion (nativeBlock r Cp Cm) n).orderEmbOfFin hC a))
    (fun a b hab => pot_mono hr (((chainUnion (nativeBlock r Bp Bm) n).orderEmbOfFin hI).monotone hab))
    (fun a b hab => pot_mono hr (((chainUnion (nativeBlock r Cp Cm) n).orderEmbOfFin hC).monotone hab))
    (fun j => by
      have e1 := sum_fin_orderEmb (chainUnion (nativeBlock r Bp Bm) n) hI
        (fun x => if pot r v x ≤ j then 1 else 0)
      have e2 := sum_fin_orderEmb (chainUnion (nativeBlock r Cp Cm) n) hC
        (fun x => if pot r v x ≤ j then 1 else 0)
      have e3 := sum_chain_pot_fn d hr n (fun z => if z ≤ j then 1 else 0)
      have : ((univ.filter fun a => pot r v ((chainUnion (nativeBlock r Bp Bm) n).orderEmbOfFin hI a) ≤ j).card : ℤ) =
          ((univ.filter fun a => pot r v ((chainUnion (nativeBlock r Cp Cm) n).orderEmbOfFin hC a) ≤ j).card : ℤ) := by
        rw [Finset.card_filter, Finset.card_filter]
        push_cast
        rw [e1, e2, e3]
      exact_mod_cast this)
  exact congrFun this a

end SkewRibbonRecognition
