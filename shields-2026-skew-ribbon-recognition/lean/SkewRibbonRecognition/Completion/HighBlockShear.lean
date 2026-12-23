/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.HighBlockAffine
import SkewRibbonRecognition.Completion.ShearInvariance

/-!
# The high block solve and the derivation constants

Formalizes the step of `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, that the shifted
and neutral left coframes have the same outside derivative: the constants of a derivation form a
subfield, so `highBlock_affine` with that subfield supplies the hypotheses of `shear_invariance`.

* `derivConstants`: the subfield of elements killed by a `ℚ`-derivation.
* `highBlock_shear`: if `T_high`, `g_low`, `B_n`, `β_n` and the shifts `c_n` are killed by `D`, then
  the high solutions of two block systems, differing by the affine data `c_n B_n`, `c_n β_n`, have
  the same `D`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The subfield of elements killed by a derivation. -/
def derivConstants (D : Derivation ℚ K K) : Subfield K where
  carrier := {x | D x = 0}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb]; simp
  one_mem' := Derivation.map_one_eq_zero D
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, ha, neg_zero]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha]; simp

theorem mem_derivConstants (D : Derivation ℚ K K) (x : K) : x ∈ derivConstants D ↔ D x = 0 :=
  Iff.rfl

variable {ιL ιH ι : Type*} [Fintype ιL] [Fintype ιH] [DecidableEq ιH]

/-- **The high solution has the same outside derivative at both alphabets.** -/
theorem highBlock_shear (D : Derivation ℚ K K) (S : Finset ι) (c : ι → K)
    (hc : ∀ n ∈ S, D (c n) = 0)
    (TH : Matrix ιH ιH K) (hTH : ∀ i j, D (TH i j) = 0) (hdet : TH.det ≠ 0)
    (B B' : Matrix ιH ιL K) (Bn : ι → Matrix ιH ιL K) (bH bH' : ιH → K) (βn : ι → ιH → K)
    (gL : ιL → K) (hgL : ∀ i, D (gL i) = 0) (hBn : ∀ n i j, D (Bn n i j) = 0)
    (hβn : ∀ n i, D (βn n i) = 0)
    (hB : B' = B + ∑ n ∈ S, c n • Bn n) (hb : bH' = bH + ∑ n ∈ S, c n • βn n)
    (gH gH' : ιH → K) (h1 : B *ᵥ gL + TH *ᵥ gH = bH) (h2 : B' *ᵥ gL + TH *ᵥ gH' = bH')
    (i : ιH) : D (gH' i) = D (gH i) := by
  obtain ⟨b, hbF, hbS⟩ := highBlock_affine (derivConstants D) S c TH hTH hdet B B' Bn bH bH' βn gL
    hgL hBn hβn hB hb gH gH' h1 h2
  exact shear_invariance D S (gH i) (gH' i) (fun n => b n i) c (hbS i) (fun n _ => hbF n i) hc

end SkewRibbonRecognition
