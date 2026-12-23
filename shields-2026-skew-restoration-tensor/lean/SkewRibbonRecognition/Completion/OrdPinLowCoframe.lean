-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinLowCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinLowCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinLowCoframe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinEntry4
import SkewRibbonRecognition.Completion.OrdPinLettersFree
import SkewRibbonRecognition.Completion.OrdPinEntry2

/-!
# A coframe read from letters killed by a derivation is killed by it

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: if a `ℚ`-derivation `D`
kills every letter `hk n`, it kills every coordinate `cofaceGK hk Q j` of the right coframe, hence
every `gfullK` and every `cfK`.  Combined with the congruence of the low coframe coordinates with
the truncated alphabet, this reduces `UpperCoframeOutsideFree` to a statement about letters
`n ≤ v`.

* `kerSubfield`, `cofaceGK_der_zero`, `gfullK_der_zero`, `gfullK_outsideFree_of_low`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Low

variable {K : Type*} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K)

/-- The elements of `K` killed by a derivation form a subfield. -/
def kerSubfield : Subfield K where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := Derivation.map_one_eq_zero D
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *; rw [map_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_setOf_eq] at *; rw [map_neg, ha, neg_zero]
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz, ha, hb]; simp
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz_inv, ha]; simp

variable {n : ℕ}

theorem cofaceGK_der_zero (hk : ℤ → K) (hD : ∀ m, D (hk m) = 0) (Q : Profile n) (j : Fin n) :
    D (cofaceGK hk Q j) = 0 := by
  let F := kerSubfield D
  have hk' : ∀ m, hk m ∈ F := hD
  let hF : ℤ → F := fun m => ⟨hk m, hk' m⟩
  have e := cofaceGK_map F.subtype hF Q j
  have : (fun m => F.subtype (hF m)) = hk := rfl
  rw [this] at e
  have hm : cofaceGK hk Q j ∈ F := by rw [← e]; exact (cofaceGK hF Q j).2
  exact hm

theorem gfullK_der_zero (hk : ℤ → K) (hD : ∀ m, D (hk m) = 0) (Q : Profile n) (y : ℤ) :
    D (gfullK hk Q y) = 0 := by
  classical
  unfold gfullK
  by_cases h0 : y = 0
  · simp [h0, Derivation.map_one_eq_zero]
  · by_cases h : ∃ j : Fin n, Q.zeta j.castSucc = y
    · simp only [h0, h, if_false, dif_pos]
      exact cofaceGK_der_zero D hk hD Q _
    · simp [h0, h]

theorem cfK_der_zero (hk : ℤ → K) (hD : ∀ m, D (hk m) = 0) (P : Profile n) (x : ℤ) :
    D (cfK hk P x) = 0 := by
  classical
  unfold cfK
  by_cases h0 : x = P.xi 0
  · simp [h0, Derivation.map_one_eq_zero]
  · by_cases hx : ∃ j : Fin n, P.xi j.succ = x
    · simp only [h0, hx, if_false, dif_pos]
      exact cofaceGK_der_zero D hk hD _ _
    · simp [h0, hx]

/-- **Outside-freeness of a low coframe coordinate**, from its congruence with the truncated
alphabet. -/
theorem gfullK_outsideFree_of_low (hk : ℤ → K) (v : ℤ) (hlow : ∀ m : ℤ, m ≤ v → D (hk m) = 0)
    (Q : Profile n) (y : ℤ)
    (hcongr : gfullK hk Q y = gfullK (fun m => if m ≤ v then hk m else 0) Q y) :
    D (gfullK hk Q y) = 0 := by
  rw [hcongr]
  refine gfullK_der_zero D _ (fun m => ?_) Q y
  by_cases hm : m ≤ v
  · simp only [hm, if_true]; exact hlow m hm
  · simp only [hm, if_false]; exact map_zero D

end Low

end SkewRibbonRecognition
