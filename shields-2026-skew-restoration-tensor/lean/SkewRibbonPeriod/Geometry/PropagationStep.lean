-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Geometry/PropagationStep.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Geometry/PropagationStep.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Geometry/PropagationStep.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Geometry.Propagation

/-!
# The propagation step of `lem:propagation`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `lem:propagation`, first clause).

`hasT_compose` is the range bookkeeping of the first clause.  Let `S` have span `d N_A + v₀` and
let `A` have `𝒯(D₁, v₁)`.  Suppose each boundary word of `S` at the position `d j + r` is a fixed
function of the outer bits `(A_j, B_j)` of `A` (`SlotFormula`), uniformly in `0 ≤ j < N_A`, for every
residue `0 ≤ r < d`; and that the diagonals `d j + v₀`, `d j + d - 1` of `S` are singletons exactly
when the diagonal `j` of `A` is.  Then `S` has `𝒯(d D₁, d v₁ + v₀)`.  The hypotheses are the
content of the coding table of a legal chart of period `d` and width `v₀`: generic residues give
constant functions, and the exceptional slots read the outer bit.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Uniform slot formula of a word `w` of `S` at the residue `r` of the blocks of length `d`: a
function of the two outer bits `(A_j, B_j)` of `A`, for `1 ≤ j < N_A`. -/
def SlotFormula (S A : Diagram) (d : ℕ) (w : Diagram → ℤ → ℤ) (r : ℕ) : Prop :=
  ∃ F : ℤ → ℤ → ℤ, ∀ j : ℕ, 1 ≤ j → j < span A →
    w S ((d * j + r : ℕ) : ℤ) = F (wordA A (j : ℤ)) (wordB A (j : ℤ))

/-- Constant residue of a word `w` of `S`: the value does not depend on the block. -/
def ConstResidue (S A : Diagram) (d : ℕ) (w : Diagram → ℤ → ℤ) (r : ℕ) : Prop :=
  ∃ c : ℤ, ∀ j : ℕ, j < span A → 1 ≤ d * j + r → w S ((d * j + r : ℕ) : ℤ) = c

theorem hasT_compose {S A : Diagram} {d v₀ D₁ v₁ : ℕ}
    (hA : HasT A D₁ v₁) (hS : IsConnectedSkew S) (hd : 0 < d) (hv₀ : v₀ < d)
    (hspan : span S = d * span A + v₀)
    (hWA : ∀ r : ℕ, r < d → (r ≤ v₀ → SlotFormula S A d wordA r) ∧
      (v₀ < r → ConstResidue S A d wordA r))
    (hWB : ∀ r : ℕ, r < d → (r ≤ v₀ → SlotFormula S A d wordB r) ∧
      (v₀ < r → ConstResidue S A d wordB r))
    (h1 : ∀ j : ℕ, j < span A → (IsSingletonAt S ((d * j + v₀ : ℕ) : ℤ) ↔
      IsSingletonAt A (j : ℤ)))
    (h2 : ∀ j : ℕ, j < span A → (IsSingletonAt S ((d * j + (d - 1) : ℕ) : ℤ) ↔
      IsSingletonAt A (j : ℤ))) :
    HasT S (d * D₁) (d * v₁ + v₀) := by
  obtain ⟨-, hvD, hN, hper, hsing⟩ := hA
  have hD₁ : 0 < D₁ := by omega
  set L := span A / D₁ with hL
  have hLD : L * D₁ ≤ span A := by omega
  have hdD : 0 < d * D₁ := Nat.mul_pos hd hD₁
  have hlt : d * v₁ + v₀ < d * D₁ := by nlinarith
  have hSN : span S = (span S / (d * D₁)) * (d * D₁) + (d * v₁ + v₀) := by
    have e : span S = (d * L) * D₁ + (d * v₁ + v₀) := by
      rw [hspan]; nlinarith [hN]
    have hdiv : span S / (d * D₁) = L := by
      rw [e, show d * L * D₁ = L * (d * D₁) by ring]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdD, Nat.div_eq_of_lt hlt, zero_add]
    rw [hdiv]; rw [e]; ring
  have hdiv : span S / (d * D₁) = L := by
    have e : span S = L * (d * D₁) + (d * v₁ + v₀) := by
      rw [hspan]; nlinarith [hN]
    rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ hdD, Nat.div_eq_of_lt hlt, zero_add]
  refine ⟨hS, hlt, hSN, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hdiv] at hk2
    have hj : d * v₁ + v₀ < k := hk1
    set j := k / d with hjdef
    set r := k % d with hr
    have hk : k = d * j + r := (Nat.div_add_mod k d).symm
    have hrd : r < d := Nat.mod_lt _ hd
    have hj2 : j + D₁ < L * D₁ := by
      have : d * (j + D₁) + r < d * (L * D₁) := by nlinarith
      nlinarith
    have hjlt : j + D₁ < span A := by omega
    have hkD : k + d * D₁ = d * (j + D₁) + r := by rw [hk]; ring
    rw [hkD]
    by_cases hr : r ≤ v₀
    · have hjv : v₁ < j := by
        by_contra hc
        have : j ≤ v₁ := by omega
        nlinarith
      obtain ⟨FA, hFA⟩ := (hWA r hrd).1 hr
      obtain ⟨FB, hFB⟩ := (hWB r hrd).1 hr
      have hp := hper j hjv hj2
      have e1 := hFA j (by omega) (by omega)
      have e2 := hFA (j + D₁) (by omega) hjlt
      have e3 := hFB j (by omega) (by omega)
      have e4 := hFB (j + D₁) (by omega) hjlt
      rw [← hk] at e1 e3
      rw [e2, e1, e4, e3, hp.1, hp.2]
      exact ⟨rfl, rfl⟩
    · have hr' : v₀ < r := by omega
      obtain ⟨cA, hcA⟩ := (hWA r hrd).2 hr'
      obtain ⟨cB, hcB⟩ := (hWB r hrd).2 hr'
      have e1 := hcA j (by omega) (by omega)
      have e2 := hcA (j + D₁) hjlt (by omega)
      have e3 := hcB j (by omega) (by omega)
      have e4 := hcB (j + D₁) hjlt (by omega)
      rw [← hk] at e1 e3
      rw [e2, e1, e4, e3]
      exact ⟨rfl, rfl⟩
  · intro t ht
    rw [hdiv] at ht
    have hjA : v₁ + t * D₁ < span A := by nlinarith
    have hjB : (t + 1) * D₁ - 1 < span A := by
      have : (t + 1) * D₁ ≤ L * D₁ := Nat.mul_le_mul_right _ ht
      have : 0 < (t + 1) * D₁ := Nat.mul_pos (by omega) hD₁
      omega
    obtain ⟨s1, s2⟩ := hsing t ht
    have a1 := (h1 _ hjA).mpr (by exact_mod_cast s1)
    have a2 := (h2 _ hjB).mpr (by exact_mod_cast s2)
    constructor
    · have e : d * v₁ + v₀ + t * (d * D₁) = d * (v₁ + t * D₁) + v₀ := by ring
      rw [e]; exact_mod_cast a1
    · have hp : 0 < (t + 1) * D₁ := Nat.mul_pos (by omega) hD₁
      have e : (t + 1) * (d * D₁) - 1 = d * ((t + 1) * D₁ - 1) + (d - 1) := by
        have : (t + 1) * (d * D₁) = d * ((t + 1) * D₁) := by ring
        rw [this]
        have : d * ((t + 1) * D₁) = d * ((t + 1) * D₁ - 1) + d := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      rw [e]; exact_mod_cast a2

end SkewRibbonPeriod
