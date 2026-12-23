-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/GradientConsumers.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/GradientConsumers.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/GradientConsumers.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Derivation.Basic
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet

/-!
# Consumers of the landing gradient equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`: the
gradient equation `ph:ordinary-gradient` at a landing and the cutoff recursion of the finite
endpoint argument that follows `ph:row-potential`.

* `LandingGradientEq`: the diagonal gradient equation `diag(H C_PP, J C_GG) x + Φ + ∇S = 0` on the
  first response of the actual chart of a landing, in the shape consumed by
  `first_response_of_gradient`.
* `cutoff_recursion`: at `τ = 0`, from `∇S_a + J_{a+1} d₀ + J_a d₁ = 0` for the cutoffs
  `1 ≤ a ≤ M - 1`, with `J₁ = 0`, `J₂ ≠ 0`, `∇J = 0` and `S_a = ∑_{m ≤ a} J_{a+1-m} T_m`, the whole
  combination `∇T_n + [n = 0] d₀ + [n = 1] d₁` vanishes for `0 ≤ n ≤ M - 2`.  This is the
  elimination of `∇T₀, …, ∇T_{M-2}` in `ph:row-potential` on a domain with `J₂ ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewGluing

section Recursion

variable {K : Type*} [CommRing K] [IsDomain K]

/-- **The cutoff recursion of `ph:row-potential` at `τ = 0`.**  Put `c_n = ∇T_n + [n = 0] d₀ +
[n = 1] d₁`.  The cutoff-`a` equation reads `∑_{m ≤ a} J_{a+1-m} c_m = 0`, and its top term
`J₁ c_a` vanishes, so with `J₂ ≠ 0` on a domain the cutoff `a` kills `c_{a-1}`. -/
theorem cutoff_recursion (D : Derivation ℤ K K) (M : ℕ) (J T : ℕ → K) (d₀ d₁ : K)
    (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (hDJ : ∀ a, D (J a) = 0)
    (heq : ∀ a, 1 ≤ a → a ≤ M - 1 →
      D (∑ m ∈ range (a + 1), J (a + 1 - m) * T m) + J (a + 1) * d₀ + J a * d₁ = 0) :
    ∀ n, n + 2 ≤ M → D (T n) + (if n = 0 then d₀ else 0) + (if n = 1 then d₁ else 0) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    set c : ℕ → K := fun m =>
      D (T m) + (if m = 0 then d₀ else 0) + (if m = 1 then d₁ else 0) with hc
    have hcut : ∀ a, 1 ≤ a → a ≤ M - 1 → ∑ m ∈ range (a + 1), J (a + 1 - m) * c m = 0 := by
      intro a ha1 haM
      have h := heq a ha1 haM
      have hD : D (∑ m ∈ range (a + 1), J (a + 1 - m) * T m) =
          ∑ m ∈ range (a + 1), J (a + 1 - m) * D (T m) := by
        rw [map_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [Derivation.leibniz, hDJ, smul_zero, add_zero, smul_eq_mul]
      have hs : ∑ m ∈ range (a + 1), J (a + 1 - m) * c m =
          ∑ m ∈ range (a + 1), J (a + 1 - m) * D (T m) + J (a + 1) * d₀ + J a * d₁ := by
        simp only [hc, mul_add, sum_add_distrib, mul_ite, mul_zero]
        rw [sum_ite_eq' (range (a + 1)) 0, sum_ite_eq' (range (a + 1)) 1]
        simp only [mem_range, show 0 < a + 1 by omega, show 1 < a + 1 by omega, ite_true]
        have : a + 1 - 1 = a := by omega
        rw [this]; simp
      rw [hs, ← hD]; exact h
    have hrec : ∀ a, 1 ≤ a → a ≤ M - 1 → a - 1 = n → c (a - 1) = 0 := by
      intro a ha1 haM han
      have h := hcut a ha1 haM
      rw [sum_range_succ, show a + 1 - a = 1 by omega, hJ1, zero_mul, add_zero] at h
      have hmid : ∑ m ∈ range a, J (a + 1 - m) * c m =
          J (a + 1 - (a - 1)) * c (a - 1) + ∑ m ∈ range (a - 1), J (a + 1 - m) * c m := by
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [sum_range_succ, add_comm]
      have hz : ∑ m ∈ range (a - 1), J (a + 1 - m) * c m = 0 := by
        refine sum_eq_zero fun m hm => ?_
        have hm' := mem_range.mp hm
        have := ih m (by omega) (by omega)
        have hcm : c m = 0 := this
        rw [hcm, mul_zero]
      rw [hmid, hz, add_zero, show a + 1 - (a - 1) = 2 by omega] at h
      exact (mul_eq_zero.mp h).resolve_left hJ2
    exact hrec (n + 1) (by omega) (by omega) (by omega)

end Recursion

namespace Comparison

/-- **The landing gradient equation** `ph:ordinary-gradient` in the diagonal form of `ph:gradient`:
for the first response `F₁` of the actual chart of a landing at the phases `(s, t)`, there are
outside-constant nonzero `H`, `J`, an outside-independent `Φ` and a function `S` with
`diag(H C_PP, J C_GG) x + Φ + ∇S = 0`, `C` the first matrix.  This is the hypothesis `heq` of
`first_response_of_gradient`. -/
def LandingGradientEq (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  ∃ (H J : CoordField (LandingCoords L)) (Φ : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width →
      CoordField (LandingCoords L)) (S : CoordField (LandingCoords L)),
    H ≠ 0 ∧ J ≠ 0 ∧
    (∀ k, outsideDer (landingPC L) (landingGC L) k H = 0) ∧
    (∀ k, outsideDer (landingPC L) (landingGC L) k J = 0) ∧
    (∀ k i, outsideDer (landingPC L) (landingGC L) k (Φ i) = 0) ∧
    ∀ i, ∑ j, (Sum.elim (fun p => Sum.elim
        (fun p' => H * firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p)
          (.inl p'))
        (fun _ => 0))
        (fun g => Sum.elim (fun _ => 0)
          (fun g' => J * firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g)
            (.inr g'))) i j)
        * outsideCoord (landingPC L) (landingGC L) j + Φ i +
          outsideDer (landingPC L) (landingGC L) i S = 0

end Comparison

end SkewRibbonRecognition
