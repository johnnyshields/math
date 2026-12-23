/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Criterion
import SkewParityWord.Example.OfLists

/-!
# The smallest nontrivial instance of `eq:minor` and `thm:parity`

Instantiates `eq:minor` and `thm:parity` (`sec:equivalence`) at `N = 1`, `r = 1`.  The pair
`exMinorA = ({1}, {0})` has target `B = {2, 3}`, `s = h₁`, and `C_B(OOE) = 2`; `eq:minor` there
reads `v₁ u₀ - v₀ u₁ = u₀² K₁`.  The pairs `exMinorB = ({0}, {0})` and `exMinorC = ({1}, {1})` both
have `s = h₀ = 1`; `thm:parity` then gives equal characters, while `exMinorA` has a different
determinant and a different character.

Sorry-free.
-/

namespace SkewParityWord

open Finset

theorem exMinorAData : FlagPair.ListData 1 [1] [0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem exMinorBData : FlagPair.ListData 1 [0] [0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem exMinorCData : FlagPair.ListData 1 [1] [1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Row end `{1}`, row start `{0}`, `N = 1`. -/
def exMinorA : FlagPair 1 1 := FlagPair.ofLists 1 [1] [0] exMinorAData

/-- Row end `{0}`, row start `{0}`, `N = 1`. -/
def exMinorB : FlagPair 1 1 := FlagPair.ofLists 1 [0] [0] exMinorBData

/-- Row end `{1}`, row start `{1}`, `N = 1`. -/
def exMinorC : FlagPair 1 1 := FlagPair.ofLists 1 [1] [1] exMinorCData

theorem exMinorA_target : exMinorA.target = {2, 3} := by decide

theorem exMinorB_target : exMinorB.target = {0, 3} := by decide

/-- **No consumer here:** a non-vacuity witness for `thm:parity` on pairs with the same determinant.
-/
theorem exMinorC_target : exMinorC.target = {1, 2} := by decide

theorem exMinorA_x : exMinorA.x 0 = 1 := by simp [exMinorA, FlagPair.ofLists_x exMinorAData]

theorem exMinorA_y : exMinorA.y 0 = 0 := by simp [exMinorA, FlagPair.ofLists_y exMinorAData]

/-- **No consumer here:** a non-vacuity witness for `thm:parity` on pairs with different characters.
-/
theorem exMinorA_s : exMinorA.s = hh 1 := by
  have : exMinorA.s =
      (Matrix.of fun i j : Fin 1 ↦ hh ((exMinorA.x i : ℤ) - exMinorA.y j)).det := rfl
  rw [this, Matrix.det_unique]
  simp [exMinorA_x, exMinorA_y]

theorem exMinorB_s : exMinorB.s = 1 := by
  have : exMinorB.s =
      (Matrix.of fun i j : Fin 1 ↦ hh ((exMinorB.x i : ℤ) - exMinorB.y j)).det := rfl
  rw [this, Matrix.det_unique]
  simp [exMinorB, FlagPair.ofLists_x exMinorBData, FlagPair.ofLists_y exMinorBData, hh]

theorem exMinorC_s : exMinorC.s = 1 := by
  have : exMinorC.s =
      (Matrix.of fun i j : Fin 1 ↦ hh ((exMinorC.x i : ℤ) - exMinorC.y j)).det := rfl
  rw [this, Matrix.det_unique]
  simp [exMinorC, FlagPair.ofLists_x exMinorCData, FlagPair.ofLists_y exMinorCData, hh]

theorem exMinorA_eps : exMinorA.eps = 1 := by
  simp only [FlagPair.eps, FlagPair.pB, exMinorA_target]
  decide

theorem exMinorA_b (a : Fin 2) : exMinorA.b a = 2 + a.1 := by
  have h := Finset.orderEmbOfFin_unique (s := exMinorA.target) exMinorA.card_target
    (f := fun a : Fin 2 ↦ 2 + a.1) (fun a ↦ by rw [exMinorA_target]; fin_cases a <;> simp)
    (fun a b hab ↦ by simpa using hab)
  exact (congrFun h a).symm

/-- `C_B(OOE) = 2` for `B = {2, 3}`: the two `O` hops commute and are followed by the `E` hop. -/
theorem exMinorA_C : exMinorA.C [Letter.O, Letter.O, Letter.E] = 2 := by
  have : exMinorA.target = {2, 3} := exMinorA_target
  simp only [FlagPair.C, this]
  decide

/-- `eq:minor` at `N = 1`, `X = {1}`, `Y = {0}`: both sides are `v₁ u₀ - v₀ u₁`. -/
theorem eq_minor_exMinorA {R : Type*} [CommRing R] (u v K : ℕ → R)
    (hK : ∀ d ≤ 1, ∑ i ∈ range (d + 1), u i * K (d - i) = v d) :
    v 1 * u 0 - v 0 * u 1 = u 0 ^ 2 * K 1 := by
  have h := eq_minor exMinorA u v K hK
  have e1 : (Matrix.of fun (a i : Fin 2) ↦ toeplitzEntry u v (exMinorA.b a) i).det =
      v 1 * u 0 - v 0 * u 1 := by
    rw [Matrix.det_fin_two]
    simp [exMinorA_b, toeplitzEntry]
  have e2 : (Matrix.of fun i j : Fin 1 ↦ kz K ((exMinorA.x i : ℤ) - exMinorA.y j)).det = K 1 := by
    rw [Matrix.det_unique]
    simp [exMinorA_x, exMinorA_y, kz]
  rw [e1, e2, exMinorA_eps] at h
  simpa using h

/-- `thm:parity` on two pairs with the same determinant `1`: the characters agree.

**No consumer here:** a non-vacuity witness for `thm:parity` on pairs with the same determinant. -/
theorem parity_exMinorB_exMinorC (w : List Letter) : exMinorB.C w = exMinorC.C w :=
  (parity_criterion exMinorB exMinorC).1 (by rw [exMinorB_s, exMinorC_s]) w

/-- `thm:parity` on pairs with different characters: the determinants differ.

**No consumer here:** a non-vacuity witness for `thm:parity` on pairs with different characters. -/
theorem exMinorA_s_ne_exMinorB_s : exMinorA.s ≠ exMinorB.s := by
  intro h
  have := (parity_criterion exMinorA exMinorB).1 h [Letter.O, Letter.O, Letter.E]
  rw [exMinorA_C] at this
  have hFB : exMinorB.C [Letter.O, Letter.O, Letter.E] = 0 := by
    have : exMinorB.target = {0, 3} := exMinorB_target
    simp only [FlagPair.C, this]
    decide
  omega

end SkewParityWord
