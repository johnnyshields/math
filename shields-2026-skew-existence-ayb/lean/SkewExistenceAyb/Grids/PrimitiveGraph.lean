/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.ExactGrid
import SkewExistenceAyb.Grids.RectangularTurn
import SkewExistenceAyb.Grids.StepGraph

/-!
# The graph on a proper horizon

`lem:primitive-graph` as a statement, together with the two steps of it and of its use that are
elementary: the first supported step attaches the final vertex, and a set closed under the steps
and missing a vertex is empty.

The connectivity assertion is proved in `Grids.Connectivity`.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewExistenceAyb.Induction PowerSeries Finset Relation

/-- The step graph on `[0, m-1]` is connected. -/
def StepConnected (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i < m, ∀ j < m, ReflTransGen (StepAdj m S) i j

/-- The steps of the arrow `A → B`: the support of `R - 1` through the terminal. -/
noncomputable def gridSteps {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) :
    Finset ℕ := by
  classical
  exact (Icc 1 (span A)).filter fun i => coeff i (ratio hA hB) ≠ 0

/-- **`lem:primitive-graph`, connectivity**, as a statement: for a primitive arrow of span `m` with
`2 m ≤ N`, under `E_{<N}`, both step graphs are connected. -/
def PrimitiveGraphStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
    cellSchur A = cellSchur B → ¬IsTranslate A B → gridDivisor hA hB = 1 → 2 * span A ≤ N →
    StepConnected (span A) (gridSteps hA hB) ∧ StepConnected (span A + 1) (gridSteps hA hB)

/-- The first supported step attaches the final vertex. -/
theorem StepConnected.succ {m : ℕ} {S : Finset ℕ} (h : StepConnected m S) {s : ℕ} (hs : s ∈ S)
    (s0 : 0 < s) (sm : s ≤ m) : StepConnected (m + 1) S := by
  have mono : ∀ i j, ReflTransGen (StepAdj m S) i j → ReflTransGen (StepAdj (m + 1) S) i j :=
    fun i j => ReflTransGen.mono (fun a b (hab : StepAdj m S a b) =>
      show StepAdj (m + 1) S a b from
        ⟨by have := hab.1; omega, by have := hab.2.1; omega, hab.2.2⟩) i j
  have hstep : StepAdj (m + 1) S (m - s) m :=
    ⟨by omega, by omega, s, hs, Or.inl (by omega)⟩
  have hlast : ∀ i < m + 1, ReflTransGen (StepAdj (m + 1) S) i (m - s) ∧
      ReflTransGen (StepAdj (m + 1) S) (m - s) i := by
    intro i hi
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
    · exact ⟨mono _ _ (h i hi _ (by omega)), mono _ _ (h _ (by omega) i hi)⟩
    · exact ⟨.single hstep.symm, .single hstep⟩
  exact fun i hi j hj => (hlast i hi).1.trans (hlast j hj).2

/-- A set closed under the steps in both directions that misses a vertex of a connected step graph
is empty. -/
theorem eq_empty_of_closed {m : ℕ} {S B : Finset ℕ} (h : StepConnected m S)
    (hB : ∀ b ∈ B, b < m) (hf : ∀ b ∈ B, ∀ s ∈ S, b + s < m → b + s ∈ B)
    (hb : ∀ b ∈ B, ∀ s ∈ S, s ≤ b → b - s ∈ B) {v : ℕ} (hv : v < m) (hvB : v ∉ B) : B = ∅ := by
  refine eq_empty_of_forall_notMem fun b hbB => hvB ?_
  have key : ∀ w, ReflTransGen (StepAdj m S) b w → w ∈ B := by
    intro w hw
    induction hw with
    | refl => exact hbB
    | tail _ st ih =>
      obtain ⟨-, hd, s, hs, rfl | rfl⟩ := st
      · exact hf _ ih s hs hd
      · simpa using hb _ ih s hs (Nat.le_add_left _ _)
  exact key v (h b (hB b hbB) v hv)

/-- **The use of `lem:rectangular-turn` against `lem:primitive-graph`**: if the full step graph of
the multiplier is connected, a set `B` satisfying the two kernel decompositions and missing the
origin is empty. -/
theorem rectangular_turn_eq_empty {K : Type*} [Field K] (S : ℕ → K) (hS0 : S 0 ≠ 0) {m : ℕ}
    (A B F : Finset ℕ) (steps : Finset ℕ) (hsteps : ∀ s ∈ steps, S s ≠ 0)
    (hconn : StepConnected (m + 1) steps) (hB : ∀ b ∈ B, b ≤ m) (h0 : 0 ∉ B)
    (h1 : ∀ a b : ℕ → K,
      (∀ f ∈ F, ∑ i ∈ A, turnHankel S m f i * a i + ∑ i ∈ B, turnHankel S m f i * b i = 0) →
      ∀ x ≤ m, x ∉ B → ∑ i ∈ B, turnHankel S m x i * b i = 0)
    (h2 : ∀ g : ℕ → K, (∀ a ∈ A, ∑ f ∈ F, turnHankel S m a f * g f = 0) →
      ∀ b ∈ B, ∑ f ∈ F, turnHankel S m b f * g f = 0) : B = ∅ := by
  obtain ⟨-, hf, hb⟩ := rectangular_turn_closed S hS0 A B F hB h1 h2
  exact eq_empty_of_closed hconn (fun b h => Nat.lt_succ_of_le (hB b h))
    (fun b h s hs hbs => hf b h s (hsteps s hs) (Nat.lt_succ_iff.1 hbs))
    (fun b h s hs hsb => hb b h s (hsteps s hs) hsb) (Nat.succ_pos m) h0

end SkewExistenceAyb.Grids
