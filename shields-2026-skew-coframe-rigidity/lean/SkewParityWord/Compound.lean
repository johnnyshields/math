/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Compound.lean (hop-history model for the chronological departure colors)
import Mathlib
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Compound
import SkewParityWord.Basic

/-!
# Compound matrices of the slot space

Formalizes `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the
determinant» (`sec:equivalence`), the action of a shear on `W = ⋀^{N+1} R²`: the coordinate of
`g v_G` at `[B]` is the minor of the slot matrix of `g` with rows `B` and columns `G`.

## Modeling choices

* The one-particle space is the free module on the `2N + 2` slots, so a one-particle operator is
  a `Matrix (Fin (2N+2)) (Fin (2N+2)) R`.
* A **state** is an `(N+1)`-subset of the slots, carried as a `Finset ℕ` inside `range (2N+2)`
  (the type of states used by `histCount`); `St N` is the subtype of states.
* **`cmp M`** is the compound matrix `Λ^{N+1} M`, indexed by states: the entry at `(S', S)` is
  the minor of `M` with rows `S'` and columns `S`, both listed increasingly.  The wedge
  `g v_G` has coordinate `cmp g B G` at `[B]`.
* **Differs from the paper's route.**  The paper works in the exterior power
  `⋀^{N+1}_ℚ R²` and its derivations; here the exterior power is replaced by its matrix of
  minors, a reindexing of the shared compound matrix `Shields.compound` along the bijection
  `stEquiv` between states and increasing selections; multiplicativity (`cmp_mul`) is its
  Cauchy–Binet.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-- The number of slots `2N + 2`: position `j ∈ {0, …, N}` carries slots `2j` and `2j + 1`. -/
abbrev nSlots (N : ℕ) : ℕ := 2 * N + 2

/-- The states: the `(N+1)`-element subsets of the slots `{0, …, 2N+1}`. -/
def states (N : ℕ) : Finset (Finset ℕ) := (range (nSlots N)).powersetCard (N + 1)

/-- The type of states. -/
abbrev St (N : ℕ) : Type := ↥(states N)

variable {N : ℕ}

theorem mem_states {S : Finset ℕ} : S ∈ states N ↔ S ⊆ range (nSlots N) ∧ S.card = N + 1 := by
  simp [states, Finset.mem_powersetCard]

theorem St.card (S : St N) : S.1.card = N + 1 := (mem_states.1 S.2).2

theorem St.lt (S : St N) {s : ℕ} (hs : s ∈ S.1) : s < nSlots N :=
  Finset.mem_range.1 ((mem_states.1 S.2).1 hs)

/-- The `i`-th smallest slot of a state, as an element of `Fin (2N+2)`. -/
def sortedSel (S : St N) : Fin (N + 1) → Fin (nSlots N) := fun i ↦
  ⟨S.1.orderEmbOfFin S.card i, S.lt (S.1.orderEmbOfFin_mem S.card i)⟩

/-- The ground state `G = {2i : 0 ≤ i ≤ N}` as a state. -/
def groundSt (N : ℕ) : St N :=
  ⟨ground N, by
    rw [mem_states]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [ground, Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [Finset.mem_range, nSlots]
      omega
    · rw [ground, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]
      simp⟩

/-- The compound matrix `Λ^{N+1} M`: the entry at `(S', S)` is the minor of `M` with rows `S'`
and columns `S`. -/
def cmp {R : Type*} [CommRing R] (M : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    Matrix (St N) (St N) R :=
  Matrix.of fun S' S ↦ (M.submatrix (sortedSel S') (sortedSel S)).det

theorem cmp_apply {R : Type*} [CommRing R] (M : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R)
    (S' S : St N) : cmp M S' S = (M.submatrix (sortedSel S') (sortedSel S)).det := rfl

/-! ### Selections and states -/

theorem sortedSel_strictMono (S : St N) : StrictMono (sortedSel S) := fun i j hij ↦ by
  have := (S.1.orderEmbOfFin S.card).strictMono hij
  exact this

theorem sortedSel_mem (S : St N) (i : Fin (N + 1)) : (sortedSel S i : ℕ) ∈ S.1 :=
  S.1.orderEmbOfFin_mem S.card i

theorem sortedSel_injective : Function.Injective (sortedSel (N := N)) := by
  intro S S' h
  apply Subtype.ext
  have key : ∀ T : St N, T.1 = Finset.univ.image (fun i ↦ (sortedSel T i : ℕ)) := by
    intro T
    ext x
    have := Finset.range_orderEmbOfFin T.1 T.card
    constructor
    · intro hx
      have hx' : x ∈ Set.range (T.1.orderEmbOfFin T.card) := by rw [this]; exact hx
      obtain ⟨i, hi⟩ := hx'
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact sortedSel_mem T i
  rw [key S, key S', h]

/-- The state with prescribed sorted slots. -/
def ofSel (g : Fin (N + 1) → Fin (nSlots N)) (hg : StrictMono g) : St N :=
  ⟨Finset.univ.image (fun i ↦ (g i : ℕ)), by
    rw [mem_states]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (g i).isLt
    · rw [Finset.card_image_of_injective _ (fun a b h ↦ hg.injective (Fin.ext h))]
      simp⟩

theorem sortedSel_ofSel (g : Fin (N + 1) → Fin (nSlots N)) (hg : StrictMono g) :
    sortedSel (ofSel g hg) = g := by
  funext i
  apply Fin.ext
  have h := Finset.orderEmbOfFin_unique (s := (ofSel g hg).1) (ofSel g hg).card
    (f := fun i ↦ (g i : ℕ)) (fun x ↦ Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
    (fun a b hab ↦ hg hab)
  exact (congrFun h i).symm

/-- States are the increasing selections of `N + 1` of the `2N + 2` slots. -/
def stEquiv (N : ℕ) : St N ≃ Shields.increasingSelections (N + 1) (nSlots N) where
  toFun S := ⟨sortedSel S, Shields.mem_increasingSelections.2 (sortedSel_strictMono S)⟩
  invFun g := ofSel g.1 (Shields.mem_increasingSelections.1 g.2)
  left_inv _ := sortedSel_injective (sortedSel_ofSel _ _)
  right_inv _ := Subtype.ext (sortedSel_ofSel _ _)

/-- `cmp` is the shared compound matrix reindexed by states. -/
theorem cmp_eq_compound {R : Type*} [CommRing R]
    (M : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    cmp M = (Shields.compound (N + 1) M).submatrix (stEquiv N) (stEquiv N) := rfl

/-- Multiplicativity of the compound matrix: Cauchy–Binet. -/
theorem cmp_mul {R : Type*} [CommRing R] (M M' : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    cmp (M * M') = cmp M * cmp M' := by
  simp only [cmp_eq_compound, Shields.compound_mul, Matrix.submatrix_mul_equiv]

theorem cmp_one {R : Type*} [CommRing R] :
    cmp (1 : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) = 1 := by
  rw [cmp_eq_compound, Shields.compound_one]
  exact Matrix.submatrix_one_equiv (stEquiv N)

/-- Naturality of the compound matrix along a ring homomorphism. -/
theorem cmp_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (M : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    cmp (M.map φ) = (cmp M).map φ := by
  ext S' S
  simp only [cmp_apply, Matrix.map_apply]
  rw [RingHom.map_det]
  rfl

end SkewParityWord
