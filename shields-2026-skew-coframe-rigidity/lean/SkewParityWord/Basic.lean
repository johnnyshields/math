/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Basic.lean (hop-history model for the chronological departure colors)
import Mathlib

/-!
# Flag pairs, targets, and parity-word characters

Formalizes `shields-2026-skew-parity-word.tex`, «Introduction» (`sec:intro`): the weak flag
pairs of a finite frame, the skew determinant `s_{X,Y}`, the initial and target slot sets of
`eq:target`, histories of right hops, and the parity-word character `C_B(w)` of `thm:parity`.

## Modeling choices

* **The ring of symmetric functions is the polynomial ring `Lam = ℚ[h₁, h₂, …]`.**  The complete
  homogeneous functions are independent generators of `Λ_ℚ`, and the paper's proof of
  `thm:parity` works with them as independent variables, so `s_{X,Y}` is the determinant
  `det (h_{x_i - y_j})` in `Lam` with `h₀ = 1` and `h_d = 0` for `d < 0`.  The bridge to the
  skew Schur polynomial of the associated pair of Young diagrams is `SkewParityWord.Schur`.
* **Slots are natural numbers** `0, 1, 2, …`.  Position `j` carries slots `2j` and `2j + 1`.  The
  paper truncates at slot `2N + 1`; since particles only move right and a target occupies only
  slots `≤ 2N + 1`, a history ending at a target never leaves the frame, so the counts agree.
* **A letter records the parity of the departure slot**: even `O`, odd `E`.  This is the
  paper's rule that a particle's odd-numbered hops record `O` and its even-numbered hops `E`,
  since each particle starts on an even slot and alternates.
* **A history is a list of hops, read chronologically**, and `histCount S w T` counts those
  with word `w` carrying the state `S` to the state `T`.  A state is its set of occupied slots.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-! ## The ring and the determinant -/

/-- The ring `ℚ[h₁, h₂, …]` of symmetric functions, with the complete homogeneous functions as
independent generators. -/
abbrev Lam : Type := MvPolynomial ℕ ℚ

/-- The complete homogeneous function `h_d`, with `h₀ = 1` and `h_d = 0` for `d < 0`. -/
noncomputable def hh (d : ℤ) : Lam :=
  if d < 0 then 0 else if d = 0 then 1 else MvPolynomial.X d.toNat

/-! ## Weak flag pairs -/

/-- A **weak flag pair** in the frame `I = {0, …, N}` with native row count `r`: row ends
`X = {x₁ < ⋯ < x_r}` and row starts `Y = {y₁ < ⋯ < y_r}` with `x_i ≥ y_i`.  Empty rows are
allowed, and `r` counts them. -/
structure FlagPair (N r : ℕ) where
  /-- the row ends; capital as in the paper's flag `X` -/
  X : Finset ℕ
  /-- the row starts; capital as in the paper's flag `Y` -/
  Y : Finset ℕ
  hXI : X ⊆ range (N + 1)
  hYI : Y ⊆ range (N + 1)
  hX : X.card = r
  hY : Y.card = r
  /-- the weak inequalities `x_i ≥ y_i`, read off the increasing enumerations -/
  weak : ∀ i : Fin r, Y.orderEmbOfFin hY i ≤ X.orderEmbOfFin hX i

variable {N r : ℕ}

namespace FlagPair

/-- The `i`-th row end `x_i`, counting from `0`. -/
noncomputable def x (F : FlagPair N r) (i : Fin r) : ℕ := F.X.orderEmbOfFin F.hX i

/-- The `i`-th row start `y_i`, counting from `0`. -/
noncomputable def y (F : FlagPair N r) (i : Fin r) : ℕ := F.Y.orderEmbOfFin F.hY i

/-- The skew determinant `s_{X,Y} = det (h_{x_i - y_j})` in `Lam`. -/
noncomputable def s (F : FlagPair N r) : Lam :=
  (Matrix.of fun i j : Fin r ↦ hh ((F.x i : ℤ) - F.y j)).det

/-- The **height** `H(j) = |Y ∩ [0,j]| - |X ∩ [0,j]|`, the number of rows crossing the cut just
after position `j`. -/
def height (F : FlagPair N r) (j : ℕ) : ℤ :=
  ((F.Y.filter (· ≤ j)).card : ℤ) - (F.X.filter (· ≤ j)).card

/-- The **occupied area** `n = ∑ (x_i - y_i)`. -/
noncomputable def area (F : FlagPair N r) : ℕ := ∑ i : Fin r, (F.x i - F.y i)

/-- The **target** `B = {2x : x ∈ X} ∪ {2j + 1 : j ∈ I ∖ Y}` of `eq:target`. -/
def target (F : FlagPair N r) : Finset ℕ :=
  F.X.image (2 * ·) ∪ ((range (N + 1)) \ F.Y).image (fun j ↦ 2 * j + 1)

/-- A **nonempty connected diagram in its unpadded frame**, in flag form: only occupied rows
(`x_i > y_i`), adjacent rows meeting (`x_i ≥ y_{i+1}`), `y_1 = 0` and `x_r = N`. -/
def UnpaddedConnected (F : FlagPair N r) : Prop :=
  0 < r ∧ (∀ i : Fin r, i.val = 0 → F.y i = 0) ∧ (∀ i : Fin r, i.val + 1 = r → F.x i = N) ∧
    (∀ i : Fin r, F.y i < F.x i) ∧ ∀ i j : Fin r, i.val + 1 = j.val → F.y j ≤ F.x i

end FlagPair

/-- The **initial slot set** `G = {2i : i ∈ I}` of `eq:target`: one particle per position, in
its first slot. -/
def ground (N : ℕ) : Finset ℕ := (range (N + 1)).image (2 * ·)

/-! ## Hops, histories and parity words -/

/-- The two kinds of hop: `O` departs an even slot, `E` an odd one.  The constructors keep the
paper's capital letters `O` and `E`. -/
inductive Letter
  | O
  | E
  deriving DecidableEq

/-- The letter recorded by a hop departing slot `s`. -/
def letterOf (s : ℕ) : Letter := if s % 2 = 0 then Letter.O else Letter.E

/-- The state after the particle in slot `s` hops one slot to the right. -/
def hop (S : Finset ℕ) (s : ℕ) : Finset ℕ := insert (s + 1) (S.erase s)

/-- The slots a particle of the state `S` may depart: occupied, with a vacant slot to the
right. -/
def movable (S : Finset ℕ) : Finset ℕ := S.filter fun s ↦ s + 1 ∉ S

/-- The number of histories with chronological word `w` from the state `S` to the state `T`:
each step hops a particle of the indicated letter into a vacancy. -/
def histCount : List Letter → Finset ℕ → Finset ℕ → ℕ
  | [], S, T => if S = T then 1 else 0
  | c :: w, S, T => ∑ s ∈ (movable S).filter (fun s ↦ letterOf s = c), histCount w (hop S s) T

/-- The **parity-word character** `C_B(w)` of the target of a flag pair: the number of histories
from `G` to `B` with chronological word `w`.  The capital is the paper's `C`, used throughout. -/
def FlagPair.C (F : FlagPair N r) (w : List Letter) : ℕ := histCount w (ground N) F.target

end SkewParityWord
