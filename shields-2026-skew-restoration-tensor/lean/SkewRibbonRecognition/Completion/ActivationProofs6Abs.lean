-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs6Abs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs6Abs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs6Abs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Border

/-!
# The compound identity of a mixed source: the block algebra

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).  The
matrix `M` of a mixed (d) source is indexed by the core `((γ ⊕ κ) ⊕ β)` of the source minor `K_t`
(top row and returned column deleted) and one port: `γ` the mark rows and columns above the
top row, `κ` the private rows and columns, `β` the low mark block.  `M` is block upper triangular on
the core, and its raised matrix `K` copies the rows `β` of `M` (`K1`, through the bijection `up`
of the low mark rows with the high mark rows) and the columns `γ` of `M` (`K2`, through the
bijection `cm` of the mark columns with the low block).

`mixed_core` is the identity `(adj M · K · adj M)_{t,S} · det G' = - det G_t · det H · det Z`, where
`Z = [[M, Y], [L, B_s]]` is the two-copy matrix in block form.  The proof is the one of the paper:
the row `w` and the column `z` of `adj M` at the port satisfy `M z = e e_S`, `w M = e e_t`; the
low rows of `K z` are `e e_S`; the left null vector of the mark block `A₀` is `w`; the source
column `y` is `M b₀ + α e_S`; and the Schur complement of `M` in `Z` is the bordered `A₀`.

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

/-- The core index type: `γ` the high mark block, `κ` the private block, `β` the low mark block. -/
abbrev MxJ (γ κ β : Type*) : Type _ := (γ ⊕ κ) ⊕ β

/-- The index type of the source matrix: the core and one port. -/
abbrev MxI (γ κ β : Type*) : Type _ := MxJ γ κ β ⊕ Unit

/-- The index type of the high rows: `γ`, `κ` and the port row `S`. -/
abbrev MxA (γ κ : Type*) : Type _ := (γ ⊕ κ) ⊕ Unit

section Mixed

variable {γ κ β F : Type*} [Field F] [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ]
  [DecidableEq κ] [DecidableEq β]

/-- The high rows of the source matrix. -/
def mxTop : MxA γ κ → MxI γ κ β := Sum.elim (fun x => Sum.inl (Sum.inl x)) fun _ => Sum.inr ()

/-- The row of `M` that the low row `b` of `K` copies. -/
def mxRow (up : β ≃ γ ⊕ Unit) (b : β) : MxI γ κ β :=
  Sum.elim (fun g => Sum.inl (Sum.inl (Sum.inl g))) (fun _ => Sum.inr ()) (up b)

/-- The left columns of the bordered mark block `A₀`, with the column of `s` last. -/
def mxCol (cm : γ ⊕ Unit ≃ β) : MxA γ κ → MxI γ κ β :=
  Sum.elim (fun x => Sum.inl (Sum.inl x)) fun _ => Sum.inl (Sum.inr (cm (Sum.inr ())))

/-- The mark block `H`. -/
def mxHp (M : Matrix (MxI γ κ β) (MxI γ κ β) F) : Matrix γ γ F :=
  Matrix.of fun i j => M (Sum.inl (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inl (Sum.inl j)))

/-- The private block `N`. -/
def mxNn (M : Matrix (MxI γ κ β) (MxI γ κ β) F) : Matrix κ κ F :=
  Matrix.of fun i j => M (Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inl (Sum.inr j)))

/-- The low mark block `G_t`. -/
def mxGt (M : Matrix (MxI γ κ β) (MxI γ κ β) F) : Matrix β β F :=
  Matrix.of fun i j => M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j))

/-- The high-left block of the core. -/
def mxA00 (M : Matrix (MxI γ κ β) (MxI γ κ β) F) : Matrix (γ ⊕ κ) (γ ⊕ κ) F :=
  Matrix.of fun x y => M (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y))

/-- The core `N` of `M`. -/
def mxCore (M : Matrix (MxI γ κ β) (MxI γ κ β) F) : Matrix (MxJ γ κ β) (MxJ γ κ β) F :=
  Matrix.of fun x y => M (Sum.inl x) (Sum.inl y)

/-- The raised rows of `K` at the high rows. -/
def mxL (K : Matrix (MxI γ κ β) (MxI γ κ β) F) : Matrix (MxA γ κ) (MxI γ κ β) F :=
  Matrix.of fun a y => K (mxTop a) y

/-- The bordered mark block `B_s = [A₀ | j_s]`. -/
def mxBs (cm : γ ⊕ Unit ≃ β) (M : Matrix (MxI γ κ β) (MxI γ κ β) F) :
    Matrix (MxA γ κ) (MxA γ κ) F :=
  Matrix.of fun a a' => M (mxTop a) (mxCol cm a')

/-- The source column vector at `s`, moved to the high rows. -/
noncomputable def mxYv (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β)
    (M : Matrix (MxI γ κ β) (MxI γ κ β) F) (x : MxI γ κ β) : F :=
  ∑ b, if mxRow up b = x then M (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inr (cm (Sum.inr ())))) else 0

/-- The right border of the two-copy matrix: the column at `s`. -/
noncomputable def mxY (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β)
    (M : Matrix (MxI γ κ β) (MxI γ κ β) F) : Matrix (MxI γ κ β) (MxA γ κ) F :=
  Matrix.of fun x a => if a = Sum.inr () then mxYv up cm M x else 0

/-- The two-copy matrix in block form. -/
noncomputable def mxZ (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β)
    (M K : Matrix (MxI γ κ β) (MxI γ κ β) F) :
    Matrix (MxI γ κ β ⊕ MxA γ κ) (MxI γ κ β ⊕ MxA γ κ) F :=
  Matrix.fromBlocks M (mxY up cm M) (mxL K) (mxBs cm M)

/-- The structure of a mixed source matrix `M` and its raised matrix `K`. -/
structure MxBlocks (up : β ≃ γ ⊕ Unit) (cm : γ ⊕ Unit ≃ β)
    (M K : Matrix (MxI γ κ β) (MxI γ κ β) F) : Prop where
  z_kg : ∀ m g, M (Sum.inl (Sum.inl (Sum.inr m))) (Sum.inl (Sum.inl (Sum.inl g))) = 0
  z_bl : ∀ b y, M (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inl y)) = 0
  K1 : ∀ b y, K (Sum.inl (Sum.inr b)) y = M (mxRow up b) y
  K2 : ∀ x g, K x (Sum.inl (Sum.inl (Sum.inl g))) = M x (Sum.inl (Sum.inr (cm (Sum.inl g))))
  detH : (mxHp M).det ≠ 0
  detN : (mxNn M).det ≠ 0
  detG : (mxGt M).det ≠ 0
  detM : M.det ≠ 0

variable {up : β ≃ γ ⊕ Unit} {cm : γ ⊕ Unit ≃ β} {M K : Matrix (MxI γ κ β) (MxI γ κ β) F}

theorem sum_mxI (f : MxI γ κ β → F) :
    ∑ x, f x = ∑ a : MxA γ κ, f (mxTop a) + ∑ b, f (Sum.inl (Sum.inr b)) := by
  simp only [Fintype.sum_sum_type, mxTop, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton]
  ring

theorem sum_mxA (f : MxA γ κ → F) :
    ∑ a, f a = ∑ x : γ ⊕ κ, f (Sum.inl x) + f (Sum.inr ()) := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]

theorem mxRow_injective (up : β ≃ γ ⊕ Unit) :
    Function.Injective (mxRow (κ := κ) up) := by
  intro a b hab
  apply up.injective
  unfold mxRow at hab
  rcases ha : up a with x | x <;> rcases hb : up b with y | y <;> rw [ha, hb] at hab <;>
    simp at hab ⊢ <;> first | exact hab | rfl

theorem mxRow_ne_top (up : β ≃ γ ⊕ Unit) (b : β) (m : κ) :
    mxRow up b ≠ Sum.inl (Sum.inl (Sum.inr m)) := by
  unfold mxRow
  generalize up b = x
  rcases x with x | x <;> simp

theorem mxRow_ne_low (up : β ≃ γ ⊕ Unit) (b b' : β) :
    mxRow (κ := κ) up b ≠ Sum.inl (Sum.inr b') := by
  unfold mxRow
  generalize up b = x
  rcases x with x | x <;> simp

end Mixed

end SkewRibbonRecognition
