-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/Shape.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/Shape.lean (dependency closure of the cell admission)
import SkewGluing.CellSchurTableau

/-!
# Skew shapes

Formalizes «Mathematical definitions» and requirement 1 of «Formalization requirements» in
`problem-statement.txt`, together with obligation G1 (diagram validity) of
«Required subsidiary theorems».

A skew Young diagram is a pair `μ ≤ λ` of Young diagrams (`SkewShape`), an explicit finite
combinatorial object.  Its cell set `SkewShape.cells` is the diagram `λ / μ` placed in `ℤ × ℤ`,
row index first, so that the composition calculus of `SkewGluing` (translation, rotation,
generalized composition) acts on it.  Rows and columns are indexed from `0`, so the cell `(i, j)`
of the problem statement's `D(λ, μ) = {(i, j) : μ_i < j ≤ λ_i}` is the cell `(i - 1, j - 1)`
here.  Diagrams differing by a translation are geometrically equivalent; `SkewGluing.translate`
is the action.

* `SkewShape.isSkew_cells`: the cell set of a shape is a skew diagram (convex for the
  northwest-to-southeast order).
* `exists_skewShape_of_isSkew` (G1): conversely, every finite skew diagram in `ℤ × ℤ`, empty or
  not, is a translate of the cell set of a shape.
* `SkewShape.exists_rotate_cells`: the `180°` rotation of a shape is again, up to translation,
  a shape.

Sorry-free.
-/

namespace SkewAreaInduction

open SkewGluing

/-- A skew Young diagram `λ / μ`: a pair of Young diagrams with `μ ≤ λ`. -/
structure SkewShape where
  /-- The outer diagram `λ`. -/
  lam : YoungDiagram
  /-- The inner diagram `μ`. -/
  mu : YoungDiagram
  /-- The containment `μ ≤ λ`. -/
  le : mu ≤ lam

namespace SkewShape

variable (S : SkewShape)

/-- The cells of `λ / μ`, as a finite set of cells of `ℤ × ℤ`. -/
def cells : Diagram := skewDiagram S.lam S.mu

/-- The number of cells of `λ / μ`. -/
def area : ℕ := S.cells.card

/-- `λ / μ` is connected: edge-connected (in particular nonempty) as a set of lattice cells. -/
def IsConnected : Prop := IsConnectedSkew S.cells

/-- The cells of a shape form a skew diagram. -/
theorem isSkew_cells : IsSkew S.cells := isSkew_skewDiagram S.lam S.mu

/-- A cell of `ℤ × ℤ` is a cell of `λ / μ` exactly when it is a pair of naturals in
`λ.cells \ μ.cells`. -/
theorem mem_cells_iff (i j : ℕ) :
    ((i : ℤ), (j : ℤ)) ∈ S.cells ↔ (i, j) ∈ Shields.skewCells S.lam S.mu :=
  mem_skewDiagram_nat i j

/-- The area of `λ / μ` is the number of cells of `λ.cells \ μ.cells`. -/
theorem area_eq_card_skewCells : S.area = (Shields.skewCells S.lam S.mu).card := by
  unfold area cells skewDiagram
  refine Finset.card_image_of_injective _ fun a b h => ?_
  simp only [Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

theorem isConnected_iff : S.IsConnected ↔ IsConnectedSkew S.cells := Iff.rfl

end SkewShape

/-- **G1 (diagram validity).**  Every finite skew diagram of `ℤ × ℤ` is a translate of the cell
set of a skew shape `λ / μ`.  The empty diagram is the empty shape. -/
theorem exists_skewShape_of_isSkew {D : Diagram} (hD : IsSkew D) :
    ∃ (S : SkewShape) (t : ℤ × ℤ), D = translate t S.cells := by
  set v : ℤ × ℤ := (-∑ x ∈ D, |x.1|, -∑ x ∈ D, |x.2|) with hv
  have h1 : ∀ x ∈ D, v.1 ≤ x.1 := by
    intro x hx
    have := Finset.single_le_sum (f := fun y : ℤ × ℤ => |y.1|) (fun y _ => abs_nonneg _) hx
    have := neg_abs_le x.1
    simp only [hv]
    omega
  have h2 : ∀ x ∈ D, v.2 ≤ x.2 := by
    intro x hx
    have := Finset.single_le_sum (f := fun y : ℤ × ℤ => |y.2|) (fun y _ => abs_nonneg _) hx
    have := neg_abs_le x.2
    simp only [hv]
    omega
  have hnn : ∀ x ∈ translate (-v) D, 0 ≤ x.1 ∧ 0 ≤ x.2 := by
    intro x hx
    rw [mem_translate, sub_neg_eq_add] at hx
    have a := h1 _ hx
    have b := h2 _ hx
    simp only [Prod.fst_add, Prod.snd_add] at a b
    omega
  obtain ⟨lam, mu, hle, hE⟩ := exists_young_pair_of_isSkew (isSkew_translate (-v) hD) hnn
  refine ⟨⟨lam, mu, hle⟩, v, ?_⟩
  change D = translate v (skewDiagram lam mu)
  rw [hE, SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]

/-- The `180°` rotation of a skew shape is, up to translation, again a skew shape. -/
theorem SkewShape.exists_rotate_cells (S : SkewShape) :
    ∃ (T : SkewShape) (t : ℤ × ℤ), rotate S.cells = translate t T.cells :=
  exists_skewShape_of_isSkew (isSkew_rotate S.isSkew_cells)

end SkewAreaInduction
