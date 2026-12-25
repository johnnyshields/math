/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Defs.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Coframe.CoequalData
import SkewCoframeRigidity.RowDegreeCoherent
import SkewCoframeRigidity.Unshifted.Components
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The exchange setting: definitions

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`): the standing hypotheses, the physical right coframes, and the objects of
the exchange cofactor `eq:exchange-cofactor`, the inclusive exchange `eq:inclusive-exchange` and the
finite causal commutant `thm:finite-exchange` (`eq:exchange-minors`).

* `Setting`: two connected normalized diagrams with the same ordinary Schur function.
* `Point`: a point of the physical graph `s = 0` over a field `E`: the letters satisfy `h₀ = 1`,
  `h₁, …, h_{M-1}` are algebraically independent over `ℚ`, and the Jacobi–Trudi determinant of
  `A` vanishes.  The paper's `E = ℚ(h₁, …, h_{M-1})` carries such a point; every field carrying
  one is covered.
* `Point.U`, `Point.V`: the physical right coframe `U_D` and `V_D = (∑ hᵢ zⁱ) U_D` modulo
  `z^{M+1}`, as polynomials (coefficients above `M` are not part of the data and are never
  read).  `Point.beta` is `β = U_B / U_A`, `Point.sigma` is `Σ`, `Point.q` is `q = min Σ`.
* `genericL`: the generic causal matrix with one variable per connected component of the gap-`k`
  join graph.

The statements of `eq:exchange-cofactor`, `eq:inclusive-exchange` and `thm:finite-exchange` are
in `Exchange.Setting`.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

/-- Two connected normalized diagrams with the same ordinary function.  Equal row counts
(`r = n + 1`) are encoded in the types; equality gives this via `rowCount_eq_of_schur_eq`.
Use `ofSchurEq` when connectedness of the second diagram is not given. -/
structure Setting (n : ℕ) where
  /-- The first diagram. -/
  A : BetaDiagram (n + 1)
  /-- The second diagram. -/
  B : BetaDiagram (n + 1)
  connected_A : A.Connected
  connected_B : B.Connected
  normalized_A : A.col (Fin.last n) = 0
  normalized_B : B.col (Fin.last n) = 0
  schur_eq : A.schur = B.schur

variable {n : ℕ}

namespace Setting

/-- The common span `M`. -/
def M (S : Setting n) : ℕ := span S.A

/-- A diagram of the comparison. -/
def IsMember (S : Setting n) (D : BetaDiagram (n + 1)) : Prop := D = S.A ∨ D = S.B

/-- The comparison of a connected normalized diagram with a normalized diagram of the same
function: connectivity of `B` is derived from `A.schur = B.schur` (`connected_of_schur_eq`).
Normalization of `B` is not derivable: the Schur function is translation invariant, so translating
`B` by one keeps `schur_eq` and breaks `normalized_B`.  No consumer: the constructor for new
comparisons. -/
def ofSchurEq (A B : BetaDiagram (n + 1)) (hA : A.Connected) (nA : A.col (Fin.last n) = 0)
    (nB : B.col (Fin.last n) = 0) (h : A.schur = B.schur) : Setting n where
  A := A
  B := B
  connected_A := hA
  connected_B := A.connected_of_schur_eq B hA h
  normalized_A := nA
  normalized_B := nB
  schur_eq := h

end Setting

/-- The row flags `X_D`, read from the row list.  Consumed by `Point.V_coeff_eq_zero_of_mem`. -/
def flagX (D : BetaDiagram (n + 1)) : Finset ℕ := Finset.univ.image fun i => (D.row i).toNat

/-- The column flags `Y_D`, read from the column list.  Consumed by
`Point.U_coeff_eq_zero_of_notMem`. -/
def flagY (D : BetaDiagram (n + 1)) : Finset ℕ := Finset.univ.image fun i => (D.col i).toNat

/-- The signed cofactor of the Jacobi–Trudi matrix `(h_{x_a - y_b})` at the row flag `x` and the
column flag `y`, extended by zero at absent flags.  `Matrix.adjugate` is the transposed cofactor
matrix, so the cofactor at `(a, b)` is `adjugate b a`. -/
noncomputable def cofactorAt {E : Type*} [Field E] (h : ℕ → E) (D : BetaDiagram (n + 1))
    (x y : ℕ) : E :=
  ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
    if D.row a = (x : ℤ) ∧ D.col b = (y : ℤ) then (fullMatrixOf h D).adjugate b a else 0

/-- A point of the physical graph `s_A = 0` over a field `E` of characteristic zero: `h₀ = 1`,
the letters `h₁, …, h_{M-1}` are algebraically independent over `ℚ`, and `s_A(h) = 0`.  The top
letter `h_M` is then determined (`s = κ [HG]_M`); letters above `M` are not constrained. -/
structure Point (S : Setting n) (E : Type*) [Field E] [CharZero E] where
  /-- The letter sequence. -/
  h : ℕ → E
  h_zero : h 0 = 1
  indep : AlgebraicIndependent ℚ (fun k : Set.Ioo 0 S.M => h k)
  graph : schurOf h S.A = 0

namespace Point

variable {S : Setting n} {E : Type*} [Field E] [CharZero E]

/-- The physical right coframe `U_D` of a diagram at a point, as a polynomial (it has degree
`< M`). -/
noncomputable def U (p : Point S E) (D : BetaDiagram (n + 1)) : E[X] := coframeOf p.h D

/-- `V_D = (∑_{i ≤ M} hᵢ zⁱ) U_D` in `E[z] / (z^{M+1})`, as the representative of degree `≤ M`. -/
noncomputable def V (p : Point S E) (D : BetaDiagram (n + 1)) : E[X] :=
  PowerSeries.trunc (S.M + 1) (PowerSeries.mk p.h * (p.U D : PowerSeries E))

/-- `β = U_B / U_A`, a unit of the power series ring (constant term one); only its coefficients
up to `M` are used. -/
noncomputable def beta (p : Point S E) : PowerSeries E :=
  (p.U S.B : PowerSeries E) * (p.U S.A : PowerSeries E)⁻¹

/-- `Σ = {j : 1 ≤ j ≤ M, [β]_j ≠ 0}`. -/
noncomputable def sigma (p : Point S E) : Finset ℕ :=
  open Classical in (Finset.Icc 1 S.M).filter fun j => PowerSeries.coeff j p.beta ≠ 0

/-- `q = min Σ` (zero for `Σ = ∅`, where the paper assigns no value). -/
noncomputable def q (p : Point S E) : ℕ :=
  open Classical in if h : p.sigma.Nonempty then p.sigma.min' h else 0

end Point

/-! ### The finite causal commutant -/

/-- Two starts `y`, `y'` of gap `k` are joined when both fit in `[0, M - k]` and `y' = y + j`
with `j ∈ Σ`. -/
def joinRel (Sg : Finset ℕ) (M k : ℕ) (y y' : ℕ) : Prop :=
  y ≤ M - k ∧ y' ≤ M - k ∧ ∃ j ∈ Sg, y' = y + j

/-- The variables of the generic causal matrix: for each gap `k`, one variable per connected
component of the join graph on the starts `[0, M - k]` (classes of starts outside `[0, M - k]` are
never used). -/
def CompVar (Sg : Finset ℕ) (M : ℕ) : Type := Σ k : ℕ, Quot (joinRel Sg M k)

/-- The generic causal matrix: the entry `(y + k, y)` is the variable of the component of the start
`y` in the gap-`k` join graph, for `y + k ≤ M`; all other entries (`x < y` or `x > M`) vanish. -/
noncomputable def genericL (Sg : Finset ℕ) (M : ℕ) (x y : ℕ) : MvPolynomial (CompVar Sg M) ℚ :=
  open Classical in
  if y ≤ x ∧ x ≤ M then MvPolynomial.X ⟨x - y, Quot.mk _ y⟩ else 0

/-- The minor `det L_{X_D, Y_D}`, with rows and columns in the decreasing order of the diagram. -/
noncomputable def minorOf {R : Type*} [CommRing R] (L : ℕ → ℕ → R) (D : BetaDiagram (n + 1)) :
    R :=
  (Matrix.of fun i j : Fin (n + 1) => L (D.row i).toNat (D.col j).toNat).det

/-- The shift `S e_y = e_{y+1}`, `S e_M = 0` on the basis indexed by `{0, …, M}`. -/
def shiftMat (M : ℕ) (R : Type*) [Semiring R] : Matrix (Fin (M + 1)) (Fin (M + 1)) R :=
  Matrix.of fun x y => if x.val = y.val + 1 then 1 else 0

/-- Multiplication by `β` on coefficient lists: `β(S) = ∑_{j ≤ M} [β]_j S^j`. -/
noncomputable def betaOp {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E) :
    Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) E :=
  ∑ j : Fin (S.M + 1), PowerSeries.coeff j.val p.beta • (shiftMat S.M E) ^ j.val

end SkewCoframeRigidity.Exchange
