/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Setting.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Defs
import SkewCoframeRigidity.Exchange.Basic
import SkewCoframeRigidity.Exchange.Inclusive
import SkewCoframeRigidity.Exchange.Commutant
import SkewCoframeRigidity.Exchange.Constants
import SkewCoframeRigidity.Exchange.Minors.Conclusion

/-!
# The coframe exchange: statements

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`): the exchange cofactor `eq:exchange-cofactor`, the inclusive exchange
`eq:inclusive-exchange` and the finite causal commutant `thm:finite-exchange`
(`eq:exchange-minors`).  The paper's `E = ℚ(h₁, …, h_{M-1})` carries the point `genericPoint S`
(`Exchange.Natural`); every statement below holds at every point over every field of characteristic
zero, and the generic point embeds in each of them.  The definitions (`Setting`, `Point`, `Point.U`, `Point.V`,
`Point.beta`, `Point.sigma`, `genericL`, …) are in `Exchange.Defs`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

variable {S : Setting n} {E : Type*} [Field E] [CharZero E]

/-- `eq:exchange-cofactor`: on the graph, the signed cofactor of the physical Jacobi–Trudi matrix
of `D ∈ {A, B}` at `(x, y)` is `κ [U_D]_y [U_{D*}]_{M-x}`, where `D*` is the half-turn and
`κ = [h_M] s` is the signed proper corner.  The identity holds for every column index `y` (for
`y > M` both sides vanish: `y` is no column flag and `U_D` has degree below `M`).  The row index
needs `x ≤ M`: for `x > M` the natural subtraction `S.M - x = 0` makes the right side
`κ [U_D]_y` while `x` is no row flag and the left side is `0`. -/
theorem exchange_cofactor (p : Point S E) {D : BetaDiagram (n + 1)} (hD : S.IsMember D)
    {x y : ℕ} (hx : x ≤ S.M) :
    cofactorAt p.h D x y =
      cornerOf p.h D * (p.U D).coeff y * (p.U D.rotation).coeff (S.M - x) :=
  p.cofactor_eq hD hx

/-- `eq:inclusive-exchange`, with the identity `U_A U_{A*} = U_B U_{B*} (mod z^{M+1})` obtained
by differentiating the equal coherent determinants in each letter before specializing: the
products agree through degree `M`, `U_B = β U_A` (as power series, in every degree), `V_B = β V_A`
and `U_{B*} = β⁻¹ U_{A*}` modulo `z^{M+1}`. -/
theorem inclusive_exchange (p : Point S E) :
    (∀ i ≤ S.M, (p.U S.A * p.U S.A.rotation).coeff i = (p.U S.B * p.U S.B.rotation).coeff i) ∧
    (∀ i, (p.U S.B).coeff i = PowerSeries.coeff i (p.beta * (p.U S.A : PowerSeries E))) ∧
    (∀ i ≤ S.M, (p.V S.B).coeff i = PowerSeries.coeff i (p.beta * (p.V S.A : PowerSeries E))) ∧
    (∀ i ≤ S.M, (p.U S.B.rotation).coeff i =
      PowerSeries.coeff i (p.beta⁻¹ * (p.U S.A.rotation : PowerSeries E))) :=
  p.inclusive

/-- `thm:finite-exchange`, `eq:exchange-minors`: in the generic causal matrix with one variable per
connected component of the gap-`k` join graph (every `k ≥ 0`), `det L_{X_A,Y_A} = det L_{X_B,Y_B}`. -/
theorem finite_exchange_minors (p : Point S E) :
    minorOf (genericL p.sigma S.M) S.A = minorOf (genericL p.sigma S.M) S.B := by
  rw [p.sigma_eq_generic]
  exact minors_eq_generic S

/-- `thm:finite-exchange`, the commutant assertion: the causal matrices with constant entries in a
field `K` algebraic over `ℚ` (embedded in `E`) that commute with `β(S)` over `E` are exactly the
evaluations of the generic causal matrix at values of the component variables in `K`.  The
rational case is `K = ℚ` (`finite_exchange_commutant_rat`). -/
theorem finite_exchange_commutant (p : Point S E) {K : Type*} [Field K] [Algebra K E]
    [Algebra ℚ K] [IsScalarTower ℚ K E] [Algebra.IsAlgebraic ℚ K]
    (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) K) (hL : ∀ x y, x < y → L x y = 0) :
    L.map (algebraMap K E) * betaOp p = betaOp p * L.map (algebraMap K E) ↔
      ∃ a : CompVar p.sigma S.M → K, ∀ x y : Fin (S.M + 1),
        L x y = MvPolynomial.aeval a (genericL p.sigma S.M x y) :=
  commutant_iff_K K p L hL

/-- The rational case of `finite_exchange_commutant`. -/
theorem finite_exchange_commutant_rat (p : Point S E)
    (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) ℚ) (hL : ∀ x y, x < y → L x y = 0) :
    L.map (algebraMap ℚ E) * betaOp p = betaOp p * L.map (algebraMap ℚ E) ↔
      ∃ a : CompVar p.sigma S.M → ℚ, ∀ x y : Fin (S.M + 1),
        L x y = MvPolynomial.eval a (genericL p.sigma S.M x y) := by
  have := finite_exchange_commutant p (K := ℚ) L hL
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

/-- `thm:finite-exchange`: both assertions together. -/
theorem finite_exchange (p : Point S E) :
    minorOf (genericL p.sigma S.M) S.A = minorOf (genericL p.sigma S.M) S.B ∧
    ∀ {K : Type _} [Field K] [Algebra K E] [Algebra ℚ K] [IsScalarTower ℚ K E]
      [Algebra.IsAlgebraic ℚ K] (L : Matrix (Fin (S.M + 1)) (Fin (S.M + 1)) K),
      (∀ x y, x < y → L x y = 0) →
      (L.map (algebraMap K E) * betaOp p = betaOp p * L.map (algebraMap K E) ↔
        ∃ a : CompVar p.sigma S.M → K, ∀ x y : Fin (S.M + 1),
          L x y = MvPolynomial.aeval a (genericL p.sigma S.M x y)) :=
  ⟨finite_exchange_minors p, fun L hL => finite_exchange_commutant p L hL⟩

end SkewCoframeRigidity.Exchange
