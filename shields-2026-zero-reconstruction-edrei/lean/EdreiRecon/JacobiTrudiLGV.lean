/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.SchurBridge
import Shields.Combinatorics.Young.LGVTableau

/-!
# `IsJacobiTrudi`, discharged

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, App. A
(`app:spectral-tests`, `lem:app-skew-Schur`): the identity `𝒮_λ = s_λ` of
`eq:Schur-mu`, which `EdreiRecon.SchurBridge` carries as the predicate
`IsJacobiTrudi` and proves only at one row.

It is now a theorem at every shape, `isJacobiTrudi`.  Nothing new is proved here: the
content is `Shields.jacobiTrudiDet_eq_skewSchur`, the Lindström--Gessel--Viennot chain in
`Shields.Combinatorics.Young`, and what remains is to match the two encodings.

* Our `jacobiTrudi d lam` indexes the shape by a function `Fin r → ℤ` and reads the entry as
  `d (λ_i - i + j)` over `ℤ`; the shared `jacobiTrudiDet d lam mu m` indexes it by a
  `YoungDiagram` and reads the entry as `jtCoeff d (λ_u + v) (μ_v + u)`, which is `d` of the
  difference when it is nonnegative and `0` otherwise.  At `mu = ⊥` the two agree entry for
  entry, because `homog` is exactly that same truncation of `completeHom`.
* `Shields.skewSchur_bot` turns the skew Schur polynomial at inner shape `⊥` into the straight
  one, which is the right-hand side `IsJacobiTrudi` asks for.

The hypothesis `μ.colLen 0 ≤ p` is what the shared theorem needs as "λ fits inside `m` rows":
past the column length every row is empty.

What this closes.  `lem:app-skew-Schur`'s skew-Schur identification was the last consumer of
`IsJacobiTrudi` as a hypothesis, and every result that carried it in its type can now discharge
it.  The Littlewood--Richardson half of that lemma is separate and is
`EdreiRecon.skewNonnegOfStraight_seSeq` on the finite Schoenberg--Edrei class.

Sorry-free.
-/

namespace EdreiRecon

section

variable {R : Type*} [CommRing R]

/-- `homog` is `Shields.completeHom` at a natural index: both are the one-row Schur
polynomial `h_m`. -/
theorem homog_natCast_eq_completeHom (n m : ℕ) (x : ℕ → R) :
    homog n x (m : ℤ) = Shields.completeHom n m x := by
  rw [homog_natCast, Shields.completeHom, Shields.skewSchur_bot]

/-- The two encodings of a Jacobi--Trudi entry agree at inner shape `⊥`. -/
theorem homog_eq_jtCoeff (n : ℕ) (x : ℕ → R) (μ : YoungDiagram) {p : ℕ} (u v : Fin p) :
    homog n x ((μ.rowLen u : ℤ) - (u : ℕ) + (v : ℕ))
      = Shields.jtCoeff (fun k => Shields.completeHom n k x) (μ.rowLen u + (v : ℕ))
          ((⊥ : YoungDiagram).rowLen v + (u : ℕ)) := by
  rw [Shields.rowLen_bot, zero_add, Shields.jtCoeff]
  by_cases h : (u : ℕ) ≤ μ.rowLen u + (v : ℕ)
  · rw [ite_eq_left h, ← homog_natCast_eq_completeHom, homog, homog, ite_eq_left (by omega),
      ite_eq_left (by omega)]
    congr 2
    omega
  · rw [ite_eq_right h, homog, ite_eq_right (by omega)]

/-- **`lem:app-skew-Schur`, the skew-Schur identification, at every shape.**  The straight
Schur test `𝒮_λ` of `eq:Schur-mu` is the Schur polynomial `s_λ`.

This is `Shields.jacobiTrudiDet_eq_skewSchur` at inner shape `⊥`, whose proof is
Lindström--Gessel--Viennot: the signed sum over path families collapses to the
non-intersecting ones, and those are the semistandard tableaux of the shape. -/
theorem isJacobiTrudi (n : ℕ) (x : ℕ → R) : IsJacobiTrudi n x := by
  intro p μ hp
  have hrow : ∀ i : ℕ, p ≤ i → μ.rowLen i = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < μ.rowLen i := Nat.pos_of_ne_zero hne
    have : i < μ.colLen 0 := by
      by_contra hle
      push Not at hle
      have : μ.rowLen i ≤ μ.rowLen (μ.colLen 0) := μ.rowLen_anti _ _ hle
      have hz : μ.rowLen (μ.colLen 0) = 0 := by
        by_contra hz
        have := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hz)
        have := (YoungDiagram.mem_iff_lt_colLen (μ := μ) (i := μ.colLen 0) (j := 0)).mp this
        omega
      omega
    omega
  have hmat : (Matrix.of fun i j : Fin p =>
        homog n x ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))
      = Matrix.of fun u v : Fin p =>
        Shields.jtCoeff (fun k => Shields.completeHom n k x) (μ.rowLen u + (v : ℕ))
          ((⊥ : YoungDiagram).rowLen v + (u : ℕ)) := by
    ext u v
    exact homog_eq_jtCoeff n x μ u v
  rw [jacobiTrudi, hmat]
  have := Shields.jacobiTrudiDet_eq_skewSchur (b := n) (m := p) x μ ⊥ bot_le hrow
  rw [Shields.jacobiTrudiDet] at this
  rw [this, Shields.skewSchur_bot]

end

end EdreiRecon
