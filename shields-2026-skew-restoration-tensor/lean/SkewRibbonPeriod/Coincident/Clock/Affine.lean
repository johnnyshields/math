-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Affine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Affine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Affine.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Blocks
import SkewRibbonPeriod.Coincident.Entry.ClassPole
import SkewRibbonPeriod.CellCut.BoardMatrix

/-!
# The class prime as `ε = c t + d`

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "`φ` is affine with nonzero coefficient in `h_u`",
"Localize `c_f ≠ 0` and set `f = ε`".

At the specialization of `Spec`, every band block `blockMat (hgen hr u) J_a K_a` has determinant
`evalHn φ` (`det_blockMat_eq_evalHn`), where `φ` is the common Schur class of the band lists.  The
blocks are the constant matrices `Nmat` plus `t` at the port, so the common determinant is
`ε = c t + d` with `c` the common port cofactor (`det_blockMat_affine`).  When `c ≠ 0`, `ε` is
transcendental, every generator value `hgen hr u d` is regular at `ε = 0`, and `ε M⁻¹` at the port
of every band block is the constant `c` (`port_res`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts HahnSeries Polynomial Matrix SkewGluing

variable {κ u g : ℕ} {hr : ℤ → ℝ}

theorem det_blockMat_eq_evalHn (hneg : ∀ k < 0, hr k = 0) (hug : u < g) (hu : 0 < u)
    {J K : Fin (κ + 1) → ℕ} (hJ : ∀ t, J t ≤ u) {φ : Lambda}
    (hφ : betaDet (fun t => (J t : ℤ)) (fun t => (K t : ℤ)) = φ) :
    (blockMat (hgen hr u) (fun j => (J j : ℤ)) (fun k => (K k : ℤ))).det =
      evalHn g u (loS hr u) xS φ := by
  rw [← hφ]
  unfold betaDet
  have := RingHom.map_det (evalHn g u (loS hr u) xS).toRingHom
    (Matrix.of fun i j : Fin (κ + 1) => hh (((J i : ℕ) : ℤ) - ((K j : ℕ) : ℤ)))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  beta_reduce
  rw [this]
  congr 1
  ext j k
  simp only [blockMat, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hh_eq_complete]
  rw [evalHn_complete_hgen hneg hug hu (by have := hJ j; omega)]

section Affine

variable {Jv Kv : ℕ → Fin (κ + 1) → ℕ}

/-- **The common determinant is affine in `t`.**  The band blocks with one common determinant have
one port cofactor `c` and one constant term `d`. -/
theorem det_blockMat_affine (hneg : ∀ k < 0, hr k = 0) (hug : u < g) (hu : 0 < u)
    (ht : Transcendental HF (RatFunc.X : RF)) (hOK : ∀ a, BandOK u (Jv a) (Kv a)) {φ : Lambda}
    (hφ : ∀ a, betaDet (fun t => (Jv a t : ℤ)) (fun t => (Kv a t : ℤ)) = φ) (a : ℕ) :
    (Nmat hr Jv Kv a (u := u)).adjugate (Fin.last κ) 0 = (Nmat hr Jv Kv 0 (u := u)).adjugate
        (Fin.last κ) 0 ∧
      (Nmat hr Jv Kv a (u := u)).det = (Nmat hr Jv Kv 0 (u := u)).det ∧
      (blockMat (hgen hr u) (fun j => ((Jv a j : ℕ) : ℤ)) (fun k => ((Kv a k : ℕ) : ℤ))).det =
        algebraMap HF RF ((Nmat hr Jv Kv 0 (u := u)).adjugate (Fin.last κ) 0) * RatFunc.X +
          algebraMap HF RF (Nmat hr Jv Kv 0 (u := u)).det := by
  have hd : ∀ b, (blockMat (hgen hr u) (fun j => ((Jv b j : ℕ) : ℤ))
      (fun k => ((Kv b k : ℕ) : ℤ))).det =
      ((Nmat hr Jv Kv b (u := u)).map (algebraMap HF RF) +
        Matrix.single 0 (Fin.last κ) (RatFunc.X : RF)).det := fun b => by
    rw [blockMat_eq hneg hu (hOK b)]
  have e : ∀ b, (blockMat (hgen hr u) (fun j => ((Jv b j : ℕ) : ℤ))
      (fun k => ((Kv b k : ℕ) : ℤ))).det = evalHn g u (loS hr u) xS φ := fun b =>
    det_blockMat_eq_evalHn hneg hug hu (hOK b).J_le (hφ b)
  have h1 := common_cofactor ht (N := Nmat hr Jv Kv a (u := u)) (N' := Nmat hr Jv Kv 0 (u := u))
    (j0 := 0) (k0 := Fin.last κ) (by rw [← hd, ← hd, e, e])
  refine ⟨h1.1, h1.2, ?_⟩
  rw [hd, det_port, h1.1, h1.2]
  ring

end Affine

end SkewRibbonPeriod
