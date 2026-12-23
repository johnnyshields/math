-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Eps.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Eps.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Eps.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Port
import SkewRibbonPeriod.Coincident.Entry.StairCongruence
import SkewRibbonPeriod.Coincident.Entry.StairChart

/-!
# The class prime and the cap residues at the physical specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Each actual internal block has one simple `φ` pole,
whose residue is its endpoint rank-one adjugate with the same signed proper coefficient.  The
actual cap cofactors have smaller span and are `φ`-units."

For a `BandSetup` the class prime is `ε = c t + d`, with `c` the port cofactor and `d` the constant
term of the common block determinant (`eps`).  Over `HF` it is transcendental (`eps_trans`), every
generator value is regular at `ε = 0` (`isRegAt_hgen`), every band block has determinant `ε`
(`blockMat_det_eps`) and the common port residue `c` (`port_res_eps`), and the two cap minors are
the nonzero constants `capR_res_ne`, `capL_res_ne`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts HahnSeries Polynomial Matrix SkewGluing PoleOrder

variable {κ u g L τ : ℕ} {hr : ℤ → ℝ} {Jv Kv : ℕ → Fin (κ + 1) → ℕ} {φ : Lambda}

/-- The row labels of band `a`. -/
def JvZ (Jv : ℕ → Fin (κ + 1) → ℕ) (a : ℕ) : Fin (κ + 1) → ℤ := fun j => ((Jv a j : ℕ) : ℤ)

/-- The column labels of band `a`. -/
def KvZ (Kv : ℕ → Fin (κ + 1) → ℕ) (a : ℕ) : Fin (κ + 1) → ℤ := fun k => ((Kv a k : ℕ) : ℤ)

/-- The port cofactor of the band blocks. -/
noncomputable def portCof (hr : ℤ → ℝ) (u : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ) : HF :=
  (Nmat hr Jv Kv 0 (u := u)).adjugate (Fin.last κ) 0

/-- The constant term of the block determinant. -/
noncomputable def constD (hr : ℤ → ℝ) (u : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ) : HF :=
  (Nmat hr Jv Kv 0 (u := u)).det

/-- The class prime `ε = c t + d`. -/
noncomputable def eps (hr : ℤ → ℝ) (u : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ) : RF :=
  algebraMap HF RF (portCof hr u Jv Kv) * RatFunc.X + algebraMap HF RF (constD hr u Jv Kv)

variable (S : BandSetup hr g u L τ κ Jv Kv φ)
include S

theorem portC_ne : portCof hr u Jv Kv ≠ 0 := adj_ne_zero S S.port

theorem eps_trans : Transcendental HF (eps hr u Jv Kv) :=
  transcendental_affine RatFunc.transcendental_X (portC_ne S)

theorem blockMat_det_eps (a : ℕ) :
    (blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a)).det = eps hr u Jv Kv :=
  (det_blockMat_affine S.hneg S.hug S.hu RatFunc.transcendental_X S.ok S.det_eq a).2.2

theorem isRegAt_X : IsRegAt (F := HF) (eps hr u Jv Kv) (RatFunc.X : RF) := by
  have := isRegAt_aeval_affine (F := HF) (h := (RatFunc.X : RF)) (c := portCof hr u Jv Kv)
    (d := constD hr u Jv Kv) (portC_ne S) Polynomial.X
  simpa [eps] using this

theorem isRegAt_hgen (d : ℤ) : IsRegAt (F := HF) (eps hr u Jv Kv) (hgen hr u d) := by
  unfold hgen
  split_ifs
  · exact isRegAt_X S
  · exact isRegAt_algebraMap _

theorem isRegAt_blockMat (a : ℕ) (i j : Fin (κ + 1)) :
    IsRegAt (F := HF) (eps hr u Jv Kv) (blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a) i j) :=
  isRegAt_hgen S _

/-- The block of band `a` is the constant part plus `t` at the port. -/
theorem blockMat_eq' (a : ℕ) :
    blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a) =
      (Nmat hr Jv Kv a (u := u)).map (algebraMap HF RF) +
        Matrix.single 0 (Fin.last κ) (RatFunc.X : RF) :=
  blockMat_eq S.hneg S.hu (S.ok a)

theorem port_res_eps (a : ℕ) :
    resAt (F := HF) (eps hr u Jv Kv)
      (eps hr u Jv Kv * (blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a))⁻¹ (Fin.last κ) 0) =
      portCof hr u Jv Kv := by
  have hε := eps_trans S
  rw [eps_port_inv (blockMat_det_eps S a) hε.ne_zero, blockMat_eq' S, ← Matrix.adjugate_apply,
    adj_port, resAt_algebraMap hε]
  exact (det_blockMat_affine S.hneg S.hug S.hu RatFunc.transcendental_X S.ok S.det_eq a).1

/-- The end row of the top cap: the entries `h_{τ - K_L k}`. -/
noncomputable def capRowV (hr : ℤ → ℝ) (u τ L : ℕ) (Kv : ℕ → Fin (κ + 1) → ℕ) : Fin (κ + 1) → RF :=
  fun k => hgen hr u ((τ : ℤ) - Kv L k)

/-- The end column of the bottom cap: the entries `h_{J_0 j - τ}`. -/
noncomputable def capColV (hr : ℤ → ℝ) (u τ : ℕ) (Jv : ℕ → Fin (κ + 1) → ℕ) : Fin (κ + 1) → RF :=
  fun j => hgen hr u (((Jv 0 j : ℕ) : ℤ) - τ)

theorem capRow_eq :
    (blockMat (hgen hr u) (JvZ Jv L) (KvZ Kv L)).updateRow 0 (capRowV hr u τ L Kv) =
      ((Nmat hr Jv Kv L (u := u)).updateRow 0
        (fun k => nu⁻¹ * hSeries hr ((τ : ℤ) - Kv L k))).map (algebraMap HF RF) := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    have : ¬ ((τ : ℤ) - Kv L j = u) := by have := S.tau_lt; omega
    simp [capRowV, hgen_apply_ne this]
  · rw [Matrix.updateRow_ne hi, blockMat_eq' S L]
    simp [hi, Matrix.single_apply, Ne.symm hi]

theorem capCol_eq :
    (blockMat (hgen hr u) (JvZ Jv 0) (KvZ Kv 0)).updateCol (Fin.last κ) (capColV hr u τ Jv) =
      ((Nmat hr Jv Kv 0 (u := u)).updateCol (Fin.last κ)
        (fun j => nu⁻¹ * hSeries hr (((Jv 0 j : ℕ) : ℤ) - τ))).map (algebraMap HF RF) := by
  ext i j
  by_cases hj : j = Fin.last κ
  · subst hj
    have : ¬ (((Jv 0 i : ℕ) : ℤ) - τ = u) := by have := (S.ok 0).J_le i; have := S.tau_pos; omega
    simp [capColV, hgen_apply_ne this]
  · rw [Matrix.updateCol_ne hj, blockMat_eq' S 0]
    simp [hj, Matrix.single_apply, Ne.symm hj]

theorem capR_res_ne :
    resAt (F := HF) (eps hr u Jv Kv)
      (eps hr u Jv Kv * ∑ p, capRowV hr u τ L Kv p *
        (blockMat (hgen hr u) (JvZ Jv L) (KvZ Kv L))⁻¹ p 0) ≠ 0 := by
  have hε := eps_trans S
  rw [eps_row_inv (blockMat_det_eps S L) hε.ne_zero, capRow_eq S,
    (resAt_det_const hε _).2]
  exact capRow_det_ne_zero S

theorem capL_res_ne :
    resAt (F := HF) (eps hr u Jv Kv)
      (eps hr u Jv Kv * ∑ q, (blockMat (hgen hr u) (JvZ Jv 0) (KvZ Kv 0))⁻¹ (Fin.last κ) q *
        capColV hr u τ Jv q) ≠ 0 := by
  have hε := eps_trans S
  rw [eps_col_inv (blockMat_det_eps S 0) hε.ne_zero, capCol_eq S,
    (resAt_det_const hε _).2]
  exact capCol_det_ne_zero S

end SkewRibbonPeriod
