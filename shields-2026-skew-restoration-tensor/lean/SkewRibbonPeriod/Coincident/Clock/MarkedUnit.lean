-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/MarkedUnit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/MarkedUnit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/MarkedUnit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Denominator
import SkewRibbonPeriod.Coincident.Clock.Eps
import SkewRibbonPeriod.Coincident.Clock.Slots

/-!
# The marked block of the top matrix is nonsingular at the physical specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "the marked block ... is nonzero".

At `lo = loS hr u`, `x = xS` the bordered band matrix `chartMatV` is the bordered band-staircase
matrix of the blocks `blockMat (hgen hr u)` with the caps `capColV`, `capRowV`
(`chartMatV_physical`).  The determinant of a bordered matrix is the product of the diagonal
determinants times minus the end entry of the inverse (`det_stairBorder_ne`), and the end entry is
nonzero by `hden_ne`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts HahnSeries Polynomial Matrix SkewGluing PoleOrder

/-- The determinant of a bordered band-staircase matrix is nonzero when the diagonal blocks are
nonsingular and the end entry of the inverse is nonzero. -/
theorem det_stairBorder_ne {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (L : ℕ)
    (M : ℕ → Matrix n n K) (x : ℕ → K) (j0 k0 : n) (c r : n → K)
    (hM : ∀ a ≤ L, IsUnit (M a).det)
    (hden : (stairEndRow L r *
      (stairMat L M (fun a b => rankOne j0 k0 (x (a - b))))⁻¹ * stairEndCol L c) () () ≠ 0) :
    (stairBorder L M x j0 k0 c r).det ≠ 0 := by
  set C : ℕ → ℕ → Matrix n n K := fun a b => rankOne j0 k0 (x (a - b)) with hC
  have hA : IsUnit (stairMat L M C).det := by
    rw [det_stairMat]
    exact Finset.prod_induction _ IsUnit (fun a b => IsUnit.mul) isUnit_one
      (fun a _ => hM a (by have := a.2; omega))
  let _ : Invertible (stairMat L M C) := Matrix.invertibleOfIsUnitDet _ hA
  have hinv : ⅟(stairMat L M C) = (stairMat L M C)⁻¹ := invOf_eq_nonsing_inv _
  unfold stairBorder
  rw [det_fromBlocks₁₁, Matrix.det_unique (n := Unit), hinv]
  refine mul_ne_zero hA.ne_zero ?_
  simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub]
  rw [neg_ne_zero]
  simpa [Matrix.mul_assoc] using hden

variable {κ u g L τ : ℕ} {hr : ℤ → ℝ} {Jv Kv : ℕ → Fin (κ + 1) → ℕ} {φ : Lambda}

theorem xS_eq : (xS : ℕ → RF) = adjX (algebraMap HF RF 1) := by
  funext d; simp [xS, adjX]

/-- **The marked block at the physical specialization is the bordered band-staircase matrix of
the generator blocks.** -/
theorem chartMatV_physical (S : BandSetup hr g u L τ κ Jv Kv φ) :
    chartMatV g u L τ Jv Kv (loS hr u) xS =
      stairBorder L (fun a => blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a)) (adjX (algebraMap HF RF 1))
        0 (Fin.last κ) (capColV hr u τ Jv) (capRowV hr u τ L Kv) := by
  have hJ : ∀ a j, Jv a j ≤ u := fun a j => (S.ok a).J_le j
  have hK : ∀ a k, Kv a k ≤ u := fun a k => by
    have := (S.ok a).K_lt k; have := (S.ok a).J_le k; omega
  rw [chartMatV_eq (j0 := 0) (k0 := Fin.last κ) S.hug S.tau_pos S.tau_lt S.hL hJ hK
    (fun a j h => (S.ok a).J_anti.injective (by rw [h, (S.ok a).J_zero]))
    (fun a k h => (S.ok a).K_anti.injective (by rw [h, (S.ok a).K_last]))
    (fun a => (S.ok a).J_zero) (fun a => (S.ok a).K_last), ← xS_eq]
  have e1 : ∀ a, (Matrix.of fun j k => topE g u (loS hr u) xS (Jv a j) (Kv a k)) =
      blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a) := fun a => by
    ext j k
    simp only [Matrix.of_apply, blockMat, JvZ, KvZ]
    exact topE_eq_hgen S.hneg S.hug S.hu (hJ a j) (hK a k)
  have e2 : (fun j => topE g u (loS hr u) xS (Jv 0 j) τ) = capColV hr u τ Jv := by
    funext j
    rw [topE_eq_hgen S.hneg S.hug S.hu (hJ 0 j) (by have := S.tau_lt; omega)]
    rfl
  have e3 : (fun k => topE g u (loS hr u) xS τ (Kv L k)) = capRowV hr u τ L Kv := by
    funext k
    rw [topE_eq_hgen S.hneg S.hug S.hu (by have := S.tau_lt; omega) (hK L k)]
    rfl
  simp only [e1, e2, e3]

/-- **The marked block of the top matrix is nonsingular.** -/
theorem marked_det_ne (S : BandSetup hr g u L τ κ Jv Kv φ) :
    (chartMatV g u L τ Jv Kv (loS hr u) xS).det ≠ 0 := by
  rw [chartMatV_physical S]
  have hε := eps_trans S
  have hdet : ∀ a ≤ L, (blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a)).det = eps hr u Jv Kv :=
    fun a _ => blockMat_det_eps S a
  have hMu : ∀ a ≤ L, IsUnit (blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a)).det :=
    fun a ha => blockMat_det_ne hε (hdet a ha)
  have hI := simpleRankOne_bands (F := HF) (K := RF) (ε := eps hr u Jv Kv)
    (h := hgen hr u) (Jv := fun a => JvZ Jv a) (Kv := fun a => KvZ Kv a)
    (j0 := 0) (k0 := Fin.last κ) (L := L) (ρ := portCof hr u Jv Kv) hε hdet
    (fun a _ i j => isRegAt_blockMat S a i j) (fun a _ => port_res_eps S a) (portC_ne S)
  refine det_stairBorder_ne L _ _ _ _ _ _ hMu ?_
  exact hden_ne (F := HF) (K := RF) (ε := eps hr u Jv Kv) hε S.hL hMu
    (fun a _ ha => hI a ha.le) (portC_ne S) one_ne_zero (capR_res_ne S) (capL_res_ne S)

end SkewRibbonPeriod
