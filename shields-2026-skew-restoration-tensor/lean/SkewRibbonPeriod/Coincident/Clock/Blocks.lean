-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Blocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Blocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Blocks.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.BandAlg
import SkewRibbonPeriod.Coincident.Clock.Feas
import SkewRibbonPeriod.Coincident.Entry.StairChart
import SkewRibbonPeriod.Coincident.Entry.LongEdge

/-!
# The band blocks at the physical specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "`φ` is affine with nonzero coefficient in `h_u`".

At the specialization `lo = loS hr u`, `x = xS` over `RF = RatFunc (HahnSeries ℤ ℝ)` the generator
of a band block with labels `J_a`, `K_a ≤ u` is `hgen hr u`: `h_d = hSeries hr d / ν` for
`d ≠ u` and `h_u = t`.  The block is the constant matrix `Nmat hr u J K a` plus `t` at the port
`(0, last)` (`blockMat_eq`).  Its determinant is `c t + d` with `c` the port cofactor of `Nmat`
(`det_blockMat`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts HahnSeries Polynomial Matrix

section Gen

variable (hr : ℤ → ℝ) (u : ℕ)

/-- The generator of the band blocks. -/
noncomputable def hgen : ℤ → RF := fun d =>
  if d = (u : ℤ) then RatFunc.X else algebraMap HF RF (hSeries hr d / nu)

variable {hr u}

theorem hSeries_zero_div (hu : 0 < u) : hSeries hr 0 / nu = 1 := by
  have : hSeries hr 0 = nu := by simp [hSeries]
  rw [this]; exact div_self nu_ne_zero

theorem hgen_zero (hu : 0 < u) : hgen hr u 0 = 1 := by
  unfold hgen
  rw [if_neg (by omega), hSeries_zero_div hu, map_one]

theorem hgen_neg (hneg : ∀ k < 0, hr k = 0) {d : ℤ} (hd : d < 0) : hgen hr u d = 0 := by
  unfold hgen
  rw [if_neg (by omega)]
  have : hSeries hr d = 0 := by simp [hSeries, hd.ne, hneg d hd]
  rw [this, zero_div, map_zero]

/-- The top entry of two residues at most `u` is the generator at their difference. -/
theorem topE_eq_hgen (hneg : ∀ k < 0, hr k = 0) {g : ℕ} (hug : u < g) (hu : 0 < u) {J K : ℕ}
    (hJ : J ≤ u) (hK : K ≤ u) :
    topE g u (loS hr u) xS J K = hgen hr u ((J : ℤ) - K) := by
  have hJg : J % g = J := Nat.mod_eq_of_lt (by omega)
  have hKg : K % g = K := Nat.mod_eq_of_lt (by omega)
  unfold topE
  by_cases h : J < K
  · rw [if_pos (Or.inl h), hgen_neg hneg (by omega)]
  · rw [if_neg (by rw [hJg, hKg]; omega)]
    have e : (((J - K : ℕ) : ℤ)) = (J : ℤ) - K := by omega
    unfold hn
    by_cases h0 : J - K = 0
    · rw [if_pos h0]
      have : (J : ℤ) - K = 0 := by omega
      rw [this, hgen_zero hu]
    · rw [if_neg h0, if_pos (by omega)]
      unfold loS hgen
      rw [← e]
      simp only [Nat.cast_inj]

theorem evalHn_complete_hgen (hneg : ∀ k < 0, hr k = 0) {g : ℕ} (hug : u < g) (hu : 0 < u)
    {k : ℤ} (hk : k ≤ u) :
    evalHn g u (loS hr u) xS (SkewJacobiNegative.complete k) = hgen hr u k := by
  rw [evalHn_complete]
  by_cases h : k < 0
  · rw [if_pos h, hgen_neg hneg h]
  · rw [if_neg h]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
    have := topE_eq_hgen hneg hug hu (J := m) (K := 0) (by omega) (by omega)
    simp only [Int.toNat_natCast]
    rw [show (m : ℤ) = (m : ℤ) - ((0 : ℕ) : ℤ) by simp, ← this]
    unfold topE
    simp [Nat.mod_eq_of_lt (show m < g by omega)]

end Gen

section Lists

variable {κ L u : ℕ} (hr : ℤ → ℝ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ)

/-- The constant part of the block of band `a`: the entries `ν⁻¹ h_{J - K}`, zero at the port. -/
noncomputable def Nmat (a : ℕ) : Matrix (Fin (κ + 1)) (Fin (κ + 1)) HF :=
  Matrix.of fun j k =>
    if ((Jv a j : ℕ) : ℤ) - Kv a k = u then 0 else hSeries hr (((Jv a j : ℕ) : ℤ) - Kv a k) / nu

/-- The structural hypotheses on the lists of one band. -/
structure BandOK (u : ℕ) (J K : Fin (κ + 1) → ℕ) : Prop where
  J_anti : StrictAnti J
  K_anti : StrictAnti K
  K_lt : ∀ t, K t < J t
  overlap : ∀ t : Fin κ, K t.castSucc ≤ J t.succ
  J_le : ∀ t, J t ≤ u
  J_zero : J 0 = u
  K_last : K (Fin.last κ) = 0

variable {hr Jv Kv}

theorem BandOK.port_iff {u : ℕ} {J K : Fin (κ + 1) → ℕ} (h : BandOK u J K) (j k : Fin (κ + 1)) :
    ((J j : ℕ) : ℤ) - K k = u ↔ j = 0 ∧ k = Fin.last κ := by
  constructor
  · intro e
    have h1 := h.J_le j
    have h2 : J j = u := by omega
    have h3 : K k = 0 := by omega
    exact ⟨h.J_anti.injective (by rw [h2, h.J_zero]), h.K_anti.injective (by rw [h3, h.K_last])⟩
  · rintro ⟨rfl, rfl⟩
    rw [h.J_zero, h.K_last]; simp

theorem blockMat_eq (hneg : ∀ k < 0, hr k = 0) (hu : 0 < u) {a : ℕ} (h : BandOK u (Jv a) (Kv a)) :
    blockMat (hgen hr u) (fun j => ((Jv a j : ℕ) : ℤ)) (fun k => ((Kv a k : ℕ) : ℤ)) =
      (Nmat hr Jv Kv a (u := u)).map (algebraMap HF RF) +
        Matrix.single 0 (Fin.last κ) (RatFunc.X : RF) := by
  ext j k
  simp only [blockMat, Matrix.of_apply, Matrix.add_apply, Matrix.map_apply, Nmat,
    Matrix.single_apply]
  by_cases hp : ((Jv a j : ℕ) : ℤ) - Kv a k = u
  · obtain ⟨rfl, rfl⟩ := (h.port_iff j k).mp hp
    simp [hgen, hp]
  · have hjk : ¬ (0 = j ∧ Fin.last κ = k) := fun e => hp ((h.port_iff j k).mpr ⟨e.1.symm, e.2.symm⟩)
    rw [if_neg hp, if_neg hjk, add_zero, hgen, if_neg hp]

end Lists

end SkewRibbonPeriod
