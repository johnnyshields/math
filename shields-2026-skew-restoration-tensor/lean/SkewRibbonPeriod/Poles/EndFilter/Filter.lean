-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/EndFilter/Filter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/EndFilter/Filter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/EndFilter/Filter.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Poles.EndFilter.Residue
import SkewRibbonPeriod.Poles.EndFilter.LocalForcing

/-!
# The end-pole filter

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`, from `eq:end-pole-expansion`, `eq:local-pole-data` and
`eq:cap-pole-regular`).

The largest end-component span `s` gives the independent high variable `h_s`, the indeterminate
`X` of `RatFunc K` over the lower field `K = ℚ(h_1, …, h_{s-1})`.

* `localFD_rat`: the endpoint factor `F_D = h_s - a₀ K⁻¹ b` of a component whose core `K`, top
  entries `a₀` and bottom entries `b` are lower is the monic linear factor `X - ω_D` with `ω_D`
  lower.
* `endSummand` is the full endpoint summand `-G_z f_z / F_D` with the forcing
  `G_z = g_z - F_D U_z` of `eq:cap-pole-regular`; `endSummand_eq` splits it as
  `-f_z g_z / F_D + U_z f_z` (the pole part and the regular part of `eq:end-pole-expansion`).
* `end_filter` is `thm:end-filter` at a span carried by both ends: if the two endpoint expansions
  `∑_{A_R} -G_u f_u / F_{D_R} + ∑_{A_L} -F_u g_u / F_{D_L} + ρ` vanish, with `ρ` lower (the
  smaller-span terms), then `A_R` and `A_L` are empty, whether the two factors differ or coincide.
* `end_filter_one` is the case where only one end carries the larger span; the paper's "treat the
  smaller end in the remaining exact equation" is this statement again, over the field of the
  smaller span.

The endpoint products `P_u = f_u g_u` are required to lie in one subring with one specialization
making all of them positive, which is the sign clause of `lem:local-forcing` (`local_forcing_pos`).

The expansion `eq:end-pole-expansion` itself is taken as the shape of the hypothesis here; it is
derived from the cap setup, with the triangular support of `A₀⁻¹ e_c`, in `EndFilter.TopFilter`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- The image of a matrix inverse under a field homomorphism is the inverse of the image. -/
theorem map_inv_ringHom {L : Type*} [Field L] {n : Type*} [Fintype n] [DecidableEq n]
    (f : K →+* L) (M : Matrix n n K) : (M.map f)⁻¹ = M⁻¹.map f := by
  change (f.mapMatrix M)⁻¹ = f.mapMatrix M⁻¹
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate]
  ext i j
  simp [Ring.inverse_eq_inv', map_inv₀]

/-- **`F_D` is affine in `h_s`.**  For lower core data the endpoint factor at `h_s = X` is the
monic linear factor `X - ω_D`, `ω_D = a₀ K⁻¹ b` lower. -/
theorem localFD_rat {n : Type*} [Fintype n] [DecidableEq n] (Km : Matrix n n K) (a0 b : n → K) :
    LocalForcing.localFD (Km.map RatFunc.C) (fun i => RatFunc.C (a0 i)) (fun i => RatFunc.C (b i))
        RatFunc.X =
      RatFunc.X - RatFunc.C (a0 ⬝ᵥ (Km⁻¹ *ᵥ b)) := by
  unfold LocalForcing.localFD
  congr 1
  rw [map_inv_ringHom]
  simp only [dotProduct, mulVec, Matrix.map_apply, map_sum, map_mul]

section Lower

/-! ### The forcings at `h_s = X`

The core `K`, the top entries `a₀`, the bottom entries `b`, the fresh row `m_σ` and the column
entries are lower, `h_s = X`.  At every anchor of `eq:cap-pole-regular`, upper and lower, the cap
forcing is `g - (X - ω_D) U` with `g`, `U`, `ω_D = a₀ K⁻¹ b` lower. -/

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem inv_mulVec_map (f : K →+* RatFunc K) (Km : Matrix n n K) (w : n → K) :
    (Km.map f)⁻¹ *ᵥ (fun i => f (w i)) = fun i => f ((Km⁻¹ *ᵥ w) i) := by
  rw [map_inv_ringHom]
  ext i
  simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

theorem dot_inv_map (f : K →+* RatFunc K) (Km : Matrix n n K) (v w : n → K) :
    (fun i => f (v i)) ⬝ᵥ ((Km.map f)⁻¹ *ᵥ (fun i => f (w i))) = f (v ⬝ᵥ (Km⁻¹ *ᵥ w)) := by
  rw [inv_mulVec_map]
  simp only [dotProduct, map_sum, map_mul]

/-- Lower data: the map of a vector into `RatFunc K`. -/
noncomputable abbrev liftC (v : n → K) : n → RatFunc K := fun i => RatFunc.C (v i)

theorem localG_lift (Km : Matrix n n K) (a0 : n → K) (hsz : K) (Mz : n → K) :
    LocalForcing.localG (Km.map RatFunc.C) (liftC a0) (RatFunc.C hsz) (liftC Mz) =
      RatFunc.C (LocalForcing.localG Km a0 hsz Mz) := by
  unfold LocalForcing.localG
  rw [dot_inv_map, map_sub]

theorem freshF_lift (Km : Matrix n n K) (b mσ : n → K) (hσ : K) :
    LocalForcing.freshF (Km.map RatFunc.C) (liftC b) (liftC mσ) (RatFunc.C hσ) =
      RatFunc.C (LocalForcing.freshF Km b mσ hσ) := by
  unfold LocalForcing.freshF
  rw [dot_inv_map, map_sub]

theorem crossK_lift (Km : Matrix n n K) (mσ : n → K) (hσz : K) (Mz : n → K) :
    LocalForcing.crossK (Km.map RatFunc.C) (liftC mσ) (RatFunc.C hσz) (liftC Mz) =
      RatFunc.C (LocalForcing.crossK Km mσ hσz Mz) := by
  unfold LocalForcing.crossK
  rw [dot_inv_map, map_sub]

theorem coreU_lift (Km : Matrix n n K) (b : n → K) (σ : n) (Mz : n → K) :
    LocalForcing.coreU (Km.map RatFunc.C) (liftC b) σ (liftC Mz) =
      RatFunc.C (LocalForcing.coreU Km b σ Mz) := by
  unfold LocalForcing.coreU LocalForcing.coreD
  rw [inv_mulVec_map, inv_mulVec_map, map_div₀]

/-- **Upper vacancy anchor at `h_s = X`.**  `G_z = g_z - (X - ω_D) k(σ, z) / f_σ`. -/
theorem capForcing_vacancy_rat (Km : Matrix n n K) (a0 b mσ : n → K) (hσ hsz hσz : K)
    (Mz : n → K) :
    LocalForcing.rowVal
        (LocalForcing.capCore (Km.map RatFunc.C) (liftC a0) (liftC b) (liftC mσ) RatFunc.X
          (RatFunc.C hσ))
        (LocalForcing.capFresh (Km.map RatFunc.C) (liftC a0) (liftC b) (liftC mσ) RatFunc.X
          (RatFunc.C hσ))
        (RatFunc.C hsz) (liftC Mz) (RatFunc.C hσz) =
      RatFunc.C (LocalForcing.localG Km a0 hsz Mz) -
        (RatFunc.X - RatFunc.C (a0 ⬝ᵥ (Km⁻¹ *ᵥ b))) *
          RatFunc.C (LocalForcing.crossK Km mσ hσz Mz / LocalForcing.freshF Km b mσ hσ) := by
  rw [LocalForcing.capForcing_vacancy, localFD_rat, localG_lift, crossK_lift, freshF_lift,
    map_div₀]

/-- **Upper bottom-column anchor at `h_s = X`.**  `G_z = g_z`, `U_z = 0`. -/
theorem capForcing_bottom_rat (Km : Matrix n n K) (a0 : n → K) (hsz : K) (Mz : n → K) :
    RatFunc.C hsz + (-((Km.map RatFunc.C)⁻¹ᵀ *ᵥ liftC a0)) ⬝ᵥ liftC Mz =
      RatFunc.C (LocalForcing.localG Km a0 hsz Mz) - (RatFunc.X - RatFunc.C 0) * RatFunc.C 0 := by
  rw [LocalForcing.capForcing_bottom, localG_lift]
  simp

/-- **Upper proper-core-column anchor at `h_s = X`.**
`G_z = g_z - (X - ω_D) e_σᵗ K⁻¹ M(I, z) / e_σᵗ K⁻¹ b`. -/
theorem capForcing_coreColumn_rat (Km : Matrix n n K) (a0 b : n → K) (σ : n) (hsz : K)
    (Mz : n → K) :
    RatFunc.C hsz +
        LocalForcing.coreColCap (Km.map RatFunc.C) (liftC a0) (liftC b) RatFunc.X σ ⬝ᵥ liftC Mz =
      RatFunc.C (LocalForcing.localG Km a0 hsz Mz) -
        (RatFunc.X - RatFunc.C (a0 ⬝ᵥ (Km⁻¹ *ᵥ b))) * RatFunc.C (LocalForcing.coreU Km b σ Mz) := by
  rw [LocalForcing.capForcing_coreColumn, localFD_rat, localG_lift, coreU_lift]

/-- **Lower vacancy anchor at `h_s = X`**, the column dual of the upper one on `Kᵀ`:
`F_z = f_z - (X - ω_D) V_z` with `V_z = k(z, τ) / g_τ`. -/
theorem lowerForcing_vacancy_rat (Km : Matrix n n K) (a0 b mτ : n → K) (hτ hz hzτ : K)
    (Mz : n → K) :
    LocalForcing.rowVal
        (LocalForcing.capCore (Kmᵀ.map RatFunc.C) (liftC b) (liftC a0) (liftC mτ) RatFunc.X
          (RatFunc.C hτ))
        (LocalForcing.capFresh (Kmᵀ.map RatFunc.C) (liftC b) (liftC a0) (liftC mτ) RatFunc.X
          (RatFunc.C hτ))
        (RatFunc.C hz) (liftC Mz) (RatFunc.C hzτ) =
      RatFunc.C (LocalForcing.localG Kmᵀ b hz Mz) -
        (RatFunc.X - RatFunc.C (a0 ⬝ᵥ (Km⁻¹ *ᵥ b))) *
          RatFunc.C (LocalForcing.crossK Kmᵀ mτ hzτ Mz / LocalForcing.freshF Kmᵀ a0 mτ hτ) := by
  rw [capForcing_vacancy_rat]
  congr 3
  rw [← transpose_nonsing_inv, dotProduct_comm, LocalForcing.transpose_inv_mulVec_dot]

/-- **Lower proper-core-row anchor at `h_s = X`**, the column dual of
`capForcing_coreColumn_rat`: `F_z = f_z - (X - ω_D) M(z, C) K⁻¹ e_τ / a₀ K⁻¹ e_τ`. -/
theorem lowerForcing_coreRow_rat (Km : Matrix n n K) (a0 b : n → K) (τ : n) (hz : K)
    (Mz : n → K) :
    RatFunc.C hz +
        LocalForcing.coreColCap (Kmᵀ.map RatFunc.C) (liftC b) (liftC a0) RatFunc.X τ ⬝ᵥ liftC Mz =
      RatFunc.C (LocalForcing.localG Kmᵀ b hz Mz) -
        (RatFunc.X - RatFunc.C (a0 ⬝ᵥ (Km⁻¹ *ᵥ b))) *
          RatFunc.C (LocalForcing.coreU Kmᵀ a0 τ Mz) := by
  rw [capForcing_coreColumn_rat]
  congr 3
  rw [← transpose_nonsing_inv, dotProduct_comm, LocalForcing.transpose_inv_mulVec_dot]

end Lower

/-- The full endpoint summand `-G f / F_D` with `G = g - F_D U` and `F_D = X - ω`. -/
noncomputable def endSummand (ω g f U : K) : RatFunc K :=
  -((RatFunc.C g - (RatFunc.X - RatFunc.C ω) * RatFunc.C U) * RatFunc.C f /
    (RatFunc.X - RatFunc.C ω))

/-- The full endpoint summand of an anchored forcing: `-G f / F_D` with `G = g - F_D U` is
`endSummand ω g f U`. -/
theorem endSummand_of_forcing {G : RatFunc K} {ω g f U : K}
    (hG : G = RatFunc.C g - (RatFunc.X - RatFunc.C ω) * RatFunc.C U) :
    -(G * RatFunc.C f / (RatFunc.X - RatFunc.C ω)) = endSummand ω g f U := by
  rw [hG]; rfl

theorem X_sub_C_ne_zero' (ω : K) : (RatFunc.X - RatFunc.C ω : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (Polynomial.X_sub_C_ne_zero ω)

/-- The pole and regular parts of an endpoint summand: `-G f / F_D = -f g / F_D + U f`. -/
theorem endSummand_eq (ω g f U : K) :
    endSummand ω g f U = -(RatFunc.C (f * g) / (RatFunc.X - RatFunc.C ω)) + RatFunc.C (U * f) := by
  have h := X_sub_C_ne_zero' ω
  unfold endSummand
  rw [map_mul, map_mul]
  field_simp
  ring

theorem sum_endSummand {ι : Type*} (A : Finset ι) (ω : K) (g f U : ι → K) :
    ∑ u ∈ A, endSummand ω (g u) (f u) (U u) =
      -(RatFunc.C (∑ u ∈ A, f u * g u) / (RatFunc.X - RatFunc.C ω)) +
        RatFunc.C (∑ u ∈ A, U u * f u) := by
  simp only [endSummand_eq, Finset.sum_add_distrib, map_sum, Finset.sum_neg_distrib,
    div_eq_mul_inv, Finset.sum_mul]

section Filter

variable {ι : Type*} (Rl : Subring K) (ev : Rl →+* ℝ) (P : ι → Rl)

/-- **`thm:end-filter`, both ends at the larger span.**  Let the upper end have summands
`-G_u f_u / (X - ω_R)` over `A_R` and the lower end `-F_u g_u / (X - ω_L)` over `A_L`, with
`G_u = g_u - (X - ω_R) U_u`, `F_u = f_u - (X - ω_L) V_u`, all data lower.  If every endpoint product
`P_u = f_u g_u` lies in `Rl` and is positive under `ev`, and the two expansions sum with a lower
`ρ` to zero, then both discrepancy sets are empty. -/
theorem coe_sum_subring {A : Finset ι} : ((∑ u ∈ A, P u : Rl) : K) = ∑ u ∈ A, (P u : K) :=
  map_sum Rl.subtype _ _

theorem end_filter {AR AL : Finset ι} {ωR ωL ρ : K} (gR fR U : ι → K) (gL fL V : ι → K)
    (hPR : ∀ u ∈ AR, (P u : K) = fR u * gR u) (hPL : ∀ u ∈ AL, (P u : K) = fL u * gL u)
    (hR : ∀ u ∈ AR, 0 < ev (P u)) (hL : ∀ u ∈ AL, 0 < ev (P u))
    (h : ∑ u ∈ AR, endSummand ωR (gR u) (fR u) (U u) +
        ∑ u ∈ AL, endSummand ωL (fL u) (gL u) (V u) + RatFunc.C ρ = 0) :
    AR = ∅ ∧ AL = ∅ := by
  rw [sum_endSummand, sum_endSummand] at h
  have eR : ∑ u ∈ AR, fR u * gR u = ((∑ u ∈ AR, P u : Rl) : K) := by
    rw [coe_sum_subring]; exact Finset.sum_congr rfl fun u hu => (hPR u hu).symm
  have eL : ∑ u ∈ AL, gL u * fL u = ((∑ u ∈ AL, P u : Rl) : K) := by
    rw [coe_sum_subring]
    exact Finset.sum_congr rfl fun u hu => by rw [hPL u hu, mul_comm]
  rw [eR, eL] at h
  refine end_filter_residue Rl ev P hR hL (ωR := ωR) (ωL := ωL)
    (ρ := ρ + ∑ u ∈ AR, U u * fR u + ∑ u ∈ AL, V u * gL u) ?_
  rw [← h, map_add, map_add]
  ring

/-- **`thm:end-filter`, one end at the larger span.**  If the summands
`-G_u f_u / (X - ω)` over `A` sum with a lower `ρ` to zero, `A` is empty. -/
theorem end_filter_one {A : Finset ι} {ω ρ : K} (g f U : ι → K)
    (hP : ∀ u ∈ A, (P u : K) = f u * g u) (hA : ∀ u ∈ A, 0 < ev (P u))
    (h : ∑ u ∈ A, endSummand ω (g u) (f u) (U u) + RatFunc.C ρ = 0) : A = ∅ := by
  rw [sum_endSummand] at h
  have e : ∑ u ∈ A, f u * g u = ((∑ u ∈ A, P u : Rl) : K) := by
    rw [coe_sum_subring]; exact Finset.sum_congr rfl fun u hu => (hP u hu).symm
  rw [e] at h
  refine end_filter_residue_one Rl ev P hA (ω := ω) (ρ := ρ + ∑ u ∈ A, U u * f u) ?_
  rw [← h, map_add]
  ring

end Filter

end SkewRibbonPeriod
