-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/ClockTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/ClockTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/ClockTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.TopDerivation
import SkewRibbonPeriod.Coincident.Entry.Defs
import SkewRibbonPeriod.Coincident.Chart.SourceCards
import SkewRibbonPeriod.Coincident.Entry.CofactorTrace

/-!
# The clock equation on the top component of the source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Apply the appropriate equation to the complete
normalized marked-band quotient in `eq:marked-floor` before specializing any high variable.  The
operator lowers floor degree by `B`."

A connected source `S` is a translate of the cell diagram of a profile with beta lists `ρ`, `κ`.
Each of the three clock equations `eq:all-coincident-clocks` on `s_S` holds on the `g`-graded top
component `Top_g s_S = det (topMat g ρ κ)` (`ClockEquation.top_det`), and in cofactor form: the sum
over the surviving entries of the shifted entry times its top cofactor vanishes
(`ClockEquation.top_cofactor`).  After specializing the high variables to the kept values `hn`
(`evalHn`), the cofactor sum is `det M · tr (M⁻¹ E)` for the specialized top matrix
`M = (topE β γ)` and the specialized shifted matrix `E = (shiftE β γ)`
(`ClockEquation.top_trace`); this is the form in which the band-path inverse of `M` enters.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewJacobiNegative MvPolynomial

variable {S : Diagram} {B g r : ℕ}

/-- The three clock equations on the top determinant of beta lists `ρ`, `κ`. -/
def TopClock {ι : Type*} [Fintype ι] [DecidableEq ι] (B g r : ℕ) (ρ κ : ι → ℕ) : Prop :=
  Response.clockDer (B * g) ((r * g : ℕ) : ℚ) (topMat g ρ κ).det = 0 ∨
  Response.clockDer (B * g) (-((r * g : ℕ) : ℚ)) (topMat g ρ κ).det = 0 ∨
  Response.hallDer (B * g) (topMat g ρ κ).det = 0

/-- **The clock on the top component.**  A clock equation on the connected source `S` holds on the
`g`-graded top component of its Jacobi--Trudi determinant, for the beta lists of its profile. -/
theorem ClockEquation.top_det (hS : IsConnectedSkew S) (hg : 0 < g)
    (h : ClockEquation S B g r) :
    ∃ (n : ℕ) (P : Profile n) (v : ℤ × ℤ) (ρ κ : Fin (n + 1) → ℕ),
      S = translate v P.cells ∧ (∀ i, P.xi i = ρ i) ∧ (∀ j, P.zeta j = κ j) ∧
        TopClock B g r ρ κ := by
  obtain ⟨n, P, v, rfl⟩ := hS.exists_profile
  set ρ : Fin (n + 1) → ℕ := fun i => (P.xi i).toNat
  set κ : Fin (n + 1) → ℕ := fun i => (P.zeta i).toNat
  have hρ : ∀ i, P.xi i = ρ i := fun i => (Int.toNat_of_nonneg (P.xi_pos i).le).symm
  have hκ : ∀ j, P.zeta j = κ j := fun j => (Int.toNat_of_nonneg (P.zeta_nonneg j)).symm
  refine ⟨n, P, v, ρ, κ, rfl, hρ, hκ, ?_⟩
  have hs : cellSchur (translate v P.cells) = P.schur := by
    rw [cellSchur_translate, cellSchur_cells]
  have htop := top_component_profile P hg ρ κ hρ hκ
  unfold ClockEquation at h
  rw [hs] at h
  rcases h with h | h | h
  · left
    rw [← htop]; exact clockDer_component_eq_zero hg B _ h _
  · right; left
    rw [← htop]; exact clockDer_component_eq_zero hg B _ h _
  · right; right
    rw [← htop]; exact hallDer_component_eq_zero hg B h _

/-- The shifted entry of the top cofactor expansion of a derivation: for the clock `λ` the entry
`h_{ρ_i - κ_j}` becomes `(ρ_i - κ_j - Bg - λ) h_{ρ_i - κ_j - Bg}`, for the Hall operator
`h_{ρ_i - κ_j - Bg}`, and residue inversions contribute nothing. -/
noncomputable def clockEntry (B g : ℕ) (lam : Option ℚ) (β γ : ℕ) : CompleteRing :=
  if β % g < γ % g then 0 else
    match lam with
    | some l =>
      (((β : ℤ) - γ : ℤ) - ((B * g : ℕ) : ℚ) - l) • complete ((β : ℤ) - γ - ((B * g : ℕ) : ℤ))
    | none => complete ((β : ℤ) - γ - ((B * g : ℕ) : ℤ))

/-- The three clock operators: `some λ` is `𝔇_{Bg}(λ)`, `none` is `δ_{Bg}`. -/
noncomputable def clockOp (B g : ℕ) : Option ℚ → Derivation ℚ CompleteRing CompleteRing
  | some l => Response.clockDer (B * g) l
  | none => Response.hallDer (B * g)

/-- The derivation of the top determinant in cofactor form, uniformly over the three clocks. -/
theorem topClock_cofactor {ι : Type*} [Fintype ι] [DecidableEq ι] (hg : 0 < g) (hB : 0 < B)
    (ρ κ : ι → ℕ) (lam : Option ℚ) :
    clockOp B g lam (topMat g ρ κ).det =
      ∑ i, ∑ j, clockEntry B g lam (ρ i) (κ j) * cof (topMat g ρ κ) i j := by
  have hgB : 0 < B * g := Nat.mul_pos hB hg
  rcases lam with _ | l
  · exact (hallDer_topMat hgB ρ κ).trans rfl
  · exact (clockDer_topMat hgB l ρ κ).trans rfl

/-- **The clock on the top component, in cofactor form.**  For the beta lists of the profile of a
connected source carrying a clock equation, one of the three cofactor sums vanishes: the positive
clock `λ = r g`, the negative clock `λ = -r g`, or the Hall operator. -/
theorem ClockEquation.top_cofactor (hS : IsConnectedSkew S) (hg : 0 < g) (hB : 0 < B)
    (h : ClockEquation S B g r) :
    ∃ (n : ℕ) (P : Profile n) (v : ℤ × ℤ) (ρ κ : Fin (n + 1) → ℕ),
      S = translate v P.cells ∧ (∀ i, P.xi i = ρ i) ∧ (∀ j, P.zeta j = κ j) ∧
        ∃ lam ∈ ({some ((r * g : ℕ) : ℚ), some (-((r * g : ℕ) : ℚ)), none} : Finset (Option ℚ)),
          ∑ i, ∑ j, clockEntry B g lam (ρ i) (κ j) * cof (topMat g ρ κ) i j = 0 := by
  obtain ⟨n, P, v, ρ, κ, hSv, hρ, hκ, hc⟩ := h.top_det hS hg
  refine ⟨n, P, v, ρ, κ, hSv, hρ, hκ, ?_⟩
  rcases hc with hc | hc | hc
  · exact ⟨some ((r * g : ℕ) : ℚ), by simp, by rw [← topClock_cofactor hg hB]; exact hc⟩
  · exact ⟨some (-((r * g : ℕ) : ℚ)), by simp, by rw [← topClock_cofactor hg hB]; exact hc⟩
  · exact ⟨none, by simp, by rw [← topClock_cofactor hg hB]; exact hc⟩

section Specialized

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The specialized shifted entry: `(β - γ - Bg - λ) hn (β - γ - Bg)` for the clock `λ`,
`hn (β - γ - Bg)` for the Hall operator, zero at residue inversions and below the shift. -/
noncomputable def shiftE (B g u : ℕ) (lo x : ℕ → K) (lam : Option ℚ) (β γ : ℕ) : K :=
  if β % g < γ % g ∨ β < γ + B * g then 0 else
    (match lam with
      | some l => ((β : ℚ) - γ - ((B * g : ℕ) : ℚ) - l)
      | none => 1) • hn g u lo x (β - γ - B * g)

theorem evalHn_clockEntry (B g u : ℕ) (lo x : ℕ → K) (lam : Option ℚ) (β γ : ℕ) :
    evalHn g u lo x (clockEntry B g lam β γ) = shiftE B g u lo x lam β γ := by
  unfold clockEntry shiftE
  by_cases h1 : β % g < γ % g
  · simp only [h1, true_or, ↓reduceIte, map_zero]
  by_cases h2 : β < γ + B * g
  · have hk : (β : ℤ) - γ - ((B * g : ℕ) : ℤ) < 0 := by push_cast at h2 ⊢; omega
    simp only [h1, h2, or_true, ↓reduceIte]
    rcases lam with _ | l
    · dsimp only; rw [evalHn_complete]; simp only [hk, ↓reduceIte]
    · dsimp only; rw [map_smul, evalHn_complete]; simp only [hk, ↓reduceIte]; rw [Algebra.smul_def, mul_zero]
  · have hk : ¬ ((β : ℤ) - γ - ((B * g : ℕ) : ℤ) < 0) := by push_cast at h2 ⊢; omega
    have e : ((β : ℤ) - γ - ((B * g : ℕ) : ℤ)).toNat = β - γ - B * g := by push_cast; omega
    simp only [h1, h2, or_self, ↓reduceIte]
    rcases lam with _ | l
    · dsimp only; rw [evalHn_complete]; simp only [hk, ↓reduceIte, e, one_smul]
    · dsimp only; rw [map_smul, evalHn_complete]; simp only [hk, ↓reduceIte, e]
      congr 1
      push_cast; ring

/-- The cofactor of a specialized matrix is the specialized cofactor. -/
theorem cof_map {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (f : CompleteRing →+* R) (A : Matrix ι ι CompleteRing) (i j : ι) :
    f (cof A i j) = cof (f.mapMatrix A) i j := by
  rw [cof_eq_adjugate, cof_eq_adjugate, ← RingHom.map_adjugate]
  rfl

/-- **The clock on the specialized top component, as a trace.**  With `M` the specialized top
matrix of the profile beta lists and `E` the specialized shifted matrix of one of the three clocks,
`det M · ∑_{i,j} E_{ij} (M⁻¹)_{ji} = 0`. -/
theorem ClockEquation.top_trace (hS : IsConnectedSkew S) (hg : 0 < g) (hB : 0 < B)
    (h : ClockEquation S B g r) (u : ℕ) (lo x : ℕ → K) :
    ∃ (n : ℕ) (P : Profile n) (v : ℤ × ℤ) (ρ κ : Fin (n + 1) → ℕ),
      S = translate v P.cells ∧ (∀ i, P.xi i = ρ i) ∧ (∀ j, P.zeta j = κ j) ∧
        ∃ lam ∈ ({some ((r * g : ℕ) : ℚ), some (-((r * g : ℕ) : ℚ)), none} : Finset (Option ℚ)),
          (Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).det *
            ∑ i, ∑ j, shiftE B g u lo x lam (ρ i) (κ j) *
              (Matrix.of fun i j => topE g u lo x (ρ i) (κ j))⁻¹ j i = 0 := by
  obtain ⟨n, P, v, ρ, κ, hSv, hρ, hκ, lam, hlam, h0⟩ := h.top_cofactor hS hg hB
  refine ⟨n, P, v, ρ, κ, hSv, hρ, hκ, lam, hlam, ?_⟩
  set M := Matrix.of fun i j => topE g u lo x (ρ i) (κ j) with hM
  have hmap : (evalHn g u lo x).toRingHom.mapMatrix (topMat g ρ κ) = M := evalHn_topMat g u lo x ρ κ
  have h1 := congrArg (evalHn g u lo x) h0
  rw [map_zero, map_sum] at h1
  simp only [map_sum, map_mul] at h1
  have h2 : ∑ i, ∑ j, shiftE B g u lo x lam (ρ i) (κ j) * cof M i j = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [evalHn_clockEntry, ← hmap]
    congr 1
    exact (cof_map (evalHn g u lo x).toRingHom (topMat g ρ κ) i j).symm
  by_cases hd : M.det = 0
  · rw [hd, zero_mul]
  · have e := sum_cof_eq_det_mul_trace M
      (Matrix.of fun i j => shiftE B g u lo x lam (ρ i) (κ j)) (isUnit_iff_ne_zero.mpr hd)
    simp only [Matrix.of_apply] at e
    rw [← e]
    exact h2

end Specialized

end SkewRibbonPeriod
