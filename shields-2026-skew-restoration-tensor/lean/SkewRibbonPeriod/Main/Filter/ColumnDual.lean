-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/ColumnDual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/ColumnDual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/ColumnDual.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Poles.EndFilter.TopFilter
import SkewRibbonPeriod.Response.Reflect

/-!
# The end-pole filter with both ends read from their own setups

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `eq:end-pole-expansion`, `thm:end-filter`).

`TopData S n Kl` bundles the hypotheses under which the highest component of a `ProjSetup` carries
the column `A⁻¹ e_c` and its component entries lie in the lower field `Kl`.  The upper end is such
a setup `S`; the lower end is the same statement for the reflected setup `S.reflect c`
(`ProjSetup.reflect`, whose core block is the transpose of the original), so the lower-end
expansion is `end_pole_expansion` applied to the reflection.

* `TopData.end_pole_expansion`: `[z⁰] ∑ G_u φ_u = -(∑_A P_u)/(h_s - ω_D) + ∑_A U_u f_u`.
* `end_filter_both`: `thm:end-filter` with the two ends at one span, each end read from its own
  setup, with no lower-end expansion supplied by hand.

**Differs from the paper's route.**  The lower end is not a separate computation: it is the upper
computation on the reflected setup, whose hypotheses are the column dual of the upper ones.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix

/-- The hypotheses of the highest-component computation, with entries in the lower field `Kl`. -/
structure TopData (S : ProjSetup) (n : Type) [Fintype n] [DecidableEq n]
    (Kl : IntermediateField ℚ LamK) where
  b : ℤ
  he : ∀ i : S.I₀, b ≤ (S.e i : ℤ) ↔ b ≤ (i : ℤ)
  hdet : S.A.det ≠ 0
  c : S.I₀
  ibot : S.I₀
  hc : b ≤ (c : ℤ)
  ρ : n → S.I₀
  κ : n → S.I₀
  hκ : Function.Injective κ
  hbot : ∀ k, κ k ≠ ibot
  hcol : ∀ i' : S.I₀, b ≤ (i' : ℤ) → i' = ibot ∨ ∃ k, κ k = i'
  hρc : ∀ j, ρ j ≠ c
  hKm : ∀ j k, S.A (ρ j) (κ k) ∈ Kl
  ha0 : ∀ k, S.A c (κ k) ∈ Kl
  hb0 : ∀ j, S.A (ρ j) ibot ∈ Kl
  hMz : ∀ z : S.Z, ∀ k, S.compM κ z k ∈ Kl
  hz : ∀ z : S.Z, hK ((z : ℤ) - (S.e ibot : ℤ)) ∈ Kl
  hKu : IsUnit (S.compK ρ κ).det
  hZ : ∀ z ∈ S.Z, z < c
  hI : ∀ i ∈ S.I₀, i ≤ c

namespace TopData

variable {S : ProjSetup} {n : Type} [Fintype n] [DecidableEq n] {Kl : IntermediateField ℚ LamK}
  (D : TopData S n Kl)

/-- The highest component's endpoint value `ω_D`. -/
noncomputable def ω : LamK := S.compω D.ρ D.κ (c := D.c) (ibot := D.ibot)

/-- The highest component's top entry `h_s = A_{c, ibot}`. -/
noncomputable def top : LamK := S.A D.c D.ibot

theorem ω_mem : D.ω ∈ Kl :=
  S.compω_mem D.ρ D.κ Kl D.hKm D.ha0 D.hb0 (c := D.c) (ibot := D.ibot)

/-- **`eq:end-pole-expansion` on one end.**  With the forcing vanishing off `A` and anchored on it,
`G_u = g_u - F_D U_u`, the constant coefficient of the limiting numerator is the pole over the
endpoint products plus the regular part. -/
theorem end_pole_expansion (hx : Transcendental Kl D.top) (G g U : S.Z → LamK)
    (A : Finset S.Z) (hout : ∀ z ∉ A, G z = 0)
    (hG : ∀ z ∈ A, G z = g z -
      LocalForcing.localFD (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (S.compB D.ρ D.ibot)
        (S.A D.c D.ibot) * U z)
    (P : S.Z → LamK) (hP : ∀ z ∈ A, P z = S.compF D.ρ D.κ (ibot := D.ibot) z * g z) :
    PowerSeries.coeff 0 (S.phiSum D.c G) =
      -((∑ z ∈ A, P z) / (D.top - D.ω)) + ∑ z ∈ A, U z * S.compF D.ρ D.κ (ibot := D.ibot) z := by
  have hFD : LocalForcing.localFD (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (S.compB D.ρ D.ibot)
      (S.A D.c D.ibot) = D.top - D.ω := rfl
  have hFD0 := transc_sub_ne_zero Kl hx D.ω_mem
  rw [← hFD] at hFD0
  rw [S.phiSum_coeff_zero_top D.he D.hdet D.hc D.ρ D.κ D.hκ D.hbot D.hcol D.hρc G D.hZ D.hI
    D.hKu hFD0]
  simp only [ProjSetup.compF] at hP
  rw [endpoint_sum_split A G _ g U P hFD0 hG hout hP, hFD]
  rfl

end TopData

/-- `end_filter_transc` with the two ends indexed by different types. -/
theorem end_filter_transc_two {L : Type*} [Field L] [Algebra ℚ L] (Kl : IntermediateField ℚ L)
    {x : L} {ι ι' : Type*} (Rl : Subring L) (ev : Rl →+* ℝ) (hx : Transcendental Kl x)
    (PR : ι → Rl) (PL : ι' → Rl) {AR : Finset ι} {AL : Finset ι'}
    (hPR : ∀ u ∈ AR, (PR u : L) ∈ Kl) (hPL : ∀ u ∈ AL, (PL u : L) ∈ Kl)
    (hR : ∀ u ∈ AR, 0 < ev (PR u)) (hL : ∀ u ∈ AL, 0 < ev (PL u))
    {ωR ωL ρ : L} (hωR : ωR ∈ Kl) (hωL : ωL ∈ Kl) (hρ : ρ ∈ Kl)
    (h : -((∑ u ∈ AR, (PR u : L)) / (x - ωR)) - (∑ u ∈ AL, (PL u : L)) / (x - ωL) + ρ = 0) :
    AR = ∅ ∧ AL = ∅ := by
  have h' : (-∑ u ∈ AR, (PR u : L)) / (x - ωR) + (-∑ u ∈ AL, (PL u : L)) / (x - ωL) + ρ = 0 := by
    rw [neg_div, neg_div, ← h]; ring
  obtain ⟨hs, -⟩ := transc_two_poles Kl hx (neg_mem (sum_mem fun u hu => hPR u hu))
    (neg_mem (sum_mem fun u hu => hPL u hu)) hωR hωL hρ h'
  have hsum0 : ∑ u ∈ AR, PR u + ∑ u ∈ AL, PL u = 0 := by
    apply Subtype.ext
    rw [Subring.coe_add, show ((∑ u ∈ AR, PR u : Rl) : L) = ∑ u ∈ AR, (PR u : L) from
      map_sum Rl.subtype _ _, show ((∑ u ∈ AL, PL u : Rl) : L) = ∑ u ∈ AL, (PL u : L) from
      map_sum Rl.subtype _ _, Subring.coe_zero]
    linear_combination -hs
  have h1 := congrArg ev hsum0
  rw [map_add, map_sum, map_sum, map_zero] at h1
  have nR : 0 ≤ ∑ u ∈ AR, ev (PR u) := Finset.sum_nonneg fun u hu => (hR u hu).le
  have nL : 0 ≤ ∑ u ∈ AL, ev (PL u) := Finset.sum_nonneg fun u hu => (hL u hu).le
  constructor
  · by_contra hne
    have := Finset.sum_pos hR (Finset.nonempty_iff_ne_empty.mpr hne); linarith
  · by_contra hne
    have := Finset.sum_pos hL (Finset.nonempty_iff_ne_empty.mpr hne); linarith

/-- **`thm:end-filter` with both ends at one span, each read from its own setup.**  The two
setups share the transcendental top entry `h_s`; each end's forcing vanishes off its discrepancy
set and is anchored on it, with lower data and positively specialized endpoint products.  If the
two end contributions plus a lower remainder vanish, both discrepancy sets are empty. -/
theorem end_filter_both {S S' : ProjSetup} {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {Kl : IntermediateField ℚ LamK}
    (D : TopData S n Kl) (D' : TopData S' n' Kl) (hx : Transcendental Kl D.top)
    (hxx : D'.top = D.top) (Rl : Subring LamK) (ev : Rl →+* ℝ)
    (G g U : S.Z → LamK) (A : Finset S.Z) (hout : ∀ z ∉ A, G z = 0)
    (hG : ∀ z ∈ A, G z = g z -
      LocalForcing.localFD (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (S.compB D.ρ D.ibot)
        (S.A D.c D.ibot) * U z)
    (hg : ∀ z ∈ A, g z ∈ Kl) (hU : ∀ z ∈ A, U z ∈ Kl)
    (P : S.Z → Rl) (hP : ∀ z ∈ A, (P z : LamK) = S.compF D.ρ D.κ (ibot := D.ibot) z * g z)
    (hA : ∀ z ∈ A, 0 < ev (P z))
    (G' g' U' : S'.Z → LamK) (A' : Finset S'.Z) (hout' : ∀ z ∉ A', G' z = 0)
    (hG' : ∀ z ∈ A', G' z = g' z -
      LocalForcing.localFD (S'.compK D'.ρ D'.κ) (S'.compA0 D'.κ D'.c) (S'.compB D'.ρ D'.ibot)
        (S'.A D'.c D'.ibot) * U' z)
    (hg' : ∀ z ∈ A', g' z ∈ Kl) (hU' : ∀ z ∈ A', U' z ∈ Kl)
    (P' : S'.Z → Rl)
    (hP' : ∀ z ∈ A', (P' z : LamK) = S'.compF D'.ρ D'.κ (ibot := D'.ibot) z * g' z)
    (hA' : ∀ z ∈ A', 0 < ev (P' z))
    {r : LamK} (hr : r ∈ Kl)
    (h : PowerSeries.coeff 0 (S.phiSum D.c G) + PowerSeries.coeff 0 (S'.phiSum D'.c G') + r = 0) :
    A = ∅ ∧ A' = ∅ := by
  have hx' : Transcendental Kl D'.top := by rw [hxx]; exact hx
  rw [D.end_pole_expansion hx G g U A hout hG (fun z => (P z : LamK)) hP,
    D'.end_pole_expansion hx' G' g' U' A' hout' hG' (fun z => (P' z : LamK)) hP'] at h
  have hω := D.ω_mem
  have hω' := D'.ω_mem
  rw [hxx] at h
  refine end_filter_transc_two Kl Rl ev hx P P' ?_ ?_ hA hA' hω hω'
    (ρ := (∑ z ∈ A, U z * S.compF D.ρ D.κ (ibot := D.ibot) z) +
      (∑ z ∈ A', U' z * S'.compF D'.ρ D'.κ (ibot := D'.ibot) z) + r) ?_ ?_
  · intro z hz; rw [hP z hz]
    exact mul_mem (S.compF_mem D.ρ D.κ Kl D.hKm D.hb0 D.hMz D.hz z) (hg z hz)
  · intro z hz; rw [hP' z hz]
    exact mul_mem (S'.compF_mem D'.ρ D'.κ Kl D'.hKm D'.hb0 D'.hMz D'.hz z) (hg' z hz)
  · exact add_mem (add_mem (sum_mem (t := A) fun z hz =>
        mul_mem (hU z hz) (S.compF_mem D.ρ D.κ Kl D.hKm D.hb0 D.hMz D.hz z))
      (sum_mem (t := A') fun z hz =>
        mul_mem (hU' z hz) (S'.compF_mem D'.ρ D'.κ Kl D'.hKm D'.hb0 D'.hMz D'.hz z))) hr
  · rw [← h]; unfold TopData.ω TopData.top; ring_nf

end SkewRibbonPeriod.Response
