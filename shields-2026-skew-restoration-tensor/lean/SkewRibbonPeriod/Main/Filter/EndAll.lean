-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/EndAll.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/EndAll.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/EndAll.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.ColumnDual

/-!
# The end-pole filter at arbitrary spans

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `thm:end-filter`: "Choose the larger end-component span `s` ... Treat the
smaller end in the remaining exact equation").

`end_filter_both` takes the two ends at one span.  Here the end of the smaller span has all its
data in the lower field of the larger span, so it is a lower remainder for the larger end; once
the larger end's set is empty its contribution is zero and the smaller end is treated alone.

* `TopData.end_pole_expansion'`: `eq:end-pole-expansion` with the forcing required to vanish off
  the discrepancy set only after multiplication by the fresh value `f_z`.
* `end_filter_lt`: both ends, the span of `D'` strictly smaller than that of `D`.
* `end_filter_all`: both ends at any spans.
* `end_filter_one_end`: one end alone, the other end absent.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix

theorem lowerField_mono {s s' : ℤ} (h : s ≤ s') : lowerField s ≤ lowerField s' :=
  IntermediateField.adjoin.mono ℚ _ _ (Set.image_mono fun j hj => by
    simp only [Set.mem_ofPred_eq] at hj ⊢; omega)

theorem endpoint_sum_split' {κ : Type*} [Fintype κ] (A : Finset κ)
    (G f g U P : κ → LamK) {F : LamK} (hF : F ≠ 0) (hG : ∀ z ∈ A, G z = g z - F * U z)
    (hout : ∀ z ∉ A, G z * f z = 0) (hP : ∀ z ∈ A, P z = f z * g z) :
    -∑ z, G z * (f z / F) = -((∑ z ∈ A, P z) / F) + ∑ z ∈ A, U z * f z := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun z _ hz => by
    rw [mul_div_assoc', hout z hz, zero_div]),
    div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [hG z hz, hP z hz]
  field_simp
  ring

namespace TopData

variable {S : ProjSetup} {n : Type} [Fintype n] [DecidableEq n] {Kl : IntermediateField ℚ LamK}
  (D : TopData S n Kl)

theorem top_eq : D.top = hK ((D.c : ℤ) - (S.e D.ibot : ℤ)) := rfl

/-- **`eq:end-pole-expansion` on one end**, with the forcing vanishing off `A` after multiplication
by the fresh value. -/
theorem end_pole_expansion' (hx : Transcendental Kl D.top) (G g U : S.Z → LamK)
    (A : Finset S.Z)
    (hout : ∀ z ∉ A, G z * S.compF D.ρ D.κ (ibot := D.ibot) z = 0)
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
  simp only [ProjSetup.compF] at hP hout
  rw [endpoint_sum_split' A G _ g U P hFD0 hG hout hP, hFD]
  rfl

end TopData

/-- **`thm:end-filter`, the larger end at the larger span.**  The end `D'` of strictly smaller span
has all its data in the lower field of the span of `D`, so it is a lower remainder for `D`; once
the set of `D` is empty its contribution vanishes and `D'` is treated alone. -/
theorem end_filter_lt {S S' : ProjSetup} {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {sR sL : ℤ}
    (D : TopData S n (lowerField sR)) (D' : TopData S' n' (lowerField sL))
    (hsR : 0 < sR) (hsL : 0 < sL) (hlt : sL < sR)
    (hR : (D.c : ℤ) - (S.e D.ibot : ℤ) = sR) (hL : (D'.c : ℤ) - (S'.e D'.ibot : ℤ) = sL)
    (Rl : Subring LamK) (ev : Rl →+* ℝ)
    (G g U : S.Z → LamK) (A : Finset S.Z)
    (hout : ∀ z ∉ A, G z * S.compF D.ρ D.κ (ibot := D.ibot) z = 0)
    (hG : ∀ z ∈ A, G z = g z -
      LocalForcing.localFD (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (S.compB D.ρ D.ibot)
        (S.A D.c D.ibot) * U z)
    (hg : ∀ z ∈ A, g z ∈ lowerField sR) (hU : ∀ z ∈ A, U z ∈ lowerField sR)
    (P : S.Z → Rl) (hP : ∀ z ∈ A, (P z : LamK) = S.compF D.ρ D.κ (ibot := D.ibot) z * g z)
    (hA : ∀ z ∈ A, 0 < ev (P z))
    (G' g' U' : S'.Z → LamK) (A' : Finset S'.Z)
    (hout' : ∀ z ∉ A', G' z * S'.compF D'.ρ D'.κ (ibot := D'.ibot) z = 0)
    (hG' : ∀ z ∈ A', G' z = g' z -
      LocalForcing.localFD (S'.compK D'.ρ D'.κ) (S'.compA0 D'.κ D'.c) (S'.compB D'.ρ D'.ibot)
        (S'.A D'.c D'.ibot) * U' z)
    (hg' : ∀ z ∈ A', g' z ∈ lowerField sL) (hU' : ∀ z ∈ A', U' z ∈ lowerField sL)
    (P' : S'.Z → Rl)
    (hP' : ∀ z ∈ A', (P' z : LamK) = S'.compF D'.ρ D'.κ (ibot := D'.ibot) z * g' z)
    (hA' : ∀ z ∈ A', 0 < ev (P' z))
    {r : LamK} (hr : r ∈ lowerField sL)
    (h : PowerSeries.coeff 0 (S.phiSum D.c G) + PowerSeries.coeff 0 (S'.phiSum D'.c G') + r = 0) :
    A = ∅ ∧ A' = ∅ := by
  have hxR : Transcendental (lowerField sR) D.top := by
    rw [D.top_eq, hR]; exact transcendental_hK hsR
  have hxL : Transcendental (lowerField sL) D'.top := by
    rw [D'.top_eq, hL]; exact transcendental_hK hsL
  have hmono := lowerField_mono hlt.le
  have hω' := D'.ω_mem
  have hF' := fun z => S'.compF_mem D'.ρ D'.κ (lowerField sL) D'.hKm D'.hb0 D'.hMz D'.hz z
  have hD'ne := transc_sub_ne_zero (lowerField sL) hxL D'.ω_mem
  have htop' : D'.top ∈ lowerField sR := by
    rw [D'.top_eq, hL]; exact hK_mem_lowerField hlt
  have hExp := D'.end_pole_expansion' hxL G' g' U' A' hout' hG' (fun z => (P' z : LamK)) hP'
  have hmemL : -((∑ z ∈ A', (P' z : LamK)) / (D'.top - D'.ω)) +
      ∑ z ∈ A', U' z * S'.compF D'.ρ D'.κ (ibot := D'.ibot) z ∈ lowerField sR := by
    refine add_mem (neg_mem (div_mem (sum_mem fun z hz => ?_) (sub_mem htop' (hmono hω')))) ?_
    · rw [hP' z hz]; exact hmono (mul_mem (hF' z) (hg' z hz))
    · exact sum_mem fun z hz => hmono (mul_mem (hU' z hz) (hF' z))
  have hE := D.end_pole_expansion' hxR G g U A hout hG (fun z => (P z : LamK)) hP
  have hAempty : A = ∅ := by
    refine end_filter_transc_one (lowerField sR) Rl ev hxR P (A := A) ?_ hA D.ω_mem
      (ρ := (∑ z ∈ A, U z * S.compF D.ρ D.κ (ibot := D.ibot) z) +
        (-((∑ z ∈ A', (P' z : LamK)) / (D'.top - D'.ω)) +
          ∑ z ∈ A', U' z * S'.compF D'.ρ D'.κ (ibot := D'.ibot) z) + r) ?_ ?_
    · intro z hz; rw [hP z hz]
      exact mul_mem (S.compF_mem D.ρ D.κ _ D.hKm D.hb0 D.hMz D.hz z) (hg z hz)
    · exact add_mem (add_mem (sum_mem fun z hz =>
          mul_mem (hU z hz) (S.compF_mem D.ρ D.κ _ D.hKm D.hb0 D.hMz D.hz z)) hmemL) (hmono hr)
    · rw [hE, hExp] at h; rw [← h]; ring
  subst hAempty
  refine ⟨rfl, ?_⟩
  rw [hE, hExp] at h
  simp only [Finset.sum_empty, zero_div, neg_zero, zero_add, add_zero] at h
  refine end_filter_transc_one (lowerField sL) Rl ev hxL P' (A := A') ?_ hA' hω'
    (ρ := (∑ z ∈ A', U' z * S'.compF D'.ρ D'.κ (ibot := D'.ibot) z) + r) ?_ ?_
  · intro z hz; rw [hP' z hz]; exact mul_mem (hF' z) (hg' z hz)
  · exact add_mem (sum_mem fun z hz => mul_mem (hU' z hz) (hF' z)) hr
  · rw [← h]; ring


/-- **`thm:end-filter`, both ends at one span.** -/
theorem end_filter_eq {S S' : ProjSetup} {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {s : ℤ}
    (D : TopData S n (lowerField s)) (D' : TopData S' n' (lowerField s))
    (hs : 0 < s)
    (hR : (D.c : ℤ) - (S.e D.ibot : ℤ) = s) (hL : (D'.c : ℤ) - (S'.e D'.ibot : ℤ) = s)
    (Rl : Subring LamK) (ev : Rl →+* ℝ)
    (G g U : S.Z → LamK) (A : Finset S.Z)
    (hout : ∀ z ∉ A, G z * S.compF D.ρ D.κ (ibot := D.ibot) z = 0)
    (hG : ∀ z ∈ A, G z = g z -
      LocalForcing.localFD (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (S.compB D.ρ D.ibot)
        (S.A D.c D.ibot) * U z)
    (hg : ∀ z ∈ A, g z ∈ lowerField s) (hU : ∀ z ∈ A, U z ∈ lowerField s)
    (P : S.Z → Rl) (hP : ∀ z ∈ A, (P z : LamK) = S.compF D.ρ D.κ (ibot := D.ibot) z * g z)
    (hA : ∀ z ∈ A, 0 < ev (P z))
    (G' g' U' : S'.Z → LamK) (A' : Finset S'.Z)
    (hout' : ∀ z ∉ A', G' z * S'.compF D'.ρ D'.κ (ibot := D'.ibot) z = 0)
    (hG' : ∀ z ∈ A', G' z = g' z -
      LocalForcing.localFD (S'.compK D'.ρ D'.κ) (S'.compA0 D'.κ D'.c) (S'.compB D'.ρ D'.ibot)
        (S'.A D'.c D'.ibot) * U' z)
    (hg' : ∀ z ∈ A', g' z ∈ lowerField s) (hU' : ∀ z ∈ A', U' z ∈ lowerField s)
    (P' : S'.Z → Rl)
    (hP' : ∀ z ∈ A', (P' z : LamK) = S'.compF D'.ρ D'.κ (ibot := D'.ibot) z * g' z)
    (hA' : ∀ z ∈ A', 0 < ev (P' z))
    {r : LamK} (hr : r ∈ lowerField s)
    (h : PowerSeries.coeff 0 (S.phiSum D.c G) + PowerSeries.coeff 0 (S'.phiSum D'.c G') + r = 0) :
    A = ∅ ∧ A' = ∅ := by
  have hx : Transcendental (lowerField s) D.top := by
    rw [D.top_eq, hR]; exact transcendental_hK hs
  have hxx : D'.top = D.top := by rw [D.top_eq, D'.top_eq, hR, hL]
  have hx' : Transcendental (lowerField s) D'.top := by rw [hxx]; exact hx
  rw [D.end_pole_expansion' hx G g U A hout hG (fun z => (P z : LamK)) hP,
    D'.end_pole_expansion' hx' G' g' U' A' hout' hG' (fun z => (P' z : LamK)) hP'] at h
  rw [hxx] at h
  refine end_filter_transc_two (lowerField s) Rl ev hx P P' ?_ ?_ hA hA' D.ω_mem D'.ω_mem
    (ρ := (∑ z ∈ A, U z * S.compF D.ρ D.κ (ibot := D.ibot) z) +
      (∑ z ∈ A', U' z * S'.compF D'.ρ D'.κ (ibot := D'.ibot) z) + r) ?_ ?_
  · intro z hz; rw [hP z hz]
    exact mul_mem (S.compF_mem D.ρ D.κ _ D.hKm D.hb0 D.hMz D.hz z) (hg z hz)
  · intro z hz; rw [hP' z hz]
    exact mul_mem (S'.compF_mem D'.ρ D'.κ _ D'.hKm D'.hb0 D'.hMz D'.hz z) (hg' z hz)
  · exact add_mem (add_mem (sum_mem fun z hz =>
        mul_mem (hU z hz) (S.compF_mem D.ρ D.κ _ D.hKm D.hb0 D.hMz D.hz z))
      (sum_mem fun z hz =>
        mul_mem (hU' z hz) (S'.compF_mem D'.ρ D'.κ _ D'.hKm D'.hb0 D'.hMz D'.hz z))) hr
  · rw [← h]; unfold TopData.ω TopData.top; ring_nf

/-- **`thm:end-filter` at arbitrary spans.**  The remainder is lower than the smaller span. -/
theorem end_filter_all {S S' : ProjSetup} {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {sR sL : ℤ}
    (D : TopData S n (lowerField sR)) (D' : TopData S' n' (lowerField sL))
    (hsR : 0 < sR) (hsL : 0 < sL)
    (hR : (D.c : ℤ) - (S.e D.ibot : ℤ) = sR) (hL : (D'.c : ℤ) - (S'.e D'.ibot : ℤ) = sL)
    (Rl : Subring LamK) (ev : Rl →+* ℝ)
    (G g U : S.Z → LamK) (A : Finset S.Z)
    (hout : ∀ z ∉ A, G z * S.compF D.ρ D.κ (ibot := D.ibot) z = 0)
    (hG : ∀ z ∈ A, G z = g z -
      LocalForcing.localFD (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (S.compB D.ρ D.ibot)
        (S.A D.c D.ibot) * U z)
    (hg : ∀ z ∈ A, g z ∈ lowerField sR) (hU : ∀ z ∈ A, U z ∈ lowerField sR)
    (P : S.Z → Rl) (hP : ∀ z ∈ A, (P z : LamK) = S.compF D.ρ D.κ (ibot := D.ibot) z * g z)
    (hA : ∀ z ∈ A, 0 < ev (P z))
    (G' g' U' : S'.Z → LamK) (A' : Finset S'.Z)
    (hout' : ∀ z ∉ A', G' z * S'.compF D'.ρ D'.κ (ibot := D'.ibot) z = 0)
    (hG' : ∀ z ∈ A', G' z = g' z -
      LocalForcing.localFD (S'.compK D'.ρ D'.κ) (S'.compA0 D'.κ D'.c) (S'.compB D'.ρ D'.ibot)
        (S'.A D'.c D'.ibot) * U' z)
    (hg' : ∀ z ∈ A', g' z ∈ lowerField sL) (hU' : ∀ z ∈ A', U' z ∈ lowerField sL)
    (P' : S'.Z → Rl)
    (hP' : ∀ z ∈ A', (P' z : LamK) = S'.compF D'.ρ D'.κ (ibot := D'.ibot) z * g' z)
    (hA' : ∀ z ∈ A', 0 < ev (P' z))
    {r : LamK} (hr : r ∈ lowerField (min sR sL))
    (h : PowerSeries.coeff 0 (S.phiSum D.c G) + PowerSeries.coeff 0 (S'.phiSum D'.c G') + r = 0) :
    A = ∅ ∧ A' = ∅ := by
  rcases lt_trichotomy sL sR with hlt | heq | hgt
  · exact end_filter_lt D D' hsR hsL hlt hR hL Rl ev G g U A hout hG hg hU P hP hA G' g' U' A'
      hout' hG' hg' hU' P' hP' hA' (by rwa [min_eq_right hlt.le] at hr) h
  · subst heq
    exact end_filter_eq D D' hsR hR hL Rl ev G g U A hout hG hg hU P hP hA G' g' U' A' hout' hG'
      hg' hU' P' hP' hA' (by rwa [min_self] at hr) h
  · have h' : PowerSeries.coeff 0 (S'.phiSum D'.c G') + PowerSeries.coeff 0 (S.phiSum D.c G) + r
        = 0 := by rw [← h]; ring
    obtain ⟨a, b⟩ := end_filter_lt D' D hsL hsR hgt hL hR Rl ev G' g' U' A' hout' hG' hg' hU' P'
      hP' hA' G g U A hout hG hg hU P hP hA (by rwa [min_eq_left hgt.le] at hr) h'
    exact ⟨b, a⟩

/-- **`thm:end-filter` with one end absent.**  The end `D` alone, with a lower remainder. -/
theorem end_filter_one_end {S : ProjSetup} {n : Type} [Fintype n] [DecidableEq n] {s : ℤ}
    (D : TopData S n (lowerField s)) (hs : 0 < s) (hD : (D.c : ℤ) - (S.e D.ibot : ℤ) = s)
    (Rl : Subring LamK) (ev : Rl →+* ℝ) (G g U : S.Z → LamK) (A : Finset S.Z)
    (hout : ∀ z ∉ A, G z * S.compF D.ρ D.κ (ibot := D.ibot) z = 0)
    (hG : ∀ z ∈ A, G z = g z -
      LocalForcing.localFD (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (S.compB D.ρ D.ibot)
        (S.A D.c D.ibot) * U z)
    (hg : ∀ z ∈ A, g z ∈ lowerField s) (hU : ∀ z ∈ A, U z ∈ lowerField s)
    (P : S.Z → Rl) (hP : ∀ z ∈ A, (P z : LamK) = S.compF D.ρ D.κ (ibot := D.ibot) z * g z)
    (hA : ∀ z ∈ A, 0 < ev (P z)) {r : LamK} (hr : r ∈ lowerField s)
    (h : PowerSeries.coeff 0 (S.phiSum D.c G) + r = 0) : A = ∅ := by
  have hx : Transcendental (lowerField s) D.top := by
    rw [D.top_eq, hD]; exact transcendental_hK hs
  have hE := D.end_pole_expansion' hx G g U A hout hG (fun z => (P z : LamK)) hP
  refine end_filter_transc_one (lowerField s) Rl ev hx P (A := A) ?_ hA D.ω_mem
    (ρ := (∑ z ∈ A, U z * S.compF D.ρ D.κ (ibot := D.ibot) z) + r) ?_ ?_
  · intro z hz; rw [hP z hz]
    exact mul_mem (S.compF_mem D.ρ D.κ _ D.hKm D.hb0 D.hMz D.hz z) (hg z hz)
  · exact add_mem (sum_mem fun z hz =>
        mul_mem (hU z hz) (S.compF_mem D.ρ D.κ _ D.hKm D.hb0 D.hMz D.hz z)) hr
  · rw [hE] at h; rw [← h]; ring

end SkewRibbonPeriod.Response
