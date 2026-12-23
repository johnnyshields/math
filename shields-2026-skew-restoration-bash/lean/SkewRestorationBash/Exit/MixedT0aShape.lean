/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedT0aReturn
import SkewRestorationBash.Exit.MixedShapeBalanced
import SkewRestorationBash.Exit.RibbonMixedShapeExit

/-!
# The mixed exit on the all-east charts at \(t=0<s<w\)

`MixedT0aShape χ`: a case-(c) chart with three or more grids, every interior coarse bit false
(all-east), and phases \(t=0<s<w\), the one genuine tail of `rs:one-mixed-tail` (case (d) is the
rotation).  `MixedT0aC` adds the chart with two grids.  The proof for this class is the chain of the
covered shape with a single reader, the forward cap, as the paper's all-east argument has it.

**The steps of the paper's argument and what each reuses.**

1. *Exact literal ports and the zero head.*  The zero head has \((R\setminus\{s\})\cup\{0\},C\): one
   true unit at \(0\), a last positive component ending at \(w\).  Its own cap deletes the unit; the
   opposite cap is the reflected zero board, whose terminal row is the column \(0\) and whose
   terminal column is the row \(0\), present exactly because \(t=0\).  In Lean the forward cap is a
   `ReaderStart` with \(0=t<c_f<w\) (`mixed_c_forward_readerStart`, which needs only \(s<w\));
   the turned cap ends in a unit, `UnitEnd` (`mixed_t0a_turned_unit_end`), so it has no
   `ReaderStart`: the hypothesis `hct` of the covered chain fails, and with it \(t<c_f\) is automatic,
   \(w-s<c_t\) holds at the formal value \(c_t=w\), and \(c_f<c_t\) holds (the owner is the forward
   reader, `hlt`).
2. *Exactly one active positive prime of span \(d=w-c_f>0\).*  `mixed_source_owner_data_t0a`,
   `mixed_turned_corner_t0a`, `mixed_owner_spec_t0a`, `mixed_owner_package_forward_t0a`.  The two
   cuts of `mixed_c_source_window_increments_of_caps` are the cut at \(c_f\)
   (`mixed_c_forward_cut_of_cap_t0a`) and the cut after the unit at \(0\) (`mixed_c_unit_cut`) in
   place of \(w+1-c_t\).  The turned last column vanishes below \(w\) (`unit_end_column`) in place of
   `hct.column`.
3. *Physical monotonicity, ordered cap count \(n+1,n\), birth cutoff \(c\).*  `mixed_cap_bit_sum_t0a`,
   `mixed_mate_stationary_above_offset_t0a`, `mixed_band_stationary_above_t0a`, the cap-head relation
   `mixed_cap_head_starts_forward_t0a`, and the exact counts of the covered chain
   (`mixed_hexact_of_lists_forward`), which do not read the turned cap.
4. *Strictly lower \(E\) from the two compensated entering traces.*  `mixed_c_pivots_forward_t0a`,
   `mixed_corner_regular_forward_t0a`, `mixed_cap_edge_pole_forward_t0a`,
   `mixed_cap_edge_ceiling_forward_t0a`, `mixed_c_hupper_forward_t0a`.
5. *Marked return, \(s'-t'=s-t\).*  `mixed_marked_return_forward_t0a` (`MixedShapeReturn`), through
   `mixed_c_marked_gradient_of_excluded_forward_t0a` and `mixed_marked_return_of_upper`.
6. *`rs:mixed-private`: the private stationarity.*  `mixed_private_excluded_forward_t0a`
   (`MixedShapeExcluded`) and `mixedShapeBalanced_of_excluded` (`MixedShapeBalanced`); the asymmetric
   branch is `ribbon_mixed_exit_of_shape`'s own.

`mixed_t0a_return`, `mixed_t0a_balanced` and `ribbon_mixed_exit_t0a` follow.  No hypothesis beyond the
shape remains in these statements; the exclusion of the marked gradient and the private gradient is
derived here by the owner chain, as for the covered shape.

**Not covered.**  Case \(t=0\) with \(s=w\) (no genuine one tail: a terminal column at \(w\)), a
live interior bit, a spanning zero board (the forward cap has no reader start), and the straight
\((d)\) rows with \(t=0<s<w\), whose gate is `rs:straight-mixed-head`.  `MixedT0aShape` does not
assert that a chart with a spanning zero board does not occur; for those the hypothesis `hcf` is
absent and `mixed_c_forward_readerStart` is not available.  The class condition on the phases is a
hypothesis of the shape, not derived from the chart.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- **The all-east mixed (c) charts at phases \(t = 0 < s < w\).** -/
def MixedT0aShape (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ 3 ≤ span χ.D ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
    ∀ {s t : ℤ}, χ.ω.IsPhases s t → t = 0 ∧ s < (χ.ω.width : ℤ)

/-- **The all-east mixed (c) charts with two grids at phases \(t=0<s<w\).** -/
def MixedT0aShapeTwo (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ span χ.D = 2 ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
    ∀ {s t : ℤ}, χ.ω.IsPhases s t → t = 0 ∧ s < (χ.ω.width : ℤ)

/-- A case-(c) chart of the class with three or more grids or with two. -/
def MixedT0aC (χ : Chart) : Prop := MixedT0aShape χ ∨ MixedT0aShapeTwo χ

theorem MixedT0aShape.c {χ : Chart} (h : MixedT0aShape χ) : MixedT0aC χ := Or.inl h

theorem MixedShapeReturn.mono {P Q : Chart → Prop} (h : MixedShapeReturn P)
    (hPQ : ∀ χ, Q χ → P χ) : MixedShapeReturn Q :=
  fun F H χ hχ hH hs hI hmix hQ => h F H χ hχ hH hs hI hmix (hPQ χ hQ)

theorem MixedShapeBalanced.mono {P Q : Chart → Prop} (h : MixedShapeBalanced P)
    (hPQ : ∀ χ, Q χ → P χ) : MixedShapeBalanced Q :=
  fun F H χ hχ hH hs hI hmix hQ => h F H χ hχ hH hs hI hmix (hPQ χ hQ)

set_option maxHeartbeats 3200000 in
-- The chart-level facts feeding the chain are rederived in one proof.
/-- **The marked return on the charts of the class at \(t=0\).** -/
theorem mixed_t0a_return : MixedShapeReturn MixedT0aC := by
  classical
  intro F H χ hχ hH hs hI hmix hshape
  have hshape' : χ.ω.case = .c ∧ 2 ≤ span χ.D ∧
      (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
      ∀ {s t : ℤ}, χ.ω.IsPhases s t → t = 0 ∧ s < (χ.ω.width : ℤ) := by
    rcases hshape with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨a, by omega, c, d⟩
    · exact ⟨a, by omega, c, d⟩
  obtain ⟨hc, hM2, hAE, hph0⟩ := hshape'
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  obtain ⟨ht, hsw⟩ := hph0 hph
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm.trans hNF
  have hFTop := cells_top_of_span hF₀ hNF
  have hHTop := cells_top_of_span hH hNH
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  have hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa using cF.2 0 (by omega)
  have hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa using cFr.2 0 (by omega)
  obtain ⟨cf, hcf⟩ := mixed_c_forward_readerStart hχ₀ hmix.1 hc hph hsw hF₀ (by omega) hcut
  have hunit := mixed_t0a_turned_unit_end hχ₀ hmix.1 hc hph ht hF₀ hFspan (by omega) hcutr
  exact mixed_marked_return_forward_t0a hχ₀ hmix.1 hc hI hph ht hF₀ hNF hFTop hH hEq₀ hNH hHTop
    hAE hM2 hcut hcutr hcf hunit

set_option maxHeartbeats 3200000 in
-- The chart-level facts feeding the chain are rederived in one proof.
/-- **The exclusion of the private gradient on the charts of the class at \(t=0\).** -/
theorem mixed_t0a_excluded : MixedShapeExcluded MixedT0aC := by
  classical
  intro F H χ hχ hH0 hs hI hmix hshape N hH hNH
  have hshape' : χ.ω.case = .c ∧ 2 ≤ span χ.D ∧
      (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
      ∀ {s t : ℤ}, χ.ω.IsPhases s t → t = 0 ∧ s < (χ.ω.width : ℤ) := by
    rcases hshape with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨a, by omega, c, d⟩
    · exact ⟨a, by omega, c, d⟩
  obtain ⟨hc, hM2, hAE, hph0⟩ := hshape'
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  obtain ⟨ht, hsw⟩ := hph0 hph
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  have hNF : span (χ.ω.compose χ.D) = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).trans hNH
  have hFTop := cells_top_of_span hF₀ hNF
  have hHTop := cells_top_of_span hH hNH
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  have hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa using cF.2 0 (by omega)
  have hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa using cFr.2 0 (by omega)
  obtain ⟨cf, hcf⟩ := mixed_c_forward_readerStart hχ₀ hmix.1 hc hph hsw hF₀ (by omega) hcut
  have hunit := mixed_t0a_turned_unit_end hχ₀ hmix.1 hc hph ht hF₀ hFspan (by omega) hcutr
  exact mixed_private_excluded_forward_t0a hχ₀ hmix.1 hc hI hph ht hF₀ hNF hFTop hH hEq₀ hNH hHTop
    hAE hM2 hcut hcutr hcf hunit

/-- **The balanced private stationarity on the charts of the class at \(t=0\).** -/
theorem mixed_t0a_balanced : MixedShapeBalanced MixedT0aC :=
  mixedShapeBalanced_of_excluded mixed_t0a_excluded

/-- **The mixed exit on a case-(c) chart of the class at \(t=0\).** -/
theorem ribbon_mixed_exit_t0a {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hmix : RibbonMixedCase χ) (hP : MixedT0aC χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  ribbon_mixed_exit_of_shape mixed_t0a_return mixed_t0a_balanced hχ hH hs hI hmix hP

end SkewRestorationBash
