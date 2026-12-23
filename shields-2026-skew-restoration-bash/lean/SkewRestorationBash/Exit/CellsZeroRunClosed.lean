/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroRunFrame
import SkewRestorationBash.Exit.CellsFirstDefect
import SkewRestorationBash.Exit.CellsSpanningZero
import SkewRestorationBash.Exit.CellsResidue
import SkewRestorationBash.Exit.LiveSiteLast
import SkewRestorationBash.Exit.CellsWholeCapBoard


/-!
# The zero-bit grid statement of a frame, with the first-grid and end equations of a run derived

`noBadZeroGrids_of_frame_first` is `noBadZeroGrids_of_frame` with the following binders removed.

* The nonspanning zero tables `hzN`, `hzO`.  The corner of `D_0 = N.zeroModel - O.zeroModel` and of
  the node differences vanishes for every half-turn pair of native reads, spanning or not
  (`run_hcorner_of_free_nodes_turn`, from `run_corner_zero_of_turn` and the half-turn field of the
  pair data).
* `FreeHeadTangentNative` of the two source reads at the first grid.  A source read free at the
  first grid agrees with its native zero model on every tangent (`freeHeadTangent_source`,
  `freeHeadTangent_source_rotate`, from `tangent_free_read`), so only the mate's statement remains,
  and only at a first grid free in the four reads.
* The first-grid freeness of a run starting at the grid `1`, and the entering equation of that run:
  the mate-minus-source window at the grid `1` has entries omitting the selected raw and decays on
  every tangent, so it kills every tangent exactly and is a column times the defect row
  (`first_defect_of_tangent`); `first_defect_entering` gives `X_1 K_d = 0`.
* The exit equation of a run ending at the last grid: the half-turned defect at the grid `1`
  (`first_defect_rotate`) and `last_defect_exit`, with the gauge prefixes of the padded caps
  (`padded_gauge_of_whole`, `padded_gauge_rotate`).

The entering equation of a run with `1 ≤ b` and the exit equation of a run with `e < span C` remain
binders, as does the freeness of the first grid for a run with `1 ≤ b`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- The tangent statement from the exact identity on the tangents. -/
theorem FreeHeadTangentNative.of_mulVec_eq {D : Diagram} {n S p w : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w}
    {T : PowerSeries CohField}
    (h : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hT p w 1 *ᵥ tdVec w d' hd' (gapRow w T) =
        N.zeroModel *ᵥ tdVec w d' hd' (gapRow w T)) :
    FreeHeadTangentNative S hT N T p := by
  intro d hd hdw i
  rw [Matrix.sub_mulVec, h d hd hdw, sub_self, Pi.zero_apply]
  exact centralInfinity_zero_lt_one S

theorem freeHeadTangent_source {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (D : CellsFrameData η s t C H) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1C : 1 < span C)
    (hfF : FreeAt (η.compose C) η.period.toNat η.width 1) :
    FreeHeadTangentNative (η.period.toNat + η.width) hFT D.N (centralNativeCellProduct η)
      η.period.toNat := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hT0 := D.pd.hT
  have hk := grid_fit hη.1 hC hFT 1 h1C
  have hT1 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1 := by
    have h := D.pd.hT
    rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, D.pd.hg0, D.pd.hh0, mul_one]
  refine FreeHeadTangentNative.of_mulVec_eq ?_
  exact tangent_free_read (by have := hη.1.period_pos; omega) hF hFT le_rfl hk D.N _ hT1 D.cN
    D.laws.left_gap (D.readF.gauge hFT).1 hfF
    (source_free_flags_at hη hph hq hC rfl hF le_rfl h1C hfF rfl D.N D.tableZ D.tableO)

theorem freeHeadTangent_source_rotate {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (D : CellsFrameData η s t C H) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1C : 1 < span C)
    (hfFr : FreeAt (rotate (η.compose C)) η.period.toNat η.width 1) :
    FreeHeadTangentNative (η.period.toNat + η.width) hFrT D.O (centralNativeCellProduct η)
      η.period.toNat := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFr : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
  have hk := grid_fit hη.1 hC hFT 1 h1C
  have hT1 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1 := by
    have h := D.pd.hT
    rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, D.pd.hg0, D.pd.hh0, mul_one]
  refine FreeHeadTangentNative.of_mulVec_eq ?_
  exact tangent_free_read (by have := hη.1.period_pos; omega) hFr hFrT le_rfl hk D.O _ hT1 D.cO
    D.laws.right_gap (D.readFr.gauge hFrT).1 hfFr
    (source_free_flags_at_rotate hη hph hq hC hC.2.1 rfl hFr le_rfl h1C hfFr D.O D.tableZR
      D.tableOR)


section FirstDefect

variable {F H : Diagram} {n p w : ℕ}

/-- **The first-grid defect is exact.**  The mate-minus-source window at the grid `1` has entries
omitting the selected raw and kills every tangent modulo the maximal ideal at `χ = ∞`, so it kills
every tangent exactly and is a column times the defect row. -/
theorem first_defect_of_tangent {S : ℕ} (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (T : PowerSeries CohField)
    (hT0 : PowerSeries.coeff 0 T = 1) (hρK : ∀ j, gapRow w T j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT p w 1 - headWin hFT p w 1) i j ∈ centralOtherRaws S)
    (hΔ : ∀ (d : ℕ) (hd : d < w + 1), ∀ i, centralInfinity S (((headWin hHT p w 1 -
      headWin hFT p w 1) *ᵥ tdVec w d hd (gapRow w T)) i) < 1) :
    ∃ u : Fin (w + 1) → CohField,
      headWin hHT p w 1 - headWin hFT p w 1 = Matrix.vecMulVec u (gapRow w T) := by
  refine ⟨_, eq_vecMulVec_of_td _ T hT0 (fun d' hd' _ => ?_)⟩
  funext i
  exact omit_small_zero S (mulVec_mem _ _ hXK _ (tdVec_mem _ _ hρK d' hd') i) (hΔ d' hd' i)

end FirstDefect



section Bridges

/-- The padded whole cap has the gauge prefix of the whole cap. -/
theorem padded_gauge_of_whole {D : Diagram} {n w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : w ≤ n)
    (g : (PowerSeries CohField)ˣ)
    (h : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) :
    ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile D).2 hT).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField) := by
  intro i hi
  rw [padded_whole_coeff _ _ i (by omega), ← congrFun (whole_cap_coefficients_eq hT) i]
  exact h i hi

/-- The padded whole cap of the half-turned profile has the gauge prefix of the cap of the
half-turned read. -/
theorem padded_gauge_rotate {D : Diagram} (hD : IsConnectedSkew D) {n w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hrT : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : w ≤ n)
    (g : (PowerSeries CohField)ˣ)
    (h : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile (rotate D)).2 hrT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) :
    ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile D).2.rotate
      ((profile_rotate_top (cellProfile D).2).trans hT)).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField) := by
  intro i hi
  rw [padded_whole_coeff _ _ i (by omega)]
  have e := whole_creation_congr ⟨_, (cellProfile D).2.rotate⟩ (cellProfile (rotate D))
    (cellProfile_rotate hD).symm ((profile_rotate_top (cellProfile D).2).trans hT) hrT
  rw [e, ← congrFun (whole_cap_coefficients_eq hrT) i]
  exact h i hi

/-- The span of the source frame in the top label. -/
theorem frame_span_eq {η : MarkedInner} (hη : η.IsLegal) {C : Diagram} (hC : IsConnectedSkew C)
    {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    n + 1 = span C * η.period.toNat + η.width := by
  have hF := hη.isConnectedSkew_compose hC
  have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have h := MarkedInner.span_compose hC hη
    rw [← hpc] at h
    exact_mod_cast h
  have hSn : span (η.compose C) = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hF).trans hFT
    exact_mod_cast this
  omega

end Bridges

section Corner

variable {F H : Diagram} {n : ℕ} {w : ℕ}

/-- The corners of a run of free nodes vanish, with no nonspanning hypothesis on the zero tables. -/
theorem run_hcorner_of_free_nodes_turn {p b R : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : 0 < w)
    (hfit : ∀ g, 1 ≤ g → g ≤ b + R → g * p + 0 + (w + 1) ≤ n + 1)
    (hnode : ∀ g, b < g → g ≤ b + R → FourFreeAt F H p w g)
    (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse)
    (hzF : ∀ g, b < g → g ≤ b + R → headWin hFT p w g = N.zeroModel)
    (hzFr : ∀ g, b < g → g ≤ b + R → headWin hFrT p w g = O.zeroModel) :
    ∀ j ≤ R + 1, RunDiff hFT hHT p w b R j 0 (Fin.last w) = 0 := by
  have cuts : ∀ D : Diagram, ∀ g, 1 ≤ g → FreeAt D p w g →
      HasPhysicalSquareCutBefore D (g * p + 0) ∧
        HasPhysicalSquareCutBefore D (g * p + 0 + (w + 1)) := by
    intro D g hg hD
    obtain ⟨c1, c2⟩ := freeAt_cuts hg hD
    exact ⟨by simpa only [Nat.add_zero] using c1,
      by simpa only [Nat.add_zero, Nat.add_assoc] using c2⟩
  refine run_corner_zero_of_turn (ℓ := b) (r := R) hF hH hwhole hFT hFrT hHT hHrT hw N O hg0 hh0
    hturn (RunDiff hFT hHT p w b R) runDiff_apply_zero runDiff_apply_succ
    (fun j h1 h2 => runDiff_apply h1 h2) (fun j h1 h2 => hfit _ (by omega) (by omega))
    (fun j h1 h2 => hzF _ (by omega) (by omega)) (fun j h1 h2 => hzFr _ (by omega) (by omega))
    (fun j h1 h2 => (cuts H _ (by omega) (hnode _ (by omega) (by omega)).1).1)
    (fun j h1 h2 => (cuts H _ (by omega) (hnode _ (by omega) (by omega)).1).2)
    (fun j h1 h2 => (cuts (rotate H) _ (by omega) (hnode _ (by omega) (by omega)).2.1).1)
    (fun j h1 h2 => (cuts (rotate H) _ (by omega) (hnode _ (by omega) (by omega)).2.1).2)
    (fun j h1 h2 => (cuts F _ (by omega) (hnode _ (by omega) (by omega)).2.2.1).1)
    (fun j h1 h2 => (cuts F _ (by omega) (hnode _ (by omega) (by omega)).2.2.1).2)
    (fun j h1 h2 => (cuts (rotate F) _ (by omega) (hnode _ (by omega) (by omega)).2.2.2).1)
    (fun j h1 h2 => (cuts (rotate F) _ (by omega) (hnode _ (by omega) (by omega)).2.2.2).2)

end Corner


section Main

/-- The entering equation of a run: `X_1 K_d = 0` under the ceiling. -/
def RunEnteringEq {F H : Diagram} {n : ℕ} (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w b R : ℕ) (N O : H8NativeRead w)
    (ρ : Fin (w + 1) → CohField) : Prop :=
  ∀ d < w, (∀ j ≤ R + 1, ∀ a c : Fin (w + 1), a.val + (d + 1) ≤ c.val →
    RunDiff hFT hHT p w b R j a c = 0) → 1 ≤ R →
    RunDiff hFT hHT p w b R 1 * runK N O ρ d = 0

/-- The exit equation of a run: `K'_d X_R = 0` under the ceiling. -/
def RunExitEq {F H : Diagram} {n : ℕ} (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w b R : ℕ) (N O : H8NativeRead w)
    (ρ : Fin (w + 1) → CohField) : Prop :=
  ∀ d < w, (∀ j ≤ R + 1, ∀ a c : Fin (w + 1), a.val + (d + 1) ≤ c.val →
    RunDiff hFT hHT p w b R j a c = 0) → 1 ≤ R →
    runK' N O ρ d * RunDiff hFT hHT p w b R R = 0

/-- A maximal run of zero-bad grids `b < g < e` that is not free-ended with equal windows. -/
def IsMaximalZeroRun {η : MarkedInner} {C H : Diagram} (hF : IsConnectedSkew (η.compose C))
    {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ) : Prop :=
  b + 2 ≤ e ∧ e ≤ span C ∧
    (∀ g, b < g → g < e → IsZeroBadGrid C hFT hHT η.period.toNat η.width g) ∧
    ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) b ∧
    ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) e ∧
    ¬ WeakFreeEndedRun (H := H) hFT (rotate_top hF hFT) hHT
      η.period.toNat η.width (span C) b e

theorem noBadZeroGrids_of_frame_first {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hw : 0 < η.width) (D : CellsFrameData η s t C H)
    (hFHH : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      FourFreeAt (η.compose C) H η.period.toNat η.width 1 → 1 < span C →
      FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
        η.period.toNat)
    (h1free : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
      IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → 1 ≤ b →
      FourFreeAt (η.compose C) H η.period.toNat η.width 1)
    (hent : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
      IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → 1 ≤ b →
      RunEnteringEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O
        (gapRow η.width (centralNativeCellProduct η)))
    (hexit : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
      IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → e < span C →
      RunExitEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O
        (gapRow η.width (centralNativeCellProduct η))) :
    NoBadZeroGrids η C H := by
  classical
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hT0 := centralNativeCellProduct_coeff_zero D
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  apply noBadZeroGrids_of_zero_run_ingredients hη.1 hC hH hwhole D.N
    (fun hHT => (D.readH.gauge hHT).1) (fun hFT => (D.readF.gauge hFT).1)
  intro n hFT hHT b e hbe heM hbad hnb hne hnfree
  have hmax : IsMaximalZeroRun hF hFT hHT b e := ⟨hbe, heM, hbad, hnb, hne, hnfree⟩
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  have hR : 1 ≤ e - b - 1 := by omega
  have hfit : ∀ g, 1 ≤ g → g ≤ b + (e - b - 1) → g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    fun g _ h => grid_fit hη.1 hC hFT g (by omega)
  have hfit' : ∀ g, 1 ≤ g → g < span C → g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    fun g _ h => grid_fit hη.1 hC hFT g h
  have hnode : ∀ g, b < g → g ≤ b + (e - b - 1) → FourFreeAt (η.compose C) H η.period.toNat
      η.width g := fun g h1 h2 => (isBadGrid_iff.mp (hbad g h1 (by omega)).1).1
  have h1C : 1 < span C := by omega
  have h1f : FourFreeAt (η.compose C) H η.period.toNat η.width 1 := by
    by_cases hb0 : b = 0
    · subst hb0
      exact hnode 1 (by omega) (by omega)
    · exact h1free hFT hHT b e hmax (by omega)
  have hzz : ∀ g, b < g → g ≤ b + (e - b - 1) → Xw C (g : ℤ) = 0 ∧ Yw C (g : ℤ) = 0 ∧
      Xw (rotate C) (g : ℤ) = 0 ∧ Yw (rotate C) (g : ℤ) = 0 := by
    intro g h1 h2
    have hz := hbad g h1 (by omega)
    have hn := hnode g h1 h2
    have hgC : g < span C := by omega
    have e1 := source_bit_of_free hη hph hq hC (by omega) hgC hF hn.2.2.1
    have e2 := source_bit_of_free_rotate hη hph hq hC (by omega) hgC hn.2.2.2
    exact ⟨hz.2.1, by rw [← e1]; exact hz.2.1, hz.2.2, by rw [← e2]; exact hz.2.2⟩
  obtain ⟨hzF, hzFr⟩ := source_zero_nodes hη hph hq hC hFT hFrT hfit (by omega) D.N D.O
    D.tableZ D.tableZR (D.readF.gauge hFT).1 (D.readFr.gauge hFrT).1 hzz
    (fun g h1 h2 => (hnode g h1 h2).2.2.1) (fun g h1 h2 => (hnode g h1 h2).2.2.2)
  obtain ⟨hXK, hD0K⟩ := run_membership_of_free_nodes hF hH hFT hFrT hHT hp0 hR hfit hnode D.N D.O
    D.pd.hw (D.readH.gauge hHT).1 (D.readF.gauge hFT).1 (D.readFr.gauge hFrT).1
    D.pd.hgL' D.pdR.hgL' hzF hzFr
  have hρK := gapRow_omits_of_pair D.pd
  have hwn : η.width + 1 ≤ n + 1 := by
    have := grid_fit hη.1 hC hFT 0 (by omega)
    simpa using this
  have hL0 : headWin hHT η.period.toNat η.width 0 = headWin hFT η.period.toNat η.width 0 :=
    (grid0_windows_of_frame hη hq hC hH hwhole D hFT hFrT hHT hHrT hwn).1
  have hR0 : headWin hHrT η.period.toNat η.width 0 = headWin hFrT η.period.toNat η.width 0 :=
    (grid0_windows_of_frame hη hq hC hH hwhole D hFT hFrT hHT hHrT hwn).2
  have hnc : NativeContactAt hFT hFrT η.period.toNat η.width (b + 1) :=
    nativeContactAt_of_grid0Rows hFT hFrT D.N D.O (hzF (b + 1) (by omega) (by omega))
      (hzFr (b + 1) (by omega) (by omega))
      (grid0Rows_of_frame hη hph hq hC hC.2.1 D hFT hFrT hwn)
  have tF := freeHeadTangent_source hη hph hq hC D hFT h1C h1f.2.2.1
  have tFr := freeHeadTangent_source_rotate hη hph hq hC D hFT hFrT h1C h1f.2.2.2
  have hcal := fun (d : ℕ) (hd : d < η.width + 1) =>
    first_grid_cal_lt_one_of_tangent hFT hFrT D.N D.O _ hT0 tF tFr d hd
  have hΔ := fun (d : ℕ) (hd : d < η.width + 1) =>
    first_grid_diff_lt_one_of_tangent hFT hHT D.N _ hT0 (hFHH hHT h1f h1C) tF d hd
  -- the first-grid defect is exact
  have hX1 : ∀ i j, (headWin hHT η.period.toNat η.width 1 -
      headWin hFT η.period.toNat η.width 1) i j ∈ centralOtherRaws (η.period.toNat + η.width) := by
    intro i j
    rw [Matrix.sub_apply]
    exact (centralOtherRaws _).sub_mem
      (free_head_window_omits (by omega) hp0 hH hHT (hfit' 1 le_rfl h1C) D.pd.hw D.N.gauge
        (D.readH.gauge hHT).1 D.pd.hgL' h1f.1 i j)
      (free_head_window_omits (by omega) hp0 hF hFT (hfit' 1 le_rfl h1C) D.pd.hw D.N.gauge
        (D.readF.gauge hFT).1 D.pd.hgL' h1f.2.2.1 i j)
  have hdef := first_defect_of_tangent hFT hHT _ hT0 hρK hX1 hΔ
  have hD0 := D0_facts_of_turn D.N D.O D.pd.hg0 D.pdR.hg0 D.pd.hturnZ
  have hgT : (↑(D.N.gauge * D.O.gauge) : PowerSeries CohField) =
      centralNativeCellProduct η := by rw [Units.val_mul]; exact D.pd.hT
  have hgT' : (↑(D.O.gauge * D.N.gauge) : PowerSeries CohField) =
      centralNativeCellProduct η := by rw [Units.val_mul, mul_comm]; exact D.pd.hT
  have hent' : RunEnteringEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O
      (gapRow η.width (centralNativeCellProduct η)) := by
    by_cases hb0 : b = 0
    · intro d _ _ hR'
      subst hb0
      exact first_defect_entering hR' hFT hHT D.N D.O D.O.gauge D.N.gauge _ hgT hD0.2.2 hdef d
    · exact hent hFT hHT b e hmax (by omega)
  have hexit' : RunExitEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O
      (gapRow η.width (centralNativeCellProduct η)) := by
    by_cases hel : e < span C
    · exact hexit hFT hHT b e hmax hel
    · have hes : e = span C := by omega
      intro d _ _ hR'
      have hrdef := first_defect_rotate hF hH hwhole hFT hFrT hHT hHrT (hfit' 1 le_rfl h1C) _ hdef
      have hSpan := frame_span_eq hη.1 hC hFT
      have hcuts : ∀ D' : Diagram, ∀ g, 1 ≤ g → FreeAt D' η.period.toNat η.width g →
          HasPhysicalSquareCutBefore D' (g * η.period.toNat + 0) ∧
            HasPhysicalSquareCutBefore D' (g * η.period.toNat + 0 + (η.width + 1)) := by
        intro D' g hg hD'
        obtain ⟨c1, c2⟩ := freeAt_cuts hg hD'
        exact ⟨by simpa only [Nat.add_zero] using c1,
          by simpa only [Nat.add_zero, Nat.add_assoc] using c2⟩
      have hl := hnode (b + (e - b - 1)) (by omega) le_rfl
      have hMr : span C - (b + (e - b - 1)) = 1 := by omega
      have c1 := hcuts H (b + (e - b - 1)) (by omega) hl.1
      have c2 := hcuts (η.compose C) (b + (e - b - 1)) (by omega) hl.2.2.1
      have c3 := hcuts (rotate H) 1 le_rfl h1f.2.1
      have c4 := hcuts (rotate (η.compose C)) 1 le_rfl h1f.2.2.2
      simp only [Nat.add_zero] at c1 c2 c3 c4
      have hwn' : η.width ≤ n := by omega
      exact last_defect_exit (M := span C) hR' hF hH hSpan hp0 (by omega) hFT hFrT hHT hHrT
        c1.1 c1.2 (by rw [hMr]; exact c3.1) (by rw [hMr]; exact c3.2) c2.1 c2.2
        (by rw [hMr]; exact c4.1) (by rw [hMr]; exact c4.2) D.N.gauge D.O.gauge
        (padded_gauge_of_whole hHT hwn' D.N.gauge (D.readH.gauge hHT).1)
        (padded_gauge_rotate hH hHT hHrT hwn' D.O.gauge (D.readHr.gauge hHrT).1)
        (padded_gauge_of_whole hFT hwn' D.N.gauge (D.readF.gauge hFT).1)
        (padded_gauge_rotate hF hFT hFrT hwn' D.O.gauge (D.readFr.gauge hFrT).1)
        D.N D.O _ hgT hD0.2.2 hrdef d
  exact ⟨runRho (gapRow η.width (centralNativeCellProduct η)),
    runK D.N D.O (gapRow η.width (centralNativeCellProduct η)),
    runK' D.N D.O (gapRow η.width (centralNativeCellProduct η)),
    hent', hexit',
    run_hint_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp0 hfit hnode h1f D.N D.O _ hρK hD0K
      hXK hzF hzFr hcal hΔ,
    run_hsame_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp0 hR hfit hnode D.N D.O _ hzF hzFr
      hL0 hR0 hnc,
    run_hcorner_of_free_nodes_turn hF hH hwhole hFT hFrT hHT hHrT hw hfit hnode D.N D.O D.pd.hg0
      D.pdR.hg0 D.pd.hturnZ hzF hzFr⟩

end Main

end SkewRestorationBash
