/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSchurBridge
import SkewRestorationBash.Exit.ConnectedPoleOfWindow
import SkewAreaInduction.HalfBand

/-!
# Two window heads of one direction have one shape (`lem:ordinary-live-cap`)

A connected beta board is realized by a connected skew diagram (`betaRealize`) with the same
physical coframe.  Two connected boards of one span with equal coframe coefficients through degree
`w` have realizations with the same normalized profile: the complete physical coframe and the span
determine the literal profile of a connected diagram.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction Polynomial
open SkewCofactorIndependence (BetaDiagram)

-- TODO-COPIED from `OrdinaryNoTailsLive.lean` (private there).
theorem native_coframe_cutoff {U : Diagram} (hU : IsConnectedSkew U)
    {k : ℕ} (hk : span U ≤ k) : (cellPhysicalCoframe U).coeff k = 0 := by
  classical
  let B := profileBetaDiagram (cellProfile U).2
  have hB : SkewCoframeRigidity.Coframe.span B = span U := native_profile_span hU
  have hk₀ : 0 < k := by have := span_pos hU; omega
  have hcol (i : Fin (cellProfile U).1) :
      k ≠ SkewCoframeRigidity.Coframe.colPos B i := by
    have h := SkewCoframeRigidity.Coframe.colPos_lt_span B i
    rw [hB] at h
    omega
  change (physicalCoframe B).coeff k = _
  unfold physicalCoframe SkewCoframeRigidity.Coframe.coframeOf
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, hk₀.ne', ite_false, zero_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  exact Finset.sum_eq_zero fun i _ => by simp [hcol i]

/-- **One shape for two heads of one direction.**  Two connected beta boards of span `w` whose
physical coframes agree through degree `w` have realizations with the same normalized profile. -/
theorem window_shape_eq {m₀ m₁ w : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (h₀ : U₀.Connected) (h₁ : U₁.Connected)
    (hs₀ : SkewCoframeRigidity.Coframe.span U₀ = w) (hs₁ : SkewCoframeRigidity.Coframe.span U₁ = w)
    (hc : ∀ k : ℕ, k ≤ w → (physicalCoframe U₀).coeff k = (physicalCoframe U₁).coeff k) :
    cellProfile (betaRealize U₀ h₀) = cellProfile (betaRealize U₁ h₁) := by
  have hV₀ := betaRealize_connected U₀ h₀
  have hV₁ := betaRealize_connected U₁ h₁
  have hsp₀ := betaRealize_span_eq U₀ h₀ hs₀
  have hsp₁ := betaRealize_span_eq U₁ h₁ hs₁
  refine cellProfile_eq_of_cellPhysicalCoframe_eq hV₀ hV₁ (hsp₀.trans hsp₁.symm) ?_
  rw [betaRealize_coframe, betaRealize_coframe]
  apply Polynomial.ext
  intro k
  by_cases hk : k ≤ w
  · exact hc k hk
  · have e₀ := native_coframe_cutoff hV₀ (k := k) (by omega)
    have e₁ := native_coframe_cutoff hV₁ (k := k) (by omega)
    rw [betaRealize_coframe] at e₀ e₁
    rw [e₀, e₁]

/-- **Equal whole.**  A connected board of span `w` whose paired physical product equals that of a
connected diagram `Wd` of span `w` through degree `w` has a realization with the same Schur
function as `Wd`.  (The physical coframe field is the full field of fractions of the raws, so
`cellSchur_eq_of_physical_products` applies directly.) -/
theorem window_whole_eq {m w : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected)
    (hs : SkewCoframeRigidity.Coframe.span U = w) (Wd : Diagram) (hW : IsConnectedSkew Wd)
    (hsW : span Wd = w)
    (hprod : ∀ k ≤ w, (physicalCoframe U * physicalCoframe U.rotation).coeff k =
      (cellPhysicalCoframe Wd * cellPhysicalCoframe (rotate Wd)).coeff k) :
    cellSchur (betaRealize U hU) = cellSchur Wd := by
  refine cellSchur_eq_of_physical_products (betaRealize_connected U hU) hW
    ((betaRealize_span_eq U hU hs).trans hsW.symm) fun k hk => ?_
  rw [betaRealize_coframe, betaRealize_rotate_coframe]
  exact hprod k (by rw [betaRealize_span_eq U hU hs] at hk; omega)

/-- **The shape-and-whole clause of `lem:ordinary-live-cap` from the window series.**  If the right
and reflected series of a window head have the coefficients of the two coframes of `U` and their
product is `S` through degree `w`, and `S` is the paired product of the source mark `Wd` through
degree `w`, then the realization of `U` is a connected skew diagram of span `w` with
`cellSchur = cellSchur Wd`. -/
theorem window_shape_and_whole {m w : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected)
    (hs : SkewCoframeRigidity.Coframe.span U = w) (Wd : Diagram) (hW : IsConnectedSkew Wd)
    (hsW : span Wd = w)
    (Rs L S : PowerSeries (markedCapLowerField w))
    (hR : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i.val Rs) = (physicalCoframe U).coeff i.val)
    (hL : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i.val L) = (physicalCoframe U.rotation).coeff i.val)
    (hprod : PowerSeries.trunc (w + 1) (Rs * L) = PowerSeries.trunc (w + 1) S)
    (hS0 : ∀ k ≤ w, algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff k S) = (cellPhysicalCoframe Wd * cellPhysicalCoframe (rotate Wd)).coeff k) :
    IsConnectedSkew (betaRealize U hU) ∧ SkewGluing.span (betaRealize U hU) = w ∧
      cellSchur (betaRealize U hU) = cellSchur Wd :=
  ⟨betaRealize_connected U hU, betaRealize_span_eq U hU hs,
    window_whole_eq U hU hs Wd hW hsW fun k hk =>
      (window_paired_product U Rs L S hR hL hprod k hk).symm.trans (hS0 k hk)⟩

/-- The number of rows of the profile of the realization of a board is its rank. -/
theorem betaRealize_rank {m : ℕ} (U : BetaDiagram (m + 1)) (hU : U.Connected) :
    (cellProfile (betaRealize U hU)).1 = m := by
  unfold betaRealize
  rw [SkewGluing.cellProfile_cells]

/-- **Equal ranks of Schur-equal window heads.**  Two connected boards whose realizations have the
Schur function of one connected diagram `Wd` have the same rank `m`, and it is the number of rows of
the profile of `Wd`.  The row count is an invariant of the Schur function of a connected diagram. -/
theorem window_rank_eq {m₀ m₁ : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (h₀ : U₀.Connected) (h₁ : U₁.Connected) (Wd : Diagram) (hW : IsConnectedSkew Wd)
    (hs₀ : cellSchur (betaRealize U₀ h₀) = cellSchur Wd)
    (hs₁ : cellSchur (betaRealize U₁ h₁) = cellSchur Wd) :
    m₀ = (cellProfile Wd).1 ∧ m₁ = (cellProfile Wd).1 := by
  constructor
  · rw [← betaRealize_rank U₀ h₀]
    exact cellProfile_fst_eq_of_cellSchur_eq (betaRealize_connected U₀ h₀) hW hs₀
  · rw [← betaRealize_rank U₁ h₁]
    exact cellProfile_fst_eq_of_cellSchur_eq (betaRealize_connected U₁ h₁) hW hs₁

/-- **All heads of one direction share one shape.**  Two window boards whose right series both
agree with the same cap gauge `g` through degree `w` have realizations with the same profile. -/
theorem window_shape_eq_of_gauge {w m₀ m₁ : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (h₀ : U₀.Connected) (h₁ : U₁.Connected)
    (hs₀ : SkewCoframeRigidity.Coframe.span U₀ = w) (hs₁ : SkewCoframeRigidity.Coframe.span U₁ = w)
    (g Rs₀ Rs₁ : PowerSeries (markedCapLowerField w))
    (hR₀ : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i.val Rs₀) = (physicalCoframe U₀).coeff i.val)
    (hR₁ : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i.val Rs₁) = (physicalCoframe U₁).coeff i.val)
    (hg₀ : PowerSeries.trunc (w + 1) g = PowerSeries.trunc (w + 1) Rs₀)
    (hg₁ : PowerSeries.trunc (w + 1) g = PowerSeries.trunc (w + 1) Rs₁) :
    cellProfile (betaRealize U₀ h₀) = cellProfile (betaRealize U₁ h₁) := by
  refine window_shape_eq U₀ U₁ h₀ h₁ hs₀ hs₁ fun k hk => ?_
  have e : ∀ Rs : PowerSeries (markedCapLowerField w),
      PowerSeries.trunc (w + 1) g = PowerSeries.trunc (w + 1) Rs →
      PowerSeries.coeff k g = PowerSeries.coeff k Rs := fun Rs h => by
    have := congrArg (fun p : Polynomial (markedCapLowerField w) => p.coeff k) h
    simpa [PowerSeries.coeff_trunc, show k < w + 1 by omega] using this
  rw [← hR₀ ⟨k, by omega⟩, ← hR₁ ⟨k, by omega⟩, ← e Rs₀ hg₀, ← e Rs₁ hg₁]

/-- **The turned head is the half-turn of the forward head.**  If the right series of the turned
window agrees through degree `w` with the reflected series of the forward window, the
realization of the turned board has the profile of the half-turn board. -/
theorem window_turned_shape_eq {w m₀ m₁ : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (h₀ : U₀.Connected) (h₁ : U₁.Connected)
    (hs₀ : SkewCoframeRigidity.Coframe.span U₀ = w) (hs₁ : SkewCoframeRigidity.Coframe.span U₁ = w)
    (Rs₁ L₀ : PowerSeries (markedCapLowerField w))
    (hR₁ : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i.val Rs₁) = (physicalCoframe U₁).coeff i.val)
    (hL₀ : ∀ i : Fin (w + 1), algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff i.val L₀) = (physicalCoframe U₀.rotation).coeff i.val)
    (hrefl : PowerSeries.trunc (w + 1) Rs₁ = PowerSeries.trunc (w + 1) L₀) :
    cellProfile (betaRealize U₁ h₁) = cellProfile (betaRealize U₀.rotation h₀.rotation) := by
  refine window_shape_eq U₁ U₀.rotation h₁ h₀.rotation hs₁
    ((SkewCoframeRigidity.Coframe.span_rotation U₀).trans hs₀) fun k hk => ?_
  have e := congrArg (fun p : Polynomial (markedCapLowerField w) => p.coeff k) hrefl
  simp only [PowerSeries.coeff_trunc, show k < w + 1 by omega, if_true] at e
  rw [← hR₁ ⟨k, by omega⟩, ← hL₀ ⟨k, by omega⟩, e]

theorem trunc_mul_congr {L : Type*} [Field L] {n : ℕ} (a : PowerSeries L) {b c : PowerSeries L}
    (h : PowerSeries.trunc n b = PowerSeries.trunc n c) :
    PowerSeries.trunc n (a * b) = PowerSeries.trunc n (a * c) := by
  rw [← PowerSeries.trunc_mul_trunc, h, PowerSeries.trunc_mul_trunc]

/-- **The turned right series from the paired cap product.**  If the paired cap product of the two
readings is the source product `S`, the turned gauge is `trunc`-equal to the turned right series,
and the forward input series `q₀` agrees with `S` through degree `w`, then the turned right series
agrees with the reflected series `q₀ · g_f⁻¹` of the forward window. -/
theorem turned_refl_of_gprod {L : Type*} [Field L] {n : ℕ} (gf : (PowerSeries L)ˣ)
    (gt Rs₁ q₀ S : PowerSeries L)
    (hgprod : PowerSeries.trunc n ((gf : PowerSeries L) * gt) = PowerSeries.trunc n S)
    (hgt : PowerSeries.trunc n gt = PowerSeries.trunc n Rs₁)
    (hq : PowerSeries.trunc n q₀ = PowerSeries.trunc n S) :
    PowerSeries.trunc n Rs₁ = PowerSeries.trunc n (q₀ * (↑gf⁻¹ : PowerSeries L)) := by
  have h1 : PowerSeries.trunc n gt =
      PowerSeries.trunc n ((↑gf⁻¹ : PowerSeries L) * ((gf : PowerSeries L) * gt)) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have h2 := trunc_mul_congr (n := n) (↑gf⁻¹ : PowerSeries L) hgprod
  have h3 := trunc_mul_congr (n := n) (↑gf⁻¹ : PowerSeries L) hq
  rw [mul_comm q₀]
  exact hgt.symm.trans (h1.trans (h2.trans h3.symm))

end SkewRestorationBash
