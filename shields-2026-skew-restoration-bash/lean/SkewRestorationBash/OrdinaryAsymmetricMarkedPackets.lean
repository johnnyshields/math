/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedSecondPole
import SkewRestorationBash.OrdinaryConnectedHeadResidues
import SkewRestorationBash.OrdinaryZeroPencil

/-!
# The original ordinary marked pair in its actual cap frames

The physical pair is transported from all four original cut windows. At a
singly live pair the actual known head can be subtracted in that field; the
remaining board fixes the actual native gap scalar. A doubled connected
zero pole uses that same gap, not a second live cap assumption.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewCofactorIndependence (BetaDiagram)
open SkewAreaInduction (PhysicalCoframeField)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "Mat" K => Matrix Seat Seat K

/-- The four original marked windows in the physical rational field. Each
is in its own actual first cap gauge. The complete physical equality follows
from the intact original whole equality, not from their corner observations. -/
theorem ordinary_original_physical_marked_pair {F H : Diagram} {N M p j : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w)
    (hw : 0 < w) (hp : w < p) (hj : 0 < j) (hjM : j < M)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (F₀ : OneTailActualCap F w) (F₁ : OneTailActualCap (rotate F) w)
    (H₀ : OneTailActualCap H w) (H₁ : OneTailActualCap (rotate H) w) (α : Low) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    ∃ P₀ P₁ Q₀ Q₁ : Mat Kphys,
      P₀.map positiveRawEmbedding = oneTailBand (h false) p w j ∧
      P₁.map positiveRawEmbedding = oneTailBand (h true) p w j ∧
      Q₀.map positiveRawEmbedding = oneTailBand (f false) p w j ∧
      Q₁.map positiveRawEmbedding = oneTailBand (f true) p w j ∧
      P₀ + P₁ = Q₀ + Q₁ ∧
      Nonempty (SecondPoleHeadObservation (w := w) α
        (liveCapGaugeResidue α H₀.lowerInverse H₀.no_zero) (oneTailBand (h false) p w j) P₀) ∧
      Nonempty (SecondPoleHeadObservation (w := w) α
        (liveCapGaugeResidue α H₁.lowerInverse H₁.no_zero) (oneTailBand (h true) p w j) P₁) ∧
      Nonempty (SecondPoleHeadObservation (w := w) α
        (liveCapGaugeResidue α F₀.lowerInverse F₀.no_zero) (oneTailBand (f false) p w j) Q₀) ∧
      Nonempty (SecondPoleHeadObservation (w := w) α
        (liveCapGaugeResidue α F₁.lowerInverse F₁.no_zero) (oneTailBand (f true) p w j) Q₁) := by
  intro f h
  obtain ⟨P₀, hm₀, ho₀⟩ := ordinary_second_pole_actual_window (h false)
    hN hw hp cH hj hjM H₀ α
  obtain ⟨P₁, hm₁, ho₁⟩ := ordinary_second_pole_actual_window (h true)
    hN hw hp cHr hj hjM H₁ α
  obtain ⟨Q₀, hs₀, hf₀⟩ := ordinary_second_pole_actual_window (f false)
    hN hw hp cF hj hjM F₀ α
  obtain ⟨Q₁, hs₁, hf₁⟩ := ordinary_second_pole_actual_window (f true)
    hN hw hp cFr hj hjM F₁ α
  have he : P₀.map positiveRawEmbedding + P₁.map positiveRawEmbedding =
      Q₀.map positiveRawEmbedding + Q₁.map positiveRawEmbedding := by
    rw [hm₀, hm₁, hs₀, hs₁]
    exact ordinary_one_tail_original_band_pair hF hH hWhole hNF hNH hN hp hjM
  refine ⟨P₀, P₁, Q₀, Q₁, hm₀, hm₁, hs₀, hs₁, ?_, ho₀, ho₁, hf₀, hf₁⟩
  apply Matrix.ext
  intro i k
  apply positiveRawEmbedding.injective
  have hij := congrArg (fun A : Mat CohField => A i k) he
  simpa only [Matrix.add_apply, Matrix.map_apply, map_add] using hij

private theorem zero_sum_of_common_gap {K : Type*} [AddCommGroup K]
    {F₀ F₁ ZF₀ ZF₁ V₀ V₁ Z₀ Z₁ Δ : K}
    (hRef : F₀ + F₁ = V₀ + V₁) (hgF₀ : F₀ - ZF₀ = Δ) (hgF₁ : F₁ - ZF₁ = Δ)
    (hg₀ : V₀ - Z₀ = Δ) (hg₁ : V₁ - Z₁ = Δ) : ZF₀ + ZF₁ = Z₀ + Z₁ := by
  have hF : ZF₀ + ZF₁ = (F₀ + F₁) - (Δ + Δ) := calc
    _ = (F₀ + F₁) - ((F₀ - ZF₀) + (F₁ - ZF₁)) := by abel
    _ = _ := congrArg (fun A => (F₀ + F₁) - A) (congrArg₂ (· + ·) hgF₀ hgF₁)
  have hV : Z₀ + Z₁ = (V₀ + V₁) - (Δ + Δ) := calc
    _ = (V₀ + V₁) - ((V₀ - Z₀) + (V₁ - Z₁)) := by abel
    _ = _ := congrArg (fun A => (V₀ + V₁) - A) (congrArg₂ (· + ·) hg₀ hg₁)
  rw [hF, hV, hRef]

section Pencil

variable {K : Type*} [Field K]

/-- At the original singly live pair, subtract the actual known live board
in the calibrated frame. The pencil returns the other complete literal list
and, by reading its own corner, identifies the actual source and candidate
gap scalars. Neither scalar is replaced by a nonspanning formula. -/
theorem ordinary_singly_live_marked_packet {raw rawOpp : Mat K}
    (Z V L : OrdinaryGapBoard raw) (Vo Lo : OrdinaryGapBoard rawOpp)
    (G Go : (Mat K)ˣ) (S : Mat K) (B : PowerSeries K) (hB : PowerSeries.constantCoeff B = 1)
    (cF cU : K) (hF : cF ≠ 0) (hU : cU ≠ 0)
    (hgap : normalizedInverse G V.physicalInverse - normalizedInverse G Z.physicalInverse =
      cU • coframeTensor w 1 B)
    (hSource : S = (normalizedInverse Go Vo.physicalInverse +
      normalizedInverse G V.physicalInverse) - cF • coframeTensor w 1 B)
    (hPair : S = normalizedInverse Go Lo.physicalInverse + normalizedInverse G L.physicalInverse)
    (hLiveRows : Lo.rows = Vo.rows) (hLiveCols : Lo.cols = Vo.cols) :
    L.rows = Z.rows ∧ L.cols = Z.cols ∧ cF = cU ∧
      normalizedInverse G L.physicalInverse = normalizedInverse G Z.physicalInverse ∧
      S = normalizedInverse Go Vo.physicalInverse + normalizedInverse G Z.physicalInverse := by
  have hLive := normalized_inverse_eq_of_board_flags Lo Vo Go hLiveRows hLiveCols
  rw [hLive] at hPair
  obtain ⟨hRow, hCol⟩ := ordinary_zero_head_of_asymmetric_pair Z V L Vo G Go S B hB
    cF cU hF hU hgap hSource hPair
  have hZ := normalized_inverse_eq_of_board_flags L Z G hRow hCol
  have hS : S = normalizedInverse Go Vo.physicalInverse + normalizedInverse G Z.physicalInverse := by
    rwa [hZ] at hPair
  let T := coframeTensor w (1 : PowerSeries K) B
  let A := normalizedInverse Go Vo.physicalInverse + normalizedInverse G V.physicalInverse
  have hSU : S = A - cU • T := by
    change S = A - cU • coframeTensor w 1 B
    rw [hS, ← hgap]
    dsimp only [A]
    abel
  have he : A - cF • T = A - cU • T := hSource.symm.trans hSU
  have hScale : cF • T = cU • T := by
    simpa only [sub_sub_cancel] using congrArg (fun X : Mat K => A - X) he
  have hTop : T 0 (Fin.last w) = 1 := by
    simp only [T, coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.val_zero,
      Fin.rev_last, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, hB, mul_one]
  have hSame : cF = cU := by
    simpa only [Matrix.smul_apply, smul_eq_mul, hTop, mul_one] using
      congrArg (fun X : Mat K => X 0 (Fin.last w)) hScale
  exact ⟨hRow, hCol, hSame, hZ, hS⟩

end Pencil

/-- After the singly live packet has fixed the common actual gap, the
original double-zero sum is the candidate zero-reference sum. A spanning
zero pole returns both complete atlas diagrams without assuming an
intrinsic product on either mate. Genuinely nonspanning double-zero pairs
are not asserted by this theorem. -/
theorem ordinary_original_spanning_zero_packet {r₀ r₁ s₀ s₁ : ℕ}
    {D₀ : BetaDiagram (r₀ + 1)} {D₁ : BetaDiagram (r₁ + 1)}
    {E₀ : BetaDiagram (s₀ + 1)} {E₁ : BetaDiagram (s₁ + 1)} {α : Low}
    {g₀ g₁ : (PowerSeries Low)ˣ} (hg₀ : PowerSeries.constantCoeff (g₀ : PowerSeries Low) = 1)
    (hg₁ : PowerSeries.constantCoeff (g₁ : PowerSeries Low) = 1)
    {A₀ A₁ F₀ F₁ ZF₀ ZF₁ Z₀ Z₁ V₀ V₁ Δ : Mat Kphys}
    (P₀ : ConnectedMarkedPole (w := w) D₀ g₀ α A₀) (P₁ : ConnectedMarkedPole (w := w) D₁ g₁ α A₁)
    (Q₀ : ConnectedMarkedPole (w := w) E₀ g₀ α Z₀) (Q₁ : ConnectedMarkedPole (w := w) E₁ g₁ α Z₁)
    (hPair : A₀ + A₁ = ZF₀ + ZF₁) (hRef : F₀ + F₁ = V₀ + V₁)
    (hgF₀ : F₀ - ZF₀ = Δ) (hgF₁ : F₁ - ZF₁ = Δ) (hgV₀ : V₀ - Z₀ = Δ) (hgV₁ : V₁ - Z₁ = Δ)
    (h₀ : HasClearedLiveMatrix (markedCapRawEval w) α V₀ 0)
    (h₁ : HasClearedLiveMatrix (markedCapRawEval w) α V₁ 0) (hw : 0 < w) :
    (r₀ = s₀ ∧ HEq D₀ E₀) ∧ (r₁ = s₁ ∧ HEq D₁ E₁) := by
  have hZ := zero_sum_of_common_gap hRef hgF₀ hgF₁ hgV₀ hgV₁
  exact ordinary_spanning_zero_heads_of_original_gap hg₀ hg₁ P₀ P₁ Q₀ Q₁ (hPair.trans hZ)
    (hgV₀.trans hgV₁.symm) h₀ h₁ hw

end SkewRestorationBash
