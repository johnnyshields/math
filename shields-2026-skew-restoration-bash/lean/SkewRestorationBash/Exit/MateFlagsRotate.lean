/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MateXYMinorFacts
import SkewRestorationBash.Exit.MateShapeRotate

/-!
# The closed flags of a shape and of the realization of the rotated board

The beta lists of the half-turn of a realization are those of the realization of the rotated
board, and so an omission fact against the latter holds against the former.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod
open SkewCofactorIndependence (BetaDiagram)

variable {w : ℕ}

theorem betaX_rotate_realize {m₀ m₁ : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (hU₀ : U₀.Connected) (hU₁ : U₁.Connected) (hUs : SkewCoframeRigidity.Coframe.span U₀ = w)
    (hprof : cellProfile (betaRealize U₁ hU₁) = cellProfile (betaRealize U₀.rotation hU₀.rotation))
    (x : ℤ) :
    x ∈ betaX (rotate (betaRealize U₀ hU₀)) ↔ x ∈ betaX (betaRealize U₁ hU₁) := by
  have hw := hw_of_span U₀ hUs
  rw [mem_betaX_rotate (betaRealize_connected U₀ hU₀), betaRealize_span, hUs,
    betaRealize_mem_betaY]
  have e : betaX (betaRealize U₁ hU₁) = betaX (betaRealize U₀.rotation hU₀.rotation) := by
    unfold betaX; rw [hprof]
  rw [e, betaRealize_mem_betaX]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [SkewCofactorIndependence.BetaDiagram.rotation_row,
      SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev]
    have e : U₀.largestLabel = U₀.row 0 - U₀.col (Fin.last m₀) := rfl
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [SkewCofactorIndependence.BetaDiagram.rotation_row,
      SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev] at hi
    have e : U₀.largestLabel = U₀.row 0 - U₀.col (Fin.last m₀) := rfl
    omega

theorem betaY_rotate_realize {m₀ m₁ : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (hU₀ : U₀.Connected) (hU₁ : U₁.Connected) (hUs : SkewCoframeRigidity.Coframe.span U₀ = w)
    (hprof : cellProfile (betaRealize U₁ hU₁) = cellProfile (betaRealize U₀.rotation hU₀.rotation))
    (y : ℤ) :
    y ∈ betaY (rotate (betaRealize U₀ hU₀)) ↔ y ∈ betaY (betaRealize U₁ hU₁) := by
  have hw := hw_of_span U₀ hUs
  rw [mem_betaY_rotate (betaRealize_connected U₀ hU₀), betaRealize_span, hUs,
    betaRealize_mem_betaX]
  have e : betaY (betaRealize U₁ hU₁) = betaY (betaRealize U₀.rotation hU₀.rotation) := by
    unfold betaY; rw [hprof]
  rw [e, betaRealize_mem_betaY]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [SkewCofactorIndependence.BetaDiagram.rotation_row,
      SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev]
    have e : U₀.largestLabel = U₀.row 0 - U₀.col (Fin.last m₀) := rfl
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [SkewCofactorIndependence.BetaDiagram.rotation_row,
      SkewCofactorIndependence.BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_rev] at hi
    have e : U₀.largestLabel = U₀.row 0 - U₀.col (Fin.last m₀) := rfl
    omega


/-- An omission against the closed flags of the realization of a board is one against those of the
half-turn of the realization of the rotated board. -/
theorem omitsRow_rotate_realize {m₀ m₁ : ℕ} (U₀ : BetaDiagram (m₀ + 1)) (U₁ : BetaDiagram (m₁ + 1))
    (hU₀ : U₀.Connected) (hU₁ : U₁.Connected) (hUs : SkewCoframeRigidity.Coframe.span U₀ = w)
    (hprof : cellProfile (betaRealize U₁ hU₁) = cellProfile (betaRealize U₀.rotation hU₀.rotation))
    (hsp₁ : span (betaRealize U₁ hU₁) = w)
    (hsp₀' : span (rotate (betaRealize U₀ hU₀)) = w)
    {C : OrdinaryGapBoard (rawBeforePole w)} {s : Fin (w + 1)}
    (h : (OneTailClosedFlags.ofSpan (betaRealize U₁ hU₁) (betaRealize_connected U₁ hU₁)
      hsp₁).OmitsRow C s) :
    (OneTailClosedFlags.ofSpan (rotate (betaRealize U₀ hU₀))
      (isConnectedSkew_rotate (betaRealize_connected U₀ hU₀)) hsp₀').OmitsRow C s := by
  have hr : (OneTailClosedFlags.ofSpan (rotate (betaRealize U₀ hU₀))
      (isConnectedSkew_rotate (betaRealize_connected U₀ hU₀)) hsp₀').rows =
      (OneTailClosedFlags.ofSpan (betaRealize U₁ hU₁) (betaRealize_connected U₁ hU₁) hsp₁).rows := by
    ext i
    simp only [OneTailClosedFlags.ofSpan, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [betaX_rotate_realize U₀ U₁ hU₀ hU₁ hUs hprof]
  have hc : (OneTailClosedFlags.ofSpan (rotate (betaRealize U₀ hU₀))
      (isConnectedSkew_rotate (betaRealize_connected U₀ hU₀)) hsp₀').cols =
      (OneTailClosedFlags.ofSpan (betaRealize U₁ hU₁) (betaRealize_connected U₁ hU₁) hsp₁).cols := by
    ext i
    simp only [OneTailClosedFlags.ofSpan, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [betaY_rotate_realize U₀ U₁ hU₀ hU₁ hUs hprof]
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [hr]; exact h1, by rw [hr]; exact h2, by rw [hc]; exact h3⟩

end SkewRestorationBash
