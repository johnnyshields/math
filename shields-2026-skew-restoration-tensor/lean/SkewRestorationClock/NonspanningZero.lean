/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/NonspanningZero.lean (dependency closure of the cell admission)
import SkewRestorationClock.OrdinaryPinch
import SkewRibbonPeriod.Aligned.Lift.Lists
import SkewRibbonPeriod.Empty.SeamWords

/-!
# The cut of a nonspanning ordinary zero choice

The two genuine ordinary tails delete internal flags of a connected
mark. The deleted lists retain both extrema. If their prefix charge were positive across the span,
the connected profile realization would give a single actual connected diagram with exactly those
lists. Thus a nonspanning zero choice has an internal square cut, and its location is constrained by
the two literal deletions. The mate comparison still uses the inclusive original product receipt.
-/

namespace SkewRestorationClock

open SkewGluing
open SkewRibbonPeriod.Response (flagI flagC mem_flagI mem_flagC)

/-- The native zero lists are the full lists of a connected diagram spanning the mark interval.
With both extreme flags retained, a spanning component accounts for the full lists. -/
def OrdinaryZeroSpans (W : Diagram) (s t : ℤ) : Prop :=
  ∃ Z : Diagram, IsConnectedSkew Z ∧ span Z = span W ∧
    ordinaryFullRows Z = (ordinaryFullRows W).erase s ∧
    ordinaryFullCols Z = (ordinaryFullCols W).erase t

private theorem betaX_eq_ordinaryFullRows {Z : Diagram} (hZ : IsConnectedSkew Z) :
    SkewRibbonPeriod.betaX Z = ordinaryFullRows Z := by
  ext i
  simp only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hZ, ordinaryFullRows,
    Finset.mem_insert, mem_flagI]

private theorem betaY_eq_ordinaryFullCols {Z : Diagram} (hZ : IsConnectedSkew Z) :
    SkewRibbonPeriod.betaY Z = ordinaryFullCols Z := by
  ext i
  simp only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hZ, ordinaryFullCols,
    Finset.mem_insert, mem_flagC]

private theorem ordinary_zero_spans_of_positive_height {W : Diagram}
    (hW : IsConnectedSkew W) {s t : ℤ} (hs : s ∈ flagI W) (ht : t ∈ flagC W)
    (hp : ∀ k : ℤ, 0 ≤ k → k < span W →
      0 < SkewRibbonPeriod.height ((ordinaryFullRows W).erase s)
        ((ordinaryFullCols W).erase t) k) : OrdinaryZeroSpans W s t := by
  let X := (ordinaryFullRows W).erase s
  let Y := (ordinaryFullCols W).erase t
  have hs' : s ∈ ordinaryFullRows W := Finset.mem_insert_of_mem hs
  have ht' : t ∈ ordinaryFullCols W := Finset.mem_insert_of_mem ht
  have hsq : X.card = Y.card := by
    dsimp only [X, Y]
    rw [Finset.card_erase_of_mem hs', Finset.card_erase_of_mem ht',
      ← betaX_eq_ordinaryFullRows hW, ← betaY_eq_ordinaryFullCols hW,
      SkewRibbonPeriod.betaX, SkewRibbonPeriod.betaY,
      Finset.card_image_of_injective _ (cellProfile W).2.xi_strictAnti.injective,
      Finset.card_image_of_injective _ (cellProfile W).2.zeta_strictAnti.injective]
  have hw : (span W : ℤ) ∈ X :=
    Finset.mem_erase.mpr ⟨ne_of_gt (mem_flagI.mp hs).2.1, Finset.mem_insert_self _ _⟩
  have h0 : 0 ∈ Y :=
    Finset.mem_erase.mpr ⟨by have := (mem_flagC.mp ht).1; omega, Finset.mem_insert_self _ _⟩
  have hRows : ∀ x ∈ X, 0 < x ∧ x ≤ span W := by
    intro x hx
    have hmem : x ∈ ordinaryFullRows W := Finset.mem_of_mem_erase hx
    rcases Finset.mem_insert.mp hmem with rfl | hx'
    · have := span_pos hW
      omega
    · obtain ⟨h1, h2, _⟩ := mem_flagI.mp hx'
      omega
  have hCols : ∀ y ∈ Y, 0 ≤ y := by
    intro y hy
    have hmem : y ∈ ordinaryFullCols W := Finset.mem_of_mem_erase hy
    rcases Finset.mem_insert.mp hmem with rfl | hy'
    · exact le_rfl
    · have := (mem_flagC.mp hy').1
      omega
  have hcard := Finset.card_pos.mpr ⟨_, hw⟩
  have hX : X.card = (X.card - 1) + 1 := by omega
  have hY := hsq.symm.trans hX
  obtain ⟨P, hPX, hPY, htop⟩ := SkewRibbonPeriod.exists_profile_of_height hX hY h0 hCols
    (fun x hx ↦ (hRows x hx).1) hw (fun x hx ↦ (hRows x hx).2) hp
  have hZ := P.isConnectedSkew_cells
  refine ⟨P.cells, hZ, ?_, ?_, ?_⟩
  · exact_mod_cast P.span_cells.trans htop
  · rw [← betaX_eq_ordinaryFullRows hZ, SkewRibbonPeriod.betaX_cells]
    exact hPX
  · rw [← betaY_eq_ordinaryFullCols hZ, SkewRibbonPeriod.betaY_cells]
    exact hPY

/-- Nonspanning of the actual ordinary zero choice produces a genuine internal zero-charge cut.
Its location is between the deleted column and row, and the full mark has height one there. -/
theorem ordinary_nonspanning_zero_cut {W : Diagram} (hW : IsConnectedSkew W) {s t : ℤ}
    (hs : s ∈ flagI W) (ht : t ∈ flagC W) (hnon : ¬ OrdinaryZeroSpans W s t) :
    ∃ k : ℤ, 0 ≤ k ∧ k < span W ∧ t ≤ k ∧ k < s ∧
      SkewGluing.height W (minContent W + k) = 1 ∧
      SkewRibbonPeriod.height ((ordinaryFullRows W).erase s)
        ((ordinaryFullCols W).erase t) k = 0 := by
  have hs' : s ∈ ordinaryFullRows W := Finset.mem_insert_of_mem hs
  have ht' : t ∈ ordinaryFullCols W := Finset.mem_insert_of_mem ht
  have hz : ∃ k : ℤ, 0 ≤ k ∧ k < span W ∧
      SkewRibbonPeriod.height ((ordinaryFullRows W).erase s)
        ((ordinaryFullCols W).erase t) k = 0 := by
    by_contra h
    apply hnon
    apply ordinary_zero_spans_of_positive_height hW hs ht
    intro k hk0 hkw
    have hge : 0 ≤ SkewRibbonPeriod.height ((ordinaryFullRows W).erase s)
        ((ordinaryFullCols W).erase t) k := by
      have := ordinary_flag_height_pos hW hk0 hkw
      rw [ordinary_deleted_height hs' ht']
      split_ifs <;> omega
    exact lt_of_le_of_ne hge (fun he ↦ h ⟨k, hk0, hkw, he.symm⟩)
  obtain ⟨k, hk0, hkw, hkz⟩ := hz
  obtain ⟨htk, hks, hh⟩ := ordinary_zero_cut hW hs' ht' hk0 hkw hkz
  rw [ordinary_flag_height_eq hW hk0 hkw] at hh
  exact ⟨k, hk0, hkw, htk, hks, hh, hkz⟩

open Polynomial

/-- The source pinch and the mate's quadratic vanishing follow from the nonspanning native zero
choice and the inclusive affine coframe comparison, with no live observation. -/
theorem ordinary_nonspanning_zero_pinch_quadratic {K : Type*} [Field K] {W : Diagram}
    (hW : IsConnectedSkew W) {s t : ℤ}
    (hs : s ∈ flagI W) (ht : t ∈ flagC W) (hnon : ¬ OrdinaryZeroSpans W s t)
    (raw : ℤ → K) (hneg : ∀ d < 0, raw d = 0)
    (lo : Matrix ((ordinaryFullCols W).erase 0) ((ordinaryFullRows W).erase s) K)
    (hi : Matrix ((ordinaryFullCols W).erase t) ((ordinaryFullRows W).erase (span W : ℤ)) K)
    (hlo : lo * ordinaryCapMatrix raw ((ordinaryFullRows W).erase s)
      ((ordinaryFullCols W).erase 0) = 1)
    (hhi : hi * ordinaryCapMatrix raw ((ordinaryFullRows W).erase (span W : ℤ))
      ((ordinaryFullCols W).erase t) = 1)
    (α : K) {Rl Rh Sl el Sh eh : Polynomial K}
    (hprod : ∀ n ≤ span W,
      (ordinaryRawCoframe α Rl (ordinaryTerminalSlope lo (span W)) *
        ordinaryRawCoframe α Rh (ordinaryReflectedSlope hi (span W))).coeff n =
      (ordinaryRawCoframe α Sl el * ordinaryRawCoframe α Sh eh).coeff n) :
    ∀ n ≤ span W,
      ((ordinaryRawCoframe α Rl (ordinaryTerminalSlope lo (span W)) *
        ordinaryRawCoframe α Rh (ordinaryReflectedSlope hi (span W))).coeff n).coeff 2 = 0 ∧
      ((ordinaryRawCoframe α Sl el * ordinaryRawCoframe α Sh eh).coeff n).coeff 2 = 0 := by
  obtain ⟨k, hk0, hkw, _, _, _, hz⟩ := ordinary_nonspanning_zero_cut hW hs ht hnon
  exact ordinary_zero_pinch_quadratic hW (Finset.mem_insert_of_mem hs) (Finset.mem_insert_of_mem ht)
    hk0 hkw hz raw hneg lo hi hlo hhi α hprod

end SkewRestorationClock
