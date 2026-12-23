/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewRestorationBash.OrdinaryBalancedPrivateResidues
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary

/-!
# A placed copy reflects under the half-turn

A complete placed private copy of `π` at the positions `i, …, j` of a connected whole `F` of span
`N + 1` is a complete placed private copy at the positions `N + 1 - j, …, N + 1 - i` of the
half-turn of `F`: the half-turn exchanges the row and column words at complementary positions and
reverses the height.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The height of the half-turn at the complementary position. -/
theorem hwd_rotate_complement {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} (hk : 0 ≤ k)
    (hkS : k < (span S : ℤ)) :
    hwd (rotate S) k = hwd S ((span S : ℤ) - 1 - k) := by
  rw [hwd_eq_height (isConnectedSkew_rotate hS) (k := k) hk
      (by simpa only [span_rotate] using hkS),
    SkewRibbonPeriod.height_rotate_at hS,
    hwd_eq_height hS (k := (span S : ℤ) - 1 - k) (by omega) (by omega)]

/-- **A placed copy reflects.** -/
theorem placed_private_rotate {N : ℕ} (R R' : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    (hrot : R'.diagram = rotate R.diagram) (π : Lambda) {i j : Fin (N + 1)} (hi0 : 0 < i.val)
    (i' j' : Fin (N + 1)) (hi' : i'.val + j.val = N + 1) (hj' : j'.val + i.val = N + 1)
    (hpl : OrdinaryPlacedPrivatePrime R i j π) :
    OrdinaryPlacedPrivatePrime R' i' j' π := by
  obtain ⟨U, hU, hπ, hj, cL, cR, hWords⟩ := hpl
  have hspan : (span R.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) := by
    rw [SkewRibbonPeriod.span_eq_xi_zero hR]; exact R.top
  have hspanN : span R.diagram = N + 1 := by exact_mod_cast hspan
  have hR' : IsConnectedSkew R'.diagram := by rw [hrot]; exact isConnectedSkew_rotate hR
  have hspan' : span R'.diagram = N + 1 := by rw [hrot, span_rotate, hspanN]
  have hjN : j.val < N + 1 := j.isLt
  have hcut : ∀ L : ℕ, 0 < L → L ≤ N + 1 →
      (HasPhysicalSquareCutBefore R.diagram L ↔
        HasPhysicalSquareCutBefore R'.diagram (N + 2 - L)) := by
    intro L hL0 hL1
    obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
    have e2 : N + 2 - (M + 1) = (N - M) + 1 := by omega
    rw [e2, physical_square_cut_after_iff_word_height hR (by omega),
      physical_square_cut_after_iff_word_height hR' (by omega), hrot,
      hwd_rotate_complement hR (by omega) (by omega)]
    have f2 : (((N - M : ℕ)) : ℤ) = (N : ℤ) - M := by omega
    rw [f2, hspan]
    have : (((N + 1 : ℕ) : ℤ)) - 1 - ((N : ℤ) - M) = (M : ℤ) := by push_cast; ring
    rw [this]
  refine ⟨rotate U, isConnectedSkew_rotate hU, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cellSchur_rotate]; exact hπ
  · rw [span_rotate]; omega
  · have := (hcut (j.val + 1) (by omega) (by omega)).mp cR
    have e : N + 2 - (j.val + 1) = i'.val := by omega
    rw [e] at this
    exact this
  · have := (hcut i.val hi0 (by omega)).mp cL
    have e : N + 2 - i.val = j'.val + 1 := by omega
    rw [e] at this
    exact this
  · intro k hk
    rw [span_rotate] at hk
    have hk' := hWords (span U - k) (by omega)
    have hsU : (span U : ℤ) = (j.val : ℤ) - i.val := by omega
    have hz1 : ((i'.val + k : ℕ) : ℤ) ≤ (span R'.diagram : ℤ) := by
      have : i'.val + k ≤ j'.val := by omega
      omega
    rw [hrot] at hz1 ⊢
    have hspanR : (span R.diagram : ℤ) = N + 1 := by exact_mod_cast hspanN
    rw [Xw_rotate_eq hR (by positivity) (by rw [hspanN] at *; omega),
      Yw_rotate_eq hR (by positivity) (by rw [hspanN] at *; omega),
      Xw_rotate_eq hU (by positivity) (by omega),
      Yw_rotate_eq hU (by positivity) (by omega)]
    have p1 : (span R.diagram : ℤ) - ((i'.val + k : ℕ) : ℤ) = ((i.val + (span U - k) : ℕ) : ℤ) := by
      push_cast
      have : k ≤ span U := by omega
      rw [Nat.cast_sub this] at *
      omega
    rw [p1]
    have q1 : (span U : ℤ) - (k : ℤ) = ((span U - k : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega)]
    rw [q1]
    exact ⟨hk'.2, hk'.1⟩

end SkewRestorationBash
