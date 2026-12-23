/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedPrivateResidues
import SkewRestorationBash.CentralEndReturn
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary
import SkewRestorationBash.Exit.RibbonLiveWindowFlags
import SkewRestorationBash.Exit.StraightHeadReflection


/-!
# Rotation symmetry of placed primes

The square cuts of the half-turned diagram are the reflected square cuts of the diagram, and a
placed copy of a connected prime at the positive-start corner \((i,j)\) of a reading is a placed
copy of the same prime at the reflected corner \((N+1-j,\,N+1-i)\) of its half-turn.  The row
word of the half-turn is the reflected column word, and the Schur function of the half-turn of a
connected shape is unchanged.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos row_zero_eq rowPos_rotation_add colPos_rotation_add
  rowPos_lt_span)

/-- The span of the beta diagram of the profile of a connected diagram is the span of the
diagram. -/
theorem beta_span_eq {D : Diagram} (hD : IsConnectedSkew D) :
    SkewCoframeRigidity.Coframe.span (profileBetaDiagram (cellProfile D).2) = span D := by
  apply Int.ofNat_injective
  exact (row_zero_eq (profileBetaDiagram (cellProfile D).2) (cellProfile D).2.zeta_last).symm.trans
    (SkewRibbonPeriod.span_eq_xi_zero hD).symm

/-- **Square cuts of the half-turn.**  A square cut before \(L\) of the half-turned diagram is a
square cut before \(\operatorname{span}D-L+1\) of the diagram, for \(L\le\operatorname{span}D\). -/
theorem cut_rotate_iff {D : Diagram} (hD : IsConnectedSkew D) {L : ℕ} (hL : L ≤ span D) :
    HasPhysicalSquareCutBefore (rotate D) L ↔
      HasPhysicalSquareCutBefore D (span D - L + 1) := by
  have hS := beta_span_eq hD
  have hcp := cellProfile_rotate hD
  have hcr : (cellProfile (rotate D)).1 = (cellProfile D).1 := by rw [hcp]
  unfold HasPhysicalSquareCutBefore
  rw [hcp, profileBetaDiagram_rotate]
  show HasSquareCutBefore (rowPos (profileBetaDiagram (cellProfile D).2).rotation)
      (colPos (profileBetaDiagram (cellProfile D).2).rotation) L ↔
    HasSquareCutBefore (rowPos (profileBetaDiagram (cellProfile D).2))
      (colPos (profileBetaDiagram (cellProfile D).2)) (span D - L + 1)
  set B := profileBetaDiagram (cellProfile D).2 with hB
  have hr : ∀ i, rowPos B.rotation i + colPos B i.rev = span D := fun i =>
    (rowPos_rotation_add B i).trans hS
  have hc : ∀ i, colPos B.rotation i + rowPos B i.rev = span D := fun i =>
    (colPos_rotation_add B i).trans hS
  have hrl : ∀ i, rowPos B i < span D := fun i => by
    have := rowPos_lt_span B i; rw [hS] at this; exact this
  have hcl : ∀ i, colPos B i ≤ rowPos B i := fun i =>
    colPos_le_rowPos B (profileBetaDiagram_connected _) i
  constructor
  · intro h i
    have h1 := h i.rev
    have e1 := hr i.rev
    have e2 := hc i.rev
    rw [Fin.rev_rev] at e1 e2
    have := hcl i
    have := hrl i
    constructor <;> intro hh <;> omega
  · intro h i
    have h1 := h i.rev
    have e1 := hr i
    have e2 := hc i
    have := hcl i.rev
    have := hrl i.rev
    constructor <;> intro hh <;> omega

/-- **Rotation symmetry of placed primes.**  A placed copy of the prime at the positive-start
corner \((i,j)\) of a reading is a placed copy of the same prime at the reflected corner
\((N+1-j,\,N+1-i)\) of its half-turn. -/
theorem placedPrime_rotate {N : ℕ} (R R' : NoTailRead N) (hR' : R'.diagram = rotate R.diagram)
    (hc : IsConnectedSkew R.diagram) (hspan : span R.diagram = N + 1) (i j : Fin (N + 1))
    (π : Lambda) (hi : 0 < i.val) (hj0 : 0 < j.val) (h : OrdinaryPlacedPrivatePrime R i j π) :
    OrdinaryPlacedPrivatePrime R' ⟨N + 1 - j.val, by omega⟩ ⟨N + 1 - i.val, by omega⟩ π := by
  obtain ⟨U, hU, hπ, hj, c0, c1, hw⟩ := h
  have hjN := j.isLt
  refine ⟨rotate U, isConnectedSkew_rotate hU, by rw [cellSchur_rotate, hπ], ?_, ?_, ?_, ?_⟩
  · rw [span_rotate]; change N + 1 - i.val = N + 1 - j.val + span U; omega
  · rw [hR']
    change HasPhysicalSquareCutBefore (rotate R.diagram) (N + 1 - j.val)
    rw [cut_rotate_iff hc (by omega), hspan]
    have : N + 1 - (N + 1 - j.val) + 1 = j.val + 1 := by omega
    rw [this]; exact c1
  · rw [hR']
    change HasPhysicalSquareCutBefore (rotate R.diagram) (N + 1 - i.val + 1)
    rw [cut_rotate_iff hc (by omega), hspan]
    have : N + 1 - (N + 1 - i.val + 1) + 1 = i.val := by omega
    rw [this]; exact c0
  · intro k hk
    rw [span_rotate] at hk
    rw [hR']
    have hS : (span R.diagram : ℤ) = N + 1 := by exact_mod_cast hspan
    have hk' := hw (span U - k) (by omega)
    have e1 : ((N + 1 - j.val + k : ℕ) : ℤ) = (span R.diagram : ℤ) - ((i.val + (span U - k) : ℕ) : ℤ) := by
      have : j.val = i.val + span U := hj
      push_cast [Nat.cast_sub (show k ≤ span U from hk), Nat.cast_sub (show j.val ≤ N + 1 by omega)]
      omega
    have e2 : (k : ℤ) = (span U : ℤ) - ((span U - k : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hk]; ring
    have hsp : (span U : ℤ) - ((span U - k : ℕ) : ℤ) = (k : ℤ) := by
      push_cast [Nat.cast_sub hk]; ring
    have hkU : (k : ℤ) ≤ span U := by exact_mod_cast hk
    have hkU' : (0 : ℤ) ≤ (span U : ℤ) - k := by omega
    have hSU : span U ≤ N + 1 := by omega
    have hA : ((N + 1 - j.val + k : ℕ) : ℤ) ≤ (span R.diagram : ℤ) := by
      have : j.val = i.val + span U := hj
      omega
    constructor
    · change Xw (rotate R.diagram) ((N + 1 - j.val + k : ℕ) : ℤ) = Xw (rotate U) (k : ℤ)
      rw [Xw_rotate_eq hc (by omega) hA, e1, Xw_rotate_eq hU (by omega) hkU, ← hsp]
      have := hk'.2
      simpa using this
    · change Yw (rotate R.diagram) ((N + 1 - j.val + k : ℕ) : ℤ) = Yw (rotate U) (k : ℤ)
      rw [Yw_rotate_eq hc (by omega) hA, e1, Yw_rotate_eq hU (by omega) hkU, ← hsp]
      have := hk'.1
      simpa using this

end SkewRestorationBash
