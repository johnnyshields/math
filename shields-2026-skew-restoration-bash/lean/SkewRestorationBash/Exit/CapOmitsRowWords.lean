/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCapCuts
import SkewRestorationBash.BalancedCapRank

/-!
# The actual cap omits a row of the closed flags of its overlap, from the first-window words

If the first window of a connected diagram has the closed words of a connected overlap `U` of span
`w` with one row slot deleted, then the actual cap of the diagram is the closed flags of `U` with
that row and the exterior column zero omitted.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- **The actual cap omits the slot row of the overlap, from the first-window words.** -/
theorem cap_omitsRow_of_words {H U : Diagram} (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    {N w : ℕ} (hUw : span U = w) (hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hw : w < N + 1) (hcut : HasPhysicalSquareCutBefore H (w + 1)) {x : ℤ} (a : Fin (w + 1))
    (ha : (a.val : ℤ) = x) (hxU : x ∈ betaX U)
    (hwords : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H k = Xw U k - (if k = x then 1 else 0) ∧ Yw H k = Yw U k) :
    (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow
      (OneTailActualCap.ofCut H w hcut).physicalBoard a := by
  have hfl := cap_flags_of_words hH hT hw hcut
  have hUwZ : (span U : ℤ) = w := by exact_mod_cast hUw
  have hrow : ∀ i : Fin (w + 1), i ∈ (OneTailClosedFlags.ofSpan U hU hUw).rows ↔
      (i.val : ℤ) ∈ betaX U := fun i => by
    simp only [OneTailClosedFlags.ofSpan, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcol : ∀ i : Fin (w + 1), i ∈ (OneTailClosedFlags.ofSpan U hU hUw).cols ↔
      (i.val : ℤ) ∈ betaY U := fun i => by
    simp only [OneTailClosedFlags.ofSpan, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨(hrow a).mpr (by rw [ha]; exact hxU), ?_, ?_⟩
  · ext i
    rw [Finset.mem_erase]
    change i ∈ (OneTailActualCap.ofCut H w hcut).rows ↔ _
    rw [(hfl i).1, hrow i, mem_betaX_iff_Xw hU, hUwZ]
    have hi := i.isLt
    have hb := Xw_bit hU (k := (i.val : ℤ)) (by positivity) (by omega)
    have hk := (hwords (i.val : ℤ) (by positivity) (by omega)).1
    by_cases hix : (i.val : ℤ) = x
    · have hia : i = a := Fin.ext (by omega)
      rw [ite_eq_left hix] at hk
      constructor
      · rintro ⟨-, h⟩; omega
      · rintro ⟨h, -⟩; exact absurd hia h
    · rw [ite_eq_right hix] at hk
      have hia : i ≠ a := fun h => hix (by rw [h]; exact ha)
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hia, by exact_mod_cast h1, by omega, by omega⟩
      · rintro ⟨-, h1, -, h2⟩
        exact ⟨by exact_mod_cast h1, by omega⟩
  · ext i
    rw [Finset.mem_erase]
    change i ∈ (OneTailActualCap.ofCut H w hcut).cols ↔ _
    rw [(hfl i).2, hcol i, mem_betaY_iff_Yw hU, hUwZ]
    have hi := i.isLt
    have hk := (hwords (i.val : ℤ) (by positivity) (by omega)).2
    have hYw : Yw U (w : ℤ) = 0 := by rw [← hUwZ]; exact Yw_span (span_pos hU)
    constructor
    · rintro ⟨h1, h2⟩
      have hne : i.val ≠ w := fun hh => by
        have e : (i.val : ℤ) = w := by exact_mod_cast hh
        rw [e] at hk h2
        rw [hYw] at hk
        omega
      refine ⟨fun h => ?_, by positivity, by omega, by omega⟩
      have h' : i.val = (0 : Fin (w + 1)).val := congrArg Fin.val h
      rw [Fin.val_zero] at h'
      omega
    · rintro ⟨h1, -, h2, h3⟩
      have : 1 ≤ i.val := by
        by_contra hh
        exact h1 (Fin.ext (by rw [Fin.val_zero]; omega))
      exact ⟨this, by omega⟩

end SkewRestorationBash
