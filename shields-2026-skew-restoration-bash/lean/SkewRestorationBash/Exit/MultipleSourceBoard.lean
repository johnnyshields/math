/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePackedWire
import SkewRestorationBash.PureCellDoubleFreeNativeProbes

/-!
# The source's first window is a central board

The composite `η.compose D` has height one at the two ends of its first private window, because the
outer's height at grid `0` is one.  So it has square cuts at `w + 1` and `p`, and the window
`[w + 1, p)` carries a `CentralReadingBoard`.  This is the existence half (`hexists`) of
`GapPositions`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The first window of a composite has square cuts at both ends. -/
theorem source_first_window_cuts {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D : Diagram} (hD : IsConnectedSkew D) :
    HasPhysicalSquareCutBefore (η.compose D) (η.width + 1) ∧
      HasPhysicalSquareCutBefore (η.compose D) η.period.toNat := by
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hwZ : ((η.width : ℕ) : ℤ) = η.widthZ := rfl
  have hp : 0 < η.period.toNat := by omega
  have hC := hη.isConnectedSkew_compose hD
  have hspos : 0 < span D := by exact_mod_cast SkewGluing.span_pos hD
  have hSpanC : (span (η.compose D) : ℤ) = span D * η.period + η.widthZ :=
    MarkedInner.span_compose_Z hη hD
  have hwq : η.widthZ < η.period := hη.2.2.1.2
  have hw0 : 0 ≤ η.widthZ := hη.2.2.1.1
  have h₀ := hη.hwd_compose_private hq hD (j := 0) le_rfl (by exact_mod_cast hspos)
  have hC0 : hwd (η.compose D) (η.width : ℤ) = 1 := by
    simpa only [zero_mul, zero_add, hwd_zero, hwZ] using h₀.1
  have hL : hwd (η.compose D) ((η.period.toNat - 1 : ℕ) : ℤ) = 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hp), Nat.cast_one, hpZ]
    simpa only [zero_mul, zero_add, hwd_zero] using h₀.2
  have hspan1 : (1 : ℤ) ≤ span D := by exact_mod_cast hspos
  have htC : η.width < span (η.compose D) := by
    have : (η.width : ℤ) < span (η.compose D) := by
      rw [hSpanC]; nlinarith
    exact_mod_cast this
  have htL : η.period.toNat - 1 < span (η.compose D) := by
    have : ((η.period.toNat - 1 : ℕ) : ℤ) < span (η.compose D) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hp), Nat.cast_one, hpZ, hSpanC]; nlinarith
    exact_mod_cast this
  refine ⟨(physical_square_cut_after_iff_word_height hC htC).mpr hC0, ?_⟩
  have := (physical_square_cut_after_iff_word_height hC htL).mpr hL
  rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt hp)] at this

/-- **The source's first window is a central board.** -/
theorem source_first_board_exists {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D : Diagram} (hD : IsConnectedSkew D) {n d : ℕ}
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hB : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    Nonempty (CentralReadingBoard hFT hB) := by
  obtain ⟨hl, hr⟩ := source_first_window_cuts hη hq hD
  have e1 : 0 * η.period.toNat + (η.width + 1) = η.width + 1 := by ring
  refine central_actual_free_diagonal_of_cuts hFT hB ?_ ?_
  · rw [e1]; exact hl
  · rw [e1, hp]; exact hr

/-- **`GapPositions` from its position half.**  The existence half of `GapPositions` is
unconditional for a legal mark with `2 ≤ period` and a connected outer, so only the equality of the
position sets remains. -/
theorem gapPositions_of_positions {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) {j : ℕ}
    (hpos : ∀ {n d : ℕ} (_hp : η.width + 1 + (d + 1) = η.period.toNat)
      (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (hB : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hFT : (cellProfile (η.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      (∀ i : Fin (d + 1),
        (((j * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) ∈
            Set.range (fun k : Fin (cellProfile H).1 => (cellProfile H).2.xi k.succ) ↔
          (((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) ∈
            Set.range (fun k : Fin (cellProfile (η.compose D)).1 =>
              (cellProfile (η.compose D)).2.xi k.succ)) ∧
      (∀ i : Fin (d + 1),
        (((j * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) ∈
            Set.range (fun k : Fin (cellProfile H).1 => (cellProfile H).2.zeta k.castSucc) ↔
          (((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) ∈
            Set.range (fun k : Fin (cellProfile (η.compose D)).1 =>
              (cellProfile (η.compose D)).2.zeta k.castSucc))) :
    GapPositions η D H j :=
  ⟨fun {_ _} hp hB hFT => source_first_board_exists hη hq hD hp hB hFT, hpos⟩

end SkewRestorationBash
