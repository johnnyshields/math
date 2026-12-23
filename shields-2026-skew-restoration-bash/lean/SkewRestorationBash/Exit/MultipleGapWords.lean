/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleBoardWords
import SkewRestorationBash.Exit.MultipleCentralWords

/-!
# The packed gap words from the board identification

At the grid after a child of a packed mate, if the mate's actual central board has the flags of an
actual central board of the source at grid `0`, then the mate's words at `j p + r`,
`w < r < p`, are the inner's.  The source's words in the first period are the inner's
(`compose_central_words`), and the mate's board words are the source's
(`central_boards_words_eq`).  This is the `hgap` conclusion of `multiple_packed_exit_of_gaps`,
with the board identification as the single remaining input.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- Grid `0` is free in every connected diagram. -/
theorem freeGrid_zero {D : Diagram} (hD : IsConnectedSkew D) : FreeGrid D 0 := by
  refine ⟨by exact_mod_cast SkewGluing.span_pos hD, ?_⟩
  intro h
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp h
  have := (CornerGluing.interior_content_strict hD hx).1
  change minContent D < content x at this
  have h0 : content x = minContent D + ((0 : ℕ) : ℤ) := hxc
  omega

/-- **Packed gap words from the board identification.** -/
theorem packed_gap_words_of_boards {η : MarkedInner} (hLN : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hspan : span H = span D * η.period.toNat + η.width)
    (hpacked : span D = (edgeComponents (interior D)).card + 1 +
      ∑ C ∈ edgeComponents (interior D), span C)
    {j : ℕ} (hj : j + 1 < span D)
    (hend : ∃ Y ∈ edgeComponents (interior H), η.period.toNat ≤ span Y ∧ ∃ a t' : ℕ,
      (minContent Y - minContent H).toNat = a * η.period.toNat ∧
      span Y = t' * η.period.toNat + η.width ∧ j = a + t')
    (hboard : ∀ {n d : ℕ} (_hp : η.width + 1 + (d + 1) = η.period.toNat)
      (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (hB : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hFT : (cellProfile (η.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (A : CentralReadingBoard hHT hA),
      ∃ B₀ : CentralReadingBoard hFT hB,
        A.board.rows = B₀.board.rows ∧ A.board.cols = B₀.board.cols) :
    ∀ r : ℤ, η.widthZ < r → r < η.period →
      Xw H ((j : ℤ) * η.period + r) = Xw η.E r ∧ Yw H ((j : ℤ) * η.period + r) = Yw η.E r := by
  intro r hr0 hr1
  have hη := hLN.1
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hwZ : η.widthZ = (η.width : ℤ) := rfl
  obtain ⟨d, hd⟩ : ∃ d : ℕ, η.width + 1 + (d + 1) = η.period.toNat := ⟨η.period.toNat - η.width - 2, by
    have : (η.width : ℤ) + 1 < η.period := by rw [hwZ] at hr0; omega
    omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r = ((η.width + 1 + k : ℕ) : ℤ) := ⟨(r - η.width - 1).toNat, by
    rw [hwZ] at hr0; omega⟩
  have hkd : k < d + 1 := by
    have : r < ((η.period.toNat : ℕ) : ℤ) := by rw [hpz]; exact hr1
    rw [hk] at this
    omega
  have hF := hη.isConnectedSkew_compose hD
  have hspanF : span (η.compose D) = span H := by
    rw [← span_eq_of_cellSchur_eq hH hF hwhole]
  have hpos : 0 < span D := by exact_mod_cast SkewGluing.span_pos hD
  have hSpanH : span H = (span H - 1) + 1 := by
    have := SkewGluing.span_pos hH; omega
  set n := span H - 1 with hn
  have hHT := cells_top_of_span hH hSpanH
  have hFT := cells_top_of_span hF (hspanF.trans hSpanH)
  have hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1 := by
    have h1 : (j + 1) * η.period.toNat ≤ span D * η.period.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hB : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1 := by
    have h1 : (0 + 1) * η.period.toNat ≤ span D * η.period.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨A⟩ := packed_mate_gap_board hη hq hD hD2 hH hwhole hspan hpacked hj hend hd hA hHT
  obtain ⟨B₀, hr, hc⟩ := hboard hd hA hB hHT hFT A
  have key : Xw H ((((j * η.period.toNat + (η.width + 1)) + k : ℕ)) : ℤ) =
        Xw (η.compose D) ((((0 * η.period.toNat + (η.width + 1)) + k : ℕ)) : ℤ) ∧
      Yw H ((((j * η.period.toNat + (η.width + 1)) + k : ℕ)) : ℤ) =
        Yw (η.compose D) ((((0 * η.period.toNat + (η.width + 1)) + k : ℕ)) : ℤ) :=
    central_boards_words_eq hH hF hHT hFT hA hB A B₀ hr hc ⟨k, hkd⟩
      (by change 0 < _ + _ + k; omega) (by change 0 < _ + _ + k; omega)
  have hmid := compose_central_words hLN hph (by exact_mod_cast hq) hD (i := 0) (x := r)
    le_rfl (by exact_mod_cast hpos) hr0 hr1
  have e1 : (((j * η.period.toNat + (η.width + 1)) + k : ℕ) : ℤ) = (j : ℤ) * η.period + r := by
    rw [hk]; push_cast; rw [hpz]; ring
  have e2 : (((0 * η.period.toNat + (η.width + 1)) + k : ℕ) : ℤ) = (0 : ℤ) * η.period + r := by
    rw [hk]; push_cast; ring
  rw [e1, e2] at key
  exact ⟨key.1.trans hmid.1, key.2.trans hmid.2⟩

end SkewRestorationBash
