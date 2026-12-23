/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePackedGaps
import SkewRestorationBash.Exit.MultipleLastGap

/-!
# The packed several-component exit, from the gap position sets

The private gap words of `multiple_packed_exit_of_gaps` follow from the position-set equality of the
mate's window at each gap grid with the source's window at grid `0` (`packed_gap_words_of_positions`),
for both the mark and its half-turn, and for the last gap from the half-turned first period
(`last_gap_words`).  The position sets are the single remaining input (`GapPositions`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)


/-- The position-set input of the gap at grid `j`, for the mark `η` against the mate `H`: the source
has a central board at grid `0`, and the literal row and column position sets of the mate's window
at grid `j` agree with the source's window at grid `0`. -/
def GapPositions (η : MarkedInner) (D H : Diagram) (j : ℕ) : Prop :=
  (∀ {n d : ℕ} (_hp : η.width + 1 + (d + 1) = η.period.toNat)
      (hB : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (hFT : (cellProfile (η.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      Nonempty (CentralReadingBoard hFT hB)) ∧
    ∀ {n d : ℕ} (_hp : η.width + 1 + (d + 1) = η.period.toNat)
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
              (cellProfile (η.compose D)).2.zeta k.castSucc))

/-- The gap words at grid `j` for the mark or its half-turn, from the position sets (`j + 1 < M`)
or from the half-turned first period (`j + 1 = M`). -/
theorem gap_words_of_positions {χ : Chart} {H : Diagram} {ω : MarkedInner} {s t : ℤ}
    (hη : χ.ω.IsLegal) (hq : 2 ≤ χ.ω.period)
    (hD : IsConnectedSkew χ.D) (hD2 : 2 ≤ χ.D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D))
    (hspan : span H = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (hpacked : span χ.D = (edgeComponents (interior χ.D)).card + 1 +
      ∑ C ∈ edgeComponents (interior χ.D), span C)
    (hLN : ω.IsLegalNonempty) (hper : ω.period = χ.ω.period) (hwid : ω.width = χ.ω.width)
    (hph : ω.IsPhases s t)
    (hch : ∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y)
    {Y0 : Diagram} (hY0 : Y0 ∈ edgeComponents (interior H)) (hh0 : χ.ω.period.toNat ≤ span Y0)
    (hωm : ω = χ.ω ∨ ω = χ.ω.rotate) (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (hgp : ∃ Y ∈ edgeComponents (interior H), χ.ω.period.toNat ≤ span Y ∧ ∃ a t' : ℕ,
        (minContent Y - minContent H).toNat = a * χ.ω.period.toNat ∧
        span Y = t' * χ.ω.period.toNat + χ.ω.width ∧ j = a + t')
    (hpos : j + 1 < span χ.D → GapPositions ω χ.D H j) :
    ∀ r : ℤ, ω.widthZ < r → r < ω.period →
      Xw H ((j : ℤ) * ω.period + r) = Xw ω.E r ∧ Yw H ((j : ℤ) * ω.period + r) = Yw ω.E r := by
  have hpt : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
  have hwhole' : cellSchur H = cellSchur (ω.compose χ.D) := by
    rcases hωm with rfl | rfl
    · exact hwhole
    · exact hwhole.trans (cellSchur_compose_eq_rotate_compose hη hD hD rfl)
  have hspan' : span H = span χ.D * ω.period.toNat + ω.width := by rw [hpt, hwid]; exact hspan
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  by_cases hlt : j + 1 < span χ.D
  · have hend : ∃ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y ∧ ∃ a t' : ℕ,
        (minContent Y - minContent H).toNat = a * ω.period.toNat ∧
        span Y = t' * ω.period.toNat + ω.width ∧ j = a + t' := by
      rw [hpt, hwid]; exact hgp
    obtain ⟨hex, hps⟩ := hpos hlt
    exact packed_gap_words_of_positions hLN hph hq' hD hD2 hH hwhole' hspan' hpacked hlt hend hex hps
  · have hjl : j + 1 = span χ.D := by omega
    intro r hr0 hr1
    have hη' := hLN.1
    have hpz : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hη'.period_pos.le
    have hwZ : ω.widthZ = (ω.width : ℤ) := rfl
    obtain ⟨rn, rfl⟩ : ∃ rn : ℕ, r = rn := ⟨r.toNat, (Int.toNat_of_nonneg (by
      have : (0 : ℤ) ≤ ω.widthZ := by rw [hwZ]; positivity
      omega)).symm⟩
    have hrw : ω.width < rn := by rw [hwZ] at hr0; omega
    have hrp : rn < ω.period.toNat := by rw [← hpz] at hr1; omega
    obtain ⟨Y, hY, hhY, -⟩ := hgp
    have hhY' : χ.ω.period.toNat ≤ span Y := hhY
    obtain ⟨-, hlast⟩ := mate_first_last_words hη hq hD hD2 hH hwhole hLN.1 hper hwid hY0 hh0
      (hch Y0 hY0 (by rw [hpt]; exact hh0))
    have hEc : IsConnectedSkew ω.E := hLN.1.1.1
    have hspanE : span ω.E = ω.period.toNat + ω.width := by
      have := hLN.1.1.span_eq
      have h2 : (span ω.E : ℤ) = ((ω.period.toNat + ω.width : ℕ) : ℤ) := by
        push_cast; rw [hpz]; try exact this
      exact_mod_cast h2
    have hwp : ω.width < ω.period.toNat := by
      have : (ω.width : ℤ) < ω.period := hη'.2.2.1.2
      omega
    have hM : 1 ≤ span χ.D := by omega
    have := last_gap_words hH hEc hM hwp hspan' hspanE (fun k hk => by
      have := hlast k (by rw [← hpt] at *; exact hk)
      simpa using this) rn hrw hrp
    have e : (j : ℤ) * ω.period + (rn : ℤ) = (((span χ.D - 1) * ω.period.toNat + rn : ℕ) : ℤ) := by
      have hjj : j = span χ.D - 1 := by omega
      rw [hjj]; push_cast
      rw [Nat.cast_sub hM, hpz]
      try (push_cast; ring)
    rw [e]
    exact this

/-- **The packed exit from the gap position sets.** -/
theorem multiple_packed_exit_of_positions {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hk : hasInteriorTopology χ.D .multipleNoncell)
    (hpk : MultiplePacked χ.D) (hnl : ¬ LineInner χ.ω) (hwpos : 0 < χ.ω.width)
    (hpos : ∀ ω : MarkedInner, (ω = χ.ω ∨ ω = χ.ω.rotate) → ∀ j : ℕ, 1 ≤ j → j + 1 < span χ.D →
      GapPositions ω χ.D H j) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hFc : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hq0 : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).period_toNat] at hnat
    exact hnat
  have hpz := Int.toNat_of_nonneg hω0.period_pos.le
  have hspanF : (span F : ℤ) = span χ.D * χ.ω.period + χ.ω.widthZ := by
    rw [ht0, span_translate]
    exact MarkedInner.span_compose_Z hω0 hD
  have hspanH : span F = span H := span_eq_of_cellSchur_eq hFc hH hs
  have hspan : span H = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have : (span H : ℤ) = ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by
      push_cast
      rw [← hspanH, hspanF, hpz]
      rfl
    exact_mod_cast this
  have hpacked : span χ.D = (edgeComponents (interior χ.D)).card + 1 +
      ∑ C ∈ edgeComponents (interior χ.D), span C := hpk
  obtain ⟨-, Z0, hZ0, hZ0c⟩ := hk
  have hZ02 : 2 ≤ span Z0 :=
    two_le_span_of_two_le_card (isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hZ0)
      hZ0c
  obtain ⟨Y0, hY0, hh0, hsch0⟩ := exists_high_child hω0 hD hD2 hH hwhole hZ0
  have hfr : PackedFrameAt H χ := by
    refine packedFrame_of_central hJ hχ hn hH hs hnl hwpos hZ0 hZ02 ?_
    intro ω s t hLN hper hwid hωm hph hch
    refine packed_central_words (χ := χ) hω0 hq0 hD hD2 hH hwhole hspan hpacked hLN hper hwid hph
      hch hY0 hh0 ?_
    intro j hj1 hjM hgp r hr0 hr1
    exact gap_words_of_positions hω0 hq0 hD hD2 hH hwhole hspan hpacked hLN hper hwid hph hch hY0 hh0
      hωm j hj1 hjM hgp (fun hlt => hpos ω hωm j hj1 hlt) r hr0 hr1
  exact packed_exit_of_frame_at hJ hχ hH hs hn hpk hfr

end SkewRestorationBash
