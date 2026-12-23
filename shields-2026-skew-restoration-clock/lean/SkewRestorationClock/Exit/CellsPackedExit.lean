/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsPackedAssembly

/-!
# The pure-cell exit for packed sources
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod

theorem cellsStartIndicator_eq_one_iff (H : Diagram) (p S j : ℕ) :
    cellsStartIndicator H p S j = 1 ↔
      PlacedPositiveComponent (chartBeta H) (j * p) (j * p + S) := by
  classical
  unfold cellsStartIndicator cellStart
  split_ifs with h <;> simp [h]

/-- The pure-cell chart obligation at a packed source whose high children are all placed blocks
of the source's proper beta diagram: the free-grid head and seam words are vacuous, and every
other word is proved. -/
theorem cells_exit_of_packed {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hk : hasInteriorTopology χ.D .cells)
    (hlow : CellsSourceStartsLower χ.ω χ.D)
    (hpack : span χ.D = 2 * (interior χ.D).card + 1) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  have hset : CellsSetting n F H χ := ⟨hχ, hH, hs, hn, hk⟩
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨ω, hdata, hcen⟩ := cellsCentral_of_jointPackage hJ F H χ hset
  obtain ⟨hω, hper, hwid, -⟩ := id hdata
  obtain ⟨s, t, hph⟩ := MarkedInner.exists_hasPhases' hω
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω0.period_pos.le
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ)
    rw [hwid]
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hN' : (span H : ℤ) = span χ.D * ω.period + ω.widthZ := by rw [hper, hwZ]; exact hN
  have hNn : span H = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have : ((span H : ℕ) : ℤ) = ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by
      push_cast
      rw [hpZ]
      have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
      omega
    exact_mod_cast this
  have hnofree := cells_packed_no_free hω0 hq hD hD2 hk.2 hk.1 hH hwhole hlow hpack hNn
  have hωp : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
  have hωw : ω.width = χ.ω.width := hwid
  -- head words
  have hHeads : CellsHeadWords H χ ω s t := by
    by_cases hw : 0 < ω.widthZ
    · intro j r hj0 hj hr0 hrw
      have hfl := cells_first_last_words hJ hset hdata
      by_cases hj1 : j = 0
      · subst hj1
        obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
        have := hfl.1 r' (by exact_mod_cast hr0) (by
          have h4 : ω.widthZ = (ω.width : ℤ) := rfl
          omega)
        simp only [zero_mul, zero_add]
        exact ⟨fun _ => this.1, fun _ => this.2⟩
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
        have hk1 : 1 ≤ k := by omega
        have hkM : k < span χ.D := by exact_mod_cast hj
        have hocc : CellsStartsAt H ω (k - 1) ∨ CellsStartsAt H ω k := by
          have := hnofree k hk1 hkM
          rcases this with h | h
          · left
            have := (cellsStartIndicator_eq_one_iff _ _ _ _).mp h
            simpa [CellsStartsAt, hωp, hωw] using this
          · right
            have := (cellsStartIndicator_eq_one_iff _ _ _ _).mp h
            simpa [CellsStartsAt, hωp, hωw] using this
        exact cellsHeadsOccupied n F H χ hset ω hdata hcen hw s t hph k hk1 hkM hocc r hr0 hrw
    · exact cellsHeadWords_of_width_zero (by omega)
  -- seam words
  have hSeams : CellsSeamWords H χ ω s t := by
    by_cases hw : 0 < ω.widthZ
    · intro j hj0 hjM
      have hfl := cells_first_last_words hJ hset hdata
      by_cases hjE : j = (span χ.D : ℤ)
      · subst hjE
        have hpω : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
        have := hfl.2
        rw [← hpω]
        have e : ((span χ.D : ℕ) : ℤ) * (ω.period.toNat : ℤ) =
            ((span χ.D * ω.period.toNat : ℕ) : ℤ) := by push_cast; ring
        rw [e]
        exact ⟨fun _ => this.1, fun _ => this.2⟩
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0.le).symm⟩
        have hk1 : 1 ≤ k := by omega
        have hkM : k < span χ.D := by omega
        refine cellsSeamsAt_of_free hset hdata hw hph hk1 hkM ?_
        intro h1 h2
        exfalso
        have := hnofree k hk1 hkM
        rcases this with h | h
        · exact h1 (by
            have := (cellsStartIndicator_eq_one_iff _ _ _ _).mp h
            simpa [CellsStartsAt, hωp, hωw] using this)
        · exact h2 (by
            have := (cellsStartIndicator_eq_one_iff _ _ _ _).mp h
            simpa [CellsStartsAt, hωp, hωw] using this)
    · exact cellsSeamWords_of_width_zero hω (by omega) hph
  obtain ⟨ψ, -, -, hproper, hchart, -⟩ :=
    prescribed_fiber_of_original_band_words hJ hχ hs hn hH hω hq' hph hm hN' hcen hHeads hSeams
      (cellsTerminal_of_jointPackage hJ F H χ hset ω hdata hcen s t hph)
  exact ⟨ψ, hproper, hchart⟩

end SkewRestorationClock
