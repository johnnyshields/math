/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsRestrictedExit

/-!
# The pure-cell exit for one specified mate

The implication of the decoded closure for a single mate `H`: from the central words of `H` and the
words on the head intervals of its free grids (and the seam words there) for one carried mark, the
chart of `H` exists.  No mark is quantified.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

open SkewRibbonPeriod (interior)

theorem cells_exit_of_free_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) {ω : MarkedInner} (hdata : CellsMarkData H χ ω)
    (hcen : CellsCentralWords H χ ω) {s t : ℤ} (hph : ω.HasPhases s t)
    (hF : 0 < ω.widthZ → ∀ k : ℕ, 1 ≤ k → k < span χ.D → ¬ CellsStartsAt H ω (k - 1) →
      ¬ CellsStartsAt H ω k → CellsHeadWordsAt H ω s t k)
    (hS : 0 < ω.widthZ → ∀ k : ℕ, 1 ≤ k → k < span χ.D → ¬ CellsStartsAt H ω (k - 1) →
      ¬ CellsStartsAt H ω k →
        (0 ∉ holesB ω.case s t → Xw H ((k : ℤ) * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H ((k : ℤ) * ω.period) = Yw ω.E ω.period)) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := id hset
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨hω, hper, hwid, -⟩ := id hdata
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ)
    rw [hwid]
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hN' : (span H : ℤ) = span χ.D * ω.period + ω.widthZ := by rw [hper, hwZ]; exact hN
  have hfl := cells_first_last_words hJ hset hdata
  -- head words
  have hHeads : CellsHeadWords H χ ω s t := by
    intro j r hj0 hj hr0 hrw
    by_cases hj1 : j = 0
    · subst hj1
      obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
      have := hfl.1 r' (by exact_mod_cast hr0) (by
        have h4 : ω.widthZ = (ω.width : ℤ) := rfl
        omega)
      simp only [zero_mul, zero_add]
      exact ⟨fun _ => this.1, fun _ => this.2⟩
    · by_cases hw : 0 < ω.widthZ
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
        have hk1 : 1 ≤ k := by omega
        have hkM : k < span χ.D := by exact_mod_cast hj
        by_cases h : CellsStartsAt H ω (k - 1) ∨ CellsStartsAt H ω k
        · exact cellsHeadsOccupied n F H χ hset ω hdata hcen hw s t hph k hk1 hkM h r hr0 hrw
        · exact hF hw k hk1 hkM (fun h' => h (Or.inl h'))
            (fun h' => h (Or.inr h')) r hr0 hrw
      · exfalso; omega
  -- seam words
  have hSeams : CellsSeamWords H χ ω s t := by
    intro j hj0 hj
    by_cases hjM : j = (span χ.D : ℤ)
    · subst hjM
      have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
      have := hfl.2
      rw [← hpZ]
      have e : ((span χ.D : ℕ) : ℤ) * (ω.period.toNat : ℤ) =
          ((span χ.D * ω.period.toNat : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      exact ⟨fun _ => this.1, fun _ => this.2⟩
    · by_cases hw : 0 < ω.widthZ
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0.le).symm⟩
        have hk1 : 1 ≤ k := by omega
        have hkM : k < span χ.D := by omega
        exact cellsSeamsAt_of_free hset hdata hw hph hk1 hkM
          (fun h1 h2 => hS hw k hk1 hkM h1 h2)
      · exact cellsSeamWords_of_width_zero (H := H) (χ := χ) hω (by omega) hph j hj0 hj
  have hTerm := cellsTerminal_of_jointPackage hJ F H χ hset ω hdata hcen s t hph
  obtain ⟨ψ, -, -, hproper, hchart, -⟩ :=
    prescribed_fiber_of_original_band_words hJ hχ hs hn hH hω hq' hph hm hN' hcen hHeads hSeams hTerm
  exact ⟨ψ, hproper, hchart⟩

end SkewRestorationBash
