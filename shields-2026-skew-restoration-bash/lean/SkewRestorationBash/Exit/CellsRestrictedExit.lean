/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSeamsOccupied
import SkewRestorationBash.Exit.CellsCarriedMark
import SkewRestorationBash.Exit.CellsCentralExit

/-!
# The pure-cell exit restricted to a class of source marks

The free-grid head and seam words are hypotheses of the pure-cell exit.  Here they are taken only
for source marks satisfying a predicate `P`, and the exit is concluded for the charts whose source
mark satisfies `P`.  Every other word family is proved, as in the unrestricted chain.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

open SkewRibbonPeriod (interior)

/-- The mark carries the source's overlap and attachment: its lower copy is a translate of the
source's (attachment case and displacement the source's), or the half-turn of the translated upper
copy (attachment case with (c), (d) exchanged). -/
def CellsCarried (χ : Chart) (ω : MarkedInner) : Prop :=
  ∃ a b : ℤ × ℤ,
    (ω.W = SkewGluing.translate a (SkewGluing.translate b χ.ω.W) ∧ ω.case = χ.ω.case ∧
      ω.v = χ.ω.v) ∨
    (ω.W = SkewGluing.rotate (SkewGluing.translate χ.ω.v
        (SkewGluing.translate a (SkewGluing.translate b χ.ω.W))) ∧
      ω.case = χ.ω.case.rotate ∧ ω.v = χ.ω.v)

/-- The central words are carried by a mark that also carries the source's overlap. -/
theorem cellsCentral_carried {n : ℕ} (hJ : JointPackage n) (F H : Diagram) (χ : Chart)
    (hset : CellsSetting n F H χ) :
    ∃ ω, CellsMarkData H χ ω ∧ CellsCentralWords H χ ω ∧ CellsCarried χ ω := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨hproper, ⟨t, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hH; omega
  obtain ⟨hpgap⟩ : Nonempty (χ.ω.period = χ.ω.period) := ⟨rfl⟩
  by_cases hgap : χ.ω.widthZ + 1 < χ.ω.period
  · have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω.period_pos.le
    have hwp : χ.ω.width + 1 + ((χ.ω.period.toNat - χ.ω.width - 2) + 1) = χ.ω.period.toNat := by
      have : (χ.ω.widthZ : ℤ) + 1 < χ.ω.period := hgap
      have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
      omega
    obtain ⟨Y, hY, hYs, hwords⟩ := cells_central_words_gap hω hq hD hD2 hk.2 hk.1 hH hwhole
      (n := span H - 1) (d := χ.ω.period.toNat - χ.ω.width - 2) hm hspan hwp
    obtain ⟨ω, hωl, hωE, hωp, hωw, hcar⟩ := cells_exit_mark_carried hJ hχ hn hH hY hYs
    refine ⟨ω, ⟨hωl, hωp, hωw, Y, hY, hYs, hωE⟩, ?_, hcar⟩
    intro j r hj0 hj hr1 hr2
    rw [hωE, hωp]
    rw [show ω.widthZ = χ.ω.widthZ from by
      change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hωw]] at hr1
    rw [hωp] at hr2
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
    obtain ⟨i, hi⟩ : ∃ i : ℕ, r = χ.ω.width + 1 + i :=
      ⟨(r - (χ.ω.width + 1)).toNat, by
        have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
        omega⟩
    have hkC : k < span χ.D := by exact_mod_cast hj
    have hiL : i < (χ.ω.period.toNat - χ.ω.width - 2) + 1 := by
      have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
      omega
    have := hwords k hkC ⟨i, hiL⟩
    have e1 : ((k * χ.ω.period.toNat + (χ.ω.width + 1)) + i : ℕ) = ((k : ℤ) * χ.ω.period + r) := by
      rw [hi]; push_cast; rw [hpZ]; ring
    have e2 : (((χ.ω.width + 1) + i : ℕ) : ℤ) = r := by rw [hi]; push_cast; ring
    simp only at this
    rw [e1, e2] at this
    exact this
  · obtain ⟨Y, hY, hYs, -⟩ : ∃ Y ∈ edgeComponents (interior H), cellSchur Y = cellSchur χ.ω.E ∧
        True := by
      obtain ⟨-, -, -, Y, hY, hYs, -⟩ := cells_exit_data hJ hχ hH hs hn hk
      exact ⟨Y, hY, hYs, trivial⟩
    obtain ⟨ω, hωl, hωE, hωp, hωw, hcar⟩ := cells_exit_mark_carried hJ hχ hn hH hY hYs
    refine ⟨ω, ⟨hωl, hωp, hωw, Y, hY, hYs, hωE⟩, ?_, hcar⟩
    apply cellsCentralWords_of_no_gap
    have : ω.widthZ = χ.ω.widthZ := by
      change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hωw]
    rw [this, hωp]
    omega


/-- The chart obligation of one source-interior case, for source marks satisfying `P`. -/
def TopologyChartExitAtFor (P : MarkedInner → Prop) (n : ℕ) (k : InteriorTopology) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → F.card = n → hasInteriorTopology χ.D k → P χ.ω →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- Head words at free grids, for source marks satisfying `P`. -/
def CellsHeadsFreeFor (P : MarkedInner → Prop) (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ → P χ.ω →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → CellsCarried χ ω → 0 < ω.widthZ →
      ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        CellsHeadWordsAt H ω s t j

/-- Seam words at free grids, for source marks satisfying `P`. -/
def CellsSeamsFreeFor (P : MarkedInner → Prop) (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ → P χ.ω →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → CellsCarried χ ω → 0 < ω.widthZ →
      ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        (0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period)

/-- The pure-cell exit for the source marks satisfying `P`, from the free-grid head and seam
words for those marks. -/
theorem topologyChartExitAtFor_cells_of_free_grids {P : MarkedInner → Prop} {n : ℕ}
    (hJ : JointPackage n) (hF : CellsHeadsFreeFor P n) (hS : CellsSeamsFreeFor P n) :
    TopologyChartExitAtFor P (n + 1) .cells := by
  intro F H χ hχ hH hs hn hk hP
  have hset : CellsSetting n F H χ := ⟨hχ, hH, hs, hn, hk⟩
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨ω, hdata, hcen, hcar⟩ := cellsCentral_carried hJ F H χ hset
  obtain ⟨hω, hper, hwid, -⟩ := id hdata
  obtain ⟨s, t, hph⟩ := MarkedInner.exists_hasPhases' hω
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
        · exact hF F H χ hset hP ω hdata hcen hcar hw s t hph k hk1 hkM (fun h' => h (Or.inl h'))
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
          (fun h1 h2 => hS F H χ hset hP ω hdata hcen hcar hw s t hph k hk1 hkM h1 h2)
      · exact cellsSeamWords_of_width_zero (H := H) (χ := χ) hω (by omega) hph j hj0 hj
  have hTerm := cellsTerminal_of_jointPackage hJ F H χ hset ω hdata hcen s t hph
  obtain ⟨ψ, -, -, hproper, hchart, -⟩ :=
    prescribed_fiber_of_original_band_words hJ hχ hs hn hH hω hq' hph hm hN' hcen hHeads hSeams hTerm
  exact ⟨ψ, hproper, hchart⟩

end SkewRestorationBash
