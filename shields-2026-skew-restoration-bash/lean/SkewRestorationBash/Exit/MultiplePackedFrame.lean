/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleWindows
import SkewRestorationBash.Exit.MultiplePackedExit

/-!
# The common frame of the packed exit, except the central words

For a nonline source of positive width whose mate has a noncell high child, the common mark of
`a22frame:common-windows` is the source mark or its half-turn.  Its legality, its phases, the
native first period, the top seam and the terminal window of the mate are all derived; only the
central words remain.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

theorem packed_frame_no_central {n : ℕ} (hJ : JointPackage n) {F H Y0 Z0 : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hnl : ¬ LineInner χ.ω) (hwpos : 0 < χ.ω.width)
    (hY0 : Y0 ∈ edgeComponents (interior H)) (hZ0 : Z0 ∈ edgeComponents (interior χ.D))
    (hZ02 : 2 ≤ span Z0) (hsch0 : cellSchur Y0 = cellSchur (χ.ω.compose Z0)) :
    ∃ (ω : MarkedInner) (s t : ℤ), ω.IsLegalNonempty ∧ ω.period = χ.ω.period ∧
      ω.width = χ.ω.width ∧ (ω = χ.ω ∨ ω = χ.ω.rotate) ∧ ω.IsPhases s t ∧
      (∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y) ∧
      CellsHeadWordsAt H ω s t 0 ∧
      ((0 ∉ holesB ω.case s t → Xw H ((span χ.D : ℤ) * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H ((span χ.D : ℤ) * ω.period) = Yw ω.E ω.period)) ∧
      CellsTerminalWords H χ ω s t := by
  obtain ⟨ω, hωl, hper, hwid, hωm, hch⟩ := common_mark_noncell_anchor hJ hχ hn hH hs hnl hY0 hZ0 hZ02
    hsch0
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hq0 : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).period_toNat] at hnat
    exact hnat
  have hI := CornerGluing.IsSkew.interior hH.1
  have hI' := CornerGluing.IsSkew.interior hD.1
  have hpz := Int.toNat_of_nonneg hω0.period_pos.le
  -- the mark has a nonempty copy
  have hWne : ω.W.Nonempty := by
    by_contra hne
    have hW0 : ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hz := (show ω.IsLegalEmpty from ⟨hωl, hW0⟩).width_zero
    have : (ω.width : ℤ) = 0 := hz
    omega
  have hLN : ω.IsLegalNonempty := ⟨hωl, hWne⟩
  obtain ⟨s, t, hph⟩ := hLN.exists_phases
  -- a high child through the mark
  have hh0 : χ.ω.period.toNat ≤ span Y0 := by
    have hZc := isConnectedSkew_component hI' hZ0
    have hc : (span (χ.ω.compose Z0) : ℤ) = (span Z0 : ℤ) * χ.ω.period + χ.ω.widthZ :=
      MarkedInner.span_compose_Z hω0 hZc
    have hsy := span_eq_of_cellSchur_eq (isConnectedSkew_component hI hY0)
      (hω0.isConnectedSkew_compose hZc) hsch0
    have hw : (0 : ℤ) ≤ χ.ω.widthZ := by change (0 : ℤ) ≤ (χ.ω.width : ℤ); positivity
    have : χ.ω.period ≤ (span Z0 : ℤ) * χ.ω.period + χ.ω.widthZ := by
      have := hω0.period_pos
      nlinarith
    omega
  have hch0 := hch Y0 hY0 hh0
  have hpt : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
  have hwZ : ω.widthZ = (χ.ω.width : ℤ) := by
    change (ω.width : ℤ) = _
    rw [hwid]
  obtain ⟨hfirst, -⟩ := mate_first_last_words hω0 hq0 hD hD2 hH hwhole hωl hper hwid hY0 hh0 hch0
  have htop := mate_top_words hω0 hq0 hD hD2 hH hwhole hωl hper hwid hY0 hh0 hch0
  have hw := hω0.2.2.1.2
  change (χ.ω.width : ℤ) < χ.ω.period at hw
  have hch' : ∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y := by
    intro Y hY hh
    exact hch Y hY (by rw [← hpt]; exact hh)
  refine ⟨ω, s, t, hLN, hper, hwid, hωm, hph, hch', ?_, ?_, ?_⟩
  · intro r hr0 hrw
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
    have hk : k < χ.ω.period.toNat := by
      rw [hwZ] at hrw
      omega
    have := hfirst k hk
    rw [hper, Nat.cast_zero, zero_mul, zero_add]
    exact ⟨fun _ => this.1, fun _ => this.2⟩
  · have := htop 0 (Nat.zero_le _)
    have e : ((span χ.D : ℤ) * ω.period) = ((span χ.D * χ.ω.period.toNat + 0 : ℕ) : ℤ) := by
      push_cast; rw [hper, hpz]; ring
    have e2 : ω.period = ((χ.ω.period.toNat + 0 : ℕ) : ℤ) := by
      push_cast; rw [hpz, hper]; ring
    rw [e, e2]
    exact ⟨fun _ => this.1, fun _ => this.2⟩
  · intro r hr0 hrw
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
    have hkw : k ≤ χ.ω.width := by
      rw [hwZ] at hrw
      exact_mod_cast hrw
    have := htop k hkw
    have e : ((span χ.D : ℤ) * ω.period + (k : ℤ)) =
        ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ) := by
      push_cast; rw [hper, hpz]
    have e2 : ω.period + (k : ℤ) = ((χ.ω.period.toNat + k : ℕ) : ℤ) := by
      push_cast; rw [hpz, hper]
    rw [e, e2]
    exact ⟨fun _ => this.1, fun _ => this.2⟩

/-- Every component of the outer's interior has a high component of the mate with the Schur
function of its child. -/
theorem exists_high_child {η : MarkedInner} (hη : η.IsLegal) {D H Z : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) (hZ : Z ∈ edgeComponents (interior D)) :
    ∃ Y ∈ edgeComponents (interior H), η.period.toNat ≤ span Y ∧
      cellSchur Y = cellSchur (η.compose Z) := by
  classical
  have hm := mate_high_schurs_eq hη hD hD2 hH hwhole
  have hmem : cellSchur (η.compose Z) ∈
      (edgeComponents (interior D)).val.map (fun C => cellSchur (η.compose C)) :=
    Multiset.mem_map.mpr ⟨Z, hZ, rfl⟩
  rw [← hm] at hmem
  obtain ⟨Y, hY, hYs⟩ := Multiset.mem_map.mp hmem
  obtain ⟨hYm, hhi⟩ := Finset.mem_filter.mp hY
  exact ⟨Y, hYm, hhi, hYs⟩

/-- The common frame of the packed exit, from the central words of the common mark.  The central
words are the single remaining input. -/
theorem packedFrame_of_central {n : ℕ} (hJ : JointPackage n) {F H Z0 : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hnl : ¬ LineInner χ.ω) (hwpos : 0 < χ.ω.width)
    (hZ0 : Z0 ∈ edgeComponents (interior χ.D)) (hZ02 : 2 ≤ span Z0)
    (hC : ∀ (ω : MarkedInner) (s t : ℤ), ω.IsLegalNonempty → ω.period = χ.ω.period →
      ω.width = χ.ω.width → (ω = χ.ω ∨ ω = χ.ω.rotate) → ω.IsPhases s t →
      (∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y) →
      CellsCentralWords H χ ω) :
    PackedFrameAt H χ := by
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  obtain ⟨Y0, hY0, -, hsch0⟩ := exists_high_child hω0 hD hD2 hH hwhole hZ0
  obtain ⟨ω, s, t, hLN, hper, hwid, hωm, hph, hch, hfirst, hlast, hterm⟩ :=
    packed_frame_no_central hJ hχ hn hH hs hnl hwpos hY0 hZ0 hZ02 hsch0
  exact ⟨ω, s, t, hLN, hper, hwid, hph, hch, hfirst, hlast, hC ω s t hLN hper hwid hωm hph hch, hterm⟩

end SkewRestorationBash
