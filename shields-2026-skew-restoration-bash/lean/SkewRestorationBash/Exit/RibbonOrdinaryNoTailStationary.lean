/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailWindows
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailExit

/-!
# Stationary interior words from the live-window link

Every marked window of a reading of the mate is either nonlive, and then has the interior
words of the first window by `ribbon_hh_no_tail_nonlive_window_words`, or live.  The only
input left for live windows is the link between a live window and the first window:
`LiveWindowCapLink`.  With it the interior words repeat at every window of the reading.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner

/-- The link between a live window of the forward reading of the mate and the first window:
the interior words of the live window are those of the first. -/
def LiveWindowCapLink : Prop :=
  ∀ (ω : MarkedInner) (D H : Diagram) (N : ℕ), ω.IsLegalNonempty → ω.case = .a → 2 ≤ ω.period →
    ω.IsPhases ω.widthZ 0 → ∀ (_ : IsConnectedSkew D), SkewRibbonPeriod.interior D = ∅ →
    2 ≤ D.card → ¬ IsRowDiagram D → ∀ (hH : IsConnectedSkew H),
    cellSchur (ω.compose D) = cellSchur H →
    span (ω.compose D) = N + 1 → ∀ (hNH : span H = N + 1),
    N + 1 = span D * ω.period.toNat + ω.width →
    ∀ j : ℕ, 0 < j → j < span D →
      oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
        (Fin.last ω.width) ≠ 0 →
      ∀ r : ℕ, 0 < r → r < ω.width →
        Xw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Xw H (r : ℤ) ∧
          Yw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Yw H (r : ℤ)

/-- With the live-window link, the interior words of the forward reading repeat at every
window before the last. -/
theorem ribbon_hh_no_tail_forward_stationary (hlink : LiveWindowCapLink) {ω : MarkedInner}
    {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card) (hrow : ¬ IsRowDiagram D)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D) :
    ∀ r : ℕ, 0 < r → r < ω.width →
      Xw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Xw H (r : ℤ) ∧
        Yw H ((j * ω.period.toNat + r : ℕ) : ℤ) = Yw H (r : ℤ) := by
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, -, -⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hM : 2 ≤ span D := two_le_span_of_two_le_card hD hD₂
  have hp₀ : 0 < ω.period.toNat := by omega
  have hpos : 0 < span (ω.compose D) := by
    rw [hspan]; have : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) hp₀
    omega
  have hNF : span (ω.compose D) = (span (ω.compose D) - 1) + 1 := by omega
  have hNH : span H = (span (ω.compose D) - 1) + 1 :=
    (span_eq_of_cellSchur_eq hF hH hWhole).symm.trans hNF
  have hN : (span (ω.compose D) - 1) + 1 = span D * ω.period.toNat + ω.width := by omega
  obtain ⟨α, g, A, ⟨P⟩, hα⟩ := ribbon_hh_no_tail_live_pole hω ha hp hph hD hI hrow
  by_cases hnon : oneTailBand (oneTailOriginalRead H hH hNH false) ω.period.toNat ω.width j 0
      (Fin.last ω.width) = 0
  · exact ribbon_hh_no_tail_nonlive_window_words hω ha hp hph hD hI hD₂ hrow hH hWhole hNF hNH hN
      P hα hj hjM hnon
  · exact hlink ω D H _ hω ha hp hph hD hI hD₂ hrow hH hWhole hNF hNH hN j hj hjM hnon

/-- The row word of the half-turn is the column word of the original at the complementary
position. -/
theorem Xw_rotate_eq {G : Diagram} (hG : IsConnectedSkew G) {k : ℤ} (h0 : 0 ≤ k)
    (h1 : k ≤ (span G : ℤ)) : Xw (rotate G) k = Yw G ((span G : ℤ) - k) := by
  have hs := span_pos hG
  have hr : (span (rotate G) : ℤ) = span G := by rw [span_rotate]
  unfold Xw Yw
  by_cases hk0 : k = 0
  · subst hk0; simp; omega
  by_cases hkN : k = (span G : ℤ)
  · subst hkN; simp [hr]; omega
  · rw [if_neg hk0, if_neg (by rw [hr]; exact hkN), if_neg (by omega), if_neg (by omega),
      wordB_rotate hG]

/-- The column word of the half-turn is the row word of the original at the complementary
position. -/
theorem Yw_rotate_eq {G : Diagram} (hG : IsConnectedSkew G) {k : ℤ} (h0 : 0 ≤ k)
    (h1 : k ≤ (span G : ℤ)) : Yw (rotate G) k = Xw G ((span G : ℤ) - k) := by
  have hs := span_pos hG
  have hr : (span (rotate G) : ℤ) = span G := by rw [span_rotate]
  unfold Xw Yw
  by_cases hk0 : k = 0
  · subst hk0; simp; omega
  by_cases hkN : k = (span G : ℤ)
  · subst hkN; simp [hr]; omega
  · rw [if_neg hk0, if_neg (by rw [hr]; exact hkN), if_neg (by omega), if_neg (by omega),
      wordA_rotate hG]

/-- A half-turned ribbon outer that is not a row is not a row. -/
theorem not_row_rotate_of_not_row {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hph : ω.IsPhases ω.widthZ 0)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hrow : ¬ IsRowDiagram D) :
    ¬ IsRowDiagram (rotate D) := by
  obtain ⟨j, hj, hjM, hne⟩ := exists_live_site_of_not_row hω ha hph hD hI hrow
  intro hr
  have hD' := isConnectedSkew_rotate hD
  have k1 : (1 : ℤ) ≤ (span D : ℤ) - j := by omega
  have k2 : (span D : ℤ) - j < span (rotate D) := by rw [span_rotate]; omega
  have j1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have j2 : (j : ℤ) < span D := by exact_mod_cast hjM
  have h0 := (SkewRibbonPeriod.words_row hD' hr k1 k2).2
  have h1 : Xw (rotate D) ((span D : ℤ) - j) = 0 := by
    rw [Xw_of_mem (P := rotate D) k1 k2]; exact h0
  rw [Xw_rotate_eq hD (by omega) (by omega)] at h1
  have e : (span D : ℤ) - ((span D : ℤ) - j) = j := by ring
  rw [e, Yw_of_mem (P := D) j1 j2, SkewRibbonPeriod.words_eq_of_ribbon hD hI j1 j2,
    ← Xw_of_mem (P := D) j1 j2] at h1
  exact hne h1

/-- The interior marked words of the mate repeat at every window, given the live-window link. -/
theorem liveMarkedWords_of_link (hlink : LiveWindowCapLink) : LiveMarkedWords := by
  intro ω D H hω ha hp hph hD hI hD₂ hrow hH hWhole j r hj0 hjM hr0 hrw
  obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le hr0.le
  have hj₀ : j₀ ≤ span D := by exact_mod_cast hjM
  have hr₀ : 0 < r₀ := by exact_mod_cast hr0
  have hr₁ : r₀ < ω.width := by exact_mod_cast hrw
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hspan, -, -⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hM : 2 ≤ span D := two_le_span_of_two_le_card hD hD₂
  have hspanH : span H = span D * ω.period.toNat + ω.width :=
    (span_eq_of_cellSchur_eq hF hH hWhole).symm.trans hspan
  have fwd := fun {jj : ℕ} (h0 : 0 < jj) (h1 : jj < span D) =>
    ribbon_hh_no_tail_forward_stationary hlink hω ha hp hph hD hI hD₂ hrow hH hWhole h0 h1
  by_cases h0 : j₀ = 0
  · subst h0; simp
  rcases lt_or_eq_of_le hj₀ with hlt | heq
  · have := fwd (Nat.pos_of_ne_zero h0) hlt r₀ hr₀ hr₁
    exact_mod_cast this
  · -- the last window, through the half-turned reading
    obtain ⟨M', hM'⟩ : ∃ M', span D = M' + 1 := ⟨span D - 1, by omega⟩
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hr₁
    have hω' : ω.rotate.IsLegalNonempty := hω.rotate
    have ha' : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
    have hp' : 2 ≤ ω.rotate.period := by rwa [MarkedInner.period_rotate]
    have hph' : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
      simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
    have hD' := isConnectedSkew_rotate hD
    have hI' : SkewRibbonPeriod.interior (rotate D) = ∅ := by
      have hcard : (rotate D).card = D.card := by
        rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]
      rw [SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD'.1, hcard, span_rotate]
      exact (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD.1).mp hI
    have hD₂' : 2 ≤ (rotate D).card := by
      rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]; exact hD₂
    have hrow' := not_row_rotate_of_not_row hω ha hph hD hI hrow
    have hH' := isConnectedSkew_rotate hH
    have hWhole' : cellSchur (ω.rotate.compose (rotate D)) = cellSchur (rotate H) := by
      rw [MarkedInner.rotate_compose hD.2.1 ω, cellSchur_rotate, cellSchur_rotate]; exact hWhole
    have hM'pos : 0 < M' := by omega
    have hspan' : span (rotate D) = M' + 1 := by rw [span_rotate]; exact hM'
    have rot := ribbon_hh_no_tail_forward_stationary hlink hω' ha' hp' hph' hD' hI' hD₂' hrow' hH'
      hWhole' (j := M') hM'pos (by omega) (s + 1) (by omega) (by
        rw [MarkedInner.width_rotate]; omega)
    rw [MarkedInner.period_rotate] at rot
    have hf := fwd (jj := 1) (by omega) (by omega) r₀ hr₀ hr₁
    subst heq
    have hspanH' : (span H : ℤ) = ((M' + 1 : ℕ) : ℤ) * ω.period.toNat + ω.width := by
      rw [hspanH, hM']; push_cast; ring
    have hk : (0 : ℤ) ≤ ((M' * ω.period.toNat + (s + 1) : ℕ) : ℤ) := by positivity
    have hk' : ((M' * ω.period.toNat + (s + 1) : ℕ) : ℤ) ≤ span H := by
      rw [hspanH']; push_cast; nlinarith
    have hk2 : (0 : ℤ) ≤ ((s + 1 : ℕ) : ℤ) := by positivity
    have hk2' : ((s + 1 : ℕ) : ℤ) ≤ span H := by
      rw [hspanH']; push_cast; nlinarith
    obtain ⟨rx, ry⟩ := rot
    rw [Xw_rotate_eq hH hk hk', Xw_rotate_eq hH hk2 hk2'] at rx
    rw [Yw_rotate_eq hH hk hk', Yw_rotate_eq hH hk2 hk2'] at ry
    have hsZ : (ω.width : ℤ) = r₀ + s + 1 := by exact_mod_cast hs
    have e1 : (span H : ℤ) - ((M' * ω.period.toNat + (s + 1) : ℕ) : ℤ) =
        ((1 * ω.period.toNat + r₀ : ℕ) : ℤ) := by
      rw [hspanH', hsZ]; push_cast; ring
    have e2 : (span H : ℤ) - ((s + 1 : ℕ) : ℤ) =
        ((M' + 1 : ℕ) : ℤ) * (ω.period.toNat : ℤ) + r₀ := by
      rw [hspanH', hsZ]; push_cast; ring
    rw [e1, e2] at rx ry
    rw [hM']
    exact ⟨ry.symm.trans hf.1, rx.symm.trans hf.2⟩

/-- The ordinary no-tail ribbon-outer chart exit, conditional only on the live-window link. -/
theorem ribbonOrdinaryNoTailChartExit_of_link (hlink : LiveWindowCapLink) :
    RibbonOrdinaryNoTailChartExit :=
  ribbon_ordinary_no_tail_chart_exit
    (ribbonHHNoTailLiveExit_of_markedWords (liveMarkedWords_of_link hlink))

end SkewRestorationBash
