/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Coding.Reversal
import SkewGluing.MixedFold.Legal
import SkewGluing.OlsonHarris.Plan.MarkFacts.Band
import SkewRestorationBash.MixedFlagReturn

/-!
# Mixed mark legality from the actual flag profiles

The reconstructed mark in `subsec:two-mixed-tails-e51` uses the full connected flag profile
of the mark and one actual private band with its two singleton pins.  Construct the full
inner in the case-(d) frame, then use the whole turn for (c).  The actual cell intersection,
connected removals and bi-infinite hat condition are the `MixFoldDiag.legal` consumer.
-/

namespace SkewRestorationBash

open SkewGluing
open SkewGluing.Plan.MarkFacts (hasDiagonalShape_of_intervals)

private def flagLo (Y : Finset ℤ) (k : ℤ) : ℤ := 1 - ((Y.filter (· ≤ k)).card : ℤ)
private def flagHi (X : Finset ℤ) (k : ℤ) : ℤ := -(↑(X.filter (· ≤ k)).card : ℤ)

private theorem flagLo_step (Y : Finset ℤ) (k : ℤ) :
    flagLo Y (k - 1) - flagLo Y k = SkewRibbonPeriod.indicator Y k := by
  have h := SkewRibbonPeriod.card_filter_le_step Y k
  unfold flagLo
  omega

private theorem flagHi_step (X : Finset ℤ) (k : ℤ) :
    flagHi X (k - 1) - flagHi X k = SkewRibbonPeriod.indicator X k := by
  have h := SkewRibbonPeriod.card_filter_le_step X k
  unfold flagHi
  omega

private theorem flag_interval {X Y : Finset ℤ} {k : ℤ}
    (h : 0 < SkewRibbonPeriod.height X Y k) : flagLo Y k ≤ flagHi X k := by
  unfold SkewRibbonPeriod.height at h
  unfold flagLo flagHi
  omega

private theorem flag_singleton {X Y : Finset ℤ} {k : ℤ}
    (h : SkewRibbonPeriod.height X Y k = 1) : flagLo Y k = flagHi X k := by
  unfold SkewRibbonPeriod.height at h
  unfold flagLo flagHi
  omega

/-- Actual cells of the closed diagonal intervals, in content coordinates starting at zero. -/
def mixedIntervalCells (N : ℕ) (L R : ℤ → ℤ) : Diagram :=
  (Finset.Ico (0 : ℤ) N).biUnion fun a => (Finset.Icc (L a) (R a)).image fun i => (i, i + a)

private theorem mem_mixedIntervalCells {N : ℕ} {L R : ℤ → ℤ} (a r : ℤ) :
    (r, r + a) ∈ mixedIntervalCells N L R ↔ 0 ≤ a ∧ a < N ∧ L a ≤ r ∧ r ≤ R a := by
  simp only [mixedIntervalCells, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
    Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, i, hi, rfl, he⟩
    have : b = a := by omega
    subst b
    exact ⟨hb.1, hb.2, hi.1, hi.2⟩
  · rintro ⟨ha, han, hlo, hhi⟩
    exact ⟨a, ⟨ha, han⟩, r, ⟨hlo, hhi⟩, rfl, rfl⟩

private theorem mixedIntervalCells_lo {N : ℕ} {L R : ℤ → ℤ} {a : ℤ}
    (ha : 0 ≤ a) (han : a < N) (hLR : L a ≤ R a) :
    diagLo (mixedIntervalCells N L R) a = L a := by
  apply diagLo_eq_of ((mem_mixedIntervalCells a (L a)).mpr ⟨ha, han, le_rfl, hLR⟩)
  intro r hr
  exact ((mem_mixedIntervalCells a r).mp hr).2.2.1

private theorem mixedIntervalCells_hi {N : ℕ} {L R : ℤ → ℤ} {a : ℤ}
    (ha : 0 ≤ a) (han : a < N) (hLR : L a ≤ R a) :
    diagHi (mixedIntervalCells N L R) a = R a := by
  apply diagHi_eq_of ((mem_mixedIntervalCells a (R a)).mpr ⟨ha, han, hLR, le_rfl⟩)
  intro r hr
  exact ((mem_mixedIntervalCells a r).mp hr).2.2.2

/-- The connected diagram of the literal full closed rows and columns.  A common flag remains
in both prefixes; the height formula does not discard its movement of the interval. -/
def mixedFlagCells (w : ℕ) (X Y : Finset ℤ) : Diagram :=
  mixedIntervalCells w (flagLo Y) (flagHi X)

private theorem isIndicatorBit (S : Finset ℤ) (k : ℤ) :
    SkewRibbonPeriod.indicator S k = 0 ∨ SkewRibbonPeriod.indicator S k = 1 := by
  by_cases h : k ∈ S <;> simp [SkewRibbonPeriod.indicator, h]

set_option maxHeartbeats 800000 in
-- Constructing all diagonal and attachment data checks several independent interval boundaries.
/-- The literal mark and one actual private profile give a legal mixed (d) marked inner.
The two physical contacts are the zero low-step at `s` and the one low-step at `t` when
those positions are inside the marked band.  No end-window agreement is assumed. -/
theorem mixed_d_legal_of_flag_profiles {X Y U V : Finset ℤ} {q w : ℕ} {s t : ℤ}
    (hMark : MixedMarkedFlagProfile X Y w) (hPrivate : MixedMarkedFlagProfile U V (q - w : ℕ))
    (hwq : w < q) (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ w)
    (hLow : s < w → s ∉ Y) (hHigh : 0 < t → t ∈ Y) :
    ∃ ω : MarkedInner, ω.IsLegalNonempty ∧ ω.IsPhases s t ∧ ω.case = .d ∧
      ω.period = q ∧ ω.width = w ∧ ω.W = mixedFlagCells w X Y ∧
      ∃ v : ℤ × ℤ, content v = w ∧ ∀ x, (x ∈ ω.E ∧ (w : ℤ) ≤ content x ∧ content x < q) ↔
        x ∈ translate v (mixedFlagCells (q - w) U V) := by
  have hw : 1 ≤ w := by omega
  have hqwd : ((q - w : ℕ) : ℤ) = (q : ℤ) - w := by omega
  have hmain0 := flag_singleton hMark.lower_singleton
  have hmainLast := flag_singleton hMark.upper_singleton
  have hpriv0 := flag_singleton hPrivate.lower_singleton
  have hprivLast : flagLo V ((q : ℤ) - w - 1) = flagHi U ((q : ℤ) - w - 1) := by
    simpa only [hqwd] using flag_singleton hPrivate.upper_singleton
  let a := flagLo Y ((w : ℤ) - 1) - 1 - flagLo V 0
  let b := a + flagLo V ((q : ℤ) - w - 1) - flagLo Y 0
  let L (k : ℤ) := if k < w then flagLo Y k - (if s ≤ k then 1 else 0)
    else if k < q then a + flagLo V (k - w)
    else b + flagLo Y (k - q) - (if k - q < t then 1 else 0)
  let R (k : ℤ) := if k < w then flagHi X k else if k < q then a + flagHi U (k - w)
    else b + flagHi X (k - q)
  let E := mixedIntervalCells (q + w) L R
  have hLR (k : ℤ) (hk : 0 ≤ k) (hN : k < (q : ℤ) + w) : L k ≤ R k := by
    by_cases hkw : k < w
    · have h := flag_interval (hMark.positive k hk hkw)
      simp only [L, R, ite_eq_left hkw]
      split_ifs <;> omega
    · by_cases hkq : k < q
      · have hh : k - (w : ℤ) < ((q - w : ℕ) : ℤ) := by omega
        have h := flag_interval (hPrivate.positive (k - w) (by omega) hh)
        simp only [L, R, ite_eq_right hkw, ite_eq_left hkq]
        omega
      · have h := flag_interval (hMark.positive (k - q) (by omega) (by omega))
        simp only [L, R, ite_eq_right hkw, ite_eq_right hkq]
        split_ifs <;> omega
  have hlo k (hk : 0 ≤ k) (hn : k < (q : ℤ) + w) : diagLo E k = L k :=
    mixedIntervalCells_lo hk (by omega) (hLR k hk hn)
  have hhi k (hk : 0 ≤ k) (hn : k < (q : ℤ) + w) : diagHi E k = R k :=
    mixedIntervalCells_hi hk (by omega) (hLR k hk hn)
  have hLbottom (k : ℤ) (hk : 1 ≤ k) (hkw : k < w) :
      L (k - 1) - L k = 0 ∨ L (k - 1) - L k = 1 := by
    have hbefore : k - 1 < (w : ℤ) := by omega
    have hstep := flagLo_step Y k
    have hb := isIndicatorBit Y k
    simp only [L, ite_eq_left hkw, ite_eq_left hbefore]
    by_cases he : k = s
    · have hz : SkewRibbonPeriod.indicator Y k = 0 := by
        unfold SkewRibbonPeriod.indicator
        exact ite_eq_right (fun hm => hLow (by omega) (he ▸ hm))
      have hfront : ¬s ≤ k - 1 := by omega
      rw [ite_eq_right hfront, ite_eq_left (show s ≤ k by omega)]
      right
      omega
    · by_cases hsk : s ≤ k
      · have hfront : s ≤ k - 1 := by omega
        rw [ite_eq_left hfront, ite_eq_left hsk]
        omega
      · have hfront : ¬s ≤ k - 1 := by omega
        rw [ite_eq_right hfront, ite_eq_right hsk]
        omega
  have hPrivStart : L w = flagLo Y ((w : ℤ) - 1) - 1 ∧ L w = R w := by
    have hn : ¬ (w : ℤ) < w := lt_irrefl _
    have hlt : (w : ℤ) < q := by omega
    simp only [L, R, ite_eq_right hn, ite_eq_left hlt, sub_self]
    constructor
    · dsimp only [a]
      omega
    · rw [hpriv0]
  have hPrivEnd : L ((q : ℤ) - 1) = a + flagLo V ((q : ℤ) - w - 1) ∧
      L ((q : ℤ) - 1) = R ((q : ℤ) - 1) := by
    have hn : ¬ (q : ℤ) - 1 < w := by omega
    have hlt : (q : ℤ) - 1 < q := by omega
    simp only [L, R, ite_eq_right hn, ite_eq_left hlt]
    have he : (q : ℤ) - 1 - w = (q : ℤ) - w - 1 := by omega
    simp [he, hprivLast]
  have hUpperStart : R q = R ((q : ℤ) - 1) ∧
      L q = L ((q : ℤ) - 1) - (if 0 < t then 1 else 0) := by
    have hn : ¬ (q : ℤ) < w := by omega
    have hRq : R q = b + flagHi X 0 := by simp [R, hn]
    have hLq : L q = b + flagLo Y 0 - (if 0 < t then 1 else 0) := by simp [L, hn]
    rw [hRq, hLq]
    rw [← hPrivEnd.2, hPrivEnd.1, ← hmain0]
    dsimp only [b]
    constructor <;> omega
  have hLupper (k : ℤ) (hqk : (q : ℤ) < k) :
      L (k - 1) - L k = 0 ∨ L (k - 1) - L k = 1 := by
    have h₁ : ¬k < (w : ℤ) := by omega
    have h₂ : ¬k - 1 < (w : ℤ) := by omega
    have h₃ : ¬k < (q : ℤ) := by omega
    have h₄ : ¬k - 1 < (q : ℤ) := by omega
    simp only [L, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄]
    have hstep := flagLo_step Y (k - q)
    have hb := isIndicatorBit Y (k - q)
    have he : k - 1 - (q : ℤ) = k - q - 1 := by omega
    rw [he]
    by_cases hEq : k - (q : ℤ) = t
    · have hz : SkewRibbonPeriod.indicator Y (k - q) = 1 := by
        unfold SkewRibbonPeriod.indicator
        exact ite_eq_left (hEq.symm ▸ hHigh (by omega))
      rw [ite_eq_left (show k - (q : ℤ) - 1 < t by omega),
        ite_eq_right (show ¬k - (q : ℤ) < t by omega)]
      left
      omega
    · by_cases hlt : k - (q : ℤ) < t
      · rw [ite_eq_left (show k - (q : ℤ) - 1 < t by omega), ite_eq_left hlt]
        omega
      · rw [ite_eq_right (show ¬k - (q : ℤ) - 1 < t by omega), ite_eq_right hlt]
        omega
  have hsteps (k : ℤ) (hk : 1 ≤ k) :
      (L (k - 1) - L k = 0 ∨ L (k - 1) - L k = 1) ∧
        (R (k - 1) - R k = 0 ∨ R (k - 1) - R k = 1) := by
    by_cases hkw : k < w
    · refine ⟨hLbottom k hk hkw, ?_⟩
      have hh : k - 1 < (w : ℤ) := by omega
      rw [show R (k - 1) = flagHi X (k - 1) by simp [R, hh],
        show R k = flagHi X k by simp [R, hkw], flagHi_step]
      exact isIndicatorBit X k
    · by_cases hew : k = w
      · subst k
        have hh : (w : ℤ) - 1 < w := by omega
        have he : R w = flagLo Y ((w : ℤ) - 1) - 1 := hPrivStart.2.symm.trans hPrivStart.1
        rw [hPrivStart.1, he]
        simp only [L, R, ite_eq_left hh, ← hmainLast]
        split_ifs <;> omega
      · by_cases hkq : k < q
        · have hw₀ : ¬ k - 1 < (w : ℤ) := by omega
          have hq₀ : k - 1 < (q : ℤ) := by omega
          have he : k - 1 - (w : ℤ) = k - w - 1 := by omega
          simp only [L, R, ite_eq_right hw₀, ite_eq_right hkw, ite_eq_left hq₀,
            ite_eq_left hkq, he]
          have ha := flagLo_step V (k - w)
          have hb := flagHi_step U (k - w)
          have hc := isIndicatorBit V (k - w)
          have hd := isIndicatorBit U (k - w)
          omega
        · by_cases heq : k = q
          · subst k
            rw [hUpperStart.1, hUpperStart.2]
            split_ifs <;> omega
          · refine ⟨hLupper k (by omega), ?_⟩
            have h₁ : ¬k - 1 < (w : ℤ) := by omega
            have h₂ : ¬k - 1 < (q : ℤ) := by omega
            have he : k - 1 - (q : ℤ) = k - q - 1 := by omega
            simp only [R, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right hkw, ite_eq_right hkq, he]
            have ha := flagHi_step X (k - q)
            have hb := isIndicatorBit X (k - q)
            omega
  have hfirst : L 0 = R 0 := by
    have hx : (0 : ℤ) < w := by omega
    have hnot : ¬s ≤ 0 := by omega
    simp only [L, R, ite_eq_left hx, ite_eq_right hnot, sub_zero, hmain0]
  have hlast : L (((q + w : ℕ) : ℤ) - 1) = R (((q + w : ℕ) : ℤ) - 1) := by
    -- The casts in this step refer to the last occupied content, not the closing flag.
    have h₁ : ¬ ((q + w : ℕ) : ℤ) - 1 < w := by omega
    have h₂ : ¬ ((q + w : ℕ) : ℤ) - 1 < q := by omega
    have h₃ : ¬ (w : ℤ) - 1 < t := by omega
    have he : ((q + w : ℕ) : ℤ) - 1 - q = (w : ℤ) - 1 := by omega
    simp only [L, R, ite_eq_right h₁, ite_eq_right h₂, he, ite_eq_right h₃, sub_zero, hmainLast]
  have hshape : HasDiagonalShape E := by
    apply hasDiagonalShape_of_intervals (c := 0) (n := q + w) (L := L) (R := R) (by omega)
    · intro k i
      simpa only [zero_add] using mem_mixedIntervalCells (N := q + w) (L := L) (R := R) k i
    · intro k hk hn
      exact hLR k hk (by omega)
    · exact fun k hk _ => (hsteps k hk).1
    · exact fun k hk _ => (hsteps k hk).2
    · exact hfirst
    · exact hlast
  have hE : IsConnectedSkew E := isConnectedSkew_iff_diagonal.mpr hshape
  have hcontents k : k ∈ contents E ↔ 0 ≤ k ∧ k < (q : ℤ) + w := by
    rw [mem_contents_iff]
    constructor
    · rintro ⟨i, hi⟩
      have h := (mem_mixedIntervalCells (N := q + w) (L := L) (R := R) k i).mp hi
      exact ⟨h.1, by omega⟩
    · intro h
      refine ⟨L k, (mem_mixedIntervalCells (N := q + w) (L := L) (R := R) k (L k)).mpr
        ⟨h.1, by omega, le_rfl, hLR k h.1 h.2⟩⟩
  have hMin : minContent E = 0 := by
    have hm := (hcontents _).mp (minContent_mem hE.2.1)
    have h := minContent_le ((hcontents 0).mpr ⟨le_rfl, by omega⟩)
    omega
  have hMax : maxContent E = (q : ℤ) + w - 1 := by
    have hm := (hcontents _).mp (maxContent_mem hE.2.1)
    have h := le_maxContent ((hcontents ((q : ℤ) + w - 1)).mpr ⟨by omega, by omega⟩)
    omega
  have hSpan : (span E : ℤ) = q + w := by
    rw [span_eq_of_isConnectedSkew hE, hMin, hMax]
    omega
  have hcapA : L (s - 1) - L s = 1 := by
    have hprev : s - 1 < (w : ℤ) := by omega
    have hpre : ¬s ≤ s - 1 := by omega
    by_cases hsw : s < w
    · simp only [L, ite_eq_left hprev, ite_eq_left hsw, ite_eq_right hpre, sub_zero,
        ite_eq_left (show s ≤ s from le_rfl)]
      have hstep := flagLo_step Y s
      rw [SkewRibbonPeriod.indicator, ite_eq_right (hLow hsw)] at hstep
      omega
    · have he : s = (w : ℤ) := by omega
      rw [he, hPrivStart.1]
      simp only [L, ite_eq_left (show (w : ℤ) - 1 < w by omega)]
      split_ifs <;> omega
  have hcapH1 (hT : 1 ≤ t) : L ((q : ℤ) + t - 1) = L ((q : ℤ) + t) := by
    have hg₁ : ¬ (q : ℤ) + t - 1 < w := by omega
    have hg₂ : ¬ (q : ℤ) + t < w := by omega
    have hq₁ : ¬ (q : ℤ) + t - 1 < q := by omega
    have hq₂ : ¬ (q : ℤ) + t < q := by omega
    have ha : (q : ℤ) + t - 1 - q = t - 1 := by omega
    have hb : (q : ℤ) + t - q = t := by omega
    simp only [L, ite_eq_right hg₁, ite_eq_right hg₂, ite_eq_right hq₁, ite_eq_right hq₂,
      ha, hb, ite_eq_left (show t - 1 < t by omega), ite_eq_right (lt_irrefl t), sub_zero]
    have hstep := flagLo_step Y t
    rw [SkewRibbonPeriod.indicator, ite_eq_left (hHigh (by omega))] at hstep
    omega
  have hdiag : MixFoldDiag E q w b s t := by
    refine ⟨hE, hMin, hSpan, hw, hwq, ht, hts, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk hkw
      rw [hhi k hk (by omega), hhi (k + q) (by omega) (by omega)]
      have h₁ : ¬ k + (q : ℤ) < w := by omega
      have h₂ : ¬ k + (q : ℤ) < q := by omega
      simp [R, hkw, h₁, h₂, add_comm]
    · intro k hk hkw
      rw [hlo k hk (by omega), hlo (k + q) (by omega) (by omega)]
      have h₁ : ¬ k + (q : ℤ) < w := by omega
      have h₂ : ¬ k + (q : ℤ) < q := by omega
      simp only [L, ite_eq_left hkw, ite_eq_right h₁, ite_eq_right h₂, add_sub_cancel_right]
      split_ifs <;> omega
    · rw [hlo w (by omega) (by omega), hhi w (by omega) (by omega)]
      exact hPrivStart.2
    · rw [hlo ((q : ℤ) - 1) (by omega) (by omega), hhi ((q : ℤ) - 1) (by omega) (by omega)]
      exact hPrivEnd.2
    · rw [hlo (s - 1) (by omega) (by omega), hlo s (by omega) (by omega)]
      exact hcapA
    · intro _
      rw [hhi ((q : ℤ) - 1) (by omega) (by omega), hhi q (by omega) (by omega)]
      exact hUpperStart.1.symm
    · intro hT
      rw [hlo ((q : ℤ) + t - 1) (by omega) (by omega), hlo ((q : ℤ) + t) (by omega) (by omega)]
      exact hcapH1 hT
  refine ⟨mixFoldMark E q b, hdiag.legal.1, hdiag.legal.2, rfl, MixFoldDiag.period_eq,
    hdiag.width_eq, ?_, ⟨(a, a + (w : ℤ)), by simp [content], ?_⟩⟩
  · ext x
    obtain ⟨i, j⟩ := x
    let k := j - i
    have hcell : (i, j) = (i, i + k) := by congr 1; dsimp [k]; omega
    rw [hdiag.mem_W, hcell]
    have hc : content (i, i + k) = k := by simp [content]
    rw [hc]
    change (0 ≤ k ∧ k < (w : ℤ) ∧ diagLo E k + (if k < s then 0 else 1) ≤ i ∧
      i ≤ diagHi E k) ↔ (i, i + k) ∈ mixedIntervalCells w (flagLo Y) (flagHi X)
    rw [mem_mixedIntervalCells]
    by_cases hk : 0 ≤ k ∧ k < (w : ℤ)
    · rw [hlo k hk.1 (by omega), hhi k hk.1 (by omega)]
      simp only [hk.1, hk.2, true_and, L, R, ite_eq_left hk.2]
      split_ifs <;> omega
    · constructor
      · intro hm
        exact (hk ⟨hm.1, hm.2.1⟩).elim
      · intro hm
        exact (hk ⟨hm.1, hm.2.1⟩).elim
  · intro x
    obtain ⟨i, j⟩ := x
    let k := j - i
    have hcell : (i, j) = (i, i + k) := by congr 1; dsimp [k]; omega
    change ((i, j) ∈ E ∧ (w : ℤ) ≤ k ∧ k < q) ↔
      (i, j) ∈ translate (a, a + (w : ℤ)) (mixedFlagCells (q - w) U V)
    rw [mem_translate, hcell]
    have he : (i, i + k) - (a, a + (w : ℤ)) = (i - a, (i - a) + (k - w)) := by
      apply Prod.ext
      · rfl
      · change i + k - (a + w) = i - a + (k - w)
        omega
    rw [he]
    change ((i, i + k) ∈ mixedIntervalCells (q + w) L R ∧ (w : ℤ) ≤ k ∧ k < q) ↔
      (i - a, (i - a) + (k - w)) ∈ mixedIntervalCells (q - w) (flagLo V) (flagHi U)
    rw [mem_mixedIntervalCells, mem_mixedIntervalCells]
    by_cases hk : (w : ℤ) ≤ k ∧ k < (q : ℤ)
    · have hn : ¬k < (w : ℤ) := by omega
      have hl : L k = a + flagLo V (k - w) := by
        simp only [L, ite_eq_right hn, ite_eq_left hk.2]
      have hr : R k = a + flagHi U (k - w) := by
        simp only [R, ite_eq_right hn, ite_eq_left hk.2]
      rw [hl, hr]
      constructor
      · rintro ⟨⟨_, _, hlo', hhi'⟩, _, _⟩
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rintro ⟨_, _, hlo', hhi'⟩
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, hk.1, hk.2⟩
    · constructor
      · intro hm
        exact (hk hm.2).elim
      · intro hm
        have h := hm.1
        have h' := hm.2.1
        exact (hk ⟨by omega, by omega⟩).elim

private theorem reflected_prefix (S : Finset ℤ) (w k : ℤ) :
    ((mixedReflectFlags w S).filter (· ≤ k)).card + (S.filter (· ≤ w - 1 - k)).card = S.card := by
  have hf : Function.Injective (fun i : ℤ => w - i) := by
    intro a b h
    change w - a = w - b at h
    omega
  rw [mixedReflectFlags, Finset.filter_image, Finset.card_image_of_injective _ hf]
  have he : S.filter (fun i => w - i ≤ k) = S.filter (fun i => ¬ i ≤ w - 1 - k) := by
    ext i
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hi, hbound⟩ <;> exact ⟨hi, by omega⟩
  rw [he, add_comm]
  exact Finset.card_filter_add_card_filter_not _

private theorem reflect_mixed_profile {X Y : Finset ℤ} {w : ℤ}
    (h : MixedMarkedFlagProfile X Y w) :
    MixedMarkedFlagProfile (mixedReflectFlags w Y) (mixedReflectFlags w X) w := by
  have hf : Function.Injective (fun i : ℤ => w - i) := by
    intro a b hh
    change w - a = w - b at hh
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mixedReflectFlags
    rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hf]
    exact h.square.symm
  · intro i hi
    obtain ⟨h0, hw⟩ := h.cols_on_band _ (mem_mixedReflectFlags.mp hi)
    omega
  · intro i hi
    obtain ⟨h0, hw⟩ := h.rows_on_band _ (mem_mixedReflectFlags.mp hi)
    omega
  · simpa using And.intro h.upper_flags.2 h.upper_flags.1
  · simpa using And.intro h.lower_flags.2 h.lower_flags.1
  · intro k hk hkw
    rw [height_mixed_reflect h.square]
    exact h.positive _ (by omega) (by omega)
  · rw [height_mixed_reflect h.square, sub_zero]
    exact h.upper_singleton
  · rw [height_mixed_reflect h.square, sub_self]
    exact h.lower_singleton

/-- Reflection of the actual closed flags is the whole cell turn, with the displayed
translation returning the first occupied content to zero. -/
theorem mixedFlagCells_reflect {X Y : Finset ℤ} {w : ℕ} (hsquare : X.card = Y.card) :
    mixedFlagCells w (mixedReflectFlags w Y) (mixedReflectFlags w X) =
      translate (1 - (X.card : ℤ), 1 - (X.card : ℤ) + ((w : ℤ) - 1))
        (SkewGluing.rotate (mixedFlagCells w X Y)) := by
  ext x
  obtain ⟨i, j⟩ := x
  let k := j - i
  let r : ℤ := 1 - (X.card : ℤ)
  have hcell : (i, j) = (i, i + k) := by congr 1; dsimp [k]; omega
  rw [mem_translate, mem_rotate, hcell]
  have he : -((i, i + k) - (r, r + ((w : ℤ) - 1))) =
      (r - i, (r - i) + ((w : ℤ) - 1 - k)) := by
    apply Prod.ext
    · change -(i - r) = r - i
      omega
    · change -(i + k - (r + ((w : ℤ) - 1))) = r - i + ((w : ℤ) - 1 - k)
      omega
  change (i, i + k) ∈ mixedFlagCells w (mixedReflectFlags w Y) (mixedReflectFlags w X) ↔
    -((i, i + k) - (r, r + ((w : ℤ) - 1))) ∈ mixedFlagCells w X Y
  rw [he]
  unfold mixedFlagCells
  rw [mem_mixedIntervalCells, mem_mixedIntervalCells]
  have hx := reflected_prefix X w k
  have hy := reflected_prefix Y w k
  unfold flagLo flagHi
  dsimp only [r]
  omega

/-- A recovered mixed (c) mark and the actual private profile reconstruct an actual legal
case-(c) marked inner.  The flag at `s` and the vacancy at `t` are exactly the insert/erase
from the deficient reading.  The middle window is a translate of the actual private diagram,
not merely a second diagram of the same span or occupied size. -/
theorem mixed_c_legal_of_flag_profiles {X Y U V : Finset ℤ} {q w : ℕ} {s t : ℤ}
    (hMark : MixedMarkedFlagProfile X Y w) (hPrivate : MixedMarkedFlagProfile U V (q - w : ℕ))
    (hwq : w < q) (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ w)
    (htVacant : t ∉ X) (hsPresent : s ∈ X) :
    ∃ ω : MarkedInner, ω.IsLegalNonempty ∧ ω.IsPhases s t ∧ ω.case = .c ∧
      ω.period = q ∧ ω.width = w ∧
      (∃ z : ℤ × ℤ, ω.W = translate z (mixedFlagCells w X Y)) ∧
      ∃ v : ℤ × ℤ, ∀ x, (x ∈ ω.E ∧ -(q : ℤ) < content x ∧ content x ≤ -(w : ℤ)) ↔
        x ∈ translate v (mixedFlagCells (q - w) U V) := by
  have hL : (w : ℤ) - t < w → (w : ℤ) - t ∉ mixedReflectFlags w X := by
    intro _ hm
    apply htVacant
    simpa using mem_mixedReflectFlags.mp hm
  have hR : 0 < (w : ℤ) - s → (w : ℤ) - s ∈ mixedReflectFlags w X := by
    intro _
    apply mem_mixedReflectFlags.mpr
    simpa using hsPresent
  obtain ⟨ν, hν, hph, hcase, hperiod, hwidth, hmark, v, _, hp⟩ :=
    mixed_d_legal_of_flag_profiles (reflect_mixed_profile hMark) (reflect_mixed_profile hPrivate)
      hwq (t := (w : ℤ) - s) (s := (w : ℤ) - t) (by omega) (by omega) (by omega) hL hR
  have hphr := hν.isPhases_rotate hph
  have hwZ : ν.widthZ = w := by unfold MarkedInner.widthZ; rw [hwidth]
  rw [hwZ, show (w : ℤ) - (w - s) = s by omega, show (w : ℤ) - (w - t) = t by omega] at hphr
  refine ⟨ν.rotate, hν.rotate, hphr, ?_, ν.period_rotate.trans hperiod, ν.width_rotate.trans hwidth,
    ?_, ?_⟩
  · change ν.case.rotate = .c
    rw [hcase]
    rfl
  · change ∃ z, SkewGluing.rotate (translate ν.v ν.W) = translate z (mixedFlagCells w X Y)
    rw [hmark, mixedFlagCells_reflect hMark.square, rotate_translate_eq, rotate_translate_eq,
      SkewGluing.rotate_rotate, translate_translate]
    exact ⟨_, rfl⟩
  · refine ⟨-v + -(1 - (U.card : ℤ), 1 - (U.card : ℤ) + (((q - w : ℕ) : ℤ) - 1)), ?_⟩
    intro x
    have hc : content (-x) = -content x := by
      rcases x with ⟨a, b⟩
      change -b - -a = -(b - a)
      omega
    have hcoord : (-(q : ℤ) < content x ∧ content x ≤ -(w : ℤ)) ↔
        (w : ℤ) ≤ content (-x) ∧ content (-x) < q := by rw [hc]; omega
    change (x ∈ SkewGluing.rotate ν.E ∧ -(q : ℤ) < content x ∧ content x ≤ -(w : ℤ)) ↔ _
    rw [mem_rotate, hcoord, hp (-x), ← mem_rotate, mixedFlagCells_reflect hPrivate.square,
      rotate_translate_eq, rotate_translate_eq, SkewGluing.rotate_rotate, translate_translate]

/-- Close the actual weak private lists with the genuine exterior pin flags.  The support
condition is open because these are the proper lists of the private band.  The pins may be
on the same occupied diagonal. -/
theorem mixed_private_flag_profile {U V : Finset ℤ} {d : ℤ} (hd : 0 < d)
    (hsquare : U.card = V.card)
    (hU : ∀ i ∈ U, 0 < i ∧ i < d) (hV : ∀ i ∈ V, 0 < i ∧ i < d)
    (hweak : ∀ k, 0 ≤ SkewRibbonPeriod.height U V k) :
    MixedMarkedFlagProfile (insert d U) (insert 0 V) d := by
  have hdU : d ∉ U := fun h => (lt_irrefl d) (hU d h).2
  have hdV : d ∉ V := fun h => (lt_irrefl d) (hV d h).2
  have h0U : 0 ∉ U := fun h => (lt_irrefl (0 : ℤ)) (hU 0 h).1
  have h0V : 0 ∉ V := fun h => (lt_irrefl (0 : ℤ)) (hV 0 h).1
  have hHeight (k : ℤ) (hk : 0 ≤ k) (hkd : k < d) :
      SkewRibbonPeriod.height (insert d U) (insert 0 V) k =
        SkewRibbonPeriod.height U V k + 1 := by
    have hnot : 0 ∉ V.filter (· ≤ k) := fun h => h0V (Finset.mem_filter.mp h).1
    unfold SkewRibbonPeriod.height
    rw [Finset.filter_insert, ite_eq_left hk, Finset.card_insert_of_notMem hnot,
      Finset.filter_insert, ite_eq_right (not_le_of_gt hkd)]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hdU, Finset.card_insert_of_notMem h0V, hsquare]
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨hd.le, le_rfl⟩
    · exact ⟨(hU i hi).1.le, (hU i hi).2.le⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨le_rfl, hd.le⟩
    · exact ⟨(hV i hi).1.le, (hV i hi).2.le⟩
  · exact ⟨by simp [show (0 : ℤ) ≠ d by omega, h0U], Finset.mem_insert_self _ _⟩
  · exact ⟨Finset.mem_insert_self _ _, by simp [hd.ne', hdV]⟩
  · intro k hk hkd
    rw [hHeight k hk hkd]
    have := hweak k
    omega
  · have hU0 : U.filter (· ≤ (0 : ℤ)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i hi => not_le_of_gt (hU i hi).1
    have hV0 : V.filter (· ≤ (0 : ℤ)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i hi => not_le_of_gt (hV i hi).1
    rw [hHeight 0 le_rfl hd]
    unfold SkewRibbonPeriod.height
    rw [hU0, hV0]
    norm_num
  · have hUlast : U.filter (· ≤ d - 1) = U := Finset.filter_eq_self.mpr fun i hi => by
      have := (hU i hi).2
      omega
    have hVlast : V.filter (· ≤ d - 1) = V := Finset.filter_eq_self.mpr fun i hi => by
      have := (hV i hi).2
      omega
    rw [hHeight (d - 1) (by omega) (by omega)]
    unfold SkewRibbonPeriod.height
    rw [hUlast, hVlast, hsquare]
    omega

/-- The literal compensated cap operations and one actual weak private band give the legal
case-(c) mark in `subsec:two-mixed-tails-e51`.  The paired weight comparison and weak cut
boards are the inputs; no contact placement, matching marked windows, or legality is assumed. -/
theorem mixed_c_legal_of_cap_moves
    {X Y L I R C U V : Finset ℤ} {q w : ℕ} {t s : ℤ}
    (hwq : w < q) (hsource : t < s) (hsquare : X.card = Y.card)
    (hx : ∀ i ∈ X, 0 ≤ i ∧ i ≤ (w : ℤ)) (hy : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ (w : ℤ))
    (hb : ∀ i ∈ C, 0 ≤ i ∧ i ≤ (w : ℤ)) (hc0 : 0 ∉ C)
    (hdel : MixedCapDeletes X Y L I)
    (hkeep : MixedCapKeepsRows (mixedReflectFlags w Y) (mixedReflectFlags w X) R C)
    (hZ : ∀ k, 0 ≤ SkewRibbonPeriod.height X Y k)
    (hL : ∀ k, 0 ≤ SkewRibbonPeriod.height L I k)
    (hR : ∀ k, 0 ≤ SkewRibbonPeriod.height R C k)
    (hweight : mixedFlagWeight L I + mixedFlagWeight R C =
      mixedFlagWeight X Y + mixedFlagWeight (mixedReflectFlags w Y) (mixedReflectFlags w X) +
        (s - t - w))
    (hPrivateSquare : U.card = V.card)
    (hU : ∀ i ∈ U, 0 < i ∧ i < ((q - w : ℕ) : ℤ))
    (hV : ∀ i ∈ V, 0 < i ∧ i < ((q - w : ℕ) : ℤ))
    (hPrivate : ∀ k, 0 ≤ SkewRibbonPeriod.height U V k) :
    ∃ (t' s' : ℤ) (ω : MarkedInner), t' ∈ X ∧ s' ∉ X ∧ s' - t' = s - t ∧
      ω.IsLegalNonempty ∧ ω.IsPhases s' t' ∧ ω.case = .c ∧ ω.period = q ∧ ω.width = w ∧
      (∃ z : ℤ × ℤ, ω.W = translate z (mixedFlagCells w (insert s' (X.erase t')) Y)) ∧
      ∃ v : ℤ × ℤ, ∀ x, (x ∈ ω.E ∧ -(q : ℤ) < content x ∧ content x ≤ -(w : ℤ)) ↔
        x ∈ translate v (mixedFlagCells (q - w) (insert ((q - w : ℕ) : ℤ) U) (insert 0 V)) := by
  obtain ⟨t', s', ht', hs', _, _, ht0, hts, hsw, hdist, _, _, _, _, hMark, _⟩ :=
    mixed_mark_flags_of_cap_moves (w := (w : ℤ)) (by omega) hsource hsquare
      hx hy hb hc0 hdel hkeep hZ hL hR hweight
  have hPrivate' := mixed_private_flag_profile (show 0 < ((q - w : ℕ) : ℤ) by omega)
    hPrivateSquare hU hV hPrivate
  have htVacant : t' ∉ insert s' (X.erase t') := by
    simp [hts.ne]
  obtain ⟨ω, hl, hph, hcase, hp, hw, hmark, hpriv⟩ := mixed_c_legal_of_flag_profiles hMark hPrivate'
    hwq ht0 hts hsw htVacant (Finset.mem_insert_self _ _)
  exact ⟨t', s', ω, ht', hs', hdist, hl, hph, hcase, hp, hw, hmark, hpriv⟩

end SkewRestorationBash
