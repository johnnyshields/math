/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedCase

/-!
# Flag profile of a connected skew diagram

A connected skew diagram of span \(w\) is the translate of the closed-flag diagram
`mixedFlagCells w X Y` for the flag sets \(X\), \(Y\) read off its diagonal steps, and
`(X, Y)` is a `MixedMarkedFlagProfile`.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

private def fLo (Y : Finset ℤ) (k : ℤ) : ℤ := 1 - ((Y.filter (· ≤ k)).card : ℤ)
private def fHi (X : Finset ℤ) (k : ℤ) : ℤ := -((X.filter (· ≤ k)).card : ℤ)

private theorem mem_mfc {w : ℕ} {X Y : Finset ℤ} (a r : ℤ) :
    (r, r + a) ∈ mixedFlagCells w X Y ↔ 0 ≤ a ∧ a < w ∧ fLo Y a ≤ r ∧ r ≤ fHi X a := by
  unfold mixedFlagCells mixedIntervalCells
  simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, i, hi, rfl, he⟩
    have : b = a := by omega
    subst this
    exact ⟨hb.1, hb.2, hi.1, hi.2⟩
  · rintro ⟨ha, han, hlo, hhi⟩
    exact ⟨a, ⟨ha, han⟩, r, ⟨hlo, hhi⟩, rfl, rfl⟩

/-- A connected skew diagram is the translate of its closed-flag diagram, with flags read from
the steps of its diagonals. -/
theorem connected_skew_flag_decode {W : Diagram} (hW : IsConnectedSkew W) :
    ∃ (X Y : Finset ℤ) (z : ℤ × ℤ), W = translate z (mixedFlagCells (span W) X Y) ∧
      MixedMarkedFlagProfile X Y (span W) ∧
      (∀ k : ℤ, 1 ≤ k → k < span W → (k ∈ Y ↔ bitA W (minContent W + k) = 1)) ∧
      (∀ k : ℤ, 1 ≤ k → k < span W → (k ∈ X ↔ bitB W (minContent W + k) = 1)) := by
  classical
  have hD := isConnectedSkew_iff_diagonal.mp hW
  set m := minContent W with hm
  set w := span W with hwdef
  have hspan : (w : ℤ) = maxContent W - m + 1 := span_eq_of_isConnectedSkew hW
  have hmM : m ≤ maxContent W := minContent_le (maxContent_mem hD.1)
  have hw1 : 1 ≤ (w : ℤ) := by omega
  have hc (k : ℤ) : k ∈ contents W ↔ m ≤ k ∧ k ≤ m + w - 1 := by
    rw [hD.mem_contents_iff]
    omega
  let lo (a : ℤ) : ℤ := diagLo W (m + a)
  let hi (a : ℤ) : ℤ := diagHi W (m + a)
  have hbits (k : ℤ) (h1 : 1 ≤ k) (h2 : k < w) :
      (bitA W (m + k) = 0 ∨ bitA W (m + k) = 1) ∧ (bitB W (m + k) = 0 ∨ bitB W (m + k) = 1) := by
    have := hD.2.2.2.1 (m + k) ((hc _).mpr ⟨by omega, by omega⟩)
      ((hc _).mpr ⟨by omega, by omega⟩)
    simpa using this
  have hend0 : lo 0 = hi 0 := by
    have := hD.2.2.2.2 m ((hc _).mpr ⟨le_rfl, by omega⟩)
      (Or.inl (fun h => by have := (hc _).mp h; omega))
    simpa [lo, hi] using this
  have hend1 : lo (w - 1) = hi (w - 1) := by
    have := hD.2.2.2.2 (m + (w - 1)) ((hc _).mpr ⟨by omega, by omega⟩)
      (Or.inr (fun h => by have := (hc _).mp h; omega))
    simpa [lo, hi] using this
  have hlohi (a : ℤ) (h0 : 0 ≤ a) (h1 : a < w) : lo a ≤ hi a :=
    diagLo_le_diagHi ((hc _).mpr ⟨by omega, by omega⟩)
  let Y : Finset ℤ := (Finset.Icc (0 : ℤ) (w - 1)).filter fun k => k = 0 ∨ bitA W (m + k) = 1
  let X : Finset ℤ := insert (w : ℤ)
    ((Finset.Icc (1 : ℤ) (w - 1)).filter fun k => bitB W (m + k) = 1)
  have hYmem (k : ℤ) : k ∈ Y ↔ 0 ≤ k ∧ k ≤ w - 1 ∧ (k = 0 ∨ bitA W (m + k) = 1) := by
    simp only [Y, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have hXmem (k : ℤ) : k ∈ X ↔ k = w ∨ (1 ≤ k ∧ k ≤ w - 1 ∧ bitB W (m + k) = 1) := by
    simp only [X, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have hYind (k : ℤ) (h1 : 1 ≤ k) (h2 : k < w) : SkewRibbonPeriod.indicator Y k = bitA W (m + k) := by
    unfold SkewRibbonPeriod.indicator
    rcases (hbits k h1 h2).1 with h | h
    · have : k ∉ Y := fun hk => by
        rcases (hYmem k).mp hk with ⟨_, _, h' | h'⟩ <;> omega
      simp [this, h]
    · have : k ∈ Y := (hYmem k).mpr ⟨by omega, by omega, Or.inr h⟩
      simp [this, h]
  have hXind (k : ℤ) (h1 : 1 ≤ k) (h2 : k < w) : SkewRibbonPeriod.indicator X k = bitB W (m + k) := by
    unfold SkewRibbonPeriod.indicator
    rcases (hbits k h1 h2).2 with h | h
    · have : k ∉ X := fun hk => by
        rcases (hXmem k).mp hk with h' | ⟨_, _, h'⟩ <;> omega
      simp [this, h]
    · have : k ∈ X := (hXmem k).mpr (Or.inr ⟨h1, by omega, h⟩)
      simp [this, h]
  have hfLo : ∀ n : ℕ, (n : ℤ) ≤ w - 1 → fLo Y n = lo n - lo 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      have : Y.filter (· ≤ (0 : ℤ)) = {0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hk, hk0⟩
          have := ((hYmem k).mp hk).1
          omega
        · rintro rfl
          exact ⟨(hYmem 0).mpr ⟨le_rfl, by omega, Or.inl rfl⟩, le_rfl⟩
      simp [fLo, this, lo]
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      have hs := SkewRibbonPeriod.card_filter_le_step Y ((n + 1 : ℕ) : ℤ)
      have hb := hYind ((n + 1 : ℕ) : ℤ) (by push_cast; omega) (by push_cast; omega)
      unfold bitA at hb
      have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
      rw [e] at hs
      simp only [fLo] at h ⊢
      have e2 : m + ((n + 1 : ℕ) : ℤ) - 1 = m + n := by push_cast; ring
      rw [e2] at hb
      simp only [lo] at h ⊢
      omega
  have hfHi : ∀ n : ℕ, (n : ℤ) ≤ w - 1 → fHi X n = hi n - hi 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      have : X.filter (· ≤ (0 : ℤ)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro k hk
        rcases (hXmem k).mp hk with h | ⟨h, _⟩ <;> omega
      simp [fHi, this, hi]
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      have hs := SkewRibbonPeriod.card_filter_le_step X ((n + 1 : ℕ) : ℤ)
      have hb := hXind ((n + 1 : ℕ) : ℤ) (by push_cast; omega) (by push_cast; omega)
      unfold bitB at hb
      have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
      rw [e] at hs
      simp only [fHi] at h ⊢
      have e2 : m + ((n + 1 : ℕ) : ℤ) - 1 = m + n := by push_cast; ring
      rw [e2] at hb
      simp only [hi] at h ⊢
      omega
  have hfLo' (a : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ w - 1) : fLo Y a = lo a - lo 0 := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact hfLo n h1
  have hfHi' (a : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ w - 1) : fHi X a = hi a - hi 0 := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact hfHi n h1
  refine ⟨X, Y, (lo 0, lo 0 + m), ?_, ?_, ?_, ?_⟩
  · ext ⟨i, j⟩
    rw [mem_translate]
    have e : (i, j) - (lo 0, lo 0 + m) = (i - lo 0, (i - lo 0) + (j - i - m)) := by
      apply Prod.ext
      · simp
      · simp; ring
    rw [e, mem_mfc]
    have e' : (i, j) = (i, i + (m + (j - i - m))) := by
      apply Prod.ext
      · rfl
      · simp
    rw [e', hD.mem_iff]
    symm
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      rw [hfLo' _ h0 (by omega)] at h2
      rw [hfHi' _ h0 (by omega)] at h3
      refine ⟨(hc _).mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · have : lo (j - i - m) ≤ i := by omega
        exact this
      · have : i ≤ hi (j - i - m) := by omega
        exact this
    · rintro ⟨h1, h2, h3⟩
      have h1' := (hc _).mp h1
      have h2' : lo (j - i - m) ≤ i := h2
      have h3' : i ≤ hi (j - i - m) := h3
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hfLo' _ (by omega) (by omega)]; omega
      · rw [hfHi' _ (by omega) (by omega)]; omega
  · have hYf : Y.filter (· ≤ (w : ℤ) - 1) = Y :=
      Finset.filter_eq_self.mpr fun k hk => ((hYmem k).mp hk).2.1
    have hXf : X.filter (· ≤ (w : ℤ) - 1) = X.erase (w : ℤ) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hk, hkw⟩
        exact ⟨by omega, hk⟩
      · rintro ⟨hk, hkm⟩
        rcases (hXmem k).mp hkm with h | ⟨_, h, _⟩
        · exact absurd h hk
        · exact ⟨hkm, h⟩
    have hwX : (w : ℤ) ∈ X := (hXmem _).mpr (Or.inl rfl)
    have hwY : (w : ℤ) ∉ Y := fun h => by have := ((hYmem _).mp h).2.1; omega
    have h0X : (0 : ℤ) ∉ X := fun h => by
      rcases (hXmem 0).mp h with h' | ⟨h', _⟩ <;> omega
    have h0Y : (0 : ℤ) ∈ Y := (hYmem 0).mpr ⟨le_rfl, by omega, Or.inl rfl⟩
    have hh (k : ℤ) : SkewRibbonPeriod.height X Y k = 1 - fLo Y k + fHi X k := by
      unfold SkewRibbonPeriod.height fLo fHi; ring
    have hhk (k : ℤ) (h0 : 0 ≤ k) (h1 : k ≤ w - 1) :
        SkewRibbonPeriod.height X Y k = hi k - lo k + 1 := by
      rw [hh, hfLo' k h0 h1, hfHi' k h0 h1]; omega
    refine ⟨?_, ?_, ?_, ⟨h0X, h0Y⟩, ⟨hwX, hwY⟩, ?_, ?_, ?_⟩
    · have h1 := hfLo' (w - 1) (by omega) le_rfl
      have h2 := hfHi' (w - 1) (by omega) le_rfl
      have h3 := Finset.card_erase_add_one hwX
      unfold fLo at h1
      unfold fHi at h2
      rw [hYf] at h1
      rw [hXf] at h2
      have := hend1
      omega
    · intro k hk
      rcases (hXmem k).mp hk with h | ⟨h1, h2, _⟩ <;> omega
    · intro k hk
      have := (hYmem k).mp hk
      omega
    · intro k h0 h1
      rw [hhk k h0 (by omega)]
      have := hlohi k h0 h1
      omega
    · rw [hhk 0 le_rfl (by omega)]
      omega
    · rw [hhk _ (by omega) le_rfl]
      omega
  · intro k h1 h2
    rw [hYmem]
    constructor
    · rintro ⟨_, _, h | h⟩
      · omega
      · exact h
    · intro h
      exact ⟨by omega, by omega, Or.inr h⟩
  · intro k h1 h2
    rw [hXmem]
    constructor
    · rintro (h | ⟨_, _, h⟩)
      · omega
      · exact h
    · intro h
      exact Or.inr ⟨h1, by omega, h⟩

/-- The source flag profile of a legal nonempty case-(d) mark: the lower copy is the translate
of the closed-flag diagram of a flag profile, the zero phase column `t` is a flag column and the
lower phase `s` is not. -/
theorem mixed_d_source_decode {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) :
    ∃ (X Y : Finset ℤ) (z : ℤ × ℤ), MixedMarkedFlagProfile X Y ω.width ∧
      ω.W = translate z (mixedFlagCells ω.width X Y) ∧ t ∈ Y ∧ s ∉ Y := by
  have hWc : IsConnectedSkew ω.W := hω.nonemptyMark.2.1
  obtain ⟨X, Y, z, hz, hprof, hY, hX⟩ := connected_skew_flag_decode hWc
  have hw : span ω.W = ω.width := rfl
  rw [hw] at hz hprof hY hX
  have hmin := hω.minContent_W
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hlts : t < s := hω.phases_lt (Or.inr hd) hph
  have hs1 := hph.1
  have hs2 := hph.2.1
  have ht1 := hph.2.2.1
  have ht2 := hph.2.2.2.1
  have hq := hω.width_lt_period
  have hbitW (k : ℤ) (h0 : 1 ≤ k) (h1 : k ≤ ω.widthZ - 1) :
      bitA ω.W (minContent ω.W + k) =
        max (ω.lo (k - 1)) (ω.lo (k - 1 + ω.period) - ω.rowShift) -
          max (ω.lo k) (ω.lo (k + ω.period) - ω.rowShift) := by
    unfold bitA
    rw [show minContent ω.W + k - 1 = minContent ω.E + (k - 1) by omega,
      hω.diagLo_W (by omega) (by omega), show minContent ω.W + k = minContent ω.E + k by omega,
      hω.diagLo_W (by omega) (by omega)]
  refine ⟨X, Y, z, hprof, hz, ?_, ?_⟩
  · by_cases ht0 : t = 0
    · rw [ht0]
      exact hprof.lower_flags.2
    · apply (hY t (by omega) (by omega)).mpr
      rw [hbitW t (by omega) (by omega)]
      have f1 := d_E_facts hω hd hph (a := t - 1) (by omega) (by omega)
      have f2 := d_E_facts hω hd hph (a := t) (by omega) (by omega)
      have b1 := hω.bit_lo' (a := t - 1) (b := t) (by ring) (by omega) (by omega)
      have b2 := hω.bit_lo' (a := t - 1 + ω.period) (b := t + ω.period) (by ring) (by omega)
        (by omega)
      unfold dLo at f1 f2
      have := f1.2.2.2.1 (by omega)
      have := f2.2.2.2.2.2.2 (by omega)
      have := f2.2.2.2.2.1 (by omega)
      omega
  · by_cases hsw : s = ω.widthZ
    · rw [hsw]
      exact hprof.upper_flags.2
    · intro hsY
      have hb := (hY s (by omega) (by omega)).mp hsY
      rw [hbitW s (by omega) (by omega)] at hb
      have f1 := d_E_facts hω hd hph (a := s - 1) (by omega) (by omega)
      have f2 := d_E_facts hω hd hph (a := s) (by omega) (by omega)
      have b1 := hω.bit_lo' (a := s - 1) (b := s) (by ring) (by omega) (by omega)
      unfold dLo at f1 f2
      have := f1.2.2.2.2.2.2 (by omega)
      have := f2.2.2.2.2.2.1 (by omega)
      omega

/-- The source decode of a legal nonempty case-(c) mark, stated on the rotated mark, which is
case (d) with phases \((w - t, w - s)\). -/
theorem mixed_c_source_decode {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hc : ω.case = .c)
    {s t : ℤ} (hph : ω.IsPhases s t) :
    ∃ (X Y : Finset ℤ) (z : ℤ × ℤ), MixedMarkedFlagProfile X Y ω.width ∧
      ω.rotate.W = translate z (mixedFlagCells ω.width X Y) ∧
      ω.widthZ - s ∈ Y ∧ ω.widthZ - t ∉ Y := by
  have h := mixed_d_source_decode hω.rotate (by rw [rotate_case, hc]; rfl) (hω.isPhases_rotate hph)
  rwa [width_rotate] at h

end SkewRestorationBash
