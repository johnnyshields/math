/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEndDiagrams
import SkewRestorationBash.Exit.TwoTailSplitReader

/-!
# The beta lists of a placed copy of an end component

A connected diagram whose words are those of the forward source on `[a, w]` has the beta lists of
the last end component `DR` of the native zero board, and a connected diagram whose words are
those of the turned source on `[w - b, w]` has the beta lists of the half-turn of the first end
component `DL`.  The source cap carries the words of the mark with row `s` deleted (forward) and
with the reflected column `t` deleted (turned), and both deletions lie outside the end components.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

theorem mem_local_flags (S : Finset ℤ) (a b i : ℤ) :
    i ∈ localComponentFlags S a b ↔ a + i ∈ S ∧ 0 ≤ i ∧ i ≤ b - a := by
  simp only [localComponentFlags, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨hj, hlow, hhigh⟩, he⟩
    have e : a + i = j := by omega
    exact ⟨e ▸ hj, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a + i, ⟨h1, by omega, by omega⟩, by omega⟩

/-- **A connected copy of the last end component, in the forward source, has its beta lists; a
connected copy of the first end component in the turned source has those of its half-turn.** -/
theorem tts_end_beta_flags {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t) (hs0 : s < χ.ω.widthZ)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < s ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      ∃ DL DR : Diagram, IsConnectedSkew DL ∧ IsConnectedSkew DR ∧ (span DL : ℤ) = b ∧
        (span DR : ℤ) = (span χ.ω.W : ℤ) - a ∧
        SkewRibbonPeriod.betaX DL =
          localComponentFlags ((ordinaryFullRows χ.ω.W).erase s) 0 b ∧
        SkewRibbonPeriod.betaY DL =
          localComponentFlags ((ordinaryFullCols χ.ω.W).erase t) 0 b ∧
        SkewRibbonPeriod.betaX DR =
          localComponentFlags ((ordinaryFullRows χ.ω.W).erase s) a (span χ.ω.W : ℤ) ∧
        SkewRibbonPeriod.betaY DR =
          localComponentFlags ((ordinaryFullCols χ.ω.W).erase t) a (span χ.ω.W : ℤ) ∧
        (∀ U : Diagram, IsConnectedSkew U → (span U : ℤ) = (span χ.ω.W : ℤ) - a →
          (∀ k : ℕ, k ≤ span U → Xw (χ.ω.compose χ.D) ((a.toNat + k : ℕ) : ℤ) = Xw U k ∧
            Yw (χ.ω.compose χ.D) ((a.toNat + k : ℕ) : ℤ) = Yw U k) →
          SkewRibbonPeriod.betaX U = SkewRibbonPeriod.betaX DR ∧
            SkewRibbonPeriod.betaY U = SkewRibbonPeriod.betaY DR) ∧
        (∀ U : Diagram, IsConnectedSkew U → (span U : ℤ) = b →
          (∀ k : ℕ, k ≤ span U →
            Xw (rotate (χ.ω.compose χ.D)) ((((span χ.ω.W : ℤ) - b).toNat + k : ℕ) : ℤ) = Xw U k ∧
            Yw (rotate (χ.ω.compose χ.D)) ((((span χ.ω.W : ℤ) - b).toNat + k : ℕ) : ℤ) =
              Yw U k) →
          SkewRibbonPeriod.betaX U = SkewRibbonPeriod.betaX (rotate DL) ∧
            SkewRibbonPeriod.betaY U = SkewRibbonPeriod.betaY (rotate DL)) := by
  classical
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, DL, DR, hDL, hDR, hspL, hspR, hXL, hYL, hXR, hYR⟩ :=
    tts_split_end_diagrams hχ hW hHH hph ht hs0 hnon
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  obtain ⟨hsI, htC⟩ := tts_contacts_mem_flags hχ hW hHH hph ht hs0
  have hsW : Xw χ.ω.W s = 1 := ((mem_fullRows_iff hWc s).mp (Finset.mem_insert_of_mem hsI)).2.2
  have htW : Yw χ.ω.W t = 1 := ((mem_fullCols_iff hWc t).mp (Finset.mem_insert_of_mem htC)).2.2
  have hcap : ∀ k : ℤ, 0 ≤ k → k ≤ (χ.ω.width : ℤ) →
      Xw (χ.ω.compose χ.D) k = Xw χ.ω.W k - (if k = s then 1 else 0) ∧
        Yw (χ.ω.compose χ.D) k = Yw χ.ω.W k := fun k h1 h2 =>
    ordinary_first_mark_closed_words hω hHH hp2 hph hD h1 h2
  have htcap : ∀ k : ℤ, 0 ≤ k → k ≤ (χ.ω.width : ℤ) →
      Xw (rotate (χ.ω.compose χ.D)) ((χ.ω.width : ℤ) - k) =
          Yw χ.ω.W k - (if k = t then 1 else 0) ∧
        Yw (rotate (χ.ω.compose χ.D)) ((χ.ω.width : ℤ) - k) = Xw χ.ω.W k := fun k h1 h2 =>
    ordinary_turned_first_mark_closed_words hω hHH hp2 hph hD h1 h2
  have hb0 : 0 ≤ b := hf.ordered
  have hXmem : ∀ z : ℤ, z ∈ (ordinaryFullRows χ.ω.W).erase s ↔
      z ≠ s ∧ 1 ≤ z ∧ z ≤ (χ.ω.width : ℤ) ∧ Xw χ.ω.W z = 1 := fun z => by
    rw [Finset.mem_erase, mem_fullRows_iff hWc, hwspan]
  have hYmem : ∀ z : ℤ, z ∈ (ordinaryFullCols χ.ω.W).erase t ↔
      z ≠ t ∧ 0 ≤ z ∧ z < (χ.ω.width : ℤ) ∧ Yw χ.ω.W z = 1 := fun z => by
    rw [Finset.mem_erase, mem_fullCols_iff hWc, hwspan]
  have haX : a ∉ (ordinaryFullRows χ.ω.W).erase s := by
    intro h
    obtain ⟨-, -, -, ⟨h0X, -⟩, -⟩ := hl.positive_profile haw
    exact h0X ((mem_local_flags _ a _ 0).mpr ⟨by simpa using h, le_rfl, by omega⟩)
  refine ⟨b, a, hf, hl, htb, hbs, hba, haw, DL, DR, hDL, hDR, hspL, hspR, hXL, hYL, hXR, hYR,
    ?_, ?_⟩
  · intro U hU hspU hword
    have key : ∀ z : ℤ, 0 ≤ z → z ≤ (χ.ω.width : ℤ) - a →
        Xw U z = Xw χ.ω.W (a + z) - (if a + z = s then 1 else 0) ∧
          Yw U z = Yw χ.ω.W (a + z) := by
      intro z hz0 hz1
      have hk : z.toNat ≤ span U := by omega
      have h := hword z.toNat hk
      have e1 : (((a.toNat + z.toNat : ℕ)) : ℤ) = a + z := by omega
      have e2 : ((z.toNat : ℕ) : ℤ) = z := by omega
      rw [e1, e2] at h
      rw [← h.1, ← h.2]
      exact hcap (a + z) (by omega) (by omega)
    constructor
    · ext x
      rw [hXR, mem_local_flags, SkewRibbonPeriod.mem_betaX_iff_Xw hU, hXmem]
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨k1, -⟩ := key x (by omega) (by omega)
        by_cases hxs : a + x = s
        · rw [ite_eq_left hxs, hxs, hsW] at k1
          omega
        · rw [ite_eq_right hxs] at k1
          refine ⟨⟨hxs, by omega, by omega, by omega⟩, by omega, by omega⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
        have hx1 : 1 ≤ x := by
          by_contra hx
          have : x = 0 := by omega
          subst this
          exact haX (by simpa using (hXmem _).mpr ⟨h1, h2, h3, h4⟩)
        obtain ⟨k1, -⟩ := key x (by omega) (by omega)
        rw [ite_eq_right h1] at k1
        refine ⟨hx1, by omega, by omega⟩
    · ext y
      rw [hYR, mem_local_flags, SkewRibbonPeriod.mem_betaY_iff_Yw hU, hYmem]
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨-, k2⟩ := key y (by omega) (by omega)
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
        obtain ⟨-, k2⟩ := key y (by omega) (by omega)
        refine ⟨by omega, by omega, by omega⟩
  · intro U hU hspU hword
    have key : ∀ z : ℤ, 0 ≤ z → z ≤ b →
        Xw U z = Yw χ.ω.W (b - z) - (if b - z = t then 1 else 0) ∧
          Yw U z = Xw χ.ω.W (b - z) := by
      intro z hz0 hz1
      have hk : z.toNat ≤ span U := by omega
      have h := hword z.toNat hk
      have e1 : ((((span χ.ω.W : ℤ) - b).toNat + z.toNat : ℕ) : ℤ) =
          (χ.ω.width : ℤ) - (b - z) := by omega
      have e2 : ((z.toNat : ℕ) : ℤ) = z := by omega
      rw [e1, e2] at h
      rw [← h.1, ← h.2]
      exact htcap (b - z) (by omega) (by omega)
    have hrL := isConnectedSkew_rotate hDL
    have hrot := fun z => terminal_closed_words_rotate hDL (x := z)
    have hbspan : span (rotate DL) = span DL := span_rotate
    have hbspZ : (span (rotate DL) : ℤ) = b := by rw [hbspan, hspL]
    constructor
    · ext x
      rw [SkewRibbonPeriod.mem_betaX_iff_Xw hU, SkewRibbonPeriod.mem_betaX_iff_Xw hrL, hbspan]
      have hxr : 0 ≤ x → x ≤ b → Xw (rotate DL) x = Yw DL (b - x) := by
        intro h0 h1
        have h := (hrot (b - x) (by omega) (by omega)).1
        have e : (span DL : ℤ) - (b - x) = x := by omega
        rw [e] at h
        exact h
      have hYd : 0 ≤ x → x ≤ b → (Yw DL (b - x) = 1 ↔ (b - x ≠ t ∧ Yw χ.ω.W (b - x) = 1)) := by
        intro hx0 hxb
        constructor
        · intro h
          have hm : (b - x) ∈ SkewRibbonPeriod.betaY DL := by
            rw [SkewRibbonPeriod.mem_betaY_iff_Yw hDL]
            refine ⟨by omega, ?_, h⟩
            by_contra hlt
            have : b - x = (span DL : ℤ) := by omega
            rw [this, Yw_span (span_pos hDL)] at h
            omega
          rw [hYL, mem_local_flags, hYmem] at hm
          simp only [zero_add] at hm
          exact ⟨hm.1.1, hm.1.2.2.2⟩
        · rintro ⟨h1, h2⟩
          have : (b - x) ∈ SkewRibbonPeriod.betaY DL := by
            rw [hYL, mem_local_flags, zero_add, hYmem]
            refine ⟨⟨h1, by omega, by omega, h2⟩, by omega, by omega⟩
          exact ((SkewRibbonPeriod.mem_betaY_iff_Yw hDL _).mp this).2.2
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨k1, -⟩ := key x (by omega) (by omega)
        refine ⟨h1, by omega, ?_⟩
        rw [hxr (by omega) (by omega), hYd (by omega) (by omega)]
        by_cases hxt : b - x = t
        · rw [ite_eq_left hxt] at k1
          have : Yw χ.ω.W (b - x) = 1 := by rw [hxt]; exact htW
          omega
        · rw [ite_eq_right hxt] at k1
          exact ⟨hxt, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨k1, -⟩ := key x (by omega) (by omega)
        refine ⟨h1, by omega, ?_⟩
        rw [hxr (by omega) (by omega), hYd (by omega) (by omega)] at h3
        rw [k1, ite_eq_right h3.1]
        omega
    · ext y
      rw [SkewRibbonPeriod.mem_betaY_iff_Yw hU, SkewRibbonPeriod.mem_betaY_iff_Yw hrL, hbspan]
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨-, k2⟩ := key y (by omega) (by omega)
        refine ⟨h1, by omega, ?_⟩
        have hyr := (hrot (b - y) (by omega) (by omega)).2
        have e : (span DL : ℤ) - (b - y) = y := by omega
        rw [e] at hyr
        rw [hyr]
        have hm : (b - y) ∈ SkewRibbonPeriod.betaX DL := by
          rw [hXL, mem_local_flags, zero_add, hXmem]
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
        exact ((SkewRibbonPeriod.mem_betaX_iff_Xw hDL _).mp hm).2.2
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨-, k2⟩ := key y (by omega) (by omega)
        refine ⟨h1, by omega, ?_⟩
        have hyr := (hrot (b - y) (by omega) (by omega)).2
        have e : (span DL : ℤ) - (b - y) = y := by omega
        rw [e] at hyr
        rw [hyr] at h3
        rw [k2]
        have hm : (b - y) ∈ SkewRibbonPeriod.betaX DL := by
          rw [SkewRibbonPeriod.mem_betaX_iff_Xw hDL]
          refine ⟨?_, by omega, h3⟩
          by_contra hlt
          have : b - y = 0 := by omega
          rw [this, Xw_zero] at h3
          omega
        rw [hXL, mem_local_flags, zero_add, hXmem] at hm
        exact hm.1.2.2.2

/-- **A connected copy of the last end component, in the forward source, has its beta lists; a
connected copy of the first end component in the turned source has those of its half-turn.** -/
theorem tts_end_beta {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t) (hs0 : s < χ.ω.widthZ)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < s ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      ∃ DL DR : Diagram, IsConnectedSkew DL ∧ IsConnectedSkew DR ∧ (span DL : ℤ) = b ∧
        (span DR : ℤ) = (span χ.ω.W : ℤ) - a ∧
        (∀ U : Diagram, IsConnectedSkew U → (span U : ℤ) = (span χ.ω.W : ℤ) - a →
          (∀ k : ℕ, k ≤ span U → Xw (χ.ω.compose χ.D) ((a.toNat + k : ℕ) : ℤ) = Xw U k ∧
            Yw (χ.ω.compose χ.D) ((a.toNat + k : ℕ) : ℤ) = Yw U k) →
          SkewRibbonPeriod.betaX U = SkewRibbonPeriod.betaX DR ∧
            SkewRibbonPeriod.betaY U = SkewRibbonPeriod.betaY DR) ∧
        (∀ U : Diagram, IsConnectedSkew U → (span U : ℤ) = b →
          (∀ k : ℕ, k ≤ span U →
            Xw (rotate (χ.ω.compose χ.D)) ((((span χ.ω.W : ℤ) - b).toNat + k : ℕ) : ℤ) = Xw U k ∧
            Yw (rotate (χ.ω.compose χ.D)) ((((span χ.ω.W : ℤ) - b).toNat + k : ℕ) : ℤ) =
              Yw U k) →
          SkewRibbonPeriod.betaX U = SkewRibbonPeriod.betaX (rotate DL) ∧
            SkewRibbonPeriod.betaY U = SkewRibbonPeriod.betaY (rotate DL)) := by
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, DL, DR, hDL, hDR, hspL, hspR, -, -, -, -, h1, h2⟩ :=
    tts_end_beta_flags hχ hW hHH hph ht hs0 hnon
  exact ⟨b, a, hf, hl, htb, hbs, hba, haw, DL, DR, hDL, hDR, hspL, hspR, h1, h2⟩

end SkewRestorationBash
