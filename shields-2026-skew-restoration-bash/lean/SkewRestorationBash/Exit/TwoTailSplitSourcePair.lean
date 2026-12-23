/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitSourceResidue

/-!
# The two source readings at the first interior pin, without equal end primes

For a split-zero source whose two end components have the same span `B`, the two source readings
at the first interior pin, taken at width `B`, are windows with the words of a connected board
(the first end component `DL` in the forward reading, the half-turn of the last, `rot DR`, in the
turned reading).  Each is occupied at the root of its own monic with the residue
`-coframeTensor B 1 (r l)`, where `r l` has the coframe product of the board as coefficients, and
its cap has `rank + 1` columns.  Nothing here compares the two primes.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
-- The words, cuts and caps of both readings are assembled in one context.
/-- **The two source readings at the first interior pin of a split zero with equal end spans.** -/
theorem tts_split_source_pair_of {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hs0 : s < χ.ω.widthZ) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM : 2 ≤ span χ.D) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {b a : ℤ} {DL DR : Diagram}
    (hf : PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s)
      ((ordinaryFullCols χ.ω.W).erase t) 0 b)
    (hl : PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s)
      ((ordinaryFullCols χ.ω.W).erase t) a (span χ.ω.W : ℤ))
    (htb : t ≤ b) (hba : b < a) (haw : a < (span χ.ω.W : ℤ))
    (hDL : IsConnectedSkew DL) (hDR : IsConnectedSkew DR) (hspL : (span DL : ℤ) = b)
    (hspR : (span DR : ℤ) = (span χ.ω.W : ℤ) - a)
    (hXL : SkewRibbonPeriod.betaX DL =
      localComponentFlags ((ordinaryFullRows χ.ω.W).erase s) 0 b)
    (hYL : SkewRibbonPeriod.betaY DL =
      localComponentFlags ((ordinaryFullCols χ.ω.W).erase t) 0 b)
    (hXR : SkewRibbonPeriod.betaX DR =
      localComponentFlags ((ordinaryFullRows χ.ω.W).erase s) a (span χ.ω.W : ℤ))
    (hYR : SkewRibbonPeriod.betaY DR =
      localComponentFlags ((ordinaryFullCols χ.ω.W).erase t) a (span χ.ω.W : ℤ))
    (hab : a = (χ.ω.width : ℤ) - b) :
    ∃ (αf αt : markedCapLowerField b.toNat)
      (Pf Pt : Matrix (Fin (b.toNat + 1)) (Fin (b.toNat + 1)) PhysicalCoframeField)
      (rf lf rt lt : PowerSeries (markedCapLowerField b.toNat)),
      noTailTopEval b.toNat (X - C αf) = noTailPanelMonic (cellProfile DL).2 ∧
      noTailTopEval b.toNat (X - C αt) = noTailPanelMonic (cellProfile (rotate DR)).2 ∧
      Pf.map positiveRawEmbedding = oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF false) χ.ω.period.toNat b.toNat 1 ∧
      Pt.map positiveRawEmbedding = oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D)
        (isConnectedSkew_of_isSourceMinimal hχ) hNF true) χ.ω.period.toNat b.toNat 1 ∧
      (∀ k ≤ b.toNat, algebraMap (markedCapLowerField b.toNat) PhysicalCoframeField
        (PowerSeries.coeff k (rf * lf)) =
        (cellPhysicalCoframe DL * cellPhysicalCoframe (rotate DL)).coeff k) ∧
      (∀ k ≤ b.toNat, algebraMap (markedCapLowerField b.toNat) PhysicalCoframeField
        (PowerSeries.coeff k (rt * lt)) =
        (cellPhysicalCoframe (rotate DR) * cellPhysicalCoframe (rotate (rotate DR))).coeff k) ∧
      HasClearedLiveMatrix (markedCapRawEval b.toNat) αf Pf (-coframeTensor b.toNat 1 (rf * lf)) ∧
      HasClearedLiveMatrix (markedCapRawEval b.toNat) αt Pt (-coframeTensor b.toNat 1 (rt * lt)) ∧
      (∀ hc : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (b.toNat + 1),
        (OneTailActualCap.ofCut (χ.ω.compose χ.D) b.toNat hc).cols.card =
          (cellProfile DL).1 + 1) ∧
      (∀ hc : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (b.toNat + 1),
        (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) b.toNat hc).cols.card =
          (cellProfile (rotate DR)).1 + 1) ∧
      TtsPinCuts (χ.ω.compose χ.D) χ.ω.period.toNat b.toNat 1 ∧
      TtsPinCuts (rotate (χ.ω.compose χ.D)) χ.ω.period.toNat b.toNat 1 := by
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hb0 : 0 ≤ b := hf.ordered
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hw0 : χ.ω.width < χ.ω.period.toNat := by
    have h := hχ.1.2.2.2.2.2.1.2
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hpZ] at h
    exact_mod_cast h
  obtain ⟨hspF, hFcut, hFrcut⟩ := ordinary_ribbon_source_grid_cuts hωL hp2 hD hI
  have hBpos : 0 < b.toNat := by
    have : 0 < b := by omega
    omega
  have hcapF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using hFcut.2 0 (by omega)
  have hcapFr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using hFrcut.2 0 (by omega)
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcapF
  let Bc := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapFr
  obtain ⟨b₁, a₁, hf₁, hl₁, -, -, -, hcutB⟩ :=
    tts_split_forward_cut hχ hW hHH hph ht hs0 hnon hNF A Bc hcapF
  obtain ⟨b₂, a₂, hf₂, hl₂, -, -, -, hcutBr⟩ :=
    tts_split_turned_cut hχ hW hHH hph ht hs0 hnon hNF A Bc hcapFr
  obtain ⟨b₃, a₃, hf₃, hl₃, -, -, -, hpin⟩ :=
    tts_split_pin_cuts hχ hW hHH hI hph ht hs0 hnon hz0 hM hspF
  have e₁ : b₁ = b := placedWeak_last_unique hf₁ hf
  have e₂ : a₂ = a := placedWeak_first_unique hl₂ hl
  have e₃ : b₃ = b := placedWeak_last_unique hf₃ hf
  have e₄ : a₃ = a := placedWeak_first_unique hl₃ hl
  rw [e₁] at hcutB
  rw [e₂, show ((χ.ω.width : ℤ) - a).toNat = b.toNat by omega] at hcutBr
  rw [e₃, e₄] at hpin
  obtain ⟨hpinF, hpinFr⟩ := hpin hab
  -- flags of the mark and of the pins
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hsI, htC⟩ := tts_contacts_mem_flags hχ hW hHH hph ht hs0
  have hsW : Xw χ.ω.W s = 1 := ((mem_fullRows_iff hWc s).mp (Finset.mem_insert_of_mem hsI)).2.2
  have htW : Yw χ.ω.W t = 1 := ((mem_fullCols_iff hWc t).mp (Finset.mem_insert_of_mem htC)).2.2
  have hXmem : ∀ z : ℤ, z ∈ (ordinaryFullRows χ.ω.W).erase s ↔
      z ≠ s ∧ 1 ≤ z ∧ z ≤ (χ.ω.width : ℤ) ∧ Xw χ.ω.W z = 1 := fun z => by
    rw [Finset.mem_erase, mem_fullRows_iff hWc, hwspan]
  have hYmem : ∀ z : ℤ, z ∈ (ordinaryFullCols χ.ω.W).erase t ↔
      z ≠ t ∧ 0 ≤ z ∧ z < (χ.ω.width : ℤ) ∧ Yw χ.ω.W z = 1 := fun z => by
    rw [Finset.mem_erase, mem_fullCols_iff hWc, hwspan]
  have hsrc := fun (j : ℕ) (hj : 0 < j) (hjM : j < span χ.D) (k : ℕ) (hk : k ≤ χ.ω.width) =>
    tts_source_zero_pin_words_gen hχ hW hHH hI hph hj hjM (hz0 j hj hjM) k hk
  have hpinX : ∀ j : ℕ, 0 < j → j < span χ.D → ∀ k : ℕ, k ≤ χ.ω.width →
      (Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔
        (k : ℤ) ∈ (ordinaryFullRows χ.ω.W).erase s) := by
    intro j hj hjM k hk
    rw [(hsrc j hj hjM k hk).1, hXmem]
    by_cases hks : (k : ℤ) = s
    · rw [ite_eq_left hks, hks, hsW]
      simp
    · rw [ite_eq_right hks, sub_zero]
      constructor
      · intro h
        refine ⟨hks, ?_, by exact_mod_cast hk, h⟩
        by_contra hlt
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.cast_zero, Xw_zero] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hpinY : ∀ j : ℕ, 0 < j → j < span χ.D → ∀ k : ℕ, k ≤ χ.ω.width →
      (Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔
        (k : ℤ) ∈ (ordinaryFullCols χ.ω.W).erase t) := by
    intro j hj hjM k hk
    rw [(hsrc j hj hjM k hk).2, hYmem]
    by_cases hkt : (k : ℤ) = t
    · rw [ite_eq_left hkt, hkt, htW]
      simp
    · rw [ite_eq_right hkt, sub_zero]
      constructor
      · intro h
        refine ⟨hkt, by positivity, ?_, h⟩
        by_contra hge
        have hkw : (k : ℤ) = (span χ.ω.W : ℤ) := by
          have hk' : (k : ℤ) ≤ (χ.ω.width : ℤ) := by exact_mod_cast hk
          omega
        have hz := Yw_span (P := χ.ω.W) (span_pos hWc)
        rw [hkw, hz] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hcapW : ∀ k : ℤ, 0 ≤ k → k ≤ (χ.ω.width : ℤ) →
      Xw (χ.ω.compose χ.D) k = Xw χ.ω.W k - (if k = s then 1 else 0) ∧
        Yw (χ.ω.compose χ.D) k = Yw χ.ω.W k := fun k h1 h2 =>
    ordinary_first_mark_closed_words hω hHH hp2 hph hD h1 h2
  have hspZ : (span (χ.ω.compose χ.D) : ℤ) =
      ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by rw [hspF]
  have hMp : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := by nlinarith
  have hbitX : ∀ k : ℕ, k ≤ χ.ω.width →
      (Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 0 ∨
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 1) := fun k hk =>
    Xw_bit hF (by positivity) (by rw [hspZ]; push_cast; omega)
  have hbitY : ∀ k : ℕ, k ≤ χ.ω.width →
      (Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 0 ∨
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 1) := fun k hk =>
    Yw_bit hF (by positivity) (by rw [hspZ]; push_cast; omega)
  have hspLN : span DL = b.toNat := by omega
  have hBw : b.toNat ≤ χ.ω.width := by omega
  have hmL : ∀ z : ℤ, z ∈ SkewRibbonPeriod.betaX DL ↔
      (z ≠ s ∧ 1 ≤ z ∧ z ≤ (χ.ω.width : ℤ) ∧ Xw χ.ω.W z = 1) ∧ 0 ≤ z ∧ z ≤ b := fun z => by
    rw [hXL, mem_local_flags, zero_add, hXmem]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
  have hmLY : ∀ z : ℤ, z ∈ SkewRibbonPeriod.betaY DL ↔
      (z ≠ t ∧ 0 ≤ z ∧ z < (χ.ω.width : ℤ) ∧ Yw χ.ω.W z = 1) ∧ 0 ≤ z ∧ z ≤ b := fun z => by
    rw [hYL, mem_local_flags, zero_add, hYmem]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
  have hwordF : ∀ k : ℕ, k ≤ span DL →
      Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw DL k ∧
      Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw DL k := by
    intro k hk
    have hkB : (k : ℤ) ≤ b := by omega
    have hkw : k ≤ χ.ω.width := by omega
    refine ⟨tts_wordX_eq hDL (by positivity) (by exact_mod_cast hk) (hbitX k hkw) ?_,
      tts_wordY_eq hDL (by positivity) (by exact_mod_cast hk) (hbitY k hkw) ?_⟩
    · rw [hpinX 1 one_pos (by omega) k hkw, hXmem, hmL]
      constructor
      · intro h; exact ⟨h, by omega, hkB⟩
      · intro h; exact h.1
    · rw [hpinY 1 one_pos (by omega) k hkw, hYmem, hmLY]
      constructor
      · intro h; exact ⟨h, by omega, hkB⟩
      · intro h; exact h.1
  have hBp : b.toNat < χ.ω.period.toNat := by omega
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  have hcapXF : ∀ x : ℕ, 1 ≤ x → x ≤ b.toNat → Xw (χ.ω.compose χ.D) (x : ℤ) = 1 →
      Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 := by
    intro x h1 h2 h
    have hxw : x ≤ χ.ω.width := by omega
    rw [(hcapW x (by positivity) (by exact_mod_cast hxw)).1] at h
    have hxs : (x : ℤ) ≠ s := by
      intro hxs
      rw [ite_eq_left hxs, hxs, hsW] at h
      omega
    rw [ite_eq_right hxs, sub_zero] at h
    exact (hpinX 1 one_pos (by omega) x hxw).2 ((hXmem _).mpr ⟨hxs, by omega,
      by exact_mod_cast hxw, h⟩)
  have hcapYF : ∀ y : ℕ, 1 ≤ y → y ≤ b.toNat →
      Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 →
      Yw (χ.ω.compose χ.D) (y : ℤ) = 1 := by
    intro y h1 h2 h
    have hyw : y ≤ χ.ω.width := by omega
    have hm := (hYmem _).mp ((hpinY 1 one_pos (by omega) y hyw).1 h)
    rw [(hcapW y (by positivity) (by exact_mod_cast hyw)).2]
    exact hm.2.2.2
  have hcapXrF : ∀ x : ℕ, 1 ≤ x → x ≤ b.toNat →
      Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 →
      Xw (χ.ω.compose χ.D) (x : ℤ) = 1 := by
    intro x h1 h2 h
    have hxw : x ≤ χ.ω.width := by omega
    have hm := (hXmem _).mp ((hpinX 1 one_pos (by omega) x hxw).1 h)
    rw [(hcapW x (by positivity) (by exact_mod_cast hxw)).1, ite_eq_right hm.1, sub_zero]
    exact hm.2.2.2
  have hcutsF : TtsPinCuts (χ.ω.compose χ.D) χ.ω.period.toNat b.toNat 1 :=
    ⟨hcutB, hFcut.1 1 one_pos (by omega), by rw [one_mul]; exact hpinF⟩
  obtain ⟨αf, Pf, rf, lf, hαf, hPf, hρf, hResf, hcardf⟩ :=
    tts_source_window_tensor_card (w := b.toNat)
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) hF hN' hBpos hBp one_pos (by omega)
    hcutsF (OneTailActualCap.ofCut (χ.ω.compose χ.D) b.toNat hcutB) hDL hspLN
    (fun k hk => hwordF k (by omega)) hcapXF hcapYF hcapXrF
  -- the turned reading
  have hspRN : span DR = b.toNat := by omega
  have hrDR := isConnectedSkew_rotate hDR
  have hspRrot : span (rotate DR) = b.toNat := by rw [span_rotate]; exact hspRN
  have hrefl := fun (x : ℕ) (hx : x ≤ χ.ω.width) =>
    reflect_pin_words hF hspF (j := span χ.D - 1) (j' := 1) (x := x) (by omega) hx
  have htcapW : ∀ k : ℤ, 0 ≤ k → k ≤ (χ.ω.width : ℤ) →
      Xw (rotate (χ.ω.compose χ.D)) ((χ.ω.width : ℤ) - k) =
          Yw χ.ω.W k - (if k = t then 1 else 0) ∧
        Yw (rotate (χ.ω.compose χ.D)) ((χ.ω.width : ℤ) - k) = Xw χ.ω.W k := fun k h1 h2 =>
    ordinary_turned_first_mark_closed_words hω hHH hp2 hph hD h1 h2
  have hMpin : span χ.D - 1 < span χ.D := by omega
  have hMpos : 0 < span χ.D - 1 := by omega
  -- the pin words of the turned read
  have hwT : ∀ x : ℕ, x ≤ χ.ω.width →
      Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) =
          Yw χ.ω.W ((χ.ω.width : ℤ) - x) - (if ((χ.ω.width : ℤ) - x) = t then 1 else 0) ∧
        Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) =
          Xw χ.ω.W ((χ.ω.width : ℤ) - x) - (if ((χ.ω.width : ℤ) - x) = s then 1 else 0) := by
    intro x hx
    have h := hsrc (span χ.D - 1) hMpos hMpin (χ.ω.width - x) (by omega)
    have e : (((χ.ω.width - x : ℕ)) : ℤ) = (χ.ω.width : ℤ) - x := by omega
    rw [e] at h
    rw [(hrefl x hx).1, (hrefl x hx).2]
    exact ⟨h.2, h.1⟩
  have hRX : ∀ k : ℕ, k ≤ b.toNat →
      Xw (rotate DR) (k : ℤ) = Yw DR ((b.toNat : ℤ) - k) ∧
      Yw (rotate DR) (k : ℤ) = Xw DR ((b.toNat : ℤ) - k) := by
    intro k hk
    have h := terminal_closed_words_rotate hDR (x := (b.toNat : ℤ) - k) (by omega)
      (by rw [hspRN]; omega)
    have e : (span DR : ℤ) - ((b.toNat : ℤ) - k) = k := by rw [hspRN]; ring
    rw [e] at h
    exact h
  have hbitXr : ∀ k : ℕ, k ≤ χ.ω.width →
      (Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 0 ∨
        Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 1) := fun k hk =>
    Xw_bit (isConnectedSkew_rotate hF) (by positivity)
      (by rw [span_rotate, hspZ]; push_cast; omega)
  have hbitYr : ∀ k : ℕ, k ≤ χ.ω.width →
      (Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 0 ∨
        Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 1) := fun k hk =>
    Yw_bit (isConnectedSkew_rotate hF) (by positivity)
      (by rw [span_rotate, hspZ]; push_cast; omega)
  have hwordT : ∀ k : ℕ, k ≤ span (rotate DR) →
      Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (rotate DR) k ∧
      Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (rotate DR) k := by
    intro k hk
    have hkB : k ≤ b.toNat := by omega
    have hkw : k ≤ χ.ω.width := by omega
    have hrf := hrefl k hkw
    have hw' : (((χ.ω.width - k : ℕ)) : ℤ) = (χ.ω.width : ℤ) - k := by omega
    rw [(hRX k hkB).1, (hRX k hkB).2]
    refine ⟨tts_wordY_eq hDR (by omega) (by rw [hspRN]; omega) (hbitXr k hkw) ?_,
      tts_wordX_eq hDR (by omega) (by rw [hspRN]; omega) (hbitYr k hkw) ?_⟩
    · have e : a + ((b.toNat : ℤ) - k) = (χ.ω.width : ℤ) - k := by omega
      rw [hrf.1, hpinY (span χ.D - 1) hMpos hMpin (χ.ω.width - k) (by omega), hYR,
        mem_local_flags, hw', e]
      constructor
      · intro h; exact ⟨h, by omega, by omega⟩
      · rintro ⟨h, -, -⟩; exact h
    · have e : a + ((b.toNat : ℤ) - k) = (χ.ω.width : ℤ) - k := by omega
      rw [hrf.2, hpinX (span χ.D - 1) hMpos hMpin (χ.ω.width - k) (by omega), hXR,
        mem_local_flags, hw', e]
      constructor
      · intro h; exact ⟨h, by omega, by omega⟩
      · rintro ⟨h, -, -⟩; exact h
  have hcapXT : ∀ x : ℕ, 1 ≤ x → x ≤ b.toNat →
      Xw (rotate (χ.ω.compose χ.D)) (x : ℤ) = 1 →
      Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 := by
    intro x h1 h2 h
    have hxw : x ≤ χ.ω.width := by omega
    have hc := (htcapW ((χ.ω.width : ℤ) - x) (by omega) (by omega)).1
    rw [show (χ.ω.width : ℤ) - ((χ.ω.width : ℤ) - x) = x by ring] at hc
    rw [(hwT x hxw).1, ← hc]
    exact h
  have hcapYT : ∀ y : ℕ, 1 ≤ y → y ≤ b.toNat →
      Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 →
      Yw (rotate (χ.ω.compose χ.D)) (y : ℤ) = 1 := by
    intro y h1 h2 h
    have hyw : y ≤ χ.ω.width := by omega
    rw [(hwT y hyw).2] at h
    have hbit := Xw_bit hWc (k := (χ.ω.width : ℤ) - y) (by omega) (by rw [hwspan]; omega)
    have hX1 : Xw χ.ω.W ((χ.ω.width : ℤ) - y) = 1 := by
      by_cases hs' : ((χ.ω.width : ℤ) - y) = s
      · rw [ite_eq_left hs'] at h
        omega
      · rw [ite_eq_right hs'] at h
        omega
    have hc := (htcapW ((χ.ω.width : ℤ) - y) (by omega) (by omega)).2
    rw [show (χ.ω.width : ℤ) - ((χ.ω.width : ℤ) - y) = y by ring] at hc
    rw [hc]
    exact hX1
  have hcapXrT : ∀ x : ℕ, 1 ≤ x → x ≤ b.toNat →
      Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 →
      Xw (rotate (χ.ω.compose χ.D)) (x : ℤ) = 1 := by
    intro x h1 h2 h
    have hxw : x ≤ χ.ω.width := by omega
    have hc := (htcapW ((χ.ω.width : ℤ) - x) (by omega) (by omega)).1
    rw [show (χ.ω.width : ℤ) - ((χ.ω.width : ℤ) - x) = x by ring] at hc
    rw [(hwT x hxw).1] at h
    rw [hc]
    exact h
  have hcutsT : TtsPinCuts (rotate (χ.ω.compose χ.D)) χ.ω.period.toNat b.toNat 1 :=
    ⟨hcutBr, hFrcut.1 1 one_pos (by omega), by rw [one_mul]; exact hpinFr⟩
  obtain ⟨αt, Pt, rt, lt, hαt, hPt, hρt, hRest, hcardt⟩ :=
    tts_source_window_tensor_card (w := b.toNat)
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) (isConnectedSkew_rotate hF) hN' hBpos hBp
    one_pos (by omega) hcutsT (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) b.toNat hcutBr)
    hrDR hspRrot (fun k hk => hwordT k (by omega)) hcapXT hcapYT hcapXrT
  exact ⟨αf, αt, Pf, Pt, rf, lf, rt, lt, hαf, hαt, hPf, hPt, hρf, hρt, hResf, hRest,
    fun _ => hcardf, fun _ => hcardt, hcutsF, hcutsT⟩

end SkewRestorationBash
