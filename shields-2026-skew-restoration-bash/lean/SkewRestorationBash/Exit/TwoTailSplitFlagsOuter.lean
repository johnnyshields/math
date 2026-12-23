/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEndFlags
import SkewRestorationBash.Exit.TwoTailSplitEqEndSchur
import SkewRestorationBash.Exit.AllEastSeparation
import SkewRestorationBash.Exit.TwoTailSplitFlags
import SkewRestorationBash.Exit.TwoTailSplitFlagsExit

/-!
# The flag moves of the split-zero mate at equal end spans and primes, from the outer block

The leading block of the pin window against the cap is read off the end residues
(`tts_split_end_flags`); the rest of the window is the single premise `TtsEqOuterFlags`.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

section WordFlags

variable {N : ℕ}

/-- **The window flags of a read, as words.**  A position of a window of the read is a proper row
(column) of the whole read exactly when the word at its absolute position is one. -/
theorem tts_window_word_iff (D : NoTailRead N) (hD : IsConnectedSkew D.diagram) {a w : ℕ}
    (h : a + (w + 1) ≤ N + 1) (x : Fin (w + 1)) (hpos : 0 < a + x.val) :
    (strideWindow h x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        Xw D.diagram ((a + x.val : ℕ) : ℤ) = 1) ∧
      (strideWindow h x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        Yw D.diagram ((a + x.val : ℕ) : ℤ) = 1) := by
  have hspD : (span D.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hx := (strideWindow h x).isLt
  have hxv : (strideWindow h x).val = a + x.val := rfl
  have hf := driver_proper_flags D (strideWindow h x) (by rw [hxv]; exact hpos)
  rw [hxv] at hf
  refine ⟨hf.1.trans ?_, hf.2.trans ?_⟩
  · rw [SkewRibbonPeriod.mem_betaX_iff_Xw hD]
    constructor
    · rintro ⟨-, -, h⟩; exact h
    · intro h1
      refine ⟨by omega, ?_, h1⟩
      rw [hspD]; omega
  · rw [SkewRibbonPeriod.mem_betaY_iff_Yw hD]
    constructor
    · rintro ⟨-, -, h⟩; exact h
    · intro h1
      refine ⟨by omega, ?_, h1⟩
      rw [hspD]; omega

/-- **The flags of an actual cap, as words.** -/
theorem tts_cap_word_iff (D : NoTailRead N) (hD : IsConnectedSkew D.diagram) {B : ℕ}
    (hB : B + 1 ≤ N + 1) (hc : HasPhysicalSquareCutBefore D.diagram (B + 1))
    (A : OneTailActualCap D.diagram B) (x : Fin (B + 1)) :
    (x ∈ A.rows ↔ 1 ≤ x.val ∧ Xw D.diagram (x.val : ℤ) = 1) ∧
      (x ∈ A.cols ↔ 1 ≤ x.val ∧ Yw D.diagram (x.val : ℤ) = 1) := by
  have h0 : 0 + (B + 1) ≤ N + 1 := by omega
  have hA := one_tail_original_cap_flag_ranges D A hc h0 x
  by_cases hx0 : x.val = 0
  · have hz : x = 0 := Fin.ext hx0
    refine ⟨⟨fun h => ?_, fun h => by omega⟩, ⟨fun h => ?_, fun h => by omega⟩⟩
    · obtain ⟨i, hi⟩ := hA.1.mpr h
      have e1 := whole_proper_row_int (cellProfile D.diagram).2 D.top i
      have e2 := (cellProfile D.diagram).2.xi_pos i.succ
      have e3 : ((wholeProperRows (cellProfile D.diagram).2 D.top i).val : ℤ) = 0 := by
        rw [hi]; simp [strideWindow, hx0]
      have e4 : ((wholeProperRows (cellProfile D.diagram).2 D.top i).val : ℤ) =
          (cellProfile D.diagram).2.xi i.succ := e1
      omega
    · exact absurd (hz ▸ h) (by simpa using A.no_zero)
  · have hpos : 0 < 0 + x.val := by omega
    have hw := tts_window_word_iff D hD h0 x hpos
    rw [Nat.zero_add] at hw
    refine ⟨?_, ?_⟩
    · rw [← hA.1, hw.1]; constructor
      · intro h; exact ⟨by omega, h⟩
      · intro h; exact h.2
    · rw [← hA.2, hw.2]; constructor
      · intro h; exact ⟨by omega, h⟩
      · intro h; exact h.2

/-- **The end-block flags of a cap and its window, as words.** -/
theorem tts_leading_words (D : NoTailRead N) (hD : IsConnectedSkew D.diagram) {p B : ℕ}
    (hB : B + 1 ≤ N + 1) (hc : HasPhysicalSquareCutBefore D.diagram (B + 1))
    (hJ : 1 * p + (B + 1) ≤ N + 1) (hp0 : 0 < p) (A : OneTailActualCap D.diagram B)
    (t' : Fin (B + 1)) (ht' : t' ∈ A.cols)
    (hfl : ∀ x : Fin (B + 1),
      (strideWindow hJ x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        x ∈ A.rows) ∧
      (strideWindow hJ x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x = 0 ∨ (x ∈ A.cols ∧ x ≠ t')))) :
    (∀ x : ℕ, x ≤ B → (Xw D.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔
      1 ≤ x ∧ Xw D.diagram (x : ℤ) = 1)) ∧
    1 ≤ t'.val ∧ Yw D.diagram ((1 * p : ℕ) : ℤ) = 1 ∧ Yw D.diagram (t'.val : ℤ) = 1 ∧
    ∀ x : ℕ, x ≤ B → 1 ≤ x → (Yw D.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔
      Yw D.diagram (x : ℤ) = 1 ∧ x ≠ t'.val) := by
  have hwin : ∀ x : Fin (B + 1), _ := fun x =>
    tts_window_word_iff D hD hJ x (by have := Nat.one_mul p; omega)
  have hcap := tts_cap_word_iff D hD hB hc A
  have ht1 := (hcap t').2.mp ht'
  refine ⟨fun x hx => ?_, ht1.1, ?_, ht1.2, fun x hx hx1 => ?_⟩
  · have := ((hwin ⟨x, by omega⟩).1).symm.trans (hfl ⟨x, by omega⟩).1
    rw [this]
    exact (hcap ⟨x, by omega⟩).1
  · have := (hwin 0).2
    have h0 := (hfl 0).2.mpr (Or.inl rfl)
    simpa using this.mp h0
  · have h1 := (hwin ⟨x, by omega⟩).2
    have h2 := (hfl ⟨x, by omega⟩).2
    have hne : (⟨x, by omega⟩ : Fin (B + 1)) ≠ 0 := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    rw [← h1, h2]
    constructor
    · rintro (h | ⟨h3, h4⟩)
      · exact absurd h hne
      · refine ⟨((hcap ⟨x, by omega⟩).2.mp h3).2, fun h => h4 (Fin.ext h)⟩
    · rintro ⟨h3, h4⟩
      refine Or.inr ⟨(hcap ⟨x, by omega⟩).2.mpr ⟨hx1, h3⟩, fun h => h4 (congrArg Fin.val h)⟩

end WordFlags

/-- The last square component start of a cap is unique. -/
theorem readerStart_unique {D : Diagram} {w : ℕ} {A : OneTailActualCap D w} {c c' : Fin (w + 1)}
    (h : BlockCorner.ReaderStart A c) (h' : BlockCorner.ReaderStart A c') : c = c' := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : c.val ≠ c'.val) with hlt | hgt
  · have h1 := h.balpos c'.val hlt (by omega)
    have h2 := h'.bal0
    omega
  · have h1 := h'.balpos c.val hgt (by omega)
    have h2 := h.bal0
    omega

/-- **The flag moves at an equal-start split-zero entrance whose end primes coincide.** -/
def tts_SplitZeroFlagsEqualSame : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    (¬ ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
      TtsEndDistinct χ hF hNF' cf.val) →
    AllEastFlagMoves H χ hH hNH

/-- **The outer block of the window against the cap.**  For `B = width − cf.val`, the rows and
columns of the pin-1 window of each reading of the mate agree with those of the cap on
`B < x ≤ width`.  The leading block `x ≤ B` is `tts_split_end_flags`; this is the remaining part,
and `tts_SplitZeroFlagsEqualSame_of_outer` shows it suffices.

It is a necessary part of the flag moves: the row clause of `AllEastFlagMoves` for `x > B ≥ 1`
is exactly the row statement here, and its column clause is the column statement here for every
instance whose replaced column lies in `[1, B]`, which is the shape the leading block forces.
Where it comes from: the paper's equal-end argument states that the contacts alter only the first
and the last end component ("the middle actual flag array is unchanged by both contacts", "the
same is true on `[c, w]`, including the true caps"), and that the middle board is the same at
every grid including both true caps.  A chart in which the window agrees with the cap off the
leading block satisfies it trivially, and for the equal case it is delivered by the middle-window
birth together with the trailing end block of every window, caps included; it is not an end
residue. -/
def TtsEqOuterFlags : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    (¬ ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
      TtsEndDistinct χ hF hNF' cf.val) →
    ∀ (σ : Bool) (x : ℕ), χ.ω.width - cf.val < x → x ≤ χ.ω.width →
      (Xw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1) ∧
      (Yw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        Yw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1)

set_option maxHeartbeats 3200000 in
-- The proof opens the end components, the reader starts, the cuts and the end flags in one context.
/-- **The flag moves at an equal-start split-zero entrance whose end primes coincide, from the
outer block.** -/
theorem tts_SplitZeroFlagsEqualSame_of_outer (h : TtsEqOuterFlags) :
    tts_SplitZeroFlagsEqualSame := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hcc
    hcuts hnd
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hs0, ht0, hnon⟩ := hTT
  have hnd' : ¬ TtsEndDistinct χ hF hNF cf.val := fun hd => hnd (fun _ _ => hd)
  have hout := h H χ N s t hχ hW hHH hI hH hs hph ⟨hs0, ht0, hnon⟩ hNF hNH hz0 hz1 hcut hcutr cf ct
    hcf hct htf hst hcc hcuts hnd
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, DL, DR, hDL, hDR, hspL, hspR, hXL, hYL, hXR, hYR,
      hfwd, htrn⟩ := tts_end_beta_flags hχ hW hHH hph ht0 hs0 hnon
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut
  let Bc := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr
  obtain ⟨b1, a1, hf1, hl1, -, -, -, c1, hc1, hR1⟩ :=
    tts_split_readerStart hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  obtain ⟨b2, a2, hf2, hl2, -, -, -, -, c2, hc2, hR2⟩ :=
    tts_split_readerStart_turned hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  have ec1 : c1 = cf := readerStart_unique hR1 hcf
  have ec2 : c2 = ct := readerStart_unique hR2 hct
  have ea : a1 = a := placedWeak_first_unique hl1 hl
  have eb : b2 = b := placedWeak_last_unique hf2 hf
  have hcfa : (cf.val : ℤ) = a := by rw [← ec1, hc1, ea]
  have hctb : (ct.val : ℤ) = (span χ.ω.W : ℤ) - b := by rw [← ec2, hc2, eb]; rfl
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hab : a = (χ.ω.width : ℤ) - b := by omega
  have hb0 : 0 ≤ b := hf.ordered
  have hsch : cellSchur DL = cellSchur DR :=
    tts_cellSchur_end_eq_of_not_distinct hDL hDR (by omega) (by omega) hspR hfwd htrn
      (by omega) (by omega) hnd' hspL
  have hBcf : χ.ω.width - cf.val = b.toNat := by omega
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨b', a', hf', hl', -, -, -, hmc⟩ :=
    tts_split_mate_cuts hχ hW hHH hph ht0 hs0 hnon hNF hF hH hs hcut hcutr
  have e1 : b' = b := placedWeak_last_unique hf' hf
  have e2 : a' = a := placedWeak_first_unique hl' hl
  rw [e1, e2] at hmc
  obtain ⟨hd₀, hd₁⟩ := hmc hab
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  have hwb : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hBw : b.toNat ≤ χ.ω.width := by omega
  have hJ : 1 * χ.ω.period.toNat + (b.toNat + 1) ≤ N + 1 := by omega
  have hB1 : b.toNat + 1 ≤ N + 1 := by omega
  obtain ⟨hFf, hFt⟩ := tts_split_end_flags_of hχ hW hHH hI hph ht0 hs0 hnon hz0 hH hs hNF hNH hf hl
    htb hba haw hDL hDR hspL hspR hXL hYL hXR hYR hab hsch hd₀ hd₁ hJ
  obtain ⟨tf, htf1, htf2⟩ := hFf
  obtain ⟨tt, htt1, htt2⟩ := hFt
  have hlead : ∀ σ : Bool, ∃ t' : ℕ,
      (∀ x : ℕ, x ≤ b.toNat → (Xw (oneTailOriginalRead H hH hNH σ).diagram
          ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        1 ≤ x ∧ Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1)) ∧
      1 ≤ t' ∧ t' ≤ b.toNat ∧ Yw (oneTailOriginalRead H hH hNH σ).diagram
        ((1 * χ.ω.period.toNat : ℕ) : ℤ) = 1 ∧
      Yw (oneTailOriginalRead H hH hNH σ).diagram (t' : ℤ) = 1 ∧
      ∀ x : ℕ, x ≤ b.toNat → 1 ≤ x → (Yw (oneTailOriginalRead H hH hNH σ).diagram
          ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        Yw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1 ∧ x ≠ t') := by
    intro σ
    cases σ
    · obtain ⟨h1, h2, h3, h4, h5⟩ := tts_leading_words (oneTailOriginalRead H hH hNH false) hH hB1
        hd₀ hJ hp0 (OneTailActualCap.ofCut H b.toNat hd₀) tf htf1 htf2
      exact ⟨tf.val, h1, h2, by have := tf.isLt; omega, h3, h4, h5⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := tts_leading_words (oneTailOriginalRead H hH hNH true)
        (isConnectedSkew_rotate hH) hB1 hd₁ hJ hp0 (OneTailActualCap.ofCut (rotate H) b.toNat hd₁)
        tt htt1 htt2
      exact ⟨tt.val, h1, h2, by have := tt.isLt; omega, h3, h4, h5⟩
  refine ⟨fun σ x hx => ?_, fun σ => ?_⟩
  · by_cases hxb : x ≤ b.toNat
    · exact (hlead σ).choose_spec.1 x hxb
    · have := (hout σ x (by omega) hx).1
      have hx1 : 1 ≤ x := by omega
      rw [this]
      exact ⟨fun h => ⟨hx1, h⟩, fun h => h.2⟩
  · obtain ⟨t', hl1', ht1', ht2', hy0, hyt, hyx⟩ := hlead σ
    refine ⟨t', Or.inr ⟨ht1', by omega, hy0, hyt, fun x hx hx1 => ?_⟩⟩
    by_cases hxb : x ≤ b.toNat
    · exact hyx x hxb hx1
    · have := (hout σ x (by omega) hx).2
      rw [this]
      exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩

end SkewRestorationBash
