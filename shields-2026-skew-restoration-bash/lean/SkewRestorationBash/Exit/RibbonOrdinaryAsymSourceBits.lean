/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerBits
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWCut
import SkewRestorationBash.Exit.RibbonOrdinaryAsymReflect
import SkewRestorationBash.TerminalNativeDictionary

/-!
# Source corner bits, the live direction

At a pin where the coarse bit of the source outer is live, the window of the source carries the
literal words of the mark, so its top corner is occupied.  The zero direction needs the corner of
a nonspanning window, stated as a proposition.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- A live source pin carries the words of the mark. -/
theorem source_live_pin_words {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D j = true) :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw χ.ω.W k ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw χ.ω.W k := by
  intro k hk
  have hbit : Xw χ.D (j : ℤ) = 1 := of_decide_eq_true hlive
  have hc : (k : ℤ) ≤ χ.ω.widthZ := by change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk
  have h := ordinary_source_interior_driver_words hχ hW hHH hI hph
    (j := (j : ℤ)) (c := (k : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM)
    (by positivity) hc
  have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  rw [hbit, sub_self] at h
  simpa only [Nat.cast_add, Nat.cast_mul, hp, ite_self, sub_zero] using h

/-- At a live pin of the forward source the top corner of the band is occupied and has the exact
value of the mark. -/
theorem source_live_pin_corner {F : Diagram} {χ : Chart} {N : ℕ} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hlive : ordinarySourceLiveBit χ.D j = true) :
    oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) =
      -(noTailPanelMonic (cellProfile χ.ω.W).2)⁻¹ ∧
    oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) ≠ 0 := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hp0 : 0 < χ.ω.period.toNat := by
    have h2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    omega
  have hjp : 0 < j * χ.ω.period.toNat := Nat.mul_pos hj hp0
  have hb : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hd : (oneTailOriginalRead F hF hNF false).diagram = F := by simp [oneTailOriginalRead]
  have hq : oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) =
      (oneTailOriginalRead F hF hNF false).Q (strideWindow hb 0) (strideWindow hb (Fin.last _)) := by
    unfold oneTailBand noTailWindow
    rw [dif_pos hb]
    rfl
  have c₀ : HasPhysicalSquareCutBefore (oneTailOriginalRead F hF hNF false).diagram
      (j * χ.ω.period.toNat) := by
    rw [hd]; exact cF.1 j hj hjM.le
  have c₁ : HasPhysicalSquareCutBefore (oneTailOriginalRead F hF hNF false).diagram
      (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [hd]
    have h := cF.2 j hjM
    have e : j * χ.ω.period.toNat + χ.ω.width + 1 = j * χ.ω.period.toNat + (χ.ω.width + 1) := by
      omega
    rwa [e] at h
  have hwords := source_live_pin_words hχ hW hHH hI hph hj hjM hlive
  obtain ⟨hv, hne⟩ := live_window_corner (oneTailOriginalRead F hF hNF false) (by rw [hd]; exact hF)
    hjp hb c₀ c₁ hWc rfl (by
      intro k hk
      rw [hd]
      exact hwords k hk)
  rw [hq]
  exact ⟨hv, hne⟩

/-- An absent column flag makes the whole negative inverse vanish in that row. -/
theorem wholeW_zero_of_col_absent {n : ℕ} (S : Diagram) (hD : IsConnectedSkew S)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (a : Fin (n + 1))
    (hY : Yw S (a.val : ℤ) = 0) (q : Fin (n + 1)) :
    embeddedNegativeInverse (wholeProperRows (cellProfile S).2 hN)
      (wholeProperCols (cellProfile S).2 hN) (wholeProperInverse (cellProfile S).2) a q = 0 := by
  apply embedded_entry_zero
  left
  rintro ⟨i, hi⟩
  obtain ⟨-, hcols⟩ := asym_proper_embedding_positions S hN
  have hpos := hcols i
  rw [hi] at hpos
  have hcast := SkewCoframeRigidity.Coframe.colPos_cast
    (SkewAreaInduction.profileBetaDiagram (cellProfile S).2) i
  have hspan : (span S : ℤ) = ((n + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans hN
  have hbeta := SkewAreaInduction.native_beta_words hD (k := (a.val : ℤ)) (by positivity)
    (by rw [hspan]; have := a.isLt; omega)
  have hmem : (a.val : ℤ) ∈ SkewRibbonPeriod.betaY S := by
    rw [SkewRibbonPeriod.betaY]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨i.castSucc, ?_⟩
    change (SkewAreaInduction.profileBetaDiagram (cellProfile S).2).col i.castSucc = _
    change ((SkewCoframeRigidity.Coframe.colPos
      (SkewAreaInduction.profileBetaDiagram (cellProfile S).2) i : ℕ) : ℤ) =
      (SkewAreaInduction.profileBetaDiagram (cellProfile S).2).col i.castSucc -
        (SkewAreaInduction.profileBetaDiagram (cellProfile S).2).col (Fin.last _) at hcast
    have hl : (SkewAreaInduction.profileBetaDiagram (cellProfile S).2).col (Fin.last _) = 0 :=
      (cellProfile S).2.zeta_last
    rw [hl, sub_zero] at hcast
    rw [← hcast, ← hpos]
  have := hbeta.2.mp hmem
  rw [hY] at this
  exact absurd this (by norm_num)

/-- An absent row flag makes the whole negative inverse vanish in that column. -/
theorem wholeW_zero_of_row_absent {n : ℕ} (S : Diagram) (hD : IsConnectedSkew S)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (q : Fin (n + 1))
    (hX : Xw S (q.val : ℤ) = 0) (a : Fin (n + 1)) :
    embeddedNegativeInverse (wholeProperRows (cellProfile S).2 hN)
      (wholeProperCols (cellProfile S).2 hN) (wholeProperInverse (cellProfile S).2) a q = 0 := by
  apply embedded_entry_zero
  right
  rintro ⟨i, hi⟩
  obtain ⟨hrows, -⟩ := asym_proper_embedding_positions S hN
  have hpos := hrows i
  rw [hi] at hpos
  have hcast := SkewCoframeRigidity.Coframe.rowPos_cast
    (SkewAreaInduction.profileBetaDiagram (cellProfile S).2) i
  have hspan : (span S : ℤ) = ((n + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans hN
  have hbeta := SkewAreaInduction.native_beta_words hD (k := (q.val : ℤ)) (by positivity)
    (by rw [hspan]; have := q.isLt; omega)
  have hmem : (q.val : ℤ) ∈ SkewRibbonPeriod.betaX S := by
    rw [SkewRibbonPeriod.betaX]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨i.succ, ?_⟩
    change (SkewAreaInduction.profileBetaDiagram (cellProfile S).2).row i.succ = _
    change ((SkewCoframeRigidity.Coframe.rowPos
      (SkewAreaInduction.profileBetaDiagram (cellProfile S).2) i : ℕ) : ℤ) =
      (SkewAreaInduction.profileBetaDiagram (cellProfile S).2).row i.succ -
        (SkewAreaInduction.profileBetaDiagram (cellProfile S).2).col (Fin.last _) at hcast
    have hl : (SkewAreaInduction.profileBetaDiagram (cellProfile S).2).col (Fin.last _) = 0 :=
      (cellProfile S).2.zeta_last
    rw [hl, sub_zero] at hcast
    rw [← hcast, ← hpos]
  have := hbeta.1.mp hmem
  rw [hX] at this
  exact absurd this (by norm_num)

/-- The corner of a source window with a zero bit is vacant. -/
def SourceZeroPinCornerVacant {N : ℕ} (D : NoTailRead N) (p w j : ℕ) : Prop :=
  oneTailBand D p w j 0 (Fin.last w) = 0

/-- At a zero-bit pin of the forward source, in the lower-only phase, the top corner of the band
is vacant: the column flag at the window start is absent. -/
theorem source_zero_pin_corner {F : Diagram} {χ : Chart} {N : ℕ} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hz : ordinarySourceLiveBit χ.D j = false) :
    oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) = 0 := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp0 : 0 < χ.ω.period.toNat := by
    have h2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    omega
  have hb : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hd : (oneTailOriginalRead F hF hNF false).diagram = F := by simp [oneTailOriginalRead]
  have hq : oneTailBand (oneTailOriginalRead F hF hNF false) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) =
      (oneTailOriginalRead F hF hNF false).Q (strideWindow hb 0) (strideWindow hb (Fin.last _)) := by
    unfold oneTailBand noTailWindow
    rw [dif_pos hb]
    rfl
  have c₀ : HasPhysicalSquareCutBefore (oneTailOriginalRead F hF hNF false).diagram
      (j * χ.ω.period.toNat) := by
    rw [hd]; exact cF.1 j hj hjM.le
  have c₁ : HasPhysicalSquareCutBefore (oneTailOriginalRead F hF hNF false).diagram
      (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [hd]
    have h := cF.2 j hjM
    have e : j * χ.ω.period.toNat + χ.ω.width + 1 = j * χ.ω.period.toNat + (χ.ω.width + 1) := by
      omega
    rwa [e] at h
  have hXD : Xw χ.D (j : ℤ) = 0 := by
    have hneq : Xw χ.D (j : ℤ) ≠ 1 := fun h => by
      have : ordinarySourceLiveBit χ.D j = true := decide_eq_true h
      rw [hz] at this; exact Bool.false_ne_true this
    have hD := hχ.1.1
    have hspan : (j : ℤ) ≤ span χ.D := by exact_mod_cast hjM.le
    rcases Xw_bit hD (by positivity) hspan with h | h
    · exact h
    · exact absurd h hneq
  have hY : Yw (oneTailOriginalRead F hF hNF false).diagram
      ((strideWindow hb 0).val : ℤ) = 0 := by
    rw [hd]
    have h := ordinary_source_interior_driver_words hχ hW hHH hI hph (j := (j : ℤ)) (c := 0)
      (by exact_mod_cast hj) (by exact_mod_cast hjM) le_rfl
      (by change (0 : ℤ) ≤ (χ.ω.width : ℤ); positivity)
    have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
    have e : ((strideWindow hb 0).val : ℤ) = (j : ℤ) * χ.period + 0 := by
      change ((j * χ.ω.period.toNat + 0 : ℕ) : ℤ) = _
      push_cast
      rw [hp]
    rw [e, h.2, hXD]
    simp [Yw_zero]
  rw [hq]
  change emptyRibbonPhysicalQ (oneTailOriginalRead F hF hNF false).diagram _
    (strideWindow hb 0) (strideWindow hb (Fin.last _)) = 0
  rw [emptyQ_window_corner _ _ hb c₀ c₁]
  exact wholeW_zero_of_col_absent _ (by rw [hd]; exact hF) _ _ hY _

/-- The forward source's corner bit at an interior pin is its coarse-step bit, in the lower-only
phase. -/
theorem source_forward_cornerBit {F : Diagram} {χ : Chart} {N : ℕ} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D) :
    readingCornerBits (oneTailOriginalRead F hF hNF) χ.ω.period.toNat χ.ω.width false j =
      ordinarySourceLiveBit χ.D j := by
  unfold readingCornerBits cornerBit
  cases hb : ordinarySourceLiveBit χ.D j
  · have h := source_zero_pin_corner hχ hW hHH hI hph hF hNF hN cF hj hjM hb
    simp [h]
  · have h := (source_live_pin_corner hχ hW hHH hI hph hF hNF hN cF hj hjM hb).2
    simp [h]

/-- A live pin of the turned source carries the words of the turned mark.  The statement and proof
follow the bootstrap's private lemma, with the forward live words from `source_live_pin_words`. -/
theorem source_turned_live_pin_words {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlive : ordinarySourceLiveBit (rotate χ.D) j = true)
    (hSpan : span F = span χ.D * χ.ω.period.toNat + χ.ω.width) :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (rotate χ.ω.W) k ∧
      Yw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (rotate χ.ω.W) k := by
  let M := span χ.D
  let w := χ.ω.width
  let p := χ.ω.period.toNat
  let b := M - j
  have hb : 0 < b := by dsimp only [b, M]; omega
  have hbM : b < M := by dsimp only [b, M]; omega
  have hbZ : (b : ℤ) = (M : ℤ) - j := Nat.cast_sub hjM.le
  have hTurnD := terminal_closed_words_rotate hχ.1.1 (x := (b : ℤ)) (by positivity)
    (by exact_mod_cast hbM.le)
  have he : (span χ.D : ℤ) - b = (j : ℤ) := by change (M : ℤ) - b = _; omega
  rw [he] at hTurnD
  have hbit : Xw (rotate χ.D) (j : ℤ) = 1 := of_decide_eq_true hlive
  have hy : Yw χ.D (b : ℤ) = 1 := hTurnD.1.symm.trans hbit
  have hr : Yw χ.D (b : ℤ) = Xw χ.D (b : ℤ) := by
    have h1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have h2 : (b : ℤ) < span χ.D := by exact_mod_cast hbM
    rw [Yw_of_mem h1 h2, Xw_of_mem h1 h2]
    exact SkewRibbonPeriod.words_eq_of_ribbon hχ.1.1 hI h1 h2
  have hNative := source_live_pin_words hχ hW hHH hI hph hb hbM
    (show ordinarySourceLiveBit χ.D b = true from decide_eq_true (hr.symm.trans hy))
  have hF := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  have hWc := (show χ.ω.IsLegalNonempty from ⟨hχ.1.2.2.2, hW⟩).nonemptyMark.2.1
  intro k hk
  let c := w - k
  have hc : c ≤ w := Nat.sub_le _ _
  have hcZ : (c : ℤ) = (w : ℤ) - k := Nat.cast_sub hk
  have hMain : (span F : ℤ) - ((b * p + c : ℕ) : ℤ) = ((j * p + k : ℕ) : ℤ) := by
    change span F = M * p + w at hSpan
    rw [hSpan, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
      Nat.cast_mul, hbZ, hcZ]
    ring
  have hv : ((b * p + c : ℕ) : ℤ) ≤ (span F : ℤ) := by
    have : 0 ≤ ((j * p + k : ℕ) : ℤ) := by positivity
    omega
  have hMark : (span χ.ω.W : ℤ) - c = (k : ℤ) := by change (w : ℤ) - c = _; omega
  have hParent := terminal_closed_words_rotate hF (x := ((b * p + c : ℕ) : ℤ))
    (by positivity) hv
  have hInner := terminal_closed_words_rotate hWc (x := (c : ℤ)) (by positivity)
    (by change (c : ℤ) ≤ (w : ℤ); exact_mod_cast hc)
  rw [hMain] at hParent
  rw [hMark] at hInner
  obtain ⟨hX, hY⟩ := hNative c hc
  exact ⟨hParent.1.trans (hY.trans hInner.1.symm), hParent.2.trans (hX.trans hInner.2.symm)⟩

/-- The turned source's corner bit at an interior pin is its coarse-step bit, in the lower-only
phase. -/
theorem source_turned_cornerBit {F : Diagram} {χ : Chart} {N : ℕ} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D) :
    readingCornerBits (oneTailOriginalRead F hF hNF) χ.ω.period.toNat χ.ω.width true j =
      ordinarySourceLiveBit (rotate χ.D) j := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hp0 : 0 < χ.ω.period.toNat := by
    have h2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    omega
  have hjp : 0 < j * χ.ω.period.toNat := Nat.mul_pos hj hp0
  have hb : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hSpan : span F = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hd : (oneTailOriginalRead F hF hNF true).diagram = rotate F := by
    simp [oneTailOriginalRead]
  have hq : oneTailBand (oneTailOriginalRead F hF hNF true) χ.ω.period.toNat χ.ω.width j 0
      (Fin.last χ.ω.width) =
      (oneTailOriginalRead F hF hNF true).Q (strideWindow hb 0) (strideWindow hb (Fin.last _)) := by
    unfold oneTailBand noTailWindow
    rw [dif_pos hb]
    rfl
  have c₀ : HasPhysicalSquareCutBefore (oneTailOriginalRead F hF hNF true).diagram
      (j * χ.ω.period.toNat) := by
    rw [hd]; exact cFr.1 j hj hjM.le
  have c₁ : HasPhysicalSquareCutBefore (oneTailOriginalRead F hF hNF true).diagram
      (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    rw [hd]
    have h := cFr.2 j hjM
    have e : j * χ.ω.period.toNat + χ.ω.width + 1 = j * χ.ω.period.toNat + (χ.ω.width + 1) := by
      omega
    rwa [e] at h
  have hFr : IsConnectedSkew (rotate F) := isConnectedSkew_rotate hF
  unfold readingCornerBits cornerBit
  cases hbit : ordinarySourceLiveBit (rotate χ.D) j
  · -- zero bit: the row flag at the window end is absent
    let b := span χ.D - j
    have hbpos : 0 < b := by omega
    have hbM : b < span χ.D := by omega
    have hbZ : (b : ℤ) = (span χ.D : ℤ) - j := Nat.cast_sub hjM.le
    have hTurnD := terminal_closed_words_rotate hχ.1.1 (x := (b : ℤ)) (by positivity)
      (by exact_mod_cast hbM.le)
    have he : (span χ.D : ℤ) - b = (j : ℤ) := by omega
    rw [he] at hTurnD
    have hXr : Xw (rotate χ.D) (j : ℤ) = 0 := by
      have hneq : Xw (rotate χ.D) (j : ℤ) ≠ 1 := fun h => by
        have : ordinarySourceLiveBit (rotate χ.D) j = true := decide_eq_true h
        rw [hbit] at this; exact Bool.false_ne_true this
      have hspan : (j : ℤ) ≤ span (rotate χ.D) := by rw [span_rotate]; exact_mod_cast hjM.le
      rcases Xw_bit (isConnectedSkew_rotate hχ.1.1) (by positivity) hspan with h | h
      · exact h
      · exact absurd h hneq
    have hYD : Yw χ.D (b : ℤ) = Xw χ.D (b : ℤ) := by
      have h1 : (1 : ℤ) ≤ b := by exact_mod_cast hbpos
      have h2 : (b : ℤ) < span χ.D := by exact_mod_cast hbM
      rw [Yw_of_mem h1 h2, Xw_of_mem h1 h2]
      exact SkewRibbonPeriod.words_eq_of_ribbon hχ.1.1 hI h1 h2
    have hXD : Xw χ.D (b : ℤ) = 0 := hYD.symm.trans (hTurnD.1.symm.trans hXr)
    have hdrv := ordinary_source_interior_driver_words hχ hW hHH hI hph (j := (b : ℤ)) (c := 0)
      (by exact_mod_cast hbpos) (by exact_mod_cast hbM) le_rfl
      (by change (0 : ℤ) ≤ (χ.ω.width : ℤ); positivity)
    have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
    have hYF : Yw F ((b : ℤ) * χ.period + 0) = 0 := by
      rw [hdrv.2, hXD]; simp [Yw_zero]
    have hTurnF := terminal_closed_words_rotate hF (x := ((b : ℤ) * χ.period + 0))
      (by
        have : 0 ≤ (b : ℤ) * χ.period := mul_nonneg (by positivity)
          (by have := hχ.1.two_le_period; have := hp; omega)
        omega)
      (by
        have hsF : (span F : ℤ) = (span χ.D : ℤ) * χ.period + χ.ω.width := by
          have := hSpan; rw [← hp]; exact_mod_cast this
        have hp2 : (2 : ℤ) ≤ χ.period := by
          have := hχ.1.two_le_period; have := hp; omega
        have hw : (χ.ω.width : ℤ) ≥ 0 := by positivity
        have : (b : ℤ) * χ.period ≤ (span χ.D : ℤ) * χ.period :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega)
    have hXpos : ((strideWindow hb (Fin.last χ.ω.width)).val : ℤ) =
        (span F : ℤ) - ((b : ℤ) * χ.period + 0) := by
      have hsF : (span F : ℤ) = (span χ.D : ℤ) * χ.period + χ.ω.width := by
        have := hSpan; rw [← hp]; exact_mod_cast this
      change ((j * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) = _
      push_cast
      rw [hsF, hbZ, hp]
      ring
    have hX0 : Xw (rotate F) ((strideWindow hb (Fin.last χ.ω.width)).val : ℤ) = 0 := by
      rw [hXpos, hTurnF.1, hYF]
    have hc : oneTailBand (oneTailOriginalRead F hF hNF true) χ.ω.period.toNat χ.ω.width j 0
        (Fin.last χ.ω.width) = 0 := by
      rw [hq]
      change emptyRibbonPhysicalQ (oneTailOriginalRead F hF hNF true).diagram _
        (strideWindow hb 0) (strideWindow hb (Fin.last _)) = 0
      rw [emptyQ_window_corner _ _ hb c₀ c₁]
      exact wholeW_zero_of_row_absent _ (by rw [hd]; exact hFr) _ _
        (by rw [hd]; exact hX0) _
    simp [hc]
  · -- live bit: the window carries the words of the turned mark
    have hwords := source_turned_live_pin_words hχ hW hHH hI hph hj hjM hbit hSpan
    have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
    obtain ⟨-, hne⟩ := live_window_corner (oneTailOriginalRead F hF hNF true)
      (by rw [hd]; exact hFr) hjp hb c₀ c₁ hWr
      (by rw [span_rotate]; rfl) (by
        intro k hk
        rw [hd]
        exact hwords k hk)
    rw [hq]
    simp [hne]

/-- In the lower-only phase the source's corner bits are its coarse-step bits, in both
directions. -/
theorem sourceCornerBitsAreLive_of_lower {F : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew F) (hNF : span F = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts F (span χ.D) χ.ω.period.toNat χ.ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate F) (span χ.D) χ.ω.period.toNat χ.ω.width) :
    SourceCornerBitsAreLive F χ.D hF hNF χ.ω.period.toNat χ.ω.width (span χ.D) := by
  intro σ k hk hkM
  cases σ
  · exact source_forward_cornerBit hχ hW hHH hI hph hF hNF hN cF hk hkM
  · exact source_turned_cornerBit hχ hW hHH hI hph hF hNF hN cFr hk hkM

end SkewRestorationBash
