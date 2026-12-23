/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitCornerRegular
import SkewRestorationBash.Exit.TwoTailSplitEqCornerRaws

/-!
# The first-row corner difference of the split-zero mate at equal reader starts

`tts_eq_corner_regular` is `tts_split_corner_regular_forward` at equal reader starts.  The two mate
corners at the first marked band are the raw entries at `(p, p + d)`; their sum is the sum of the two
source corners, and each source corner is the raw corner of the opposite cap, a placed copy of that
cap's end prime (`tts_eq_source_corner_raws`).  So the sum is regular at every prime other than the
two end primes, and no placed copy of such a prime sits at the corner in either reading, which makes
each corner regular there.  The two end primes may coincide.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

local notation "inc" => positiveRawEmbedding

set_option maxHeartbeats 6400000 in
/-- **The first-row corner difference of the split-zero mate at equal reader starts is regular at
every selected prime other than the two end primes.**  The two end primes `U` (of the forward cap)
and `U'` (of the turned cap) may coincide. -/
theorem tts_eq_corner_regular {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hcq : cf.val = ct.val)
    (hcuts : TtsSplitCuts χ cf ct) :
    ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
      (U' : Diagram) (hU' : IsConnectedSkew U') (hcN' : ct.val < N + 1)
      (hspanU' : span U' = χ.ω.width - ct.val)
      (hprime' : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN'⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U'))
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U' hU'.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨χ.ω.width - cf.val, by have := cf.isLt; omega⟩ := by
  classical
  intro U hU hcN hwN hspanU hprime U' hU' hcN' hspanU' hprime' P hP cS hne hne'
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrc, hcorner⟩ := tts_eq_source_owner_data hχ hW hHH
    hI hph ht0 hF hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hcq hcuts
  have hraws := tts_eq_source_corner_raws hχ hW hHH hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct
    htf hst hcq hcuts hcN hcN' hwN (by have := cf.isLt; omega)
  have hrow := tts_split_pivot_row0_above_sites hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hcuts.1 hcuts.2
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have hfit : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hd0 : 0 < w - cf.val := by omega
  have hdw : w - cf.val < w + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_⟩
    have := (hGrid D hD).2 1 (by omega)
    rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
  have hm : ∀ τ : Bool, h τ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro τ; cases τ <;> simp
  have hms : ∀ τ : Bool, f τ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro τ; cases τ <;> simp
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  -- the first rows of the mate bands above the terminal span
  have hrowh : ∀ τ : Bool, ∀ b : Fin (w + 1), w - cf.val < b.val →
      noTailWindow (h τ) p (w + 1) 0 b = 0 := by
    intro τ b hb
    have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
    have := hrow 1 le_rfl (by omega) b hb'
    cases τ
    · have h1 := this.1
      rwa [show oneTailBand (h false) p w 1 = noTailWindow (h false) p (w + 1) from band1 _] at h1
    · have h1 := this.2
      rwa [show oneTailBand (h true) p w 1 = noTailWindow (h true) p (w + 1) from band1 _] at h1
  have hhR : ∀ τ : Bool, IsConnectedSkew (h τ).diagram := by
    intro τ; cases τ
    · simpa [h, oneTailOriginalRead] using hH
    · simpa [h, oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hfR : ∀ τ : Bool, IsConnectedSkew (f τ).diagram := by
    intro τ; cases τ
    · simpa [f, oneTailOriginalRead] using hF
    · simpa [f, oneTailOriginalRead] using isConnectedSkew_rotate hF
  let iS : Fin (N + 1) := strideWindow hfit 0
  let jS : Fin (N + 1) := strideWindow hfit ⟨w - cf.val, hdw⟩
  have hi : 0 < iS.val := by change 0 < p + 0; omega
  have hij : iS.val < jS.val := by change p + 0 < p + (w - cf.val); omega
  have hjv : jS.val = iS.val + (w - cf.val) := by change p + (w - cf.val) = p + 0 + _; omega
  have hEraw : ∀ τ : Bool, noTailWindow (h τ) p (w + 1) 0 ⟨w - cf.val, hdw⟩ =
      ordinaryPrivateRaw (h τ) iS jS := fun τ =>
    band_first_row_entry_eq_raw (h τ) hfit (hcuts _ (hm τ)).1 (hcuts _ (hm τ)).2 hdw (hrowh τ)
  have hrowraw : ∀ τ : Bool, ∀ b : Fin (N + 1), jS < b → ordinaryPrivateRaw (h τ) iS b = 0 :=
    fun τ b hb => raw_row_beyond (h τ) hfit (hcuts _ (hm τ)).1 (hcuts _ (hm τ)).2 (hrowh τ) b
      (by rw [Fin.lt_def] at hb; change p + (w - cf.val) < b.val at hb; omega)
  have hcutI : ∀ τ : Bool, HasPhysicalSquareCutBefore (h τ).diagram iS.val :=
    fun τ => (hcuts _ (hm τ)).1
  -- the source: the forward corner at the offset vanishes and the turned first row is `y`
  have e1f : ∀ b : Fin (w + 1), noTailWindow (f false) p (w + 1) 0 b = r b := by
    intro b
    have e1 := congrFun (congrFun hrS 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at e1
    have h1 : noTailWindow (f false) p (w + 1) = padWin (padSource (cellProfile (χ.ω.compose
        χ.D)).2 hFTop false) p w := by
      have := (band1 (f false)).symm.trans (padWin_eq_band_false hF hNF hFTop (show 1 * p + (w + 1)
          ≤ N + 1 by omega)).symm
      rw [Nat.one_mul] at this
      exact this
    have hz := hr0 b
    rw [h1]
    linear_combination e1 + hz
  have e1t : ∀ b : Fin (w + 1), noTailWindow (f true) p (w + 1) 0 b = y b := by
    intro b
    have e1 := congrFun (congrFun hyS 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at e1
    have h1 : noTailWindow (f true) p (w + 1) = padWin (padSource (cellProfile (χ.ω.compose χ.D)).2
        hFTop true) p w := by
      have := (band1 (f true)).symm.trans (padWin_eq_band_true hF hNF hFTop (show 1 * p + (w + 1) ≤
          N + 1 by omega)).symm
      rw [Nat.one_mul] at this
      exact this
    have hz := hy0 b
    rw [h1]
    linear_combination e1 + hz
  have hrows : ∀ b : Fin (w + 1), w - cf.val < b.val → noTailWindow (f true) p (w + 1) 0 b = 0 := by
    intro b hb
    rw [e1t b]; exact hys b hb
  have hrowsf : ∀ b : Fin (w + 1), w - cf.val < b.val →
      noTailWindow (f false) p (w + 1) 0 b = 0 := by
    intro b hb
    rw [e1f b]; exact hrs b hb
  have hZpair : noTailWindow (h false) p (w + 1) 0 ⟨w - cf.val, hdw⟩ +
      noTailWindow (h true) p (w + 1) 0 ⟨w - cf.val, hdw⟩ =
      noTailWindow (f false) p (w + 1) 0 ⟨w - cf.val, hdw⟩ +
      noTailWindow (f true) p (w + 1) 0 ⟨w - cf.val, hdw⟩ := by
    have hP : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
        noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
      rw [win _ p hfit, win _ p hfit, win _ p hfit, win _ p hfit]
      exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
        X.submatrix (strideWindow hfit) (strideWindow hfit)) hEq
    have e := congrFun (congrFun hP 0) ⟨w - cf.val, hdw⟩
    simp only [Matrix.add_apply] at e
    exact e
  have hζraw : noTailWindow (f true) p (w + 1) 0 ⟨w - cf.val, hdw⟩ =
      ordinaryPrivateRaw (f true) iS jS :=
    band_first_row_entry_eq_raw (f true) hfit (hcuts _ (hms true)).1 (hcuts _ (hms true)).2 hdw
      hrows
  have hζrawf : noTailWindow (f false) p (w + 1) 0 ⟨w - cf.val, hdw⟩ =
      ordinaryPrivateRaw (f false) iS jS :=
    band_first_row_entry_eq_raw (f false) hfit (hcuts _ (hms false)).1 (hcuts _ (hms false)).2 hdw
      hrowsf
  -- each source corner is the raw corner of the opposite cap, a placed copy of that cap's prime
  obtain ⟨hcfraw, hctraw⟩ := hraws
  have hcfr : ordinaryPrivateRaw (f false) iS jS =
      ordinaryPrivateRaw (f true) ⟨ct.val, hcN'⟩ ⟨w, hwN⟩ := hζrawf.symm.trans hcfraw
  have hctr : ordinaryPrivateRaw (f true) iS jS =
      ordinaryPrivateRaw (f false) ⟨cf.val, hcN⟩ ⟨w, hwN⟩ := hζraw.symm.trans hctraw
  have hprimeC : OrdinaryPlacedPrivatePrime (f false) ⟨cf.val, hcN⟩ ⟨w, hwN⟩
      (CornerGluing.cellSchur U hU.1) := by
    rw [(SkewRibbonPeriod.cellSchur_eq_corner hU).symm]; exact hprime
  have hprimeC' : OrdinaryPlacedPrivatePrime (f true) ⟨ct.val, hcN'⟩ ⟨w, hwN⟩
      (CornerGluing.cellSchur U' hU'.1) := by
    rw [(SkewRibbonPeriod.cellSchur_eq_corner hU').symm]; exact hprime'
  obtain ⟨yf, hyf⟩ := raw_regular_of_placed_distinct cS (f true) (hfR true) ⟨ct.val, hcN'⟩
    ⟨w, hwN⟩ (by have := hct.pos; omega) _ hprimeC' hne'
  obtain ⟨yt, hyt⟩ := raw_regular_of_placed_distinct cS (f false) (hfR false) ⟨cf.val, hcN⟩
    ⟨w, hwN⟩ hcf0 _ hprimeC hne
  -- no placed copy of the prime of `P` at the corner in either reading
  have hnp : ∀ τ : Bool,
      ¬ OrdinaryPlacedPrivatePrime (h τ) iS jS (CornerGluing.cellSchur P hP.1) := by
    intro τ hpl
    have hpl0 := hpl
    obtain ⟨U'', hU'', hπ'', hLast'', -⟩ := hpl0
    have hPs : SkewGluing.cellSchur P = CornerGluing.cellSchur P hP.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hP.1
    have hspanP : span U'' = CornerGluing.span P :=
      span_eq_of_cellSchur_eq hU'' hP (hπ''.trans hPs.symm)
    have hjP : jS.val = iS.val + CornerGluing.span P := by rw [← hspanP]; exact hLast''
    obtain ⟨zf, hzf, hrf⟩ := ordinary_private_raw_span_residue cS (h false) (hhR false) iS jS hi hjP
    obtain ⟨zt, hzt, hrt⟩ := ordinary_private_raw_span_residue cS (h true) (hhR true) iS jS hi hjP
    have hsr : ordinaryPrivateRaw (h false) iS jS + ordinaryPrivateRaw (h true) iS jS =
        ordinaryPrivateRaw (f false) iS jS + ordinaryPrivateRaw (f true) iS jS := by
      rw [← hEraw, ← hEraw, ← hζraw, ← hζrawf]; exact hZpair
    have hsum : zf + zt = selectedBirthMonic cS * (yf + yt) := by
      apply private_physical_local_injective cS
      rw [map_add, hzf, hzt, ← mul_add, hsr, hcfr, hctr, map_mul, map_add, hyf, hyt]
    have hres0 : cS.regularResidue (zf + zt) = 0 := by
      rw [hsum, map_mul, selected_birth_monic_residue, zero_mul]
    rw [map_add, hrf, hrt] at hres0
    cases τ
    · rw [if_pos hpl] at hres0
      by_cases hq : OrdinaryPlacedPrivatePrime (h true) iS jS (CornerGluing.cellSchur P hP.1)
      · rw [if_pos hq] at hres0
        have : (2 : OtherField cS.top) = 0 := by linear_combination -hres0
        exact two_ne_zero this
      · rw [if_neg hq, add_zero] at hres0
        exact one_ne_zero (neg_eq_zero.mp hres0)
    · rw [if_pos hpl] at hres0
      by_cases hq : OrdinaryPlacedPrivatePrime (h false) iS jS (CornerGluing.cellSchur P hP.1)
      · rw [if_pos hq] at hres0
        have : (2 : OtherField cS.top) = 0 := by linear_combination -hres0
        exact two_ne_zero this
      · rw [if_neg hq, zero_add] at hres0
        exact one_ne_zero (neg_eq_zero.mp hres0)
  have hreg : ∀ τ : Bool, ∃ z : cS.RegularRing,
      privatePhysicalLocal cS z = ordinaryPrivateRaw (h τ) iS jS := fun τ =>
    raw_regular_of_not_placed cS (h τ) (hhR τ) iS jS hi hij (hcutI τ) (hrowraw τ) (hnp τ)
  obtain ⟨zσ, hzσ⟩ := hreg false
  obtain ⟨zσ', hzσ'⟩ := hreg true
  refine ⟨zσ - zσ', ?_⟩
  rw [Matrix.sub_apply, hEraw false, hEraw true, ← hzσ, ← hzσ', ← map_sub]
  rfl

end SkewRestorationBash
