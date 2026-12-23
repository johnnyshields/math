/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCalib
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMateOutgoing
import SkewRestorationBash.Exit.RibbonOrdinaryAsymExitWords

/-!
# The interior pin words from the live reference and the zero reference words

With zero upper defects every window of the forward reading has the words of the live reference pin
or of the zero reference pin.  The live reference carries the words of every calibrated overlap; the
zero reference words are the one remaining statement.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The calibrated overlap is unique on words, and so are its slots. -/
theorem calibration_unique {H U U' : Diagram} {M p w : ℕ} {x y : ℤ} {a : Fin (w + 1)}
    {b : Fin (w + 1)}
    (h : OrdinaryCapCalibratedWords H U M p w x y)
    (h' : ∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H k = Xw U' k - (if k = (a.val : ℤ) then 1 else 0) ∧ Yw H k = Yw U' k)
    (h'' : ∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H ((M : ℤ) * p + k) = Xw U' k ∧
          Yw H ((M : ℤ) * p + k) = Yw U' k - (if k = (w : ℤ) - b.val then 1 else 0)) :
    (∀ k : ℤ, 0 ≤ k → k ≤ w → Xw U k = Xw U' k ∧ Yw U k = Yw U' k) ∧
      x = a.val ∧ y = (w : ℤ) - b.val := by
  obtain ⟨hf, hl⟩ := h
  have hXY : ∀ k : ℤ, 0 ≤ k → k ≤ w → Xw U k = Xw U' k ∧ Yw U k = Yw U' k := by
    intro k hk0 hkw
    have e1 := (hl k hk0 hkw).1
    have e2 := (h'' k hk0 hkw).1
    have e3 := (hf k hk0 hkw).2
    have e4 := (h' k hk0 hkw).2
    exact ⟨e1.symm.trans e2, e3.symm.trans e4⟩
  refine ⟨hXY, ?_, ?_⟩
  · have ha0 : (0 : ℤ) ≤ a.val := by positivity
    have haw : (a.val : ℤ) ≤ w := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
    have e1 := (hf (a.val : ℤ) ha0 haw).1
    have e2 := (h' (a.val : ℤ) ha0 haw).1
    rw [(hXY _ ha0 haw).1] at e1
    by_contra hne
    rw [if_pos rfl] at e2
    rw [if_neg (fun h => hne h.symm)] at e1
    omega
  · have hb : (0 : ℤ) ≤ (w : ℤ) - b.val := by
      have := b.isLt; omega
    have hbw : (w : ℤ) - b.val ≤ w := by omega
    have e1 := (hl _ hb hbw).2
    have e2 := (h'' _ hb hbw).2
    rw [(hXY _ hb hbw).2] at e1
    by_contra hne
    rw [if_pos rfl] at e2
    rw [if_neg (fun h => hne h.symm)] at e1
    omega

/-- **The interior pin words, modulo the words of the zero reference pin.** -/
theorem pin_words_conclusion {χ : Chart} {s : ℤ} {N : ℕ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
    (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hdec : OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
      (poleTensor α r) ZF (sourceBits χ.D))
    (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hsum : ZeroBitPairSum ZF Zm)
    (hKB : ∀ σ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k = true →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
        Zm σ - poleTensor α r)
    (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
    (hMD : MateDecomposition (M := span χ.D) (p := χ.ω.period.toNat) hH hNH α r Zm
      (readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width) X)
    (hB : ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
      OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
      ∀ k, 0 < k → k < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k =
        false →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k =
        true →
      ∀ c : ℕ, c ≤ χ.ω.width →
        Xw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Xw U (c : ℤ) - (if (c : ℤ) = x then 1 else 0) ∧
        Yw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) = Yw U (c : ℤ) - (if (c : ℤ) = y then 1 else 0)) :
    (∀ j, 0 < j → j < span χ.D → ∀ i k : Fin (χ.ω.width + 1), i ≤ k → X j i k = 0) →
      ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
        OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
        OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y := by
  intro hNE U x y hU hUw hcal
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hSrc : SourceCornerBitsAreLive (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat
      χ.ω.width (span χ.D) :=
    sourceCornerBitsAreLive_of_lower hχ hW hHH hI hph hF hNF hN cF cFr
  have hm := (ordinary_cornerBits_match hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr).congr_source
    (fun σ k hk hkM => hSrc σ k hk hkM)
  have hreflM := cornerBits_reflect_of_cornerReflection
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr)
  have hAs' : sourceBits χ.D false j ≠ sourceBits χ.D true j := by
    simpa [sourceBits] using hAs
  have hneM : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false j ≠
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true j := by
    rcases hm j hj hjM with h | h
    · rw [h, h]; exact hAs'
    · rw [h, h]; simpa using hAs'.symm
  obtain ⟨⟨kf, hkf, hkfM, hbf, hbf'⟩, ⟨kt, hkt, hktM, hbt, hbt'⟩⟩ :=
    single_live_pins hreflM hj hjM hneM
  have hP : ∀ k₀, 0 < k₀ → k₀ < span χ.D →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k₀ =
        false →
      readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k₀ =
        true →
      Zm false =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k₀ :=
    fun k₀ hk hkM hb0 hb1 =>
      (zm_pencil_at_pin hχ hW hHH hI hH hEq hph hNF hNH α r ZF Zm hF hdec hsum hKB hk hkM).1
        hb0 hb1
  -- the calibrated overlap
  obtain ⟨A, B, Us, hUs, hUsw, a, b, hOmA, hOmB, hsch, -, -, -, -, -, -, hfirst, hlast⟩ :=
    ordinary_one_tail_calibrated_original_caps hχ hW hHH hI hH hEq hph hshort hj hjM hAs
  obtain ⟨hUU, hxa, hyb⟩ := calibration_unique hcal hfirst hlast
  -- the live reference words
  have hcorner : ∀ σ k, readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width σ k = true ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) ≠ 0 := by
    intro σ k
    unfold readingCornerBits cornerBit
    simp
  have hcornerF : ∀ σ k, readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat
      χ.ω.width σ k = false ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = 0 := by
    intro σ k
    unfold readingCornerBits cornerBit
    simp
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa using cHr.2 0 (by omega)
  obtain ⟨hforward, -⟩ := mate_single_live_words hχ hW hHH hI hH hEq hph hshort hNF hNH hj hjM hAs
    α hα hcapH hcapHr hkf hkfM
  obtain ⟨m, Uf, hUf, hfl, hconn, hspanU, hschur, hwordsf⟩ :=
    hforward ⟨(hcorner false kf).mp hbf, (hcornerF true kf).mp hbf'⟩
  have hf := hfl false
  simp only [Bool.false_eq_true, ite_false] at hf
  have hUfs : SkewCoframeRigidity.Coframe.span Uf = χ.ω.width :=
    (betaRealize_span Uf hUf).symm.trans hspanU
  have hliveStar := live_pin_words_eq (p := χ.ω.period.toNat) (k := kf) Uf hUf hUs hUsw hsch
    hcapH hUfs hschur hf.1 hf.2 hwordsf A a hOmA
  -- the pin words
  intro jj hj0 hjj c hc0 hcw
  lift jj to ℕ using hj0.le
  lift c to ℕ using hc0
  have hjj' : jj < span χ.D := by exact_mod_cast hjj
  have hj0' : 0 < jj := by exact_mod_cast hj0
  have hcw' : c ≤ χ.ω.width := by exact_mod_cast hcw
  obtain ⟨hlive, hzero⟩ := pin_words_of_refs (H := H) (N := N) (p := χ.ω.period.toNat)
    (w := χ.ω.width) (M := span χ.D) hH hNH hN hpw cH α r Zm X hMD hKB hP hNE hkf hkfM hkt
    hktM hbf hbt' hbt jj hj0' hjj'
  have hcast : ((jj : ℤ) * (χ.ω.period.toNat : ℤ) + (c : ℤ)) =
      ((jj * χ.ω.period.toNat + c : ℕ) : ℤ) := by push_cast; ring
  rw [hcast]
  by_cases hb : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
      false jj = true
  · left
    obtain ⟨e1, e2⟩ := hlive hb c hcw'
    obtain ⟨l1, l2⟩ := hliveStar c hcw'
    obtain ⟨u1, u2⟩ := hUU (c : ℤ) (by positivity) (by exact_mod_cast hcw')
    exact ⟨e1.trans (l1.trans u1.symm), e2.trans (l2.trans u2.symm)⟩
  · right
    have hb' : readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width
        false jj = false := by simpa using hb
    obtain ⟨e1, e2⟩ := hzero hb' c hcw'
    obtain ⟨z1, z2⟩ := hB U x y hU hUw hcal kt hkt hktM hbt' hbt c hcw'
    exact ⟨e1.trans z1, e2.trans z2⟩

/-- **The lower-only HH exit, modulo the words of the zero reference pin.** -/
theorem ordinary_one_tail_lowerHH_exit_of_zero_words
    (hB : ∀ (H : Diagram) (χ : Chart) (s : ℤ) (N : ℕ),
      χ.IsSourceMinimal (χ.ω.compose χ.D) → IsConnectedSkew H →
      cellSchur (χ.ω.compose χ.D) = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ →
      χ.ω.W.Nonempty → χ.ω.case = .a → χ.ω.IsPhases s 0 → s < χ.ω.widthZ →
      ∀ (j : ℕ), 0 < j → j < span χ.D →
        ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j →
      ∀ (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1) (hH : IsConnectedSkew H)
        (α : markedCapLowerField χ.ω.width)
        (r : Fin (χ.ω.width + 1) → Polynomial (markedCapLowerField χ.ω.width))
        (ZF : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField)
        (hF : IsConnectedSkew (χ.ω.compose χ.D))
        (Zm : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField),
        noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 →
        noTailTopEval χ.ω.width (r (Fin.last χ.ω.width)) = 1 →
        OrdinarySourceBandDecomposition hF hNF (span χ.D) χ.ω.period.toNat χ.ω.width
          (poleTensor α r) ZF (sourceBits χ.D) →
        ZeroBitPairSum ZF Zm →
        (∀ σ k, 0 < k → k < span χ.D →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width σ k =
            true →
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k =
            Zm σ - poleTensor α r) →
        ∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
          OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
          ∀ k, 0 < k → k < span χ.D →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width false k =
            false →
          readingCornerBits (oneTailOriginalRead H hH hNH) χ.ω.period.toNat χ.ω.width true k =
            true →
          ∀ c : ℕ, c ≤ χ.ω.width →
            Xw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) =
              Xw U (c : ℤ) - (if (c : ℤ) = x then 1 else 0) ∧
            Yw H ((k * χ.ω.period.toNat + c : ℕ) : ℤ) =
              Yw U (c : ℤ) - (if (c : ℤ) = y then 1 else 0)) :
    RibbonOrdinaryOneTailLowerHHExit := by
  apply ordinary_one_tail_lowerHH_exit_of_words
  intro H χ s N hχ hH hEq hI hW hHH hph hshort j hj hjM hAs hNF hNH hH' α r ZF hF Zm hα hr hdec
    hsum hKB X hMD
  exact pin_words_conclusion hχ hW hHH hI hH hEq hph hshort hNF hNH hj hjM hAs α hα r ZF hF hdec Zm
    hsum hKB X hMD (hB H χ s N hχ hH hEq hI hW hHH hph hshort j hj hjM hAs hNF hNH hH' α r ZF hF Zm
      hα hr hdec hsum hKB)

end SkewRestorationBash
