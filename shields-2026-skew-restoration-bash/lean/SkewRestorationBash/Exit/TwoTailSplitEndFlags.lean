/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitMateEnd
import SkewRestorationBash.Exit.TwoTailSplitSourceResidue

/-!
# The end-block flags of the mate at a split zero with equal end spans and primes

The leading block, of width `B`, of each mate cap at the first interior pin: the cap has the full
row list of the window of its reading and the proper columns of that window plus exactly one
further column; the window has the flags of the cap with that column replaced by column zero.

The statement needs only the end blocks.  The middle of the window is not read here: the end
blocks come from the residues of the two readings at the shared prime and from the paired rank,
which use no information on the window between the end blocks.  In particular the theorem takes
no hypothesis on the stationarity of the interior bands, so the middle-window birth that
completes the flags of the whole window does not consume these end blocks and is not consumed by
them.  The cap-gauge product relation `hpiZ` of `tts_split_mate_pin_flags` is not used: the
output series of each head is one, so each cap's creation column at the root is the coframe of
that reading's own head board, and no relation between the two readings' boards is needed.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- **The end-block flags of the mate caps at the first interior pin.** -/
theorem tts_split_end_flags_of {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hs0 : s < χ.ω.widthZ) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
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
      localComponentFlags ((ordinaryFullCols χ.ω.W).erase t) a (span χ.ω.W : ℤ)) :
    a = (χ.ω.width : ℤ) - b → cellSchur DL = cellSchur DR →
        ∀ (hd₀ : HasPhysicalSquareCutBefore H (b.toNat + 1))
          (hd₁ : HasPhysicalSquareCutBefore (rotate H) (b.toNat + 1))
          (hJ : 1 * χ.ω.period.toNat + (b.toNat + 1) ≤ N + 1),
          (∃ t' : Fin (b.toNat + 1), t' ∈ (OneTailActualCap.ofCut H b.toNat hd₀).cols ∧
            ∀ x : Fin (b.toNat + 1),
              (strideWindow hJ x ∈ Set.range
                  (wholeProperRows (cellProfile (oneTailOriginalRead H hH hNH false).diagram).2
                    (oneTailOriginalRead H hH hNH false).top) ↔
                x ∈ (OneTailActualCap.ofCut H b.toNat hd₀).rows) ∧
              (strideWindow hJ x ∈ Set.range
                  (wholeProperCols (cellProfile (oneTailOriginalRead H hH hNH false).diagram).2
                    (oneTailOriginalRead H hH hNH false).top) ↔
                (x = 0 ∨ (x ∈ (OneTailActualCap.ofCut H b.toNat hd₀).cols ∧ x ≠ t')))) ∧
          (∃ t' : Fin (b.toNat + 1), t' ∈ (OneTailActualCap.ofCut (rotate H) b.toNat hd₁).cols ∧
            ∀ x : Fin (b.toNat + 1),
              (strideWindow hJ x ∈ Set.range
                  (wholeProperRows (cellProfile (oneTailOriginalRead H hH hNH true).diagram).2
                    (oneTailOriginalRead H hH hNH true).top) ↔
                x ∈ (OneTailActualCap.ofCut (rotate H) b.toNat hd₁).rows) ∧
              (strideWindow hJ x ∈ Set.range
                  (wholeProperCols (cellProfile (oneTailOriginalRead H hH hNH true).diagram).2
                    (oneTailOriginalRead H hH hNH true).top) ↔
                (x = 0 ∨ (x ∈ (OneTailActualCap.ofCut (rotate H) b.toNat hd₁).cols ∧
                  x ≠ t')))) := by
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := hSF
  have hres := tts_split_source_residue_of hχ hW hHH hI hph ht hs0 hnon hz0 hM hNF hf hl htb
    hba haw hDL hDR hspL hspR hXL hYL hXR hYR
  intro hab hsch hd₀ hd₁ hJ
  obtain ⟨αf, Sf, St, ρ, hα, hSf, hSt, hρ0, hρk, hresid, hc1, hc2, cutsF, cutsFr⟩ :=
    hres hab hsch
  have hb0 : 0 ≤ b := hf.ordered
  have hBpos : 0 < b.toNat := by
    have : 0 < b := by omega
    omega
  have hBw : b.toNat ≤ χ.ω.width := by
    have : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
    omega
  have hBp : b.toNat < χ.ω.period.toNat := by omega
  have hspLN : span DL = b.toNat := by omega
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hspF
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  obtain ⟨b', a', hf', hl', -, -, -, hpinH⟩ :=
    tts_split_mate_pin_cuts hχ hW hHH hI hph ht hs0 hnon hz0 hM hspF hH hs
  have e₁ : b' = b := placedWeak_last_unique hf' hf
  have e₂ : a' = a := placedWeak_first_unique hl' hl
  rw [e₁, e₂] at hpinH
  obtain ⟨hpinHf, hpinHr⟩ := hpinH hab
  have cutsH : TtsPinCuts H χ.ω.period.toNat b.toNat 1 :=
    ⟨hd₀, cH.1 1 one_pos (by omega), by rw [one_mul]; exact hpinHf⟩
  have cutsHr : TtsPinCuts (rotate H) χ.ω.period.toNat b.toNat 1 :=
    ⟨hd₁, cHr.1 1 one_pos (by omega), by rw [one_mul]; exact hpinHr⟩
  let rdH := oneTailOriginalRead H hH hNH
  let capH : ∀ σ, OneTailActualCap (rdH σ).diagram b.toNat
    | false => OneTailActualCap.ofCut H b.toNat hd₀
    | true => OneTailActualCap.ofCut (rotate H) b.toNat hd₁
  have cHσ : ∀ σ, TtsPinCuts (rdH σ).diagram χ.ω.period.toNat b.toNat 1
    | false => cutsH
    | true => cutsHr
  have hsum := tts_cap_rank_sum hF hH hs hNF hNH hN hpw hM hBw cutsF cutsFr cutsH cutsHr
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) b.toNat cutsF.1)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) b.toNat cutsFr.1)
    (OneTailActualCap.ofCut H b.toNat hd₀) (OneTailActualCap.ofCut (rotate H) b.toNat hd₁)
  have hrank : (capH false).cols.card + (capH true).cols.card =
      2 * ((cellProfile DL).1 + 1) := by
    have h1 := hc1 cutsF.1
    have h2 := hc2 cutsFr.1
    have h3 : (OneTailActualCap.ofCut H b.toNat hd₀).cols.card +
        (OneTailActualCap.ofCut (rotate H) b.toNat hd₁).cols.card =
        2 * ((cellProfile DL).1 + 1) := by omega
    exact h3
  have hpair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw (j := 1)
    (by omega)
  have hJw : 1 * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
      Nat.mul_le_mul_right _ hM
    omega
  have hSmaps : (Sf + St).map positiveRawEmbedding =
      oneTailBand (rdH false) χ.ω.period.toNat b.toNat 1 +
        oneTailBand (rdH true) χ.ω.period.toNat b.toNat 1 := by
    rw [Matrix.map_add _ (fun x y => map_add _ x y), hSf, hSt,
      tts_band_corner (rdH false) hBw hJw, tts_band_corner (rdH true) hBw hJw,
      tts_band_corner (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) hBw hJw,
      tts_band_corner (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) hBw hJw]
    ext x y
    have h := congrFun (congrFun hpair (Fin.castLE (by omega : b.toNat + 1 ≤ χ.ω.width + 1) x))
      (Fin.castLE (by omega : b.toNat + 1 ≤ χ.ω.width + 1) y)
    simp only [Matrix.add_apply, Matrix.submatrix_apply] at h ⊢
    exact h.symm
  have key := tts_split_mate_end_flags rdH hN' hBpos hBp (j := 1) one_pos (by omega) cHσ capH
    αf hDL (by rw [hspLN]) hα hrank Sf St ρ hSmaps hρ0 hρk hresid
  exact ⟨key false, key true⟩

/-- **The end-block flags of the mate caps at the first interior pin.** -/
theorem tts_split_end_flags {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hs0 : s < χ.ω.widthZ) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1) :
    ∃ b a : ℤ, ∃ DL DR : Diagram,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      IsConnectedSkew DL ∧ IsConnectedSkew DR ∧ (span DL : ℤ) = b ∧
      (span DR : ℤ) = (span χ.ω.W : ℤ) - a ∧
      (a = (χ.ω.width : ℤ) - b → cellSchur DL = cellSchur DR →
        ∀ (hd₀ : HasPhysicalSquareCutBefore H (b.toNat + 1))
          (hd₁ : HasPhysicalSquareCutBefore (rotate H) (b.toNat + 1))
          (hJ : 1 * χ.ω.period.toNat + (b.toNat + 1) ≤ N + 1),
          (∃ t' : Fin (b.toNat + 1), t' ∈ (OneTailActualCap.ofCut H b.toNat hd₀).cols ∧
            ∀ x : Fin (b.toNat + 1),
              (strideWindow hJ x ∈ Set.range
                  (wholeProperRows (cellProfile (oneTailOriginalRead H hH hNH false).diagram).2
                    (oneTailOriginalRead H hH hNH false).top) ↔
                x ∈ (OneTailActualCap.ofCut H b.toNat hd₀).rows) ∧
              (strideWindow hJ x ∈ Set.range
                  (wholeProperCols (cellProfile (oneTailOriginalRead H hH hNH false).diagram).2
                    (oneTailOriginalRead H hH hNH false).top) ↔
                (x = 0 ∨ (x ∈ (OneTailActualCap.ofCut H b.toNat hd₀).cols ∧ x ≠ t')))) ∧
          (∃ t' : Fin (b.toNat + 1), t' ∈ (OneTailActualCap.ofCut (rotate H) b.toNat hd₁).cols ∧
            ∀ x : Fin (b.toNat + 1),
              (strideWindow hJ x ∈ Set.range
                  (wholeProperRows (cellProfile (oneTailOriginalRead H hH hNH true).diagram).2
                    (oneTailOriginalRead H hH hNH true).top) ↔
                x ∈ (OneTailActualCap.ofCut (rotate H) b.toNat hd₁).rows) ∧
              (strideWindow hJ x ∈ Set.range
                  (wholeProperCols (cellProfile (oneTailOriginalRead H hH hNH true).diagram).2
                    (oneTailOriginalRead H hH hNH true).top) ↔
                (x = 0 ∨ (x ∈ (OneTailActualCap.ofCut (rotate H) b.toNat hd₁).cols ∧
                  x ≠ t'))))) := by
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, DL, DR, hDL, hDR, hspL, hspR, hXL, hYL, hXR, hYR,
      -, -⟩ := tts_end_beta_flags hχ hW hHH hph ht hs0 hnon
  exact ⟨b, a, DL, DR, hf, hl, htb, hba, haw, hDL, hDR, hspL, hspR,
    tts_split_end_flags_of hχ hW hHH hI hph ht hs0 hnon hz0 hH hs hNF hNH hf hl htb hba haw
      hDL hDR hspL hspR hXL hYL hXR hYR⟩

end SkewRestorationBash
