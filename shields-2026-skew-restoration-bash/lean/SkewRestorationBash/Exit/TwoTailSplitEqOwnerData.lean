/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitOwnerData

/-!
# The source first rows of the split-zero source at equal reader starts

With `c_f = c_t` the first-row tensors of the two source increments both end at the common offset
`d = w - c_f`, and their entries at `d` need not vanish: the forward entry is the corner of the
turned cap window and the turned entry is the corner of the forward cap window.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The two end primes are distinct.**  No connected diagram `U` has its Schur function placed at
the corner `(c, w)` of both source reads: the prime of the last square component of the forward cap
differs from the prime of the last square component of the turned cap. -/
def TtsEndDistinct (χ : Chart) {N : ℕ} (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1) (c : ℕ) : Prop :=
  ∀ (U : Diagram) (hcN : c < N + 1) (hwN : χ.ω.width < N + 1),
    OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨c, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U) →
    OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨c, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U) → False

theorem TtsEndDistinct.fwd {χ : Chart} {N : ℕ} {hF : IsConnectedSkew (χ.ω.compose χ.D)}
    {hNF : span (χ.ω.compose χ.D) = N + 1} {c : ℕ} (hD : TtsEndDistinct χ hF hNF c)
    (U : Diagram) (hcN : c < N + 1) (hwN : χ.ω.width < N + 1)
    (h : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨c, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) :
    ¬ OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨c, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U) := fun h' => hD U hcN hwN h h'

theorem TtsEndDistinct.tur {χ : Chart} {N : ℕ} {hF : IsConnectedSkew (χ.ω.compose χ.D)}
    {hNF : span (χ.ω.compose χ.D) = N + 1} {c : ℕ} (hD : TtsEndDistinct χ hF hNF c)
    (U : Diagram) (hcN : c < N + 1) (hwN : χ.ω.width < N + 1)
    (h : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨c, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) :
    ¬ OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨c, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U) := fun h' => hD U hcN hwN h' h

/-- **Source first-row data of the split-zero source, equal reader starts.**  Both first-row
tensors vanish above \(d\), and their entries at \(d\) are the corners of the opposite cap
windows. -/
theorem tts_eq_source_owner_data {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hq : cf.val = ct.val)
    (hcuts : TtsSplitCuts χ cf ct) :
    ∃ r y : Fin (χ.ω.width + 1) → CohField,
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) ∧
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → r b = 0) ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val → y b = 0) ∧
      (∀ j a : Fin (χ.ω.width + 1), j.val = χ.ω.width - ct.val → a = ct →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (1 * χ.ω.period.toNat) χ.ω.width 0 j =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (0 * χ.ω.period.toNat) χ.ω.width a (Fin.last χ.ω.width)) ∧
      (∀ j a : Fin (χ.ω.width + 1), j.val = χ.ω.width - cf.val → a = cf →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width 0 j =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (0 * χ.ω.period.toNat) χ.ω.width a (Fin.last χ.ω.width)) := by
  classical
  revert hcut hcutr cf ct hcf hct htf hst hq hcuts
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf ct hcf hct htf hst hq hcuts
  obtain ⟨hsplitF, hsplitT⟩ := hcuts
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hfitN : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hct1 := ct.isLt
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hct0 := hct.pos
  -- the first rows
  obtain ⟨r, hr, hr0⟩ := tts_split_source_first_row_support hχ hW hHH hI hph ht0 hF hFTop hN hwp
    (by omega) cF (j := 1) (by omega) (by omega) (hAE 1 (by omega) (by omega))
    (L := w + 1 - ct.val) (by omega) hsplitF
  have hFs : span F₀ = M * p + w := hFspan
  obtain ⟨y, hy, hy0⟩ := tts_split_source_turned_first_row_support hχ hW hHH hI hph ht0 hF hGr hN
    hwp (by omega) cFr (k := 1) (by omega) (by omega)
    (by simpa using hAE (M - 1) (by omega) (by omega)) (L := w + 1 - cf.val) (by omega) hsplitT
    hNF
  have hread : ∀ b : Bool, (oneTailOriginalRead F₀ hF hNF b) =
      (if b then (⟨rotate F₀, hGr⟩ : NoTailRead N) else ⟨F₀, hFTop⟩) := by
    intro b; cases b <;> rfl
  have hXband : ∀ j, j < M → padWin (padSource (cellProfile F₀).2 hFTop false) (j * p) w =
      oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_false hF hNF hFTop (hfitN j hj)
    rw [hread false] at this
    exact this
  have hYband : ∀ j, j < M → padWin (padSource (cellProfile F₀).2 hFTop true) (j * p) w =
      oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w j := by
    intro j hj
    have := padWin_eq_band_true hF hNF hFTop (hfitN j hj)
    rw [hread true] at this
    exact this
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left _ (by omega)
  have hf0 := window_zero_first_row (⟨F₀, hFTop⟩ : NoTailRead N)
    (show 0 + (w + 1) ≤ N + 1 by omega) (by simpa using cF.2 0 (by omega))
  have ht0' := window_zero_first_row (⟨rotate F₀, hGr⟩ : NoTailRead N)
    (show 0 + (w + 1) ≤ N + 1 by omega) (by simpa using cFr.2 0 (by omega))
  refine ⟨r, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hXband 1 (by omega), hXband 0 (by omega)]; exact hr
  · rw [hYband 1 (by omega), hYband 0 (by omega)]; exact hy
  · intro b
    rw [hXband 0 (by omega)]
    have e : oneTailBand (⟨F₀, hFTop⟩ : NoTailRead N) p w 0 =
        noTailWindow ⟨F₀, hFTop⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact hf0 b
  · intro b
    rw [hYband 0 (by omega)]
    have e : oneTailBand (⟨rotate F₀, hGr⟩ : NoTailRead N) p w 0 =
        noTailWindow ⟨rotate F₀, hGr⟩ 0 (w + 1) := by
      simp [oneTailBand]
    rw [e]; exact ht0' b
  · intro b hb; exact hr0 b (by omega)
  · intro b hb; exact hy0 b (by omega)
  · exact tts_split_forward_corner hχ hW hHH hI hph hF hNF hFTop hAE hcutr hct y
      (by rw [hYband 1 (by omega), hYband 0 (by omega)]; exact hy) (fun b hb => hy0 b (by omega))
  · exact tts_split_turned_corner hχ hW hHH hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf r
      (by rw [hXband 1 (by omega), hXband 0 (by omega)]; exact hr) (fun b hb => hr0 b (by omega))

end SkewRestorationBash
