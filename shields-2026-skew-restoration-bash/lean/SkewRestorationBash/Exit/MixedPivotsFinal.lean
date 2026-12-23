/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCapPivot
import SkewRestorationBash.Exit.MixedOwnerSpec
import SkewRestorationBash.Exit.MixedOwnerSpecTurned
import SkewRestorationBash.Exit.MixedMarkedStationary

/-!
# The pivots of the mixed (c) mate, and the cap-move inputs from the marked gradient and the ceiling

For either owner order the three pivots of the short commutant test are derived: the first-row
corner of \(D=Z_f-Z_t\) at the terminal offset is nonzero (`mixed_pivot_D0d`), row 0 of \(D\)
vanishes above it (`mixed_pivot_D0hi`), and the cap corner of \(D\) at the owner start is nonzero
(`mixed_pivot_cap_corner`, `mixed_pivot_cap_corner_turned`); the last pivot is read at the first band
through the ceiling `hceil`.  So `mixed_c_cap_move_inputs_of_ceiling_forward` and `_turned` have
only the marked gradient and the ceiling as premises.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
/-- **The three pivots of the mixed (c) short commutant test, forward owner.**  At the terminal
offset `d = w - c_f` the first-row corner of `D = Z_f - Z_t` is nonzero (`MixedOwnerSpec`), row 0
of `D` vanishes above `d`, and the cap corner `(c_f, w)` of `D` is nonzero; with the ceiling `hceil`
(the first band agrees with the cap window at the corner `(c_f, w)`), the last entry of `D` in row
`c_f` of the first band is nonzero. -/
theorem mixed_c_pivots_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - cf.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 cf
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) cf (Fin.last χ.ω.width)) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
        ⟨χ.ω.width - cf.val, by omega⟩ ≠ 0 ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - cf.val < b.val →
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0) ∧
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
        cf (Fin.last χ.ω.width) ≠ 0 := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hct1 := ct.isLt
  have hcfw : cf.val < χ.ω.width := hcf.lt
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  obtain ⟨r, y, -, -, -, -, -, -, hspec⟩ := mixed_owner_spec hχ hW hc hI hph ht0 hF hNF hFTop hH hs
    hNH hHTop hAE hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  refine ⟨?_, ?_, ?_⟩
  · exact mixed_pivot_D0d hNH hH hHTop hspec (by omega) (by omega) (by omega)
  · intro b hb
    exact mixed_pivot_D0hi hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct
      htf hst b (by omega)
  · have hp := mixed_pivot_cap_corner hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf
      hct hlt U hU hcN hwN hspanU hprime
    rw [Matrix.sub_apply, hceil false, hceil true, ← Matrix.sub_apply]
    exact hp


set_option maxHeartbeats 3200000 in
/-- **The three pivots of the mixed (c) short commutant test, turned owner.**  At the terminal
offset `d = w - c_f` the first-row corner of `D = Z_f - Z_t` is nonzero (`MixedOwnerSpec`), row 0
of `D` vanishes above `d`, and the cap corner `(c_f, w)` of `D` is nonzero; with the ceiling `hceil`
(the first band agrees with the cap window at the corner `(c_f, w)`), the last entry of `D` in row
`c_f` of the first band is nonzero. -/
theorem mixed_c_pivots_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - ct.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 ct
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) ct (Fin.last χ.ω.width)) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
        ⟨χ.ω.width - ct.val, by omega⟩ ≠ 0 ∧
      (∀ b : Fin (χ.ω.width + 1), χ.ω.width - ct.val < b.val →
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0) ∧
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
        ct (Fin.last χ.ω.width) ≠ 0 := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hct1 := ct.isLt
  have hctw : ct.val < χ.ω.width := hct.lt
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  obtain ⟨r, y, -, -, -, -, -, -, hspec⟩ := mixed_owner_spec_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs
    hNH hHTop hAE hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  refine ⟨?_, ?_, ?_⟩
  · exact mixed_pivot_D0d hNH hH hHTop hspec (by omega) (by omega) (by omega)
  · intro b hb
    exact mixed_pivot_D0hi hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct
      htf hst b (by omega)
  · have hp := mixed_pivot_cap_corner_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf
      hct hlt U hU hcN hwN hspanU hprime
    rw [Matrix.sub_apply, hceil false, hceil true, ← Matrix.sub_apply]
    exact hp


set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate from the marked gradient and the ceiling, forward
owner.**  The pivots are derived (`mixed_c_pivots_forward`); the premises are the marked gradient (in the shape of
`AllEastMarkedGradient`) and the ceiling `hceil`, the agreement of the first band with the cap window
at the owner corner. -/
theorem mixed_c_cap_move_inputs_of_ceiling_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - cf.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 cf
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) cf (Fin.last χ.ω.width))
    (hcd : cf.val ≤ χ.ω.width - cf.val)
    (grad : ℕ → CohField)
    (hBias : ∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q)
    (hgz : ∀ q, χ.ω.width < q → grad q = 0)
    (hex : ∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) := by
  obtain ⟨hD0d, hD0hi, hDcw⟩ := mixed_c_pivots_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
    hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime hceil
  have hcw : cf.val + (χ.ω.width - cf.val) = χ.ω.width := by
    have := cf.isLt; omega
  exact mixed_c_cap_move_inputs_of_gradient hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM3 grad
    hBias hgz hex (c₀ := cf.val) (d := χ.ω.width - cf.val) hcd hcw hD0d hD0hi hDcw

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate from the marked gradient and the ceiling, turned
owner.**  The pivots are derived (`mixed_c_pivots_turned`); the premises are the marked gradient (in the shape of
`AllEastMarkedGradient`) and the ceiling `hceil`, the agreement of the first band with the cap window
at the owner corner. -/
theorem mixed_c_cap_move_inputs_of_ceiling_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - ct.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 ct
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) ct (Fin.last χ.ω.width))
    (hcd : ct.val ≤ χ.ω.width - ct.val)
    (grad : ℕ → CohField)
    (hBias : ∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q)
    (hgz : ∀ q, χ.ω.width < q → grad q = 0)
    (hex : ∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) := by
  obtain ⟨hD0d, hD0hi, hDcw⟩ := mixed_c_pivots_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
    hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime hceil
  have hcw : ct.val + (χ.ω.width - ct.val) = χ.ω.width := by
    have := ct.isLt; omega
  exact mixed_c_cap_move_inputs_of_gradient hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM3 grad
    hBias hgz hex (c₀ := ct.val) (d := χ.ω.width - ct.val) hcd hcw hD0d hD0hi hDcw

end SkewRestorationBash
