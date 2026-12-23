/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedExactOfLists
import SkewRestorationBash.Exit.SourceListsOfCapHead

/-!
# The start lists of the mixed (c) source, from the cap-head relation at the owner prime

For the forward owner the lists `SourceListsAt` follow from one relation of the forward source: the
cap window (the first period) and the head window (the second) carry the same starts of the owner
prime `U`, `a ∈ L ↔ a + p ∈ L` for `1 ≤ a ≤ w`.  The relation of the head and end windows
(`head_end_starts_first`) holds for every phases `(s, t)`, and `source_lists_of_cap_head` assembles
the lists.

In the all-east source the cap and head windows have the same words, so every start agrees.  In the
mixed (c) forward source the cap deletes column 0 and the row `t` of the zero board: the flags it
alters lie in the first genuine component, the one containing column 0, whose start is the
constant at index 0 and not a positive start.  The positive starts the deletion creates are
fragments of that component, each of span below its span, and the component has span at most `d`,
the larger of the two end spans.  So no start of the prime of span `d` is created or destroyed at a
positive position, which is the relation `hCapHead`.

**`hCapHead` is not proved for the mixed source.**

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **The start lists of the forward mixed (c) source at the owner prime, from the cap-head
relation.** -/
theorem mixed_lists_of_cap_head_forward {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - cf.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hCapHead : ∀ {a : ℤ}, 1 ≤ a → a ≤ χ.ω.width →
      (a ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2) ↔
        a + χ.ω.period.toNat ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2))) :
    SourceListsAt U hU (χ.ω.compose χ.D) cf.val := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hcf0 := hcf.pos
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hspanU' : CornerGluing.span U = χ.ω.width - cf.val := hspanU
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have cp : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) χ.ω.period.toNat := by
    simpa using cF.1 1 one_pos (by omega)
  have cHp : HasPhysicalSquareCutBefore (χ.ω.compose χ.D)
      (χ.ω.period.toNat + χ.ω.width + 1) := by
    simpa [Nat.add_assoc] using cF.2 1 (by omega)
  have cM : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (span χ.D * χ.ω.period.toNat) :=
    cF.1 (span χ.D) (by omega) le_rfl
  have hcL : (cf.val : ℤ) ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2) :=
    placed_prime_mem_starts (hD := hU) (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) hF
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ hcf0 (by rw [hπ]; exact hprime)
  exact source_lists_of_cap_head (hB := hU) hω hp2 hph hχ.1.1 hM hF hNF hN cp hcut cHp cM hcf0
    (by rw [hspanU']; have := cf.isLt; omega) (by rw [hspanU']; have := hcf.lt; omega) hcL
    hCapHead

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, forward owner, from the ceiling and the cap-head
relation.**  The lists `SourceListsAt` are derived from `hCapHead`; the premises `hCapHead` and
`hcornerU` are not proved for the mixed source. -/
theorem mixed_c_cap_move_inputs_of_cap_head_forward {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 cf
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) cf (Fin.last χ.ω.width))
    (hmid : (χ.ω.width - cf.val) < cf.val → CapDefectMid (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width cf.val (χ.ω.width - cf.val))
    (hCapHead : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) {a : ℤ}, 1 ≤ a → a ≤ χ.ω.width →
      (a ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2) ↔
        a + χ.ω.period.toNat ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2)))
    (hcornerU : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = (χ.ω.width - cf.val))
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨(χ.ω.width - cf.val), by have := cf.isLt; omega⟩) :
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
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) 
  
  := by
  exact mixed_c_cap_move_inputs_of_lists_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
      hAE
    hM3 hcut hcutr hcf hct htf hst hlt hceil hmid
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_forward hχ hW hI hph hF hNF hcut hcf U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 => hCapHead U hU hcN hwN hspanU hprime h1 h2)) hcornerU

end SkewRestorationBash
