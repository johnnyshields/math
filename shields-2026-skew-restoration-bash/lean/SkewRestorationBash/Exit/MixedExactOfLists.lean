/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedChangeOtherPrime
import SkewRestorationBash.Exit.MixedExactCounts

/-!
# The exactness of the mixed (c) occupancy counts, from the start lists of the source

`mixed_hexact_of_lists_forward` gives the premise `hexact` of
`mixed_c_cap_move_inputs_of_corner_forward`
from the start lists of the forward source at the owner prime (`SourceListsAt`): the lists of the
two
readings of the source are related by the reflection about the owner start `c_f`, the forward list
being the starts below `c_f`, `c_f`, and later starts.  The count lemmas of the all-east chain apply
unchanged to the lists.

**The lists `SourceListsAt` are not proved for the mixed source.**

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- **`hexact` of the forward owner from the source start lists.** -/
theorem mixed_hexact_of_lists_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hLists : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      SourceListsAt U hU (χ.ω.compose χ.D) cf.val) :
    ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1 := by
  classical
  intro U hU hcN hwN hspanU hprime σ hab
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hcf.pos
  have hcutH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hspanU' : CornerGluing.span U = χ.ω.width - cf.val := hspanU
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have hcL : (cf.val : ℤ) ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2) :=
    placed_prime_mem_starts (hD := hU) (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) hF
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ hcf0 (by rw [hπ]; exact hprime)
  let cB : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have key := lists_mate_exact_counts (N := N) (w := χ.ω.width) (p := χ.ω.period.toNat)
    (F := χ.ω.compose χ.D) (H := H) hF hH hs hNH (B := U) (hB := hU) cB hNF (c := cf.val) hcf0
    (by rw [hspanU']; have := cf.isLt; omega) (by omega) hcut hcutr hcutH hcutHr hcL
    (hLists U hU hcN hwN hspanU hprime) σ (by rw [hspanU', hπ]; exact hab)
  rw [hspanU', hπ] at key
  exact key

/-- The reading of the half-turn of `H` with the opposite flag is the reading of `H`. -/
theorem mixedRead_rotate_true {N : ℕ} (H : Diagram) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hHr : IsConnectedSkew (rotate H)) (hNHr : span (rotate H) = N + 1) :
    oneTailOriginalRead (rotate H) hHr hNHr true = oneTailOriginalRead H hH hNH false := by
  unfold oneTailOriginalRead
  simp only [Bool.false_eq_true, ite_true, ite_false]
  congr 1
  exact rotate_rotate

/-- The reading of the half-turn of `H` is the opposite reading of `H`. -/
theorem mixedRead_rotate_false {N : ℕ} (H : Diagram) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hHr : IsConnectedSkew (rotate H)) (hNHr : span (rotate H) = N + 1) :
    oneTailOriginalRead (rotate H) hHr hNHr false = oneTailOriginalRead H hH hNH true := by
  unfold oneTailOriginalRead
  simp only [Bool.false_eq_true, ite_true, ite_false]

/-- **`hexact` of the turned owner from the source start lists.** -/
theorem mixed_hexact_of_lists_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {ct : Fin (χ.ω.width + 1)}
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (hLists : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      SourceListsAt U hU (rotate (χ.ω.compose χ.D)) ct.val) :
    ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1 := by
  classical
  intro U hU hcN hwN hspanU hprime σ hab
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hct0 := hct.pos
  have hcutH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hspanU' : CornerGluing.span U = χ.ω.width - ct.val := hspanU
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hNFr : span (rotate (χ.ω.compose χ.D)) = N + 1 := span_rotate.trans hNF
  have hNHr : span (rotate H) = N + 1 := span_rotate.trans hNH
  have hcL : (ct.val : ℤ) ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (χ.ω.compose χ.D))).2) :=
    placed_prime_mem_starts (hD := hU) (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      (by simpa [oneTailOriginalRead] using hFr) ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ hct0
      (by rw [hπ]; exact hprime)
  let cB : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have hcutFrr : HasPhysicalSquareCutBefore (rotate (rotate (χ.ω.compose χ.D))) (χ.ω.width + 1) :=
      by
    rw [rotate_rotate]; exact hcut
  have hcutHrr : HasPhysicalSquareCutBefore (rotate (rotate H)) (χ.ω.width + 1) := by
    rw [rotate_rotate]; exact hcutH
  have hwhole : cellSchur (rotate (χ.ω.compose χ.D)) = cellSchur (rotate H) := by
    rw [cellSchur_rotate, cellSchur_rotate, hs]
  have hrd : ∀ τ : Bool, oneTailOriginalRead (rotate H) hHr hNHr τ =
      oneTailOriginalRead H hH hNH (!τ) := by
    intro τ
    cases τ
    · exact mixedRead_rotate_false H hH hNH hHr hNHr
    · exact mixedRead_rotate_true H hH hNH hHr hNHr
  have key := lists_mate_exact_counts (N := N) (w := χ.ω.width) (p := χ.ω.period.toNat)
    (F := rotate (χ.ω.compose χ.D)) (H := rotate H) hFr hHr hwhole hNHr (B := U) (hB := hU) cB hNFr
    (c := ct.val) hct0 (by rw [hspanU']; have := ct.isLt; omega) (by omega) hcutr hcutFrr hcutHr
    hcutHrr hcL (hLists U hU hcN hwN hspanU hprime) (!σ)
    (by
      rw [hspanU', hπ]
      simp only [hrd, Bool.not_not]
      exact hab)
  rw [hspanU', hπ] at key
  simp only [hrd, Bool.not_not] at key
  exact key

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, forward owner, from the ceiling and the source
start
lists.**  The exactness `hexact` is derived from the lists `SourceListsAt`; the premises `hLists`
and
`hcornerU` are not proved for the mixed source. -/
theorem mixed_c_cap_move_inputs_of_lists_forward {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hLists : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      SourceListsAt U hU (χ.ω.compose χ.D) cf.val)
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
  exact mixed_c_cap_move_inputs_of_corner_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
      hAE
    hM3 hcut hcutr hcf hct htf hst hlt hceil hmid
    (mixed_hexact_of_lists_forward hχ hW hI hF hNF hH hs hNH hcut hcutr hcf hLists) hcornerU


set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, turned owner, from the ceiling and the source start
lists.**  The exactness `hexact` is derived from the lists `SourceListsAt`; the premises `hLists`
and
`hcornerU` are not proved for the mixed source. -/
theorem mixed_c_cap_move_inputs_of_lists_turned {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 ct
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) ct (Fin.last χ.ω.width))
    (hmid : (χ.ω.width - ct.val) < ct.val → CapDefectMid (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width ct.val (χ.ω.width - ct.val))
    (hLists : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      SourceListsAt U hU (rotate (χ.ω.compose χ.D)) ct.val)
    (hcornerU : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = (χ.ω.width - ct.val))
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨(χ.ω.width - ct.val), by have := ct.isLt; omega⟩) :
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
  exact mixed_c_cap_move_inputs_of_corner_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
      hAE
    hM3 hcut hcutr hcf hct htf hst hlt hceil hmid
    (mixed_hexact_of_lists_turned hχ hW hI hF hNF hH hs hNH hcut hcutr hct hLists) hcornerU

end SkewRestorationBash
