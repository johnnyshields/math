/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCapEdgeTurned
import SkewRestorationBash.Exit.CapEdgeOccupancy
import SkewRestorationBash.Exit.SourceListsOfCapHead
import SkewRestorationBash.Exit.MixedListsOfCapHead

/-!
# The cap and head windows of the mixed (c) source carry the same starts of the owner prime

For the forward owner the windows of the source at positions `p` (head) and `0` (cap) differ only in
the first row (`mixed_source_owner_data`: the forward increment is `e_0 ⊗ r`), and have no entry
above the offset `d`.  By `cap_edge_entry_residue` the offset-`d` entry `(i, i + d)` with `i ≠ 0` of
that difference, cleared by the monic, has residue the negative change of the placed indicators
of the head seat `(p + i, p + i + d)` and the cap seat `(i, i + d)`.  The entry is zero, so the
indicators agree: a start of the owner prime in the cap window is a start in the head window and
conversely.  This is the relation `hCapHead` of `mixed_lists_of_cap_head_forward`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- A placed copy of a prime at a seat of full span, at a positive position, is a start. -/
theorem placed_iff_mem_starts {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} (i j : Fin (N + 1))
    (hi : 0 < i.val) (hj : j.val = i.val + CornerGluing.span D) :
    OrdinaryPlacedPrivatePrime R i j (CornerGluing.cellSchur D hD.1) ↔
      (i.val : ℤ) ∈ selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) := by
  constructor
  · intro h
    exact placed_prime_mem_starts (hD := hD) R hR i j hi h
  · intro h
    obtain ⟨i', j', hia, hi0, hja, hpl⟩ := selected_start_placed_span (hD := hD) R hR h
    have e1 : i' = i := Fin.ext (by exact_mod_cast hia)
    have hiv : (i'.val : ℤ) = (i.val : ℤ) := by rw [e1]
    have e2 : j' = j := Fin.ext (by
      have : (j'.val : ℤ) = (j.val : ℤ) := by omega
      exact_mod_cast this)
    rw [← e1, ← e2]; exact hpl

set_option maxHeartbeats 3200000 in
/-- **The cap and head windows of the forward mixed (c) source carry the same starts of the owner
prime.** -/
theorem mixed_cap_head_starts_forward {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val) :
    ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) {a : ℤ}, 1 ≤ a → a ≤ χ.ω.width →
      (a ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2) ↔
        a + χ.ω.period.toNat ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2)) := by
  classical
  intro U hU hcN hwN hspanU hprime a ha1 haw
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := mixed_source_owner_data hχ hW hc hI hph ht0 hF
    hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hlt
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  have hspanU' : CornerGluing.span U = χ.ω.width - cf.val := hspanU
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let R := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hRd : R.diagram = χ.ω.compose χ.D := rfl
  have a₁ : HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)) := by
    have := cF.2 0 (by omega)
    rwa [show 0 * p + w + 1 = 0 + (w + 1) by omega] at this
  have b₀ : HasPhysicalSquareCutBefore R.diagram p := by
    have := cF.1 1 (by omega) (by omega)
    rw [Nat.one_mul] at this
    exact this
  have b₁ : HasPhysicalSquareCutBefore R.diagram (p + (w + 1)) := by
    have := cF.2 1 (by omega)
    rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
  have band1 : ∀ R' : NoTailRead N, oneTailBand R' p w 1 = noTailWindow R' p (w + 1) := by
    intro R'; simp [oneTailBand]
  have hz0 : ∀ R' : NoTailRead N, noTailWindow R' 0 (w + 1) = noTailWindow R' (0 * p) (w + 1) :=
    fun R' => by rw [Nat.zero_mul]
  have hfitS1 : 1 * p + (w + 1) ≤ N + 1 := by omega
  have hfitS0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have sfP : noTailWindow R p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (1 * p) w :=
    (band1 R).symm.trans (padWin_eq_band_false hF hNF hFTop hfitS1).symm
  have sf0 : noTailWindow R 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_false hF hNF hFTop hfitS0).symm
  have hSf : noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := by
    rw [sfP, sf0]; exact hrS
  have hcutB : BalancedPrivateUpperCut (CornerGluing.span U)
      (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1)) := by
    intro i j hij
    rw [hSf]
    simp only [Matrix.vecMulVec_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.single_eq_same, one_mul]
      exact hrs j (by rw [hspanU'] at hij; simpa using hij)
    · simp [Pi.single_apply, hi]
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have key : ∀ (i j : Fin (w + 1)), 0 < i.val → j.val = i.val + CornerGluing.span U →
      (OrdinaryPlacedPrivatePrime R (strideWindow ha i) (strideWindow ha j)
          (CornerGluing.cellSchur U hU.1) ↔
        OrdinaryPlacedPrivatePrime R (strideWindow hfit0 i) (strideWindow hfit0 j)
          (CornerGluing.cellSchur U hU.1)) := by
    intro i j hi hij
    obtain ⟨z, hz1, hz2⟩ := cap_edge_entry_residue cU R hF hpos ha hfit0 a₁ b₀ b₁ hcutB i j hij
    have hi0 : i ≠ 0 := fun h => by subst h; simp at hi
    have hent : (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1)) i j = 0 := by
      rw [hSf]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi0]
    have hz : z = 0 := by
      apply private_physical_local_injective cU
      rw [hz1, hent, mul_zero, map_zero]
    rw [hz, map_zero] at hz2
    rw [if_neg hi0] at hz2
    have hcast : ((((placedBit R (strideWindow ha i) (strideWindow ha j)
          (CornerGluing.cellSchur U hU.1) -
        placedBit R (strideWindow hfit0 i) (strideWindow hfit0 j)
          (CornerGluing.cellSchur U hU.1) : ℤ)) : ℤ) : OtherField cU.top) = 0 := by
      have := hz2.symm
      rw [neg_eq_zero] at this
      exact this
    have hint : placedBit R (strideWindow ha i) (strideWindow ha j)
          (CornerGluing.cellSchur U hU.1) =
        placedBit R (strideWindow hfit0 i) (strideWindow hfit0 j)
          (CornerGluing.cellSchur U hU.1) := by
      have := Int.cast_eq_zero.mp hcast
      omega
    unfold placedBit at hint
    by_cases h1 : OrdinaryPlacedPrivatePrime R (strideWindow ha i) (strideWindow ha j)
        (CornerGluing.cellSchur U hU.1) <;>
      by_cases h2 : OrdinaryPlacedPrivatePrime R (strideWindow hfit0 i) (strideWindow hfit0 j)
        (CornerGluing.cellSchur U hU.1) <;> simp [h1, h2] at hint ⊢
  -- from the seats to the lists
  obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = (a' : ℤ) := ⟨a.toNat, by omega⟩
  have ha1' : 1 ≤ a' := by exact_mod_cast ha1
  have haw' : a' ≤ w := by exact_mod_cast haw
  have hseatCap : ∀ b : ℤ, b ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) → b < (w + 1 : ℕ) →
      b + (CornerGluing.span U : ℤ) < (w + 1 : ℕ) := fun b hb hlt =>
    selected_start_seat R hF hb (L₂ := w + 1) (by simpa using a₁) hlt
  have hseatHead : ∀ b : ℤ, b ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) → b < ((p + (w + 1) : ℕ) : ℤ) →
      b + (CornerGluing.span U : ℤ) < ((p + (w + 1) : ℕ) : ℤ) := fun b hb hlt =>
    selected_start_seat R hF hb (L₂ := p + (w + 1)) b₁ hlt
  show (((a' : ℕ) : ℤ) ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) ↔
    ((a' : ℤ) + (p : ℤ)) ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2))
  by_cases hfit : a' + CornerGluing.span U ≤ w
  · let i : Fin (w + 1) := ⟨a', by omega⟩
    let j : Fin (w + 1) := ⟨a' + CornerGluing.span U, by omega⟩
    have hk := key i j (by simp only [i]; omega) (by simp only [i, j])
    have e1 := placed_iff_mem_starts (hD := hU) R hF (strideWindow ha i) (strideWindow ha j)
      (by change 0 < p + a'; omega) (by change p + (a' + CornerGluing.span U) = p + a' + _; omega)
    have e0 := placed_iff_mem_starts (hD := hU) R hF (strideWindow hfit0 i) (strideWindow hfit0 j)
      (by change 0 < 0 + a'; omega) (by change 0 + (a' + CornerGluing.span U) = 0 + a' + _; omega)
    have c1 : (((strideWindow ha i : Fin (N + 1)).val : ℕ) : ℤ) = (a' : ℤ) + (p : ℤ) := by
      change ((p + a' : ℕ) : ℤ) = _; push_cast; ring
    have c0 : (((strideWindow hfit0 i : Fin (N + 1)).val : ℕ) : ℤ) = (a' : ℤ) := by
      change ((0 + a' : ℕ) : ℤ) = _; push_cast; ring
    rw [c1] at e1
    rw [c0] at e0
    exact e0.symm.trans (hk.symm.trans e1)
  · constructor
    · intro h
      exfalso
      have := hseatCap _ h (by push_cast; omega)
      omega
    · intro h
      exfalso
      have := hseatHead _ h (by push_cast; omega)
      omega

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, forward owner, with the single premise `hmid`.** 
The
corner regularity, the exactness of the counts, the ceiling and the cap-head relation are all
derived
(`mixed_cap_head_starts_forward`); `hmid` is the vanishing of the rows `d < n ≤ c` of the
first-row-removed cap difference, empty when the owner start is at most `d`. -/
theorem mixed_c_cap_move_inputs_forward_of_mid {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hmid : (χ.ω.width - cf.val) < cf.val → CapDefectMid (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width cf.val (χ.ω.width - cf.val)) :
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
  exact mixed_c_cap_move_inputs_forward_of_cap_head_closed hχ hW hc hI hph ht0 hF hNF hFTop hH hs
      hNH
    hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hmid
    (fun U hU hcN hwN hspanU hprime {a} h1 h2 =>
      mixed_cap_head_starts_forward hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct htf hst
        hlt U hU hcN hwN hspanU hprime h1 h2)

set_option maxHeartbeats 3200000 in
/-- **The cap and head windows of the turned mixed (c) source carry the same starts of the owner
prime.** -/
theorem mixed_cap_head_starts_turned {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val) :
    ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) {a : ℤ}, 1 ≤ a → a ≤ χ.ω.width →
      (a ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (χ.ω.compose χ.D))).2) ↔
        a + χ.ω.period.toNat ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (χ.ω.compose χ.D))).2)) := by
  classical
  intro U hU hcN hwN hspanU hprime a ha1 haw
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := mixed_source_owner_data_turned hχ hW hc hI
      hph ht0 hF
    hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hlt
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hcf0 := hct.pos
  have hcfw := hct.lt
  have hspanU' : CornerGluing.span U = χ.ω.width - ct.val := hspanU
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let R := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hRd : R.diagram = rotate (χ.ω.compose χ.D) := rfl
  have hRc : IsConnectedSkew R.diagram := isConnectedSkew_rotate hF
  have a₁ : HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)) := by
    have := cFr.2 0 (by omega)
    rwa [show 0 * p + w + 1 = 0 + (w + 1) by omega] at this
  have b₀ : HasPhysicalSquareCutBefore R.diagram p := by
    have := cFr.1 1 (by omega) (by omega)
    rw [Nat.one_mul] at this
    exact this
  have b₁ : HasPhysicalSquareCutBefore R.diagram (p + (w + 1)) := by
    have := cFr.2 1 (by omega)
    rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
  have band1 : ∀ R' : NoTailRead N, oneTailBand R' p w 1 = noTailWindow R' p (w + 1) := by
    intro R'; simp [oneTailBand]
  have hz0 : ∀ R' : NoTailRead N, noTailWindow R' 0 (w + 1) = noTailWindow R' (0 * p) (w + 1) :=
    fun R' => by rw [Nat.zero_mul]
  have hfitS1 : 1 * p + (w + 1) ≤ N + 1 := by omega
  have hfitS0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have sfP : noTailWindow R p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (1 * p) w :=
    (band1 R).symm.trans (padWin_eq_band_true hF hNF hFTop hfitS1).symm
  have sf0 : noTailWindow R 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_true hF hNF hFTop hfitS0).symm
  have hSf : noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := by
    rw [sfP, sf0]; exact hyS
  have hcutB : BalancedPrivateUpperCut (CornerGluing.span U)
      (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1)) := by
    intro i j hij
    rw [hSf]
    simp only [Matrix.vecMulVec_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [Pi.single_eq_same, one_mul]
      exact hys j (by rw [hspanU'] at hij; simpa using hij)
    · simp [Pi.single_apply, hi]
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have key : ∀ (i j : Fin (w + 1)), 0 < i.val → j.val = i.val + CornerGluing.span U →
      (OrdinaryPlacedPrivatePrime R (strideWindow ha i) (strideWindow ha j)
          (CornerGluing.cellSchur U hU.1) ↔
        OrdinaryPlacedPrivatePrime R (strideWindow hfit0 i) (strideWindow hfit0 j)
          (CornerGluing.cellSchur U hU.1)) := by
    intro i j hi hij
    obtain ⟨z, hz1, hz2⟩ := cap_edge_entry_residue cU R hRc hpos ha hfit0 a₁ b₀ b₁ hcutB i j hij
    have hi0 : i ≠ 0 := fun h => by subst h; simp at hi
    have hent : (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1)) i j = 0 := by
      rw [hSf]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi0]
    have hz : z = 0 := by
      apply private_physical_local_injective cU
      rw [hz1, hent, mul_zero, map_zero]
    rw [hz, map_zero] at hz2
    rw [if_neg hi0] at hz2
    have hcast : ((((placedBit R (strideWindow ha i) (strideWindow ha j)
          (CornerGluing.cellSchur U hU.1) -
        placedBit R (strideWindow hfit0 i) (strideWindow hfit0 j)
          (CornerGluing.cellSchur U hU.1) : ℤ)) : ℤ) : OtherField cU.top) = 0 := by
      have := hz2.symm
      rw [neg_eq_zero] at this
      exact this
    have hint : placedBit R (strideWindow ha i) (strideWindow ha j)
          (CornerGluing.cellSchur U hU.1) =
        placedBit R (strideWindow hfit0 i) (strideWindow hfit0 j)
          (CornerGluing.cellSchur U hU.1) := by
      have := Int.cast_eq_zero.mp hcast
      omega
    unfold placedBit at hint
    by_cases h1 : OrdinaryPlacedPrivatePrime R (strideWindow ha i) (strideWindow ha j)
        (CornerGluing.cellSchur U hU.1) <;>
      by_cases h2 : OrdinaryPlacedPrivatePrime R (strideWindow hfit0 i) (strideWindow hfit0 j)
        (CornerGluing.cellSchur U hU.1) <;> simp [h1, h2] at hint ⊢
  -- from the seats to the lists
  obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = (a' : ℤ) := ⟨a.toNat, by omega⟩
  have ha1' : 1 ≤ a' := by exact_mod_cast ha1
  have haw' : a' ≤ w := by exact_mod_cast haw
  have hseatCap : ∀ b : ℤ, b ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) → b < (w + 1 : ℕ) →
      b + (CornerGluing.span U : ℤ) < (w + 1 : ℕ) := fun b hb hlt =>
    selected_start_seat R hRc hb (L₂ := w + 1) (by simpa using a₁) hlt
  have hseatHead : ∀ b : ℤ, b ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) → b < ((p + (w + 1) : ℕ) : ℤ) →
      b + (CornerGluing.span U : ℤ) < ((p + (w + 1) : ℕ) : ℤ) := fun b hb hlt =>
    selected_start_seat R hRc hb (L₂ := p + (w + 1)) b₁ hlt
  show (((a' : ℕ) : ℤ) ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) ↔
    ((a' : ℤ) + (p : ℤ)) ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2))
  by_cases hfit : a' + CornerGluing.span U ≤ w
  · let i : Fin (w + 1) := ⟨a', by omega⟩
    let j : Fin (w + 1) := ⟨a' + CornerGluing.span U, by omega⟩
    have hk := key i j (by simp only [i]; omega) (by simp only [i, j])
    have e1 := placed_iff_mem_starts (hD := hU) R hRc (strideWindow ha i) (strideWindow ha j)
      (by change 0 < p + a'; omega) (by change p + (a' + CornerGluing.span U) = p + a' + _; omega)
    have e0 := placed_iff_mem_starts (hD := hU) R hRc (strideWindow hfit0 i) (strideWindow hfit0 j)
      (by change 0 < 0 + a'; omega) (by change 0 + (a' + CornerGluing.span U) = 0 + a' + _; omega)
    have c1 : (((strideWindow ha i : Fin (N + 1)).val : ℕ) : ℤ) = (a' : ℤ) + (p : ℤ) := by
      change ((p + a' : ℕ) : ℤ) = _; push_cast; ring
    have c0 : (((strideWindow hfit0 i : Fin (N + 1)).val : ℕ) : ℤ) = (a' : ℤ) := by
      change ((0 + a' : ℕ) : ℤ) = _; push_cast; ring
    rw [c1] at e1
    rw [c0] at e0
    exact e0.symm.trans (hk.symm.trans e1)
  · constructor
    · intro h
      exfalso
      have := hseatCap _ h (by push_cast; omega)
      omega
    · intro h
      exfalso
      have := hseatHead _ h (by push_cast; omega)
      omega

set_option maxHeartbeats 3200000 in
/-- **The start lists of the rotated mixed (c) source at the turned owner prime, from the cap-head
relation.**  The rotated source is `χ.ω.rotate.compose (rotate χ.D)`, a composite with the same
period and width and the rotated phases, so `source_lists_of_cap_head` applies to it. -/
theorem mixed_lists_of_cap_head_turned {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {ct : Fin (χ.ω.width + 1)}
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - ct.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
    (hCapHead : ∀ {a : ℤ}, 1 ≤ a → a ≤ χ.ω.width →
      (a ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (χ.ω.compose χ.D))).2) ↔
        a + χ.ω.period.toNat ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (χ.ω.compose χ.D))).2))) :
    SourceListsAt U hU (rotate (χ.ω.compose χ.D)) ct.val := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hct0 := hct.pos
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hωr : χ.ω.rotate.IsLegalNonempty := hω.rotate
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hp2r : 2 ≤ χ.ω.rotate.period := hp2
  have hphr := hω.isPhases_rotate hph
  have hDr : IsConnectedSkew (rotate χ.D) := isConnectedSkew_rotate hχ.1.1
  have hDne : χ.D.Nonempty := hχ.1.1.2.1
  have hcomp : χ.ω.rotate.compose (rotate χ.D) = rotate (χ.ω.compose χ.D) :=
    MarkedInner.rotate_compose hDne χ.ω
  have hspanD : span (rotate χ.D) = span χ.D := span_rotate
  have hwr : χ.ω.rotate.width = χ.ω.width := MarkedInner.width_rotate χ.ω
  have hpr : χ.ω.rotate.period.toNat = χ.ω.period.toNat := rfl
  have hspanU' : CornerGluing.span U = χ.ω.width - ct.val := hspanU
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have hFr : IsConnectedSkew (χ.ω.rotate.compose (rotate χ.D)) := by
    rw [hcomp]; exact isConnectedSkew_rotate hF
  have hNFr : span (χ.ω.rotate.compose (rotate χ.D)) = N + 1 := by
    rw [hcomp]; exact span_rotate.trans hNF
  have hNr : N + 1 = span (rotate χ.D) * χ.ω.rotate.period.toNat + χ.ω.rotate.width := by
    rw [hspanD, hpr, hwr]; exact hN
  have cp : HasPhysicalSquareCutBefore (χ.ω.rotate.compose (rotate χ.D))
      χ.ω.rotate.period.toNat := by
    rw [hcomp, hpr]
    have := cFr.1 1 one_pos (by omega)
    rwa [Nat.one_mul] at this
  have cW : HasPhysicalSquareCutBefore (χ.ω.rotate.compose (rotate χ.D)) (χ.ω.rotate.width + 1) :=
      by
    rw [hcomp, hwr]; exact hcutr
  have cHp : HasPhysicalSquareCutBefore (χ.ω.rotate.compose (rotate χ.D))
      (χ.ω.rotate.period.toNat + χ.ω.rotate.width + 1) := by
    rw [hcomp, hpr, hwr]
    have := cFr.2 1 (by omega)
    rwa [Nat.one_mul] at this
  have cM : HasPhysicalSquareCutBefore (χ.ω.rotate.compose (rotate χ.D))
      (span (rotate χ.D) * χ.ω.rotate.period.toNat) := by
    rw [hcomp, hspanD, hpr]
    exact cFr.1 (span χ.D) (by omega) le_rfl
  have hcL : (ct.val : ℤ) ∈ selectedNativeBirthStarts (hD := hU)
      (SkewRibbonPeriod.toCornerProfile
        (cellProfile (χ.ω.rotate.compose (rotate χ.D))).2) := by
    rw [hcomp]
    exact placed_prime_mem_starts (hD := hU) (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
      (by simpa [oneTailOriginalRead] using isConnectedSkew_rotate hF) ⟨ct.val, hcN⟩
      ⟨χ.ω.width, hwN⟩ hct0 (by rw [hπ]; exact hprime)
  have key := source_lists_of_cap_head (hB := hU) hωr hp2r hphr hDr (by omega) hFr hNFr hNr cp cW
      cHp
    cM hct0 (by rw [hspanU', hwr]; have := ct.isLt; omega)
    (by rw [hspanU']; have := hct.lt; omega) hcL (by
      intro a h1 h2
      rw [hcomp, hpr]
      exact hCapHead h1 (by rw [hwr] at h2; exact h2))
  rw [hcomp] at key
  exact key

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, turned owner, with the single premise `hmid`.** The
start lists of the rotated source are derived (`mixed_cap_head_starts_turned`,
`mixed_lists_of_cap_head_turned`); `hmid` is the vanishing of the rows `d < n ≤ c`, empty when the
owner start is at most `d`. -/
theorem mixed_c_cap_move_inputs_turned_of_mid {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hmid : (χ.ω.width - ct.val) < ct.val → CapDefectMid (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width ct.val (χ.ω.width - ct.val)) :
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
  exact mixed_c_cap_move_inputs_turned_of_lists_closed hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH
    hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hmid
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_turned hχ hW hI hph hF hNF hcutr hct U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_turned hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct htf
            hst hlt U hU hcN hwN hspanU hprime h1 h2))

end SkewRestorationBash
