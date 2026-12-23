/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedShapeBalanced
import SkewRestorationBash.Exit.MixedCapReaderStart
import SkewRestorationBash.Exit.MixedPrivateExcludedCovered
import SkewRestorationBash.Exit.MixedT0aOwner

/-!
# The cap-head relation, the pivots and the corner regularity of the all-east mixed (c) mate at
\(t=0\)

The cap and head windows carry the same starts of the owner prime, the band of the mate is
stationary above the offset, the three pivots of the short commutant test hold, and the first-row
corner difference is regular at every selected prime other than the owner prime; each is the step of
the covered chain with the turned reader start replaced by the unit end of the turned first cap.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

local notation "inc" => positiveRawEmbedding

set_option maxHeartbeats 3200000 in
/-- `mixed_cap_head_starts_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_cap_head_starts_forward_t0a {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (_hspanU : span U = χ.ω.width - cf.val)
      (_hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) {a : ℤ}, 1 ≤ a → a ≤ χ.ω.width →
      (a ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2) ↔
        a + χ.ω.period.toNat ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2)) := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  intro U hU hcN hwN hspanU hprime a ha1 haw
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := mixed_source_owner_data_t0a hχ hW hc hI hph ht hF
    hNF hFTop hGr hAE hcut hcutr hcf hunit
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
    · simp [hi]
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
      rw [hSf]; simp [Matrix.vecMulVec_apply, hi0]
    have hz : z = 0 := by
      apply private_physical_local_injective cU
      rw [hz1, hent, mul_zero, map_zero]
    rw [hz, map_zero] at hz2
    rw [ite_eq_right hi0] at hz2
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

/-- `mixed_band_stationary_above` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_band_stationary_above_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∀ (τ : Bool) (a b : Fin (χ.ω.width + 1)),
      a.val + (χ.ω.width - cf.val) < b.val →
      oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width 1 a b =
        oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width 0 a b := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hstat := mixed_mate_stationary_above_offset_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hunit
  obtain ⟨-, -, hinc⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hn0 := padWin_add_eq (a := 0 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hn1 := padWin_add_eq (a := 1 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_false hH hNH hHTop (hfit j hj)
  have hbt : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_true hH hNH hHTop (hfit j hj)
  have sf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (j * χ.ω.period.toNat)
          χ.ω.width =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width j :=
    fun j hj => padWin_eq_band_false hF hNF hFTop (hfit j hj)
  have st' : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (j * χ.ω.period.toNat)
          χ.ω.width =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width j :=
    fun j hj => padWin_eq_band_true hF hNF hFTop (hfit j hj)
  intro τ a b hab
  have hab' : a.val + (χ.ω.width - cf.val) < b.val := by
    have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) ≥ χ.ω.width - cf.val := le_max_left _ _
    omega
  have hs1 := hstat 1 (by omega) a b hab
  have f1 := hinc false 0 1 (by omega) a b hab
  have t1 := hinc true 0 1 (by omega) a b hab
  simp only [zero_add, Matrix.sub_apply] at f1 t1
  have e1 : padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width a b +
      padWin (padSource (cellProfile H).2 hHTop true) (1 * χ.ω.period.toNat) χ.ω.width a b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (1 * χ.ω.period.toNat)
        χ.ω.width a b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (1 * χ.ω.period.toNat)
        χ.ω.width a b := by
    have := congrFun (congrFun hn1 a) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have e0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width a b +
      padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width a b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (0 * χ.ω.period.toNat)
        χ.ω.width a b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (0 * χ.ω.period.toNat)
        χ.ω.width a b := by
    have := congrFun (congrFun hn0 a) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  rw [hbf 1 (by omega), hbf 0 (by omega)] at hs1
  rw [hbf 1 (by omega), hbt 1 (by omega), sf 1 (by omega), st' 1 (by omega)] at e1
  rw [hbf 0 (by omega), hbt 0 (by omega), sf 0 (by omega), st' 0 (by omega)] at e0
  rw [sf 1 (by omega), sf 0 (by omega)] at f1
  rw [st' 1 (by omega), st' 0 (by omega)] at t1
  cases τ
  · exact hs1
  · linear_combination e1 - e0 - hs1 + f1 + t1

set_option maxHeartbeats 1600000 in
/-- `mixed_pivot_row0_above` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_pivot_row0_above_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∀ b : Fin (χ.ω.width + 1), (χ.ω.width - cf.val) < b.val →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 0 b = 0 ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 0 b = 0 := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hstat := mixed_mate_stationary_above_offset_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hunit
  obtain ⟨-, -, hinc⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hHT := hHTop
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hHrT' : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hn0 := padWin_add_eq (a := 0 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hn1 := padWin_add_eq (a := 1 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_false hH hNH hHTop (hfit j hj)
  have hbt : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_true hH hNH hHTop (hfit j hj)
  have r0f := cap_band_row_zero hH hHTop hN hwp hM0 cH
  have r0t := cap_band_row_zero (isConnectedSkew_rotate hH) hHrT' hN hwp hM0 cHr
  intro b hb
  have hb' : χ.ω.width - cf.val < b.val := hb
  have a1 := hstat 1 (by omega) 0 b (by simpa using hb')
  have e1 : padWin (padSource (cellProfile H).2 hHTop false) (1 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (1 * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (1 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (1 * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hn1 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have e0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hn0 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have f := hinc false 0 1 (by omega) 0 b (by simpa using hb')
  have ft := hinc true 0 1 (by omega) 0 b (by simpa using hb')
  have r0f' := r0f b
  have r0t' := r0t b
  have bf0 := hbf 0 hM0
  have bt0 := hbt 0 hM0
  have bf1 := hbf 1 (by omega)
  have bt1 := hbt 1 (by omega)
  have hf0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0 := by
    rw [bf0]; exact r0f'
  have ht0' : padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0 := by
    rw [bt0]; exact r0t'
  simp only [Matrix.sub_apply, zero_add] at f ft
  rw [← bf1, ← bt1]
  constructor
  · rw [a1]; exact hf0
  · linear_combination e1 - a1 + f + ft + ht0' - e0

/-- `mixed_pivot_D0hi` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_pivot_D0hi_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∀ b : Fin (χ.ω.width + 1), (χ.ω.width - cf.val) < b.val →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0 := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  intro b hb
  obtain ⟨h1, h2⟩ := mixed_pivot_row0_above_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hunit b hb
  rw [Matrix.sub_apply, h1, h2, sub_zero]

set_option maxHeartbeats 3200000 in
/-- `mixed_pivot_row0_above_sites` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_pivot_row0_above_sites_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∀ j, 1 ≤ j → j < span χ.D → ∀ b : Fin (χ.ω.width + 1),
      (χ.ω.width - cf.val) < b.val →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0 b = 0 ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j 0 b = 0 := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hstat := mixed_mate_stationary_above_offset_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hunit
  obtain ⟨-, -, hinc⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hHT := hHTop
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hHrT' : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hn0 := padWin_add_eq (a := 0 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  intro j hj1 hjM
  have hnj := padWin_add_eq (a := j * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_false hH hNH hHTop (hfit j hj)
  have hbt : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_true hH hNH hHTop (hfit j hj)
  have r0f := cap_band_row_zero hH hHTop hN hwp hM0 cH
  have r0t := cap_band_row_zero (isConnectedSkew_rotate hH) hHrT' hN hwp hM0 cHr
  intro b hb
  have hb' : χ.ω.width - cf.val < b.val := hb
  have a1 := hstat j (by omega) 0 b (by simpa using hb')
  have e1 : padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (j * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (j * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hnj 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have e0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hn0 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have f := hinc false 0 j (by omega) 0 b (by simpa using hb')
  have ft := hinc true 0 j (by omega) 0 b (by simpa using hb')
  have r0f' := r0f b
  have r0t' := r0t b
  have bf0 := hbf 0 hM0
  have bt0 := hbt 0 hM0
  have bf1 := hbf j hjM
  have bt1 := hbt j hjM
  have hf0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      0 := by
    rw [bf0]; exact r0f'
  have ht0' : padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      0 := by
    rw [bt0]; exact r0t'
  simp only [Matrix.sub_apply, zero_add] at f ft
  rw [← bf1, ← bt1]
  constructor
  · rw [a1]; exact hf0
  · linear_combination e1 - a1 + f + ft + ht0' - e0

set_option maxHeartbeats 1600000 in
/-- `mixed_pivot_cap_corner` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_pivot_cap_corner_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr))
    (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1) (hwN : χ.ω.width < N + 1)
    (hspanU : span U = χ.ω.width - cf.val)
    (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) :
    (noTailWindow (oneTailOriginalRead H hH hNH false) 0 (χ.ω.width + 1) -
        noTailWindow (oneTailOriginalRead H hH hNH true) 0 (χ.ω.width + 1)) cf
        (Fin.last χ.ω.width) ≠ 0 := by
  classical
  revert hcut hcutr cf hcf hunit hcN hwN hspanU hprime
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro hcut hcutr cf hcf hunit hcN hwN hspanU hprime
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hcw : cf.val < w := hcf.lt
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := hcut
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (w + 1) := hcutr
  have hcutH : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  have hSchur : (cellProfile F₀).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  let Rmf := oneTailOriginalRead H hH hNH false
  let Rmt := oneTailOriginalRead H hH hNH true
  let Rsf := oneTailOriginalRead F₀ hF hNF false
  let Rst := oneTailOriginalRead F₀ hF hNF true
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  have hNode : padWin (Qm false) (0 * p) w + padWin (Qm true) (0 * p) w =
      padWin (Qs false) (0 * p) w + padWin (Qs true) (0 * p) w :=
    padWin_add_eq (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbMf : noTailWindow Rmf (0 * p) (w + 1) = padWin (Qm false) (0 * p) w :=
    (padWin_eq_band_false hH hNH hHTop (hfit 0 (by omega))).symm
  have hbMt : noTailWindow Rmt (0 * p) (w + 1) = padWin (Qm true) (0 * p) w :=
    (padWin_eq_band_true hH hNH hHTop (hfit 0 (by omega))).symm
  have hbSf : noTailWindow Rsf (0 * p) (w + 1) = padWin (Qs false) (0 * p) w :=
    (padWin_eq_band_false hF hNF hFTop (hfit 0 (by omega))).symm
  have hbSt : noTailWindow Rst (0 * p) (w + 1) = padWin (Qs true) (0 * p) w :=
    (padWin_eq_band_true hF hNF hFTop (hfit 0 (by omega))).symm
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  -- the mate caps' last columns vanish below the start of the forward cap
  have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut F₀ w hcutF) (OneTailActualCap.ofCut (rotate F₀) w hcutFr)
    (OneTailActualCap.ofCut H w hcutH) (OneTailActualCap.ofCut (rotate H) w hcutHr)
  have hvan := BlockCorner.pair_support_below_of_vanish hw _ _ _ _ hPair hcf
    (fun a ha => (BlockCorner.unit_end_column _ hw hunit) a (by omega))
  -- the corner entry of a window is the raw corner entry
  have cornerRaw : ∀ (R : NoTailRead N) (cap : OneTailActualCap R.diagram w),
      HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)) →
      (∀ a : Fin (w + 1), a.val < cf.val →
        liveCapNormalized cap.physicalBoard.inverse cap.no_zero a (Fin.last w) = 0) →
      (hcm : (liveCapNormalized cap.physicalBoard.inverse cap.no_zero).map inc =
        oneTailBand R p w 0) →
      noTailWindow R 0 (w + 1) cf (Fin.last w) = ordinaryPrivateRaw R ⟨cf.val, hcN⟩ ⟨w, hwN⟩ := by
    intro R cap hcut hvanR hcm
    have hXc : ∀ a : Fin (w + 1), a.val < cf.val →
        noTailWindow R 0 (w + 1) a (Fin.last w) = 0 := by
      intro a ha
      have h1 := congrFun (congrFun hcm a) (Fin.last w)
      rw [hz0 R]
      refine Eq.trans h1.symm ?_
      exact (congrArg positiveRawEmbedding (hvanR a ha)).trans (map_zero _)
    have h0cut : HasPhysicalSquareCutBefore R.diagram 0 := fun i =>
      ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
    obtain ⟨hg, hwin⟩ := ordinary_private_raw_window R hfit0' h0cut hcut
    have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg
      ((ordinaryPrivateRaw R).submatrix (strideWindow hfit0') (strideWindow hfit0')) cf
      (fun b hb => by rw [← hwin]; exact hXc b hb)
    rw [hwin, h1]
    simp only [Matrix.submatrix_apply]
    congr 1 <;> exact Fin.ext (by simp [strideWindow])
  have hmf := cornerRaw Rmf (OneTailActualCap.ofCut H w hcutH)
    (by simpa [Rmf, oneTailOriginalRead] using hcutH)
    (fun a ha => (hvan a ha).1)
    (ordinary_one_tail_actual_cap_window_map Rmf hN hwp hM cH (OneTailActualCap.ofCut H w hcutH))
  have hmt := cornerRaw Rmt (OneTailActualCap.ofCut (rotate H) w hcutHr)
    (by simpa [Rmt, oneTailOriginalRead] using hcutHr)
    (fun a ha => (hvan a ha).2)
    (ordinary_one_tail_actual_cap_window_map Rmt hN hwp hM cHr
      (OneTailActualCap.ofCut (rotate H) w hcutHr))
  -- the local elements of the raw corner entries
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  have hspanU' : CornerGluing.span U = w - cf.val := hspanU
  have hc0 : 0 < cf.val := hcf0
  have hinj := private_physical_local_injective cU
  obtain ⟨zcf, hzcf, hrcf⟩ := ordinary_private_raw_span_residue cU Rmf hH ⟨cf.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = cf.val + CornerGluing.span U; rw [hspanU']; omega)
  obtain ⟨zct, hzct, hrct⟩ := ordinary_private_raw_span_residue cU Rmt (isConnectedSkew_rotate hH)
    ⟨cf.val, hcN⟩ ⟨w, hwN⟩ hc0
    (by change w = cf.val + CornerGluing.span U; rw [hspanU']; omega)
  have hbitsum := mixed_cap_bit_sum_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hcut hcutr
    hcf hunit U hU hcN hwN hspanU hprime
  intro h0
  rw [Matrix.sub_apply, sub_eq_zero] at h0
  have e : zcf = zct := hinj (by rw [hzcf, hzct, ← hmf, ← hmt, h0])
  have h2 := congrArg cU.regularResidue e
  rw [hrcf, hrct] at h2
  unfold placedBit at hbitsum
  exact bit_neg_contra _ _ hbitsum h2

set_option maxHeartbeats 3200000 in
/-- `mixed_c_pivots_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_c_pivots_forward_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr))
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
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hcf1 := cf.isLt
  have hct1 := ct.isLt
  have hcfw : cf.val < χ.ω.width := hcf.lt
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  obtain ⟨r, y, -, -, -, -, -, -, hspec⟩ := mixed_owner_spec_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs
    hNH hHTop hAE hcut hcutr hcf hunit U hU hcN hwN hspanU hprime
  refine ⟨?_, ?_, ?_⟩
  · exact mixed_pivot_D0d hNH hH hHTop hspec (by omega) (by omega) (by omega)
  · intro b hb
    exact mixed_pivot_D0hi_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hunit b (by omega)
  · have hp := mixed_pivot_cap_corner_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf
      hunit U hU hcN hwN hspanU hprime
    rw [Matrix.sub_apply, hceil false, hceil true, ← Matrix.sub_apply]
    exact hp

set_option maxHeartbeats 6400000 in
/-- `mixed_corner_regular_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_corner_regular_forward_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (_hspanU : span U = χ.ω.width - cf.val)
      (_hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨χ.ω.width - cf.val, by have := cf.isLt; omega⟩ := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  intro U hU hcN hwN hspanU hprime P hP cS hne
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec_t0a hχ hW hc hI hph ht hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hunit U hU hcN hwN hspanU hprime
  obtain ⟨r', y', hrS', hyS', -, -, -, -, hrd'⟩ := mixed_source_owner_data_t0a hχ hW hc hI hph ht hF
    hNF hFTop hGr hAE hcut hcutr hcf hunit
  have hrow := mixed_pivot_row0_above_sites_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hunit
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
    have hb' : χ.ω.width - cf.val < b.val := by omega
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
  have hrr : ∀ b, r b = r' b := fun b => by
    have e1 := congrFun (congrFun hrS 0) b
    have e2 := congrFun (congrFun hrS' 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at e1 e2
    rw [← e1, ← e2]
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
  have hsf0 : noTailWindow (f false) p (w + 1) 0 ⟨w - cf.val, hdw⟩ = 0 := by
    rw [e1f, hrr, hrd' _ rfl]
  have hZpair : noTailWindow (h false) p (w + 1) 0 ⟨w - cf.val, hdw⟩ +
      noTailWindow (h true) p (w + 1) 0 ⟨w - cf.val, hdw⟩ =
      noTailWindow (f true) p (w + 1) 0 ⟨w - cf.val, hdw⟩ := by
    have hP : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
        noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
      rw [win _ p hfit, win _ p hfit, win _ p hfit, win _ p hfit]
      exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
        X.submatrix (strideWindow hfit) (strideWindow hfit)) hEq
    have e := congrFun (congrFun hP 0) ⟨w - cf.val, hdw⟩
    simp only [Matrix.add_apply] at e
    rw [e, hsf0, zero_add]
  have hζraw : noTailWindow (f true) p (w + 1) 0 ⟨w - cf.val, hdw⟩ =
      ordinaryPrivateRaw (f true) iS jS :=
    band_first_row_entry_eq_raw (f true) hfit (hcuts _ (hms true)).1 (hcuts _ (hms true)).2 hdw
      hrows
  -- the turned source corner is a placed copy of the terminal prime
  have hspanU' : CornerGluing.span U = w - cf.val := hspanU
  have h1b : 1 * p < N + 1 := by omega
  have h2b : 1 * p + (w - cf.val) < N + 1 := by omega
  obtain ⟨-, -, -, -, cU, hbits⟩ := hspec
  obtain ⟨-, hrest⟩ := hbits h1b h2b
  obtain ⟨zmf, zmt, zsf, zst, -, -, hzsf, hzst, -, -, hsum, -⟩ := hrest ⟨w - cf.val, hdw⟩ rfl
  have hzsf0 : zsf = 0 := by
    apply private_physical_local_injective cU
    rw [hzsf, hrr, hrd' _ rfl, mul_zero, map_zero]
  have hzst_res : cU.regularResidue zst = -1 := by
    rw [hzsf0, map_zero, zero_add] at hsum
    exact hsum
  have hplU : OrdinaryPlacedPrivatePrime (f true) iS jS (CornerGluing.cellSchur U hU.1) := by
    obtain ⟨z', hz', hr'⟩ := ordinary_private_raw_span_residue cU (f true) (hfR true) iS jS hi
      (by rw [hspanU']; exact hjv)
    have hzz : zst = z' := by
      apply private_physical_local_injective cU
      rw [hzst, hz', ← hζraw, e1t]
    rw [← hzz, hzst_res] at hr'
    by_contra hnp
    rw [ite_eq_right hnp] at hr'
    exact one_ne_zero (neg_eq_zero.mp hr')
  obtain ⟨yreg, hy⟩ := raw_regular_of_placed_distinct cS (f true) (hfR true) iS jS hi _ hplU hne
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
        ordinaryPrivateRaw (f true) iS jS := by
      rw [← hEraw, ← hEraw, ← hζraw]; exact hZpair
    have hsum : zf + zt = selectedBirthMonic cS * yreg := by
      apply private_physical_local_injective cS
      rw [map_add, hzf, hzt, ← mul_add, hsr, map_mul, hy]
    have hres0 : cS.regularResidue (zf + zt) = 0 := by
      rw [hsum, map_mul, selected_birth_monic_residue, zero_mul]
    rw [map_add, hrf, hrt] at hres0
    cases τ
    · rw [ite_eq_left hpl] at hres0
      by_cases hq : OrdinaryPlacedPrivatePrime (h true) iS jS (CornerGluing.cellSchur P hP.1)
      · rw [ite_eq_left hq] at hres0
        have : (2 : OtherField cS.top) = 0 := by linear_combination -hres0
        exact two_ne_zero this
      · rw [ite_eq_right hq, add_zero] at hres0
        exact one_ne_zero (neg_eq_zero.mp hres0)
    · rw [ite_eq_left hpl] at hres0
      by_cases hq : OrdinaryPlacedPrivatePrime (h false) iS jS (CornerGluing.cellSchur P hP.1)
      · rw [ite_eq_left hq] at hres0
        have : (2 : OtherField cS.top) = 0 := by linear_combination -hres0
        exact two_ne_zero this
      · rw [ite_eq_right hq, zero_add] at hres0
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
