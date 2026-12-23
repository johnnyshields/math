/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedFirstEdgeEAN

/-!
# The paired first-edge bits of the mixed source

On the first grid edge the changes of the placed-prime indicators of the two readings of the mate
sum to the indicator of the first-row slot, \(z^{\mathrm f}_i+z^{\mathrm t}_i=[i=d]\): the windows
of the two readings add to the windows of the two source readings, whose first-row corrections
\(e_0\otimes r\) and \(e_0\otimes y\) add to the prime's pole (`MixedOwnerSpec`).  With
`last_edge_of_first` this gives the last-edge equation.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 1600000 in
theorem mixed_first_edge_pair {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (d : ℕ) (hd0 : 0 < d) (hdw : d < χ.ω.width)
    (hstat : ∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1), a.val + d < b.val →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
        padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
          χ.ω.width a b) :
    ∀ (r y : Fin (χ.ω.width + 1) → CohField),
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) r) →
      (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width -
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (0 * χ.ω.period.toNat) χ.ω.width =
      Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b, padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → r b = 0) →
      (∀ b : Fin (χ.ω.width + 1), d < b.val → y b = 0) →
      ∀ (U : Diagram) (hU : IsConnectedSkew U),
        MixedOwnerSpec (χ := χ) hNH hH hHTop d U hU (r ⟨d, by omega⟩) (y ⟨d, by omega⟩) →
        ∀ i : Fin (χ.ω.width + 1),
          firstEdgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat d (cellSchur U) i.val +
            firstEdgeBit (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat d (cellSchur U) i.val =
          if i.val = d then 1 else 0 := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period
  have hfit : ∀ i, i ≤ M → i * p + (w + 1) ≤ N + 1 + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p hi
    omega
  have hfitN : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hSchur : (cellProfile F₀).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  intro r y hrS hyS hr0 hy0 hrsupp hysupp U hU hspec
  have hd : d < w + 1 := by omega
  obtain ⟨hstat', hc0, hcw, hspanU, cU, hbits⟩ := hspec
  have hspanU' : CornerGluing.span U = d := hspanU
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  let A (σ : Bool) (i : ℕ) := padWin (Qm σ) (i * p) w
  let S (σ : Bool) (i : ℕ) := padWin (Qs σ) (i * p) w
  let T := ordinaryStrideShift CohField (w + 1) d
  let q : Fin (w + 1) := ⟨d, hd⟩
  have hdm : ∀ i k : Fin (w + 1), i.val + d < k.val → (A false 1 - A false 0) i k = 0 := by
    intro i k h
    rw [Matrix.sub_apply]
    have h1 := hstat 1 (by omega) i k h
    change padWin (Qm false) (1 * p) w i k - padWin (Qm false) (0 * p) w i k = 0
    rw [h1, sub_self]
  have hinj := private_physical_local_injective cU
  have hp1 : 1 * p < N + 1 := by
    have := Nat.mul_le_mul_right p (show 1 ≤ M by omega); omega
  have hp2' : 1 * p + (d) < N + 1 := by
    have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega
  let j₀ : Fin (w + 1) := q
  obtain ⟨hsum1, hz⟩ := hbits hp1 hp2'
  obtain ⟨zmf, zmt, zsf, zst, hzmf, hzmt, hzsf, hzst, hrmf, hrmt, hrsf, hrst⟩ := hz j₀ rfl
  let Rmf := oneTailOriginalRead H hH hNH false
  have hbMf : ∀ i, i < M → noTailWindow Rmf (i * p) (w + 1) = padWin (Qm false) (i * p) w :=
    fun i hi => (padWin_eq_band_false hH hNH hHTop (by
      have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at this; omega)).symm
  have hbMt : ∀ i, i < M → noTailWindow (oneTailOriginalRead H hH hNH true) (i * p) (w + 1) =
      padWin (Qm true) (i * p) w :=
    fun i hi => (padWin_eq_band_true hH hNH hHTop (by
      have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at this; omega)).symm
  have hz0 : noTailWindow Rmf 0 (w + 1) = noTailWindow Rmf (0 * p) (w + 1) := by rw [Nat.zero_mul]
  have cutC : HasPhysicalSquareCutBefore Rmf.diagram (0 + (w + 1)) := by
    have h := cH.2 0 (by omega)
    rw [Nat.zero_mul, Nat.zero_add] at h
    rw [Nat.zero_add]
    exact h
  have cutB : HasPhysicalSquareCutBefore Rmf.diagram (1 * p) := cH.1 1 (by omega) (by omega)
  have cutB' : HasPhysicalSquareCutBefore Rmf.diagram (1 * p + (w + 1)) := by
    have h := cH.2 1 (by omega)
    rwa [Nat.add_assoc] at h
  have hcutW : BalancedPrivateUpperCut (CornerGluing.span U)
      (noTailWindow Rmf (1 * p) (w + 1) - noTailWindow Rmf 0 (w + 1)) := by
    intro a b hab
    rw [Matrix.sub_apply, hz0, hbMf 1 (by omega), hbMf 0 (by omega)]
    have := hdm a b (by rw [hspanU'] at hab; exact hab)
    simp only [Matrix.sub_apply, A, Nat.zero_mul] at this ⊢
    exact this
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have hfit1 : 1 * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  have hexgen : ∀ (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (cutC' : HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)))
      (cutB₀ : HasPhysicalSquareCutBefore R.diagram (1 * p))
      (cutB₁ : HasPhysicalSquareCutBefore R.diagram (1 * p + (w + 1)))
      (hcutW' : BalancedPrivateUpperCut (CornerGluing.span U)
        (noTailWindow R (1 * p) (w + 1) - noTailWindow R 0 (w + 1)))
      (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
      (hΔ : noTailWindow R (1 * p) (w + 1) - noTailWindow R 0 (w + 1) = Δ),
      ∀ i : Fin (w + 1), ∃ z : cU.RegularRing,
      privatePhysicalLocal cU z = privatePhysicalLocal cU (selectedBirthMonic cU) *
        (T * Δ) i i ∧
      cU.regularResidue z =
        -((firstEdgeBit R p (d) (cellSchur U) i.val : ℤ) : OtherField cU.top) := by
    intro R hR cutC' cutB₀ cutB₁ hcutW' Δ hΔ
    intro i
    by_cases hdi : d ≤ i.val
    · let i' : Fin (w + 1) := ⟨i.val - (d), by omega⟩
      have hT : (T * Δ) i i = Δ i' i := by
        rw [shift_mul_apply (K := CohField), dif_pos hdi]
      obtain ⟨z, hz1, hz2⟩ := cap_window_diag_residue cU R hR hfit1 (by omega) cutC' cutB₀
        cutB₁ hcutW' i' i (by simp only [i']; omega)
      refine ⟨z, ?_, ?_⟩
      · rw [hT, hz1, hΔ]
      · rw [hz2, hπ]
        have hb1 : 1 * p + (i.val - (d)) < N + 1 := by omega
        have hb2 : 1 * p + i.val < N + 1 := by omega
        have ha1 : i.val - (d) < N + 1 := by omega
        have ha2 : i.val < N + 1 := by omega
        have e1 : placedBit R (strideWindow hfit1 i') (strideWindow hfit1 i) (cellSchur U) =
            seatBit R (1 * p + (i.val - (d))) (1 * p + i.val) (cellSchur U) := by
          unfold seatBit; rw [dif_pos ⟨hb1, hb2⟩]; rfl
        have e2 : ¬ i'.val = 0 → placedBit R (strideWindow hfit0' i') (strideWindow hfit0' i)
            (cellSchur U) = seatBit R (i.val - (d)) i.val (cellSchur U) := by
          intro _; unfold seatBit; rw [dif_pos ⟨ha1, ha2⟩]
          congr 1 <;> exact Fin.ext (by simp [strideWindow, i'])
        unfold firstEdgeBit
        rw [if_pos hdi, e1]
        by_cases h0 : i'.val = 0
        · have : i.val = d := by simp only [i'] at h0; omega
          rw [if_pos h0, if_pos this]
        · have : ¬ i.val = d := by simp only [i'] at h0; omega
          rw [if_neg h0, if_neg this, e2 h0]
    · refine ⟨0, ?_, ?_⟩
      · rw [map_zero, shift_mul_apply (K := CohField), dif_neg hdi, mul_zero]
      · unfold firstEdgeBit
        rw [if_neg hdi]
        simp
  have hex := hexgen Rmf hH cutC cutB cutB' hcutW (A false 1 - A false 0)
    (by rw [hz0, hbMf 1 (by omega), hbMf 0 (by omega)])
  choose ys hys using hex
  have hrS' : S false 1 - S false 0 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r :=
    hrS
  have hyS' : S true 1 - S true 0 = Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y :=
    hyS
  let e0 : Fin (w + 1) → CohField := Pi.single 0 1
  obtain ⟨hsum1, hz⟩ := hbits hp1 hp2'
  obtain ⟨zmf, zmt, zsf, zst, hzmf, hzmt, hzsf, hzst, hrmf, hrmt, hsum2, hprod⟩ := hz q rfl
  have hRt : (oneTailOriginalRead H hH hNH true).diagram = rotate H := by
    simp [oneTailOriginalRead]
  have hRtc : IsConnectedSkew (oneTailOriginalRead H hH hNH true).diagram := by
    rw [hRt]; exact isConnectedSkew_rotate hH
  have cutCt : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
      (0 + (w + 1)) := by
    rw [hRt]
    have h := cHr.2 0 (by omega)
    rw [Nat.zero_mul, Nat.zero_add] at h
    rw [Nat.zero_add]
    exact h
  have cutBt : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram (1 * p) := by
    rw [hRt]; exact cHr.1 1 (by omega) (by omega)
  have cutBt' : HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
      (1 * p + (w + 1)) := by
    rw [hRt]
    have h := cHr.2 1 (by omega)
    rwa [Nat.add_assoc] at h
  have hz0t : noTailWindow (oneTailOriginalRead H hH hNH true) 0 (w + 1) =
      noTailWindow (oneTailOriginalRead H hH hNH true) (0 * p) (w + 1) := by rw [Nat.zero_mul]
  have hNode : ∀ i ≤ M, A false i + A true i = S false i + S true i := by
    intro i hi
    exact padWin_add_eq (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hrel : A true 1 - A true 0 = Matrix.vecMulVec e0 r + Matrix.vecMulVec e0 y -
      (A false 1 - A false 0) := by
    have h0 := hNode 0 (by omega)
    have h1 := hNode 1 (by omega)
    have e1 : A true 1 = S false 1 + S true 1 - A false 1 := by rw [← h1]; abel
    have e0' : A true 0 = S false 0 + S true 0 - A false 0 := by rw [← h0]; abel
    have e2 : S false 1 = S false 0 + Matrix.vecMulVec e0 r := by rw [← hrS']; abel
    have e3 : S true 1 = S true 0 + Matrix.vecMulVec e0 y := by rw [← hyS']; abel
    rw [e1, e0', e2, e3]
    abel
  have hcutWt : BalancedPrivateUpperCut (CornerGluing.span U)
      (noTailWindow (oneTailOriginalRead H hH hNH true) (1 * p) (w + 1) -
        noTailWindow (oneTailOriginalRead H hH hNH true) 0 (w + 1)) := by
    intro a b hab
    rw [Matrix.sub_apply, hz0t, hbMt 1 (by omega), hbMt 0 (by omega)]
    have e : padWin (Qm true) (1 * p) w a b - padWin (Qm true) (0 * p) w a b =
        (A true 1 - A true 0) a b := rfl
    rw [e, hrel]
    have hab' : a.val + d < b.val := by rw [hspanU'] at hab; exact hab
    have h2 := hdm a b hab'
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply] at h2 ⊢
    by_cases ha : a = 0
    · subst ha
      rw [hrsupp b (by omega), hysupp b (by omega), h2]; simp [e0]
    · have e' : (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) a = 0 := by
        simp only [Pi.single_apply, ha, if_false]
      simp only [e0, e', zero_mul, zero_add]
      rw [h2]; simp
  have hext := hexgen (oneTailOriginalRead H hH hNH true) hRtc cutCt cutBt cutBt' hcutWt
    (A true 1 - A true 0) (by rw [hz0t, hbMt 1 (by omega), hbMt 0 (by omega)])
  intro i
  obtain ⟨zt, hzt1, hzt2⟩ := hext i
  have hTe0 : T *ᵥ e0 = Pi.single q 1 := by
    simpa [T, e0, q] using shift_mulVec_first (K := CohField) (n := w + 1) (q := d) (by omega)
  have hTy : ∀ u : Fin (w + 1) → CohField,
      (T * Matrix.vecMulVec e0 u) i i = if i = q then u q else 0 := by
    intro u
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_apply, hTe0]
    by_cases hi : i = q
    · subst hi; simp
    · simp [hi]
  have hsumz : privatePhysicalLocal cU (ys i + zt) =
      privatePhysicalLocal cU (if i = q then zsf + zst else 0) := by
    rw [map_add, (hys i).1, hzt1, ← mul_add, ← Matrix.add_apply, ← Matrix.mul_add]
    have : A false 1 - A false 0 + (A true 1 - A true 0) =
        Matrix.vecMulVec e0 r + Matrix.vecMulVec e0 y := by rw [hrel]; abel
    rw [this, Matrix.mul_add, Matrix.add_apply, hTy r, hTy y]
    by_cases hi : i = q
    · simp only [hi, if_true]; rw [map_add, hzsf, hzst]; ring
    · simp only [hi, if_false, map_zero, mul_zero, add_zero]
  have hzz := hinj hsumz
  have hres := congrArg cU.regularResidue hzz
  rw [map_add, (hys i).2, hzt2] at hres
  by_cases hi : i = q
  · rw [if_pos hi, map_add, hsum2] at hres
    have hiv : i.val = d := by rw [hi]
    rw [if_pos hiv]
    have : ((firstEdgeBit Rmf p d (cellSchur U) i.val : ℤ) : OtherField cU.top) +
        ((firstEdgeBit (oneTailOriginalRead H hH hNH true) p d (cellSchur U) i.val : ℤ) :
          OtherField cU.top) = 1 := by linear_combination -hres
    exact_mod_cast this
  · rw [if_neg hi, map_zero] at hres
    have hiv : ¬ i.val = d := fun h => hi (Fin.ext h)
    rw [if_neg hiv]
    have : ((firstEdgeBit Rmf p d (cellSchur U) i.val : ℤ) : OtherField cU.top) +
        ((firstEdgeBit (oneTailOriginalRead H hH hNH true) p d (cellSchur U) i.val : ℤ) :
          OtherField cU.top) = 0 := by linear_combination -hres
    exact_mod_cast this

end SkewRestorationBash
