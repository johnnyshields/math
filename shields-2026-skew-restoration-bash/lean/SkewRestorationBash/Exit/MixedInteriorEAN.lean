/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailInteriorEAN
import SkewRestorationBash.Exit.MixedSourceCuts

/-!
# The interior-edge equation at an arbitrary terminal offset

The interior-edge equation of `mate_interior_ean`, with the reader start \(c\) replaced by the
terminal offset \(d=w-c\) and the source facts supplied as hypotheses: the forward and the
turned source windows are constant between the two sites, and the windows of the mate have no
entry beyond the offset \(d\) against the first window.  The equation does not depend on the
attachment case of the mark.  It applies to the all-east mixed (c) source with
\(d=\max(L_1-1,w-L_2)\) (`mixed_c_source_window_increments_of_mark_cuts`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The data of a terminal prime \(U\) at the offset \(d\): the mate windows agree with the
first window beyond offset \(d\), the span of \(U\) is \(d\), and the first-row corner
carries it in exactly one reading. -/
def OffsetSpec {χ : Chart} {H : Diagram} {N : ℕ}
    (hNH : span H = N + 1) (hH : IsConnectedSkew H)
    (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (d : ℕ) (U : Diagram) (hU : IsConnectedSkew U) : Prop :=
      (∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1),
        a.val + d < b.val →
        padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
          padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
            χ.ω.width a b) ∧
      0 < d ∧ d < χ.ω.width ∧ span U = d ∧
      ∃ cU : SelectedCoordinate U hU,
        ∀ (h1 : 1 * χ.ω.period.toNat < N + 1)
          (h2 : 1 * χ.ω.period.toNat + d < N + 1),
          (placedBit (oneTailOriginalRead H hH hNH false) ⟨1 * χ.ω.period.toNat, h1⟩
              ⟨1 * χ.ω.period.toNat + d, h2⟩ (cellSchur U) +
            placedBit (oneTailOriginalRead H hH hNH true) ⟨1 * χ.ω.period.toNat, h1⟩
              ⟨1 * χ.ω.period.toNat + d, h2⟩ (cellSchur U) = 1) ∧
          ∀ j₀ : Fin (χ.ω.width + 1), j₀.val = d →
            ∃ zmf zmt : cU.RegularRing,
              privatePhysicalLocal cU zmf = privatePhysicalLocal cU (selectedBirthMonic cU) *
                noTailWindow (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
                  (χ.ω.width + 1) 0 j₀ ∧
              privatePhysicalLocal cU zmt = privatePhysicalLocal cU (selectedBirthMonic cU) *
                noTailWindow (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat)
                  (χ.ω.width + 1) 0 j₀ ∧
              cU.regularResidue zmf = -((placedBit (oneTailOriginalRead H hH hNH false)
                ⟨1 * χ.ω.period.toNat, h1⟩ ⟨1 * χ.ω.period.toNat + d, h2⟩
                (cellSchur U) : ℤ) : OtherField cU.top) ∧
              cU.regularResidue zmt = -((placedBit (oneTailOriginalRead H hH hNH true)
                ⟨1 * χ.ω.period.toNat, h1⟩ ⟨1 * χ.ω.period.toNat + d, h2⟩
                (cellSchur U) : ℤ) : OtherField cU.top)

/-- **The interior-edge equation (EAN) at the offset \(d\).** -/
theorem mate_interior_ean_of_offset {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hXint : ∀ j, 0 < j → j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (j * χ.ω.period.toNat)
          χ.ω.width =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
          (1 * χ.ω.period.toNat) χ.ω.width)
    (hYint : ∀ j, 0 < j → j < span χ.D →
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (j * χ.ω.period.toNat)
          χ.ω.width =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
          (1 * χ.ω.period.toNat) χ.ω.width)
    (d : ℕ) (U : Diagram) (hU : IsConnectedSkew U) (hspec : OffsetSpec (χ := χ) hNH hH hHTop d U hU) :
      ∀ j, 1 ≤ j → j + 1 < span χ.D →
        ∑ i : Fin (χ.ω.width + 1),
            (edgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
              d j (cellSchur U) i.val) ^ 2 =
          (2 * seatBit (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
              (1 * χ.ω.period.toNat + d) (cellSchur U) - 1) *
            ∑ i : Fin (χ.ω.width + 1),
              edgeBit (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
                d j (cellSchur U) i.val := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  obtain ⟨hstat, hc0, hcw, hspanU, cU, hbits⟩ := hspec
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  intro j hj1 hj2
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
  have hd : d < w + 1 := by omega
  have hspanU' : CornerGluing.span U = d := hspanU
  let Rmf := oneTailOriginalRead H hH hNH false
  let Rmt := oneTailOriginalRead H hH hNH true
  let Qm := padSource (cellProfile H).2 hHTop
  let Qs := padSource (cellProfile F₀).2 hFTop
  let A (σ : Bool) (i : ℕ) := padWin (Qm σ) (i * p) w
  let S (σ : Bool) (i : ℕ) := padWin (Qs σ) (i * p) w
  let cc (σ : Bool) (t q k : ℕ) : CohField :=
    if h : t * p + q < N + 1 + 1 then
      columnCoefficients (Qm σ *ᵥ Pi.single (⟨t * p + q, h⟩ : Fin (N + 1 + 1)) 1) (t * p + k)
    else 0
  let ff (σ : Bool) (t q k : ℕ) : CohField :=
    if h : t * p + q < N + 1 + 1 then
      columnCoefficients (Qs σ *ᵥ Pi.single (⟨t * p + q, h⟩ : Fin (N + 1 + 1)) 1) (t * p + k)
    else 0
  have hNode : ∀ i ≤ M, A false i + A true i = S false i + S true i := by
    intro i hi
    exact padWin_add_eq (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hSelf : ∀ i ≤ M, ∀ q < w + 1,
      let T := ordinaryStrideShift CohField (w + 1) q
      tracePair T T (A false i) (A false i) + tracePair T T (A true i) (A true i) =
        tracePair T T (S false i) (S false i) + tracePair T T (S true i) (S true i) := by
    intro i hi q hq T
    have h := padded_ordinary_window_self_trace hωL hp2 hχ.1.1 hI hH hs hFTop hHTop i hi q
      (by omega) (hfit i hi)
    have e : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q (i * p) w = Q.submatrix (strideWindow (hfit i hi)) (strideWindow (hfit i hi)) :=
      fun Q => padWin_eq Q (hfit i hi)
    change tracePair T T (padWin (Qm false) (i * p) w) (padWin (Qm false) (i * p) w) +
        tracePair T T (padWin (Qm true) (i * p) w) (padWin (Qm true) (i * p) w) =
      tracePair T T (padWin (Qs false) (i * p) w) (padWin (Qs false) (i * p) w) +
        tracePair T T (padWin (Qs true) (i * p) w) (padWin (Qs true) (i * p) w)
    simp only [Qm, Qs, padSource, e]
    exact h
  have hEdge : ∀ i q, i + 1 ≤ M → q < w + 1 →
      let T := ordinaryStrideShift CohField (w + 1) q
      pathEdge T (Shields.toeplitzLower (cc false 1 q) (w + 1)) (A false i) (A false (i + 1)) +
        pathEdge T (Shields.toeplitzLower (cc true 1 q) (w + 1)) (A true i) (A true (i + 1)) =
      pathEdge T (Shields.toeplitzLower (ff false 1 q) (w + 1)) (S false i) (S false (i + 1)) +
        pathEdge T (Shields.toeplitzLower (ff true 1 q) (w + 1)) (S true i) (S true (i + 1)) := by
    intro i q hjt hq T
    have hu : 1 * p + q < N + 1 + 1 := by
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega
    have hsum : (i + 1) * p = i * p + 1 * p := Nat.add_mul _ _ _
    have hb : i * p + 1 * p + (w + 1) ≤ N + 1 + 1 := by rw [← hsum]; exact hfit (i + 1) hjt
    have h := padded_balanced_adjacent_of_ordinary_chart_stride hωL hp2 hχ.1.1 hI hH hs hFTop
      hHTop i 1 le_rfl hjt (⟨1 * p + q, hu⟩ : Fin (N + 1 + 1)) q rfl (hfit i (by omega)) hb
    have ea : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q (i * p) w =
          Q.submatrix (strideWindow (hfit i (by omega))) (strideWindow (hfit i (by omega))) :=
      fun Q => padWin_eq Q (hfit i (by omega))
    have eb : ∀ Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) CohField,
        padWin Q ((i + 1) * p) w = Q.submatrix (strideWindow hb) (strideWindow hb) := by
      intro Q
      rw [hsum]; exact padWin_eq Q hb
    change pathEdge T (Shields.toeplitzLower (cc false 1 q) (w + 1))
        (padWin (Qm false) (i * p) w) (padWin (Qm false) ((i + 1) * p) w) +
      pathEdge T (Shields.toeplitzLower (cc true 1 q) (w + 1))
        (padWin (Qm true) (i * p) w) (padWin (Qm true) ((i + 1) * p) w) =
      pathEdge T (Shields.toeplitzLower (ff false 1 q) (w + 1))
        (padWin (Qs false) (i * p) w) (padWin (Qs false) ((i + 1) * p) w) +
      pathEdge T (Shields.toeplitzLower (ff true 1 q) (w + 1))
        (padWin (Qs true) (i * p) w) (padWin (Qs true) ((i + 1) * p) w)
    simp only [Qm, Qs, padSource, cc, ff, dif_pos hu, ea, eb]
    exact h
  -- the source windows are constant between the two sites
  have hSf : S false (j + 1) = S false j :=
    (hXint (j + 1) (by omega) hj2).trans (hXint j (by omega) (by omega)).symm
  have hSt : S true (j + 1) = S true j :=
    (hYint (j + 1) (by omega) hj2).trans (hYint j (by omega) (by omega)).symm
  have hdm : ∀ i k : Fin (w + 1), i.val + (d) < k.val →
      (A false (j + 1) - A false j) i k = 0 := by
    intro i k h
    rw [Matrix.sub_apply]
    have h1 := hstat (j + 1) (by omega) i k h
    have h2 := hstat j (by omega) i k h
    change padWin (Qm false) ((j + 1) * p) w i k - padWin (Qm false) (j * p) w i k = 0
    rw [h1, h2, sub_self]
  let T := ordinaryStrideShift CohField (w + 1) (d)
  have hΔ : (A false (j + 1) - S false (j + 1)) - (A false j - S false j) =
      A false (j + 1) - A false j := by rw [hSf]; abel
  have hpol := boundary_edge_energy T (Shields.toeplitzLower (cc false 1 (d)) (w + 1))
    (Shields.toeplitzLower (cc true 1 (d)) (w + 1))
    (Shields.toeplitzLower (ff false 1 (d)) (w + 1))
    (Shields.toeplitzLower (ff true 1 (d)) (w + 1))
    (A false j) (A false (j + 1)) (A true j) (A true (j + 1)) (S false j) (S false (j + 1))
    (S true j) (S true (j + 1))
    (no_tail_shift_commute _ _) (no_tail_shift_commute _ _) (no_tail_shift_commute _ _)
    (no_tail_shift_commute _ _) (toeplitz_lower_apply_lt _) (toeplitz_lower_apply_lt _)
    (toeplitz_lower_apply_lt _) (toeplitz_lower_apply_lt _) (hNode j (by omega))
    (hNode (j + 1) (by omega)) (hEdge j (d) (by omega) hd)
    (hSelf j (by omega) (d) hd) (hSelf (j + 1) (by omega) (d) hd)
    (fun i k _ => by rw [hSf, sub_self, mul_zero]; rfl)
    (fun i k _ => by rw [hSt, sub_self, mul_zero]; rfl)
    (fun i k hik => by
      rw [hΔ]
      exact bnd_shift_mul_lower (d) _ (fun a b h => hdm a b h) i k hik)
  rw [hΔ] at hpol
  have hZ : ∀ i k : Fin (w + 1), i < k → (T * (A false (j + 1) - A false j)) i k = 0 :=
    bnd_shift_mul_lower (d) _ (fun a b h => hdm a b h)
  rw [tracePair_self_eq_sum_squares T _ hZ] at hpol
  let Wd := Shields.toeplitzLower (cc false 1 (d)) (w + 1) -
    Shields.toeplitzLower (cc true 1 (d)) (w + 1)
  have hWd : ∀ i k : Fin (w + 1), i < k → Wd i k = 0 := fun i k hik => by
    change Shields.toeplitzLower (cc false 1 (d)) (w + 1) i k -
      Shields.toeplitzLower (cc true 1 (d)) (w + 1) i k = 0
    rw [toeplitz_lower_apply_lt _ i k hik, toeplitz_lower_apply_lt _ i k hik, sub_zero]
  have hWdiag : ∀ i : Fin (w + 1),
      Wd i i = cc false 1 (d) 0 - cc true 1 (d) 0 := fun i => by
    change Shields.toeplitzLower (cc false 1 (d)) (w + 1) i i -
      Shields.toeplitzLower (cc true 1 (d)) (w + 1) i i = _
    simp [Shields.toeplitzLower_apply]
  have hx : ∑ i : Fin (w + 1), ((T * (A false (j + 1) - A false j)) i i) ^ 2 =
      (cc false 1 (d) 0 - cc true 1 (d) 0) *
        ∑ i : Fin (w + 1), (T * (A false (j + 1) - A false j)) i i := by
    rw [hpol, trace_mul_lower _ _ hZ hWd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hWdiag i, mul_comm]
  have hinj := private_physical_local_injective cU
  have hp1 : 1 * p < N + 1 := by
    have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega
  have hp2' : 1 * p + (d) < N + 1 := by
    have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega
  let j₀ : Fin (w + 1) := ⟨d, by omega⟩
  obtain ⟨-, hz⟩ := hbits hp1 hp2'
  obtain ⟨zmf, zmt, hzmf, hzmt, hrmf, hrmt⟩ := hz j₀ rfl
  obtain ⟨hsum1, -⟩ := hbits hp1 hp2'
  have hbMf : ∀ i, i < M → noTailWindow Rmf (i * p) (w + 1) = padWin (Qm false) (i * p) w :=
    fun i hi => (padWin_eq_band_false hH hNH hHTop (hfitN i hi)).symm
  have hbMt : ∀ i, i < M → noTailWindow Rmt (i * p) (w + 1) = padWin (Qm true) (i * p) w :=
    fun i hi => (padWin_eq_band_true hH hNH hHTop (hfitN i hi)).symm
  have hccw : ∀ σ : Bool, cc σ 1 (d) 0 = padWin (Qm σ) (1 * p) w 0 j₀ := by
    intro σ
    have hu : 1 * p + (d) < N + 1 + 1 := by omega
    have hlt : 1 * p + 0 < N + 1 + 1 := by omega
    simp only [cc, dif_pos hu]
    rw [Matrix.mulVec_single_one, padWin_eq _ (hfit 1 (by omega))]
    simp only [columnCoefficients, dif_pos hlt]
    rfl
  have hm : privatePhysicalLocal cU (zmf - zmt) = privatePhysicalLocal cU (selectedBirthMonic cU) *
      (cc false 1 (d) 0 - cc true 1 (d) 0) := by
    rw [map_sub, hzmf, hzmt, hccw, hccw, ← hbMf 1 (by omega), ← hbMt 1 (by omega), mul_sub]
  have cutA : HasPhysicalSquareCutBefore Rmf.diagram (j * p) := cH.1 j (by omega) (by omega)
  have cutA' : HasPhysicalSquareCutBefore Rmf.diagram (j * p + (w + 1)) := by
    have h := cH.2 j (by omega)
    rwa [Nat.add_assoc] at h
  have cutB : HasPhysicalSquareCutBefore Rmf.diagram ((j + 1) * p) :=
    cH.1 (j + 1) (by omega) (by omega)
  have cutB' : HasPhysicalSquareCutBefore Rmf.diagram ((j + 1) * p + (w + 1)) := by
    have h := cH.2 (j + 1) hj2
    rwa [Nat.add_assoc] at h
  have hcutW : BalancedPrivateUpperCut (CornerGluing.span U)
      (noTailWindow Rmf ((j + 1) * p) (w + 1) - noTailWindow Rmf (j * p) (w + 1)) := by
    intro a b hab
    rw [Matrix.sub_apply, hbMf (j + 1) hj2, hbMf j (by omega)]
    have := hdm a b (by rw [hspanU'] at hab; exact hab)
    simpa using this
  have hex : ∀ i : Fin (w + 1), ∃ z : cU.RegularRing,
      privatePhysicalLocal cU z = privatePhysicalLocal cU (selectedBirthMonic cU) *
        (T * (A false (j + 1) - A false j)) i i ∧
      cU.regularResidue z =
        -((edgeBit Rmf p (d) j (cellSchur U) i.val : ℤ) : OtherField cU.top) := by
    intro i
    by_cases hdi : d ≤ i.val
    · let i' : Fin (w + 1) := ⟨i.val - (d), by omega⟩
      have hT : (T * (A false (j + 1) - A false j)) i i =
          (A false (j + 1) - A false j) i' i := by
        rw [shift_mul_apply (K := CohField), dif_pos hdi]
      obtain ⟨z, hz1, hz2⟩ := window_diag_residue cU Rmf hH (hfitN j (by omega))
        (hfitN (j + 1) hj2)
        (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
        cutA cutA' cutB cutB' hcutW i' i (by simp only [i']; omega)
      refine ⟨z, ?_, ?_⟩
      · rw [hT, hz1, Matrix.sub_apply, Matrix.sub_apply, hbMf (j + 1) hj2, hbMf j (by omega)]
      · rw [hz2]
        have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
          (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
        rw [hπ]
        have hb1 : (j + 1) * p + (i.val - (d)) < N + 1 := by
          have := hfitN (j + 1) hj2; omega
        have hb2 : (j + 1) * p + i.val < N + 1 := by
          have := hfitN (j + 1) hj2; omega
        have ha1 : j * p + (i.val - (d)) < N + 1 := by
          have := hfitN j (by omega); omega
        have ha2 : j * p + i.val < N + 1 := by
          have := hfitN j (by omega); omega
        unfold edgeBit seatBit
        rw [if_pos hdi, dif_pos ⟨hb1, hb2⟩, dif_pos ⟨ha1, ha2⟩]
        rfl
    · refine ⟨0, ?_, ?_⟩
      · rw [map_zero, shift_mul_apply (K := CohField), dif_neg hdi, mul_zero]
      · unfold edgeBit
        rw [if_neg hdi]
        simp
  choose y hy using hex
  have key := cleared_square_identity (privatePhysicalLocal cU) hinj
    (privatePhysicalLocal cU (selectedBirthMonic cU))
    (fun i => (T * (A false (j + 1) - A false j)) i i)
    (cc false 1 (d) 0 - cc true 1 (d) 0) hx y (zmf - zmt)
    (fun i => (hy i).1) hm cU.regularResidue
  simp only [(hy _).2, map_sub, hrmf, hrmt] at key
  have hsb : seatBit Rmf (1 * p) (1 * p + (d)) (cellSchur U) =
      placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + (d), hp2'⟩ (cellSchur U) :=
    dif_pos ⟨hp1, hp2'⟩
  rw [hsb]
  have hsum1' : ((placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + (d), hp2'⟩ (cellSchur U) : ℤ) :
      OtherField cU.top) +
      ((placedBit Rmt ⟨1 * p, hp1⟩ ⟨1 * p + (d), hp2'⟩ (cellSchur U) : ℤ) :
        OtherField cU.top) = 1 := by exact_mod_cast hsum1
  have hfin : (((∑ i : Fin (w + 1), (edgeBit Rmf p (d) j (cellSchur U) i.val) ^ 2 : ℤ)) :
      OtherField cU.top) =
      ((((2 * placedBit Rmf ⟨1 * p, hp1⟩ ⟨1 * p + (d), hp2'⟩ (cellSchur U) - 1) *
        ∑ i : Fin (w + 1), edgeBit Rmf p (d) j (cellSchur U) i.val : ℤ)) :
          OtherField cU.top) := by
    push_cast
    push_cast at key
    simp only [neg_sq, Finset.sum_neg_distrib] at key
    linear_combination key - (∑ i : Fin (w + 1),
      ((edgeBit Rmf p (d) j (cellSchur U) i.val : ℤ) : OtherField cU.top)) * hsum1'
  exact_mod_cast hfin

end SkewRestorationBash
