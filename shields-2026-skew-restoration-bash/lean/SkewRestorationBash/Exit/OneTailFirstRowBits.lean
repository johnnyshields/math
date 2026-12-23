/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailMateStationary
import SkewRestorationBash.Exit.OneTailFirstRowResidue
import SkewRestorationBash.Exit.OneTailTerminalPrime
import SkewRestorationBash.Exit.OneTailReaderUnique


/-!
# The placed bits of the mate at the first-row corner sum to one

At the interior grid site \(1\), the offset-\(d\) first-row corner of the two readings of the
mate carries the connected terminal prime \(\pi\) in exactly one of them.  Over the four reads
(mate and source, both readings) at the selected prime of the terminal component, the
residues of the cleared corner entries satisfy the same-index sum identity; the forward source has
no corner there and the turned source has the pole entry of the forward cap.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The first-row data of a reader start `c` and a terminal prime `U` of the source. -/
def FirstRowSpec {χ : Chart} {H : Diagram} {N : ℕ}
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U) : Prop :=
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) ∧
      (∀ j, j ≤ span χ.D → ∀ a b : Fin (χ.ω.width + 1),
        a.val + (χ.ω.width - c.val) < b.val →
        padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width a b =
          padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat)
            χ.ω.width a b) ∧
      0 < c.val ∧ c.val < χ.ω.width ∧ span U = χ.ω.width - c.val ∧
      ∃ cU : SelectedCoordinate U hU,
        ∀ (h1 : 1 * χ.ω.period.toNat < N + 1)
          (h2 : 1 * χ.ω.period.toNat + (χ.ω.width - c.val) < N + 1),
          (placedBit (oneTailOriginalRead H hH hNH false) ⟨1 * χ.ω.period.toNat, h1⟩
              ⟨1 * χ.ω.period.toNat + (χ.ω.width - c.val), h2⟩ (cellSchur U) +
            placedBit (oneTailOriginalRead H hH hNH true) ⟨1 * χ.ω.period.toNat, h1⟩
              ⟨1 * χ.ω.period.toNat + (χ.ω.width - c.val), h2⟩ (cellSchur U) = 1) ∧
          ∀ j₀ : Fin (χ.ω.width + 1), j₀.val = χ.ω.width - c.val →
            ∃ zmf zmt zst : cU.RegularRing,
              privatePhysicalLocal cU zmf = privatePhysicalLocal cU (selectedBirthMonic cU) *
                noTailWindow (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
                  (χ.ω.width + 1) 0 j₀ ∧
              privatePhysicalLocal cU zmt = privatePhysicalLocal cU (selectedBirthMonic cU) *
                noTailWindow (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat)
                  (χ.ω.width + 1) 0 j₀ ∧
              cU.regularResidue zmf = -((placedBit (oneTailOriginalRead H hH hNH false)
                ⟨1 * χ.ω.period.toNat, h1⟩ ⟨1 * χ.ω.period.toNat + (χ.ω.width - c.val), h2⟩
                (cellSchur U) : ℤ) : OtherField cU.top) ∧
              cU.regularResidue zmt = -((placedBit (oneTailOriginalRead H hH hNH true)
                ⟨1 * χ.ω.period.toNat, h1⟩ ⟨1 * χ.ω.period.toNat + (χ.ω.width - c.val), h2⟩
                (cellSchur U) : ℤ) : OtherField cU.top) ∧
              privatePhysicalLocal cU zst = privatePhysicalLocal cU (selectedBirthMonic cU) *
                noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) (1 * χ.ω.period.toNat)
                  (χ.ω.width + 1) 0 j₀ ∧
              cU.regularResidue zst = -1

/-- **The first-row corner bits of the mate sum to one.** -/
theorem mate_first_row_bit_sum {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  obtain ⟨c, hcR, hc0, hcw, hstat⟩ :=
    mate_stationary_above_terminal_span hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  obtain ⟨c', hcR', -, -, hXint, hcorner, hYeq, -, -, -, hSrc⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hcutF : HasPhysicalSquareCutBefore F₀ (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc : c' = c := BlockCorner.ReaderStart.unique (hcR' hcutF) (hcR hcutF)
  subst hcc
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ :=
    BlockCorner.source_terminal_prime hF hNF hcutF (hcR hcutF)
  refine ⟨c', U, hU, ?_⟩
  unfold FirstRowSpec
  refine ⟨hcR, hstat, hc0, hcw, hspanU, ?_⟩
  have hd0 : 0 < p := by omega
  have hfit : ∀ i, i < M → i * p + (w + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hfit1 : 1 * p + (w + 1) ≤ N + 1 := hfit 1 (by omega)
  have hfit0 : 0 * p + (w + 1) ≤ N + 1 := hfit 0 (by omega)
  have hfit0' : 0 + (w + 1) ≤ N + 1 := by omega
  have hfitP : ∀ i, i ≤ M → i * p + (w + 1) ≤ N + 1 + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p hi
    omega
  let G := (cellProfile H).2
  let Gs := (cellProfile F₀).2
  -- the four reads
  let Rmf := oneTailOriginalRead H hH hNH false
  let Rmt := oneTailOriginalRead H hH hNH true
  let Rsf := oneTailOriginalRead F₀ hF hNF false
  let Rst := oneTailOriginalRead F₀ hF hNF true
  have cutsOf : ∀ (D : Diagram) (g : OrdinaryRibbonGridCuts D M p w),
      HasPhysicalSquareCutBefore D (0 + (w + 1)) ∧ HasPhysicalSquareCutBefore D (1 * p) ∧
        HasPhysicalSquareCutBefore D (1 * p + (w + 1)) := by
    intro D g
    refine ⟨?_, g.1 1 (by omega) (by omega), ?_⟩
    · simpa [Nat.add_assoc] using g.2 0 (by omega)
    · simpa only [Nat.add_assoc] using g.2 1 (by omega)
  let cU : SelectedCoordinate U hU := (exists_selectedCoordinate hU).some
  refine ⟨cU, fun h1 h2 => ?_⟩
  have hspanU' : CornerGluing.span U = w - c'.val := hspanU
  let j₀ : Fin (w + 1) := ⟨w - c'.val, by omega⟩
  have hj₀ : j₀.val = CornerGluing.span U := hspanU'.symm
  have hSchur : Gs.schur = G.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  let Qm := padSource G hHTop
  let Qs := padSource Gs hFTop
  have hNode : ∀ j, padWin (Qm false) (j * p) w + padWin (Qm true) (j * p) w =
      padWin (Qs false) (j * p) w + padWin (Qs true) (j * p) w := fun j =>
    padWin_add_eq (padded_whole_normalized_pair Gs G hFTop hHTop hSchur)
  have hbMf : ∀ j, j < M → noTailWindow Rmf (j * p) (w + 1) = padWin (Qm false) (j * p) w :=
    fun j hj => (padWin_eq_band_false hH hNH hHTop (hfit j hj)).symm
  have hbMt : ∀ j, j < M → noTailWindow Rmt (j * p) (w + 1) = padWin (Qm true) (j * p) w :=
    fun j hj => (padWin_eq_band_true hH hNH hHTop (hfit j hj)).symm
  have hbSf : ∀ j, j < M → noTailWindow Rsf (j * p) (w + 1) = padWin (Qs false) (j * p) w :=
    fun j hj => (padWin_eq_band_false hF hNF hFTop (hfit j hj)).symm
  have hbSt : ∀ j, j < M → noTailWindow Rst (j * p) (w + 1) = padWin (Qs true) (j * p) w :=
    fun j hj => (padWin_eq_band_true hF hNF hFTop (hfit j hj)).symm
  -- the four changes have no entry above the offset
  have dmf : ∀ i k : Fin (w + 1), i.val + (w - c'.val) < k.val →
      (padWin (Qm false) (1 * p) w - padWin (Qm false) (0 * p) w) i k = 0 := by
    intro i k h
    rw [Matrix.sub_apply, hstat 1 (by omega) i k h, sub_self]
  have dsf : ∀ i k : Fin (w + 1), i.val + (w - c'.val) < k.val →
      (padWin (Qs false) (1 * p) w - padWin (Qs false) (0 * p) w) i k = 0 := by
    intro i k h
    rw [hXint 1 (by omega) (by omega), sub_self]; rfl
  have dst : ∀ i k : Fin (w + 1), i.val + (w - c'.val) < k.val →
      (padWin (Qs true) (1 * p) w - padWin (Qs true) (0 * p) w) i k = 0 := fun i k h =>
    hSrc true 0 1 (by omega) i k h
  have dmt : ∀ i k : Fin (w + 1), i.val + (w - c'.val) < k.val →
      (padWin (Qm true) (1 * p) w - padWin (Qm true) (0 * p) w) i k = 0 := by
    intro i k h
    have h1 := congrFun (congrFun (hNode 1) i) k
    have h0 := congrFun (congrFun (hNode 0) i) k
    have e1 := dmf i k h
    have e2 := dsf i k h
    have e3 := dst i k h
    simp only [Matrix.add_apply, Matrix.sub_apply] at h1 h0 e1 e2 e3 ⊢
    linear_combination h1 - h0 - e1 + e2 + e3
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hcutR : ∀ (R : NoTailRead N) (Wb Wa : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      noTailWindow R (1 * p) (w + 1) = Wb → noTailWindow R 0 (w + 1) = Wa →
      (∀ i k : Fin (w + 1), i.val + (w - c'.val) < k.val → (Wb - Wa) i k = 0) →
      BalancedPrivateUpperCut (CornerGluing.span U)
        (noTailWindow R (1 * p) (w + 1) - noTailWindow R 0 (w + 1)) := by
    intro R Wb Wa h1 h2 h i k hik
    rw [h1, h2]
    exact h i k (by rw [hspanU'] at hik; exact hik)
  have cH' := cutsOf H cH
  have cHr' := cutsOf (rotate H) cHr
  have cF' := cutsOf F₀ cF
  have cFr' := cutsOf (rotate F₀) cFr
  obtain ⟨zmf, hzmf, hrmf⟩ := first_row_corner_residue cU Rmf hH hfit1 (by omega)
    cH'.1 cH'.2.1 cH'.2.2
    (hcutR Rmf _ _ (hbMf 1 (by omega)) ((hz0 Rmf).trans (hbMf 0 (by omega))) dmf) j₀ hj₀
  obtain ⟨zmt, hzmt, hrmt⟩ := first_row_corner_residue cU Rmt (isConnectedSkew_rotate hH)
    hfit1 (by omega) cHr'.1 cHr'.2.1 cHr'.2.2
    (hcutR Rmt _ _ (hbMt 1 (by omega)) ((hz0 Rmt).trans (hbMt 0 (by omega))) dmt) j₀ hj₀
  obtain ⟨zsf, hzsf, hrsf⟩ := first_row_corner_residue cU Rsf hF hfit1 (by omega)
    cF'.1 cF'.2.1 cF'.2.2
    (hcutR Rsf _ _ (hbSf 1 (by omega)) ((hz0 Rsf).trans (hbSf 0 (by omega))) dsf) j₀ hj₀
  obtain ⟨zst, hzst, hrst⟩ := first_row_corner_residue cU Rst (isConnectedSkew_rotate hF)
    hfit1 (by omega) cFr'.1 cFr'.2.1 cFr'.2.2
    (hcutR Rst _ _ (hbSt 1 (by omega)) ((hz0 Rst).trans (hbSt 0 (by omega))) dst) j₀ hj₀
  have hinj := private_physical_local_injective cU
  have hnode1 := congrFun (congrFun (hNode 1) 0) j₀
  simp only [Matrix.add_apply] at hnode1
  have key : noTailWindow Rmf (1 * p) (w + 1) 0 j₀ + noTailWindow Rmt (1 * p) (w + 1) 0 j₀ =
      noTailWindow Rsf (1 * p) (w + 1) 0 j₀ + noTailWindow Rst (1 * p) (w + 1) 0 j₀ := by
    rw [hbMf 1 (by omega), hbMt 1 (by omega), hbSf 1 (by omega), hbSt 1 (by omega)]
    exact hnode1
  have hsum : zmf + zmt = zsf + zst := by
    apply hinj
    calc privatePhysicalLocal cU (zmf + zmt) =
          privatePhysicalLocal cU (selectedBirthMonic cU) *
            (noTailWindow Rmf (1 * p) (w + 1) 0 j₀ + noTailWindow Rmt (1 * p) (w + 1) 0 j₀) := by
          rw [map_add, hzmf, hzmt, mul_add]
      _ = privatePhysicalLocal cU (selectedBirthMonic cU) *
            (noTailWindow Rsf (1 * p) (w + 1) 0 j₀ + noTailWindow Rst (1 * p) (w + 1) 0 j₀) := by
          rw [key]
      _ = privatePhysicalLocal cU (zsf + zst) := by
          rw [map_add, hzsf, hzst, mul_add]
  have hres := congrArg cU.regularResidue hsum
  rw [map_add, map_add, hrmf, hrmt, hrsf, hrst] at hres
  have hsf0 : noTailWindow Rsf (1 * p) (w + 1) 0 j₀ = 0 := by
    rw [hbSf 1 (by omega), hXint 1 (by omega) (by omega), ← hbSf 0 (by omega), ← hz0 Rsf]
    exact window_zero_first_row Rsf hfit0' cF'.1 j₀
  have hzsf0 : zsf = 0 := by
    apply hinj
    rw [hzsf, hsf0, mul_zero, map_zero]
  rw [hzsf0, map_zero] at hrsf
  have hst0 : noTailWindow Rst (1 * p) (w + 1) 0 j₀ =
      noTailWindow Rsf 0 (w + 1) c' (Fin.last w) := by
    rw [hbSt 1 (by omega), hz0 Rsf, hbSf 0 (by omega)]
    exact hcorner j₀ c' rfl rfl
  have hcapmap := ordinary_one_tail_actual_cap_window_map Rsf hN hwp hM cF
    (OneTailActualCap.ofCut F₀ w hcutF)
  have hXc : ∀ a : Fin (w + 1), a.val < c'.val →
      noTailWindow Rsf 0 (w + 1) a (Fin.last w) = 0 := by
    intro a ha
    have h1 := congrFun (congrFun hcapmap a) (Fin.last w)
    rw [hz0 Rsf]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding (((hcR hcutF).column hw).1 a ha)).trans (map_zero _)
  have h0cut : HasPhysicalSquareCutBefore Rsf.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨hg, hwin⟩ := ordinary_private_raw_window Rsf hfit0' h0cut cF'.1
  have hcorner_raw : noTailWindow Rsf 0 (w + 1) c' (Fin.last w) =
      ordinaryPrivateRaw Rsf ⟨c'.val, hcN⟩ ⟨w, hwN⟩ := by
    have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg
      ((ordinaryPrivateRaw Rsf).submatrix (strideWindow hfit0') (strideWindow hfit0')) c'
      (fun b hb => by rw [← hwin]; exact hXc b hb)
    rw [hwin, h1]
    simp only [Matrix.submatrix_apply]
    congr 1 <;> exact Fin.ext (by simp [strideWindow])
  obtain ⟨zc, hzc, hrc⟩ := ordinary_private_raw_span_residue cU Rsf hF ⟨c'.val, hcN⟩ ⟨w, hwN⟩
    hc0 (by change w = c'.val + CornerGluing.span U; rw [hspanU']; omega)
  have hπ : CornerGluing.cellSchur U hU.1 = cellSchur U :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
  have hzst_eq : zst = zc := by
    apply hinj
    rw [hzst, hzc, hst0, hcorner_raw]
  rw [if_pos (by rw [hπ]; exact hprime)] at hrc
  have hzst_res : cU.regularResidue zst = -1 := by rw [hzst_eq]; exact hrc
  rw [hzst_eq, hrc] at hrst
  rw [← hπ]
  have e1 : ((placedBit Rsf (strideWindow hfit1 0) (strideWindow hfit1 j₀)
      (CornerGluing.cellSchur U hU.1) : ℤ) : OtherField cU.top) = 0 := by
    exact_mod_cast (neg_eq_zero.mp hrsf.symm)
  have e2 : ((placedBit Rst (strideWindow hfit1 0) (strideWindow hfit1 j₀)
      (CornerGluing.cellSchur U hU.1) : ℤ) : OtherField cU.top) = 1 := by
    exact_mod_cast (neg_inj.mp hrst.symm)
  have e3 : (((placedBit Rmf (strideWindow hfit1 0) (strideWindow hfit1 j₀)
      (CornerGluing.cellSchur U hU.1) + placedBit Rmt (strideWindow hfit1 0)
      (strideWindow hfit1 j₀) (CornerGluing.cellSchur U hU.1) : ℤ)) : OtherField cU.top) = 1 := by
    push_cast
    linear_combination -hres + e1 + e2
  refine ⟨by exact_mod_cast e3, fun j₀' hj₀' => ?_⟩
  have hjj : j₀' = j₀ := Fin.ext hj₀'
  subst hjj
  refine ⟨zmf, zmt, zst, hzmf, hzmt, ?_, ?_, hzst, hzst_res⟩
  · exact hrmf
  · exact hrmt

end SkewRestorationBash
