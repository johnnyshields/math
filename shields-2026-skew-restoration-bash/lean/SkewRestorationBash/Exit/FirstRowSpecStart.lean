/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailFirstRowBits

/-!
# A first-row spec carries its prime at the source cap corner

The terminal prime `U` of a `FirstRowSpec` is carried by the forward source reading at the cap
corner `(c, w)`.  The spec records that the entry of the turned source at the first-row corner of
site 1 has residue `-1` at the prime of `U`; that entry is the forward cap corner entry
(`source_window_increments`), whose residue at the prime of span `w - c` is `-1` exactly when the
corner is a placed copy (`ordinary_private_raw_span_residue`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

theorem firstRowSpec_start {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) {c : Fin (χ.ω.width + 1)} {U : Diagram} {hU : IsConnectedSkew U}
    (hspec : FirstRowSpec hF hNF hH hNH hHTop c U hU) :
    ∃ (hc : c.val < N + 1) (hw : χ.ω.width < N + 1),
      OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨c.val, hc⟩ ⟨χ.ω.width, hw⟩ (CornerGluing.cellSchur U hU.1) := by
  classical
  obtain ⟨hcRs, hstat, hc0, hcw, hspanU, cU, hbits⟩ := hspec
  set p := χ.ω.period.toNat with hp
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  obtain ⟨c', hcR', -, -, hXint, hcorner, hYeq, -, -, -, hSrc⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + χ.ω.width := hNF.symm.trans hFspan
  have hcutF : HasPhysicalSquareCutBefore F₀ (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc : c' = c := BlockCorner.ReaderStart.unique (hcR' hcutF) (hcRs hcutF)
  subst hcc
  have hd0 : 0 < p := by omega
  have hMp : 0 < M * p := Nat.mul_pos (by omega) hd0
  have hcN : c'.val < N + 1 := by omega
  have hwN : χ.ω.width < N + 1 := by omega
  refine ⟨hcN, hwN, ?_⟩
  have hfit : ∀ i, i < M → i * p + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hfit1 : 1 * p + (χ.ω.width + 1) ≤ N + 1 := hfit 1 (by omega)
  have hfit0 : 0 * p + (χ.ω.width + 1) ≤ N + 1 := hfit 0 (by omega)
  have hfit0' : 0 + (χ.ω.width + 1) ≤ N + 1 := by omega
  let Rsf := oneTailOriginalRead F₀ hF hNF false
  let Rst := oneTailOriginalRead F₀ hF hNF true
  have hspanU' : CornerGluing.span U = χ.ω.width - c'.val := hspanU
  let j₀ : Fin (χ.ω.width + 1) := ⟨χ.ω.width - c'.val, by omega⟩
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (χ.ω.width + 1) = noTailWindow R (0 * p) (χ.ω.width + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hSchur : (cellProfile F₀).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hbSf : ∀ j, j < M → noTailWindow Rsf (j * p) (χ.ω.width + 1) =
      padWin (padSource (cellProfile F₀).2 hFTop false) (j * p) χ.ω.width :=
    fun j hj => (padWin_eq_band_false hF hNF hFTop (hfit j hj)).symm
  have hbSt : ∀ j, j < M → noTailWindow Rst (j * p) (χ.ω.width + 1) =
      padWin (padSource (cellProfile F₀).2 hFTop true) (j * p) χ.ω.width :=
    fun j hj => (padWin_eq_band_true hF hNF hFTop (hfit j hj)).symm
  have hst0 : noTailWindow Rst (1 * p) (χ.ω.width + 1) 0 j₀ =
      noTailWindow Rsf 0 (χ.ω.width + 1) c' (Fin.last χ.ω.width) := by
    rw [hbSt 1 (by omega), hz0 Rsf, hbSf 0 (by omega)]
    exact hcorner j₀ c' rfl rfl
  have hcapmap := ordinary_one_tail_actual_cap_window_map Rsf hN hwp hM cF
    (OneTailActualCap.ofCut F₀ χ.ω.width hcutF)
  have hXc : ∀ a : Fin (χ.ω.width + 1), a.val < c'.val →
      noTailWindow Rsf 0 (χ.ω.width + 1) a (Fin.last χ.ω.width) = 0 := by
    intro a ha
    have h1 := congrFun (congrFun hcapmap a) (Fin.last χ.ω.width)
    rw [hz0 Rsf]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding (((hcRs hcutF).column hw).1 a ha)).trans (map_zero _)
  have h0cut : HasPhysicalSquareCutBefore Rsf.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have cF1 : HasPhysicalSquareCutBefore F₀ (0 + (χ.ω.width + 1)) := by
    simpa [Nat.add_assoc] using cF.2 0 (by omega)
  obtain ⟨hg, hwin⟩ := ordinary_private_raw_window Rsf hfit0' h0cut cF1
  have hcorner_raw : noTailWindow Rsf 0 (χ.ω.width + 1) c' (Fin.last χ.ω.width) =
      ordinaryPrivateRaw Rsf ⟨c'.val, hcN⟩ ⟨χ.ω.width, hwN⟩ := by
    have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg
      ((ordinaryPrivateRaw Rsf).submatrix (strideWindow hfit0') (strideWindow hfit0')) c'
      (fun b hb => by rw [← hwin]; exact hXc b hb)
    rw [hwin, h1]
    simp only [Matrix.submatrix_apply]
    congr 1 <;> exact Fin.ext (by simp [strideWindow])
  obtain ⟨zc, hzc, hrc⟩ := ordinary_private_raw_span_residue cU Rsf hF ⟨c'.val, hcN⟩ ⟨χ.ω.width, hwN⟩
    hc0 (by change χ.ω.width = c'.val + CornerGluing.span U; rw [hspanU']; omega)
  have h1p : 1 * p < N + 1 := by omega
  have h2p : 1 * p + (χ.ω.width - c'.val) < N + 1 := by omega
  obtain ⟨-, hj⟩ := hbits h1p h2p
  obtain ⟨zmf, zmt, zst, -, -, -, -, hzst, hzstres⟩ := hj j₀ rfl
  have hinj := private_physical_local_injective cU
  have hzst_eq : zst = zc := by
    apply hinj
    rw [hzst, hzc, hst0, hcorner_raw]
  rw [hzst_eq] at hzstres
  by_contra hnp
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnp), hzstres] at hrc
  exact neg_ne_zero.mpr one_ne_zero hrc

end SkewRestorationBash
