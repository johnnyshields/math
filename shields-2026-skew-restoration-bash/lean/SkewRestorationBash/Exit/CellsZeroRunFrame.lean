/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroRuns
import SkewRestorationBash.Exit.CellsGrid0Mate
import SkewRestorationBash.Exit.CellsFreeHeadTangent
import SkewRestorationBash.Exit.CellsRunInputs

/-!
# The zero-bit grid statement of a frame

`noBadZeroGrids_of_frame` is `noBadZeroGrids_of_entering_exit` with its inputs taken from a frame
`CellsFrameData`: the native reads, the tables, the pair data (`hg0`, `hh0`, the low raws of the
gauges and of the defect row), the gauges of the four reads, the grid-`0` windows
(`grid0_windows_of_frame`), the native contact at the first node of a run
(`nativeContactAt_of_grid0Rows`) and the first-grid inputs `hΔ`, `hcal`, which follow from
`FreeHeadTangentNative` of the three reads `H`, `F`, `rotate F`.  What remains is stated as binders:
the nonspanning zero tables `hzN`, `hzO`, `FreeHeadTangentNative`, and the entering and exit
equations of a maximal zero-bad run.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

theorem centralNativeCellProduct_coeff_zero {η : MarkedInner} {s t : ℤ} {C H : Diagram}
    (D : CellsFrameData η s t C H) :
    PowerSeries.coeff 0 (centralNativeCellProduct η) = 1 := by
  have h := D.pd.hT
  rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, D.pd.hg0, D.pd.hh0, mul_one]

theorem noBadZeroGrids_of_frame {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hw : 0 < η.width) (D : CellsFrameData η s t C H)
    (hzN : 0 ∉ D.N.zero.cols ∨ Fin.last η.width ∉ D.N.zero.rows ∨ D.N.zero.HasZeroCut)
    (hzO : 0 ∉ D.O.zero.cols ∨ Fin.last η.width ∉ D.O.zero.rows ∨ D.O.zero.HasZeroCut)
    (hFHH : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
        η.period.toNat)
    (hFHF : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      FreeHeadTangentNative (η.period.toNat + η.width) hFT D.N (centralNativeCellProduct η)
        η.period.toNat)
    (hFHFr : ∀ {n : ℕ} (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      FreeHeadTangentNative (η.period.toNat + η.width) hFrT D.O (centralNativeCellProduct η)
        η.period.toNat)
    (hrun : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ), b + 2 ≤ e → e ≤ span C →
      (∀ g, b < g → g < e →
        IsZeroBadGrid C hFT hHT η.period.toNat η.width g) →
      ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) b →
      ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) e →
      ¬ WeakFreeEndedRun (H := H) hFT (rotate_top (hη.1.isConnectedSkew_compose hC) hFT) hHT
        η.period.toNat η.width (span C) b e →
      FourFreeAt (η.compose C) H η.period.toNat η.width 1 ∧
      (∀ d < η.width,
        (∀ j ≤ (e - b - 1) + 1, ∀ a c : Fin (η.width + 1), a.val + (d + 1) ≤ c.val →
          RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) j a c = 0) →
        1 ≤ e - b - 1 →
        RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) 1 *
          runK D.N D.O (gapRow η.width (centralNativeCellProduct η)) d = 0) ∧
      (∀ d < η.width,
        (∀ j ≤ (e - b - 1) + 1, ∀ a c : Fin (η.width + 1), a.val + (d + 1) ≤ c.val →
          RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) j a c = 0) →
        1 ≤ e - b - 1 →
        runK' D.N D.O (gapRow η.width (centralNativeCellProduct η)) d *
          RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1) = 0)) :
    NoBadZeroGrids η C H := by
  classical
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hT0 := centralNativeCellProduct_coeff_zero D
  have hcal : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (d : ℕ) (hd : d < η.width + 1),
      ∀ i, centralInfinity (η.period.toNat + η.width) ((((D.N.zeroModel - D.O.zeroModel) -
        (headWin hFT η.period.toNat η.width 1 -
          headWin (rotate_top hF hFT) η.period.toNat η.width 1)) *ᵥ
            tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1 := by
    intro n hFT d hd
    exact first_grid_cal_lt_one_of_tangent hFT (rotate_top hF hFT) D.N D.O _ hT0 (hFHF hFT)
      (hFHFr _) d hd
  have hΔ : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (d : ℕ) (hd : d < η.width + 1),
      ∀ i, centralInfinity (η.period.toNat + η.width) (((headWin hHT η.period.toNat η.width 1 -
        headWin hFT η.period.toNat η.width 1) *ᵥ
          tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1 := by
    intro n hFT hHT d hd
    exact first_grid_diff_lt_one_of_tangent hFT hHT D.N _ hT0 (hFHH hHT) (hFHF hFT) d hd
  have hwn : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      η.width + 1 ≤ n + 1 := by
    intro n hFT
    have hs : 0 < span C := by exact_mod_cast SkewGluing.span_pos hC
    have := grid_fit hη.1 hC hFT 0 hs
    simpa using this
  have hL0 : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      headWin hHT η.period.toNat η.width 0 = headWin hFT η.period.toNat η.width 0 := by
    intro n hFT hHT
    exact (grid0_windows_of_frame hη hq hC hH hwhole D hFT (rotate_top hF hFT) hHT
      (rotate_top hH hHT) (hwn hFT)).1
  have hR0 : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      headWin (rotate_top hH hHT) η.period.toNat η.width 0 =
        headWin (rotate_top hF hFT) η.period.toNat η.width 0 := by
    intro n hFT hHT
    exact (grid0_windows_of_frame hη hq hC hH hwhole D hFT (rotate_top hF hFT) hHT
      (rotate_top hH hHT) (hwn hFT)).2
  have hrun' : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ), b + 2 ≤ e → e ≤ span C →
      (∀ g, b < g → g < e →
        IsZeroBadGrid C hFT hHT η.period.toNat η.width g) →
      ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) b →
      ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) e →
      ¬ WeakFreeEndedRun (H := H) hFT (rotate_top hF hFT) hHT
        η.period.toNat η.width (span C) b e →
      FourFreeAt (η.compose C) H η.period.toNat η.width 1 ∧
      NativeContactAt hFT (rotate_top hF hFT) η.period.toNat η.width (b + 1) ∧
      (∀ d < η.width,
        (∀ j ≤ (e - b - 1) + 1, ∀ a c : Fin (η.width + 1), a.val + (d + 1) ≤ c.val →
          RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) j a c = 0) →
        1 ≤ e - b - 1 →
        RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) 1 *
          runK D.N D.O (gapRow η.width (centralNativeCellProduct η)) d = 0) ∧
      (∀ d < η.width,
        (∀ j ≤ (e - b - 1) + 1, ∀ a c : Fin (η.width + 1), a.val + (d + 1) ≤ c.val →
          RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) j a c = 0) →
        1 ≤ e - b - 1 →
        runK' D.N D.O (gapRow η.width (centralNativeCellProduct η)) d *
          RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1) = 0) := by
    intro n hFT hHT b e hbe heM hbad hnb hne hnfree
    obtain ⟨h1free, hent, hexit⟩ := hrun hFT hHT b e hbe heM hbad hnb hne hnfree
    refine ⟨h1free, ?_, hent, hexit⟩
    have hFrT := rotate_top hF hFT
    have hfit : ∀ g, 1 ≤ g → g ≤ b + 1 → g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
      fun g _ h => grid_fit hη.1 hC hFT g (by omega)
    have hnode : ∀ g, b < g → g ≤ b + 1 → FourFreeAt (η.compose C) H η.period.toNat
        η.width g := fun g h1 h2 => (isBadGrid_iff.mp (hbad g h1 (by omega)).1).1
    have hzz : ∀ g, b < g → g ≤ b + 1 → Xw C (g : ℤ) = 0 ∧ Yw C (g : ℤ) = 0 ∧
        Xw (rotate C) (g : ℤ) = 0 ∧ Yw (rotate C) (g : ℤ) = 0 := by
      intro g h1 h2
      have hz := hbad g h1 (by omega)
      have hn := hnode g h1 h2
      have hgC : g < span C := by omega
      have e1 := source_bit_of_free hη hph hq hC (by omega) hgC hF hn.2.2.1
      have e2 := source_bit_of_free_rotate hη hph hq hC (by omega) hgC hn.2.2.2
      exact ⟨hz.2.1, by rw [← e1]; exact hz.2.1, hz.2.2, by rw [← e2]; exact hz.2.2⟩
    obtain ⟨hzF, hzFr⟩ := source_zero_nodes hη hph hq hC hFT hFrT hfit (by omega) D.N D.O
      D.tableZ D.tableZR (D.readF.gauge hFT).1 (D.readFr.gauge hFrT).1 hzz
      (fun g h1 h2 => (hnode g h1 h2).2.2.1) (fun g h1 h2 => (hnode g h1 h2).2.2.2)
    exact nativeContactAt_of_grid0Rows hFT hFrT D.N D.O (hzF (b + 1) (by omega) le_rfl)
      (hzFr (b + 1) (by omega) le_rfl)
      (grid0Rows_of_frame hη hph hq hC hC.2.1 D hFT hFrT (hwn hFT))
  intro n g hFT hHT h1 hgC hfF hfFr hfH hfHr hx hxr
  exact noBadZeroGrids_of_entering_exit hη hph hq hC hH hwhole hw D.N D.O D.tableZ D.tableZR
    (gapRow η.width (centralNativeCellProduct η)) (η.period.toNat + η.width) D.pd.hw D.pd.hg0
    D.pdR.hg0 hzN hzO D.pd.hgL' D.pdR.hgL' (gapRow_omits_of_pair D.pd)
    (fun hHT => (D.readH.gauge hHT).1) (fun hFT => (D.readF.gauge hFT).1)
    (fun hFrT => (D.readFr.gauge hFrT).1) hcal hΔ hL0 hR0 hrun' hFT hHT h1 hgC hfF hfFr hfH hfHr hx hxr

end SkewRestorationBash
