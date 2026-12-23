/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap
import SkewRestorationBash.LiveCapAssembly
import SkewRestorationBash.OrdinaryParityRestore
import SkewRestorationBash.OrdinaryCapLabels
import SkewRestorationBash.OrdinaryTailCutoff

/-!
# Balanced nonspanning reference calibration

For `rs:balanced-calibration`, the cap, live head and nonspanning zero choice are separate
physical solves. The comparison uses the sum of the true cap matrices and the inclusive
whole and centered products, not equality of either mate gauge separately. The exact EBC
endpoints and the zero-pair defect constraints are supplied before taking any energy limit.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

section References

variable {K : Type*} [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries K
local notation "e₀" => (Pi.single 0 1 : Seat → K)
local notation "eₜ" => (Pi.single (Fin.last w) 1 : Seat → K)

/-- Coefficient comparison on the full retained marked band, including degree `w`. -/
def BalancedCapBandEq (w : ℕ) (a b : PowerSeries K) : Prop :=
  ∀ j ≤ w, PowerSeries.coeff j a = PowerSeries.coeff j b

private theorem band_tensor_eq {a b : PS} (h : BalancedCapBandEq w a b) :
    coframeTensor w 1 a = coframeTensor w 1 b := by
  apply Matrix.ext
  intro i j
  have hj := h j.rev.val (Nat.lt_succ_iff.mp j.rev.isLt)
  simp only [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, hj]

private theorem band_row_cross_sum (χ : K) (g h R S d e : PS)
    (hg : g = R + PowerSeries.C χ * d) (hh : h = S + PowerSeries.C χ * e)
    (hz : ∀ n ≤ w, PowerSeries.coeff n (d * e) = 0) :
    BalancedCapBandEq w (S * g + R * h) (R * S + g * h) := by
  intro n hn
  have he : S * g + R * h = R * S + g * h - (PowerSeries.C χ)^2 * (d * e) := by
    rw [hg, hh]
    ring
  rw [he, map_sub, pow_two, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    hz n hn, mul_zero, mul_zero, sub_zero]

private theorem band_tensor_add (p q : PS) :
    coframeTensor w 1 (p + q) = coframeTensor w 1 p + coframeTensor w 1 q := by
  apply Matrix.ext
  intro i j
  simp only [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, map_add,
    Matrix.add_apply, mul_add]

/-- The paired complete live references are equal once the original cap sums and both
inclusive products match. This calculation keeps the two affine caps in their own frames. -/
theorem ordinary_balanced_live_ref_sum (χ : K) (hχ : χ ≠ 0)
    {g h R S d e g' h' R' S' d' e' : PS}
    (hg : g = R + PowerSeries.C χ * d) (hh : h = S + PowerSeries.C χ * e)
    (hg' : g' = R' + PowerSeries.C χ * d') (hh' : h' = S' + PowerSeries.C χ * e')
    (hz : ∀ n ≤ w, PowerSeries.coeff n (d * e) = 0)
    (hz' : ∀ n ≤ w, PowerSeries.coeff n (d' * e') = 0)
    (hB : BalancedCapBandEq w (g * h) (g' * h'))
    (hB₀ : BalancedCapBandEq w (R * S) (R' * S'))
    {I J I' J' V W V' W' : Mat} (hcap : I + J = I' + J')
    (hV : χ • V = χ • I - coframeTensor w 1 (S * g))
    (hW : χ • W = χ • J - coframeTensor w 1 (R * h))
    (hV' : χ • V' = χ • I' - coframeTensor w 1 (S' * g'))
    (hW' : χ • W' = χ • J' - coframeTensor w 1 (R' * h')) :
    V + W = V' + W' := by
  have hb : BalancedCapBandEq w (S * g + R * h) (S' * g' + R' * h') := by
    intro n hn
    rw [band_row_cross_sum (w := w) χ g h R S d e hg hh hz n hn,
      band_row_cross_sum (w := w) χ g' h' R' S' d' e' hg' hh' hz' n hn,
      map_add, map_add, hB₀ n hn, hB n hn]
  have ht := band_tensor_eq hb
  rw [band_tensor_add, band_tensor_add] at ht
  have he : χ • (V + W) = χ • (V' + W') := by
    rw [smul_add, smul_add, hV, hW, hV', hW']
    calc
      _ = χ • (I + J) - (coframeTensor w 1 (S * g) + coframeTensor w 1 (R * h)) := by
        rw [smul_add]; abel
      _ = _ := by rw [hcap, ht, smul_add]; abel
  apply Matrix.ext
  intro i j
  apply mul_left_cancel₀ hχ
  exact congrFun (congrFun he i) j

/-- The actual paired zero references inherit the live sum using both exact cleared gaps.
This is an equality of complete matrices, not just of their first rows. -/
theorem ordinary_balanced_zero_ref_sum (χ : K) (hχ : χ ≠ 0) {g h g' h' : PS}
    (hB : BalancedCapBandEq w (g * h) (g' * h'))
    {V W V' W' Z Q Z' Q' : Mat} (hlive : V + W = V' + W')
    (hz : χ • Z = χ • V + coframeTensor w 1 (g * h))
    (hq : χ • Q = χ • W + coframeTensor w 1 (h * g))
    (hz' : χ • Z' = χ • V' + coframeTensor w 1 (g' * h'))
    (hq' : χ • Q' = χ • W' + coframeTensor w 1 (h' * g')) :
    Z + Q = Z' + Q' := by
  have ht := band_tensor_eq hB
  have ht' : coframeTensor w 1 (h * g) = coframeTensor w 1 (h' * g') := by
    simpa only [mul_comm h g, mul_comm h' g'] using ht
  have he : χ • (Z + Q) = χ • (Z' + Q') := by
    rw [smul_add, smul_add, hz, hq, hz', hq', ht, ht']
    calc
      _ = χ • (V + W) + (coframeTensor w 1 (g' * h') + coframeTensor w 1 (h' * g')) := by
        rw [smul_add]; abel
      _ = _ := by rw [hlive, smul_add]; abel
  apply Matrix.ext
  intro i j
  apply mul_left_cancel₀ hχ
  exact congrFun (congrFun he i) j

/-- At a double-zero pair the original complete same-index sum gives opposite defects.
The two original nonspanning corners give the true inclusive extreme zero separately. -/
theorem ordinary_balanced_zero_pair_defects {A B Z Q Z' Q' : Mat}
    (hpair : A + B = Z' + Q') (href : Z + Q = Z' + Q')
    (hA : A 0 (Fin.last w) = 0) (hB : B 0 (Fin.last w) = 0)
    (hZ : Z 0 (Fin.last w) = 0) (hQ : Q 0 (Fin.last w) = 0) :
    (A - Z) + (B - Q) = 0 ∧
      (A - Z) 0 (Fin.last w) = 0 ∧ (B - Q) 0 (Fin.last w) = 0 := by
  refine ⟨?_, by simp [Matrix.sub_apply, hA, hZ], by simp [Matrix.sub_apply, hB, hQ]⟩
  calc
    _ = (A + B) - (Z + Q) := by abel
    _ = 0 := by rw [hpair, href, sub_self]

/-- A balanced pair with two displaying heads has no defect once the actual live inverses
are identified. A double-zero pair uses the original sum, not a pole allocation. -/
theorem ordinary_balanced_head_defects {live : Bool} {A B V W Z Q Z' Q' : Mat}
    (hLive : live = true → A = V ∧ B = W)
    (hZero : live = false → A + B = Z' + Q' ∧
      A 0 (Fin.last w) = 0 ∧ B 0 (Fin.last w) = 0)
    (href : Z + Q = Z' + Q') (hZ : Z 0 (Fin.last w) = 0) (hQ : Q 0 (Fin.last w) = 0) :
    let Xm := A - (if live then V else Z)
    let Xp := B - (if live then W else Q)
    Xm + Xp = 0 ∧ Xm 0 (Fin.last w) = 0 ∧ Xp 0 (Fin.last w) = 0 := by
  cases live
  · obtain ⟨hpair, hA, hB⟩ := hZero rfl
    simpa only [Bool.false_eq_true, ite_false] using
      ordinary_balanced_zero_pair_defects hpair href hA hB hZ hQ
  · obtain ⟨rfl, rfl⟩ := hLive rfl
    simp

/-- The physical data of one nonspanning native reading. The connected Schur solve and
literal omissions are recorded separately; neither live/zero gap nor EBC is assumed. -/
structure OrdinaryBalancedReading (H : Mat) (χ : K) where
  proper : OrdinaryGapBoard H
  cap : OrdinaryGapBoard H
  live : OrdinaryGapBoard H
  zero : OrdinaryGapBoard H
  s : Seat
  t : Seat
  omissions : cap.IsLiteralOrdinaryCap live zero s t
  proper_cols : proper.cols = cap.cols
  retained_rows : ∀ i ∈ cap.rows, i ≠ Fin.last w → i ∈ proper.rows
  gauge : PSˣ
  center : PS
  left : PS
  slope : PS
  unit_gauge : PowerSeries.constantCoeff (gauge : PS) = 1
  unit_center : PowerSeries.constantCoeff center = 1
  unit_left : PowerSeries.constantCoeff left = 1
  creation : (capSeriesGauge w gauge : Mat) *ᵥ e₀ = creationColumn cap.physicalInverse H e₀
  terminal_col : cap.physicalInverse.col (Fin.last w) = coframeColumn w slope
  residual_row : (fun j => (1 : Mat) (Fin.last w) j +
      (H * proper.physicalInverse) (Fin.last w) j) = coframeRow w left
  affine : (gauge : PS) = center + PowerSeries.C χ * slope
  connected_schur : χ • live.physicalInverse =
    χ • proper.physicalInverse - coframeTensor w center left
  raw_lower : H.IsLowerTriangular
  nonspanning : 0 ∉ zero.cols ∨ Fin.last w ∉ zero.rows ∨ zero.HasZeroCut

namespace OrdinaryBalancedReading

variable {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {χ : K}
  (A : OrdinaryBalancedReading (w := w) H χ)

/-- Own normalization, shared by the three local physical inverse reads. -/
noncomputable def normalized (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  normalizedInverse (capSeriesGauge w A.gauge) P

private theorem cap_first_row_zero :
    (Pi.single 0 1 : Fin (w + 1) → K) ᵥ* A.cap.physicalInverse = (0 : Fin (w + 1) → K) := by
  rw [Matrix.single_one_vecMul]
  funext j
  exact A.cap.output_absent (j := j) (by rw [A.omissions.cap_cols]; simp)

private theorem cap_last_col :
    A.cap.physicalInverse *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → K) =
      coframeColumn w A.slope := by
  rw [Matrix.mulVec_single_one]
  exact A.terminal_col

/-- The row-replacement formula for the actual connected live reference. -/
theorem cleared_live :
    χ • A.normalized A.live.physicalInverse =
      χ • A.normalized A.cap.physicalInverse - coframeTensor w 1 (A.left * (A.gauge : PS)) :=
  ordinary_cleared_live_reference A.proper A.cap A.live A.gauge A.center A.left A.slope χ
    A.proper_cols A.retained_rows A.terminal_col A.residual_row A.affine A.connected_schur

private theorem live_corner (hχ : χ ≠ 0) : A.live.physicalInverse 0 (Fin.last w) = -χ⁻¹ := by
  have h := congrFun (congrFun A.connected_schur (0 : Seat)) (Fin.last w)
  have hp : A.proper.physicalInverse 0 (Fin.last w) = 0 := by
    apply A.proper.output_absent
    rw [A.proper_cols, A.omissions.cap_cols]
    simp
  change χ * A.live.physicalInverse 0 (Fin.last w) =
    χ * A.proper.physicalInverse 0 (Fin.last w) -
      coframeColumn w A.center 0 * coframeRow w A.left (Fin.last w) at h
  simp only [hp, coframeColumn, coframeRow, Fin.rev_last, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, A.unit_center, A.unit_left,
    mul_zero, one_mul, zero_sub] at h
  apply mul_left_cancel₀ hχ
  rw [h, mul_neg, mul_inv_cancel₀ hχ]

end OrdinaryBalancedReading

/-- The two exact gap identities for the literal candidate are produced by the physical
inverse equations, not by equality of the two individual cap gauges. -/
theorem ordinary_balanced_reference_gap {H Hopp : Mat} {χ : K}
    (A : OrdinaryBalancedReading H χ) (B : OrdinaryBalancedReading Hopp χ) (hχ : χ ≠ 0)
    (hL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (hZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse) :
    χ • A.normalized A.zero.physicalInverse =
      χ • A.normalized A.live.physicalInverse +
        coframeTensor w 1 ((A.gauge : PS) * (B.gauge : PS)) ∧
    χ • B.normalized B.zero.physicalInverse =
      χ • B.normalized B.live.physicalInverse +
        coframeTensor w 1 ((B.gauge : PS) * (A.gauge : PS)) := by
  exact ordinary_literal_paired_zero_gaps A.omissions B.omissions A.gauge B.gauge χ hχ
    A.unit_gauge B.unit_gauge A.creation B.creation hL hZ A.raw_lower B.raw_lower
    A.nonspanning B.nonspanning (A.live_corner hχ) (B.live_corner hχ)

/-- Actual EBC in one reading: the last normalized input vanishes, while the first row of
the native zero is the centered compensated row. The same theorem applies after turning. -/
theorem ordinary_balanced_reference_EBC {H Hopp : Mat} {χ : K}
    (A : OrdinaryBalancedReading H χ) (B : OrdinaryBalancedReading Hopp χ) (hχ : χ ≠ 0)
    (hLeft : A.left = B.center) (hLeftOpp : B.left = A.center)
    (hL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (hZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (A.slope * B.slope) = 0) :
    let Z := A.normalized A.zero.physicalInverse
    let J := A.normalized (ordinaryCapTurn B.cap.physicalInverse)
    let ρ := coframeRow w ((A.gauge : PS) * (B.gauge : PS))
    A.normalized A.cap.physicalInverse = Z - Matrix.vecMulVec e₀ (e₀ ᵥ* Z) ∧
      J = Z - Matrix.vecMulVec (Z *ᵥ eₜ) ρ ∧ J *ᵥ eₜ = 0 ∧
      e₀ ᵥ* Z = coframeRow w (A.center * B.slope) := by
  obtain ⟨hg, hgo⟩ := ordinary_balanced_reference_gap A B hχ hL hZ
  have hv := A.cleared_live
  have hvo := B.cleared_live
  rw [hLeft] at hv
  rw [hLeftOpp] at hvo
  have he := ordinary_balanced_EBC_of_cleared_refs χ hχ A.gauge B.gauge A.center B.center
    A.slope B.slope A.unit_gauge B.unit_gauge B.unit_center A.affine B.affine hquad
    A.cap.physicalInverse B.cap.physicalInverse B.zero.physicalInverse
    (A.normalized A.live.physicalInverse) (B.normalized B.live.physicalInverse)
    A.cap_first_row_zero A.cap_last_col hv (by rw [hZ]; exact hg) hvo hgo
  have hfirst := ordinary_pinched_zero_endpoints χ hχ A.gauge B.gauge A.center B.center
    A.slope B.slope A.unit_gauge B.unit_gauge B.unit_center A.affine B.affine hquad
    A.cap.physicalInverse (A.normalized A.live.physicalInverse)
    (A.normalized A.zero.physicalInverse)
    A.cap_first_row_zero A.cap_last_col hv hg
  refine ⟨?_, ?_⟩
  · exact (sub_eq_iff_eq_add.mpr hfirst.1).symm
  · simpa only [hZ, OrdinaryBalancedReading.normalized] using he

/-- Calibrate both originals in their own literal marked frames. Only the inclusive
centered and actual products and the original paired cap matrix sum are compared. -/
theorem ordinary_balanced_paired_references {H Ho F Fo : Mat} {χ : K}
    (A : OrdinaryBalancedReading H χ) (B : OrdinaryBalancedReading Ho χ)
    (C : OrdinaryBalancedReading F χ) (D : OrdinaryBalancedReading Fo χ) (hχ : χ ≠ 0)
    (ha : A.left = B.center) (hb : B.left = A.center)
    (hc : C.left = D.center) (hd : D.left = C.center)
    (htL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (htZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse)
    (hfL : ordinaryCapTurn D.live.physicalInverse = C.live.physicalInverse)
    (hfZ : ordinaryCapTurn D.zero.physicalInverse = C.zero.physicalInverse)
    (hz : ∀ n ≤ w, PowerSeries.coeff n (A.slope * B.slope) = 0)
    (hz' : ∀ n ≤ w, PowerSeries.coeff n (C.slope * D.slope) = 0)
    (hB : BalancedCapBandEq w ((A.gauge : PS) * (B.gauge : PS))
      ((C.gauge : PS) * (D.gauge : PS)))
    (hB₀ : BalancedCapBandEq w (A.center * B.center) (C.center * D.center))
    (hcap : A.normalized A.cap.physicalInverse + B.normalized B.cap.physicalInverse =
      C.normalized C.cap.physicalInverse + D.normalized D.cap.physicalInverse) :
    A.normalized A.live.physicalInverse + B.normalized B.live.physicalInverse =
      C.normalized C.live.physicalInverse + D.normalized D.live.physicalInverse ∧
    A.normalized A.zero.physicalInverse + B.normalized B.zero.physicalInverse =
      C.normalized C.zero.physicalInverse + D.normalized D.zero.physicalInverse := by
  have hv := A.cleared_live
  have hw := B.cleared_live
  have hv' := C.cleared_live
  have hw' := D.cleared_live
  rw [ha] at hv
  rw [hb] at hw
  rw [hc] at hv'
  rw [hd] at hw'
  have hLive := ordinary_balanced_live_ref_sum χ hχ A.affine B.affine C.affine D.affine
    hz hz' hB hB₀ hcap hv hw hv' hw'
  obtain ⟨hza, hzb⟩ := ordinary_balanced_reference_gap A B hχ htL htZ
  obtain ⟨hzc, hzd⟩ := ordinary_balanced_reference_gap C D hχ hfL hfZ
  exact ⟨hLive, ordinary_balanced_zero_ref_sum χ hχ hB hLive hza hzb hzc hzd⟩

/-- Move the exact live-cap flag return from native numerical positions back to the
actual inclusive cap seats. The full live rows and proper live columns are the
original connected head's flags, not an extension of the observed cap gauge. -/
theorem ordinary_omissions_of_live_cap_flags {rows cols liveRows liveCols : Finset Seat}
    {S T : Finset ℕ}
    (hcols : cols.map Fin.valEmbedding = T)
    (hLiveCols : liveCols.map Fin.valEmbedding = insert 0 T)
    (hLiveRows : liveRows.map Fin.valEmbedding = S)
    (hrows : ∃ s ∈ S, s ∉ rows.map Fin.valEmbedding ∧ rows.map Fin.valEmbedding = S.erase s)
    (hzero : (0 : Seat) ∉ cols) :
    cols = liveCols.erase 0 ∧ ∃ s ∈ liveRows, s ∉ rows ∧ rows = liveRows.erase s := by
  constructor
  · ext i
    have hc : i ∈ cols ↔ i.val ∈ T := by rw [← hcols]; exact (Finset.mem_map' _).symm
    have hl : i ∈ liveCols ↔ i.val ∈ insert 0 T := by
      rw [← hLiveCols]
      exact (Finset.mem_map' _).symm
    have hT : 0 ∉ T := by
      intro ht
      apply hzero
      rw [← hcols] at ht
      exact (Finset.mem_map' Fin.valEmbedding (a := (0 : Seat))).mp ht
    rw [hc, Finset.mem_erase, hl]
    by_cases h : i = 0
    · subst i
      simp [hT]
    · have hn : i.val ≠ 0 := fun hi => h (Fin.ext hi)
      simp [h, hn]
  · obtain ⟨s, hs, hsa, hsr⟩ := hrows
    have hsm : s ∈ liveRows.map Fin.valEmbedding := hLiveRows.symm ▸ hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hsm
    refine ⟨j, hj, fun he => hsa (Finset.mem_map.mpr ⟨j, he, rfl⟩), ?_⟩
    ext i
    have hr : i ∈ rows ↔ i.val ∈ S.erase j.val := by
      change i ∈ rows ↔ Fin.valEmbedding i ∈ S.erase (Fin.valEmbedding j)
      rw [← hsr]
      exact (Finset.mem_map' _).symm
    have hl : i ∈ liveRows ↔ i.val ∈ S := by rw [← hLiveRows]; exact (Finset.mem_map' _).symm
    rw [hr, Finset.mem_erase, Finset.mem_erase, hl]
    constructor
    · exact fun ⟨hne, hmem⟩ => ⟨fun he => hne (congrArg Fin.val he), hmem⟩
    · exact fun ⟨hne, hmem⟩ => ⟨fun he => hne (Fin.ext he), hmem⟩

/-- A candidate zero board with the literal contact erasures can now be consumed by
the physical gap theorem. This adapter does not build its weak inverse. -/
theorem ordinary_literal_choice_of_return {H : Mat} {cap live zero : OrdinaryGapBoard H}
    {s t : Seat}
    (hc : cap.cols = live.cols.erase 0) (hr : cap.rows = live.rows.erase s)
    (hZr : zero.rows = live.rows.erase s) (hZc : zero.cols = live.cols.erase t) :
    cap.IsLiteralOrdinaryCap live zero s t := ⟨hr, hc, hZr, hZc⟩

/-- Both returned live-cap readings have their literal omissions on the actual inclusive
seats. The numerical flag receipt is the output of `live_cap_assembly`. -/
theorem ordinary_balanced_live_cap_omissions {r : ℕ}
    (D : Bool → SkewCofactorIndependence.BetaDiagram (r + 1))
    (rows cols liveRows liveCols : Bool → Finset Seat)
    (hflags : ∀ σ, (cols σ).map Fin.valEmbedding = SkewCoframeRigidity.Coframe.colSet (D σ) ∧
      ∃ s ∈ insert w (SkewCoframeRigidity.Coframe.rowSet (D σ)),
        s ∉ (rows σ).map Fin.valEmbedding ∧
        (rows σ).map Fin.valEmbedding =
          (insert w (SkewCoframeRigidity.Coframe.rowSet (D σ))).erase s)
    (hCols : ∀ σ, (liveCols σ).map Fin.valEmbedding =
      insert 0 (SkewCoframeRigidity.Coframe.colSet (D σ)))
    (hRows : ∀ σ, (liveRows σ).map Fin.valEmbedding =
      insert w (SkewCoframeRigidity.Coframe.rowSet (D σ)))
    (hz : ∀ σ, 0 ∉ cols σ) :
    ∀ σ, cols σ = (liveCols σ).erase 0 ∧
      ∃ s ∈ liveRows σ, s ∉ rows σ ∧ rows σ = (liveRows σ).erase s :=
  fun σ => ordinary_omissions_of_live_cap_flags (hflags σ).1 (hCols σ) (hRows σ)
    (hflags σ).2 (hz σ)

open SkewAreaInduction (PhysicalCoframeField)

/-- The original whole and the four actual end cuts produce the inclusive product
required by the balanced reference comparison. The theorem does not compare the
individual cap factors. -/
theorem ordinary_balanced_cap_product_of_original {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {w : ℕ} (hw : w < span F)
    (hFl : hwd F w = 1) (hFr : hwd (rotate F) w = 1)
    (hHl : hwd H w = 1) (hHr : hwd (rotate H) w = 1) :
    BalancedCapBandEq w
      ((directedMarkedCap F w : PowerSeries PhysicalCoframeField) *
        (directedMarkedCap (rotate F) w : PowerSeries PhysicalCoframeField))
      ((directedMarkedCap H w : PowerSeries PhysicalCoframeField) *
        (directedMarkedCap (rotate H) w : PowerSeries PhysicalCoframeField)) := by
  intro n hn
  rw [← Polynomial.coe_mul, ← Polynomial.coe_mul, Polynomial.coeff_coe, Polynomial.coeff_coe]
  exact inclusive_directed_cap_product_of_cellSchur_eq hF hH hwhole hw hFl hFr hHl hHr n hn

/-- The fixed-unit scalar comparison pays the last coefficient of the centered product.
The lower coefficients come from positive whole gradients. The input scalar is the
actual monic-whole convolution `a25mixed:fixed-unit-convolution`. -/
theorem balanced_centered_product_inclusive {w : ℕ} (raw R S R' S' : PS)
    (hunit : PowerSeries.constantCoeff raw = 1)
    (hlow : ∀ n < w, PowerSeries.coeff n (R * S) = PowerSeries.coeff n (R' * S'))
    (hmonic : PowerSeries.coeff w (raw * (R * S)) = PowerSeries.coeff w (raw * (R' * S'))) :
    BalancedCapBandEq w (R * S) (R' * S') := by
  intro n hn
  rcases lt_or_eq_of_le hn with ht | he
  · exact hlow n ht
  subst n
  have h : PowerSeries.coeff w (raw * ((R * S) - (R' * S'))) = 0 := by
    rw [mul_sub, map_sub, hmonic, sub_self]
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, w)] at h
  · simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hunit, one_mul,
      sub_eq_zero] using h
  · intro p hp hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hlt : p.2 < w := by
      by_contra! h
      exact hne (Prod.ext (by omega) (by omega))
    rw [map_sub, hlow _ hlt, sub_self, mul_zero]
  · simp

end References

section ActualCap

open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters)
open SkewCoframeRigidity.Coframe (rowPos colPos colPos_pos)

variable {w : ℕ}
local notation "Kp" => PhysicalCoframeField
local notation "Seat" => Fin (w + 1)
local notation "Mphys" => Matrix Seat Seat Kp
local notation "PSp" => PowerSeries Kp
local notation "Bp" D => SkewAreaInduction.profileBetaDiagram (Sigma.snd (cellProfile D))

/-- The common affine raw of the two actual returned caps. -/
noncomputable def ordinaryBalancedRaw (w : ℕ) (α : markedCapLowerField w) : Kp :=
  physicalCoframeLetters w - algebraMap (markedCapLowerField w) Kp α

private theorem balanced_raw_ne_zero (hw : 0 < w) (α : markedCapLowerField w) :
    ordinaryBalancedRaw w α ≠ 0 := by
  intro h
  apply Polynomial.X_sub_C_ne_zero α
  apply marked_cap_raw_eval_injective hw
  rw [map_sub, map_zero,
    show markedCapRawEval w X = physicalCoframeLetters w from Polynomial.aeval_X _,
    show markedCapRawEval w (C α) = algebraMap (markedCapLowerField w) Kp α from
      Polynomial.aeval_C (physicalCoframeLetters w) α]
  exact h

private theorem balanced_actual_center_unit (D : Diagram)
    (c : HasPhysicalSquareCutBefore D (w + 1)) (α : markedCapLowerField w) :
    PowerSeries.constantCoeff (ordinaryMappedCapCenter D w α) = 1 := by
  have hs : PowerSeries.constantCoeff (ordinaryMappedCapSlope D w) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ordinaryMappedCapSlope,
      Polynomial.coeff_coe, Polynomial.coeff_map]
    have hzero : (directedMarkedCapSlope D w).coeff 0 = 0 :=
      directed_marked_cap_slope_coeff_zero_of_absent_column
        (fun j hj => (Nat.ne_of_gt (colPos_pos (Bp D) j.val)) hj)
    rw [hzero, map_zero]
  have h := congrArg (fun p : PSp => PowerSeries.constantCoeff p)
    (ordinary_actual_cap_affine_series D w α)
  rwa [ordinary_actual_cap_const_one D w c, map_add, map_mul, hs, mul_zero, add_zero, eq_comm] at h

/-- Use the actual first cap solve as the gauge and slope in a balanced native reading.
The raw embedding identification is on the full cap matrix. The live Schur
decomposition and the zero's genuine cut or missing flag remain independent inputs. -/
noncomputable def ordinaryBalancedReadingOfActualCap {H : Mphys} (D : Diagram)
    (c : HasPhysicalSquareCutBefore D (w + 1)) (α : markedCapLowerField w)
    (proper cap live zero : OrdinaryGapBoard H) (s t : Seat)
    (hflags : cap.IsLiteralOrdinaryCap live zero s t)
    (hcols : proper.cols = cap.cols)
    (hrows : ∀ i ∈ cap.rows, i ≠ Fin.last w → i ∈ proper.rows)
    (rows cols : MarkedCapSeat D w ↪ Seat)
    (hr : ∀ i, (rows i).val = rowPos (Bp D) i.val)
    (hc : ∀ i, (cols i).val = colPos (Bp D) i.val)
    (hcap : cap.physicalInverse = embeddedNegativeInverse rows cols
      (((markedCapLowerMatrix D w)⁻¹).map (algebraMap (markedCapLowerField w) Kp)))
    (hcreation : ∀ i : Seat, (directedMarkedCap D w).coeff i.val =
      creationColumn cap.physicalInverse H (Pi.single 0 1) i)
    (L : PSp) (hL : PowerSeries.constantCoeff L = 1)
    (hresidual : (fun j => (1 : Mphys) (Fin.last w) j +
      (H * proper.physicalInverse) (Fin.last w) j) = coframeRow w L)
    (hlive : ordinaryBalancedRaw w α • live.physicalInverse =
      ordinaryBalancedRaw w α • proper.physicalInverse -
        coframeTensor w (ordinaryMappedCapCenter D w α) L)
    (hH : H.IsLowerTriangular)
    (hzero : 0 ∉ zero.cols ∨ Fin.last w ∉ zero.rows ∨ zero.HasZeroCut) :
    OrdinaryBalancedReading H (ordinaryBalancedRaw w α) where
  proper := proper
  cap := cap
  live := live
  zero := zero
  s := s
  t := t
  omissions := hflags
  proper_cols := hcols
  retained_rows := hrows
  gauge := ordinaryMarkedCapUnit D w c
  center := ordinaryMappedCapCenter D w α
  left := L
  slope := ordinaryMappedCapSlope D w
  unit_gauge := ordinary_actual_cap_const_one D w c
  unit_center := balanced_actual_center_unit D c α
  unit_left := hL
  creation := by
    rw [Matrix.mulVec_single_one]
    funext i
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n
      (directedMarkedCap D w : PSp)) (w + 1) i 0 = _
    simpa only [Shields.toeplitzLower_apply, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero,
      Polynomial.coeff_coe] using hcreation i
  terminal_col := by
    rw [← Matrix.mulVec_single_one, hcap]
    exact mapped_ordinary_cap_last_input rows cols hr hc
  residual_row := hresidual
  affine := ordinary_actual_cap_affine_series D w α
  connected_schur := hlive
  raw_lower := hH
  nonspanning := hzero

/-- Tie the EBC entrance to the original actual solved slopes, including the degree-`w`
comparison. The field evaluation and inverse-column interpretation are those of
`OrdinaryPinchRows`, not an individual source--mate factor equality. -/
theorem ordinary_balanced_EBC_of_original_pinch {H Hopp : Mphys} {D : Diagram}
    (hw : 0 < w) (α : markedCapLowerField w)
    (A : OrdinaryBalancedReading H (ordinaryBalancedRaw w α))
    (B : OrdinaryBalancedReading Hopp (ordinaryBalancedRaw w α))
    (hs : A.slope = ordinaryMappedCapSlope D w)
    (hso : B.slope = ordinaryMappedCapSlope (rotate D) w)
    (hLeft : A.left = B.center) (hLeftOpp : B.left = A.center)
    (hL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (hZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse)
    (hq : ∀ n ≤ w, (directedMarkedCapSlope D w *
      directedMarkedCapSlope (rotate D) w).coeff n = 0) :
    let Z := A.normalized A.zero.physicalInverse
    let J := A.normalized (ordinaryCapTurn B.cap.physicalInverse)
    let ρ := coframeRow w ((A.gauge : PSp) * (B.gauge : PSp))
    A.normalized A.cap.physicalInverse = Z - Matrix.vecMulVec
        (Pi.single 0 1) (Pi.single 0 1 ᵥ* Z) ∧
      J = Z - Matrix.vecMulVec (Z *ᵥ Pi.single (Fin.last w) 1) ρ ∧
      J *ᵥ Pi.single (Fin.last w) 1 = 0 ∧
      Pi.single 0 1 ᵥ* Z = coframeRow w (A.center * B.slope) := by
  apply ordinary_balanced_reference_EBC A B (balanced_raw_ne_zero hw α) hLeft hLeftOpp hL hZ
  rw [hs, hso]
  exact mapped_ordinary_pinch_quad_zero hq

/-- The actual original cap comparison and actual source/mate pinch coefficients feed the
complete paired reference comparison. The center-pair receipt belongs to the two complete
live heads, not to either directed cap in isolation. -/
theorem ordinary_balanced_refs_of_original_caps {F D : Diagram}
    (hF : IsConnectedSkew F) (hD : IsConnectedSkew D) (hwhole : cellSchur F = cellSchur D)
    (hw : 0 < w) (hFw : w < span F)
    (hFl : hwd F w = 1) (hFr : hwd (rotate F) w = 1)
    (hDl : hwd D w = 1) (hDr : hwd (rotate D) w = 1)
    (α : markedCapLowerField w)
    {M Mopp S Sopp : Mphys}
    (A : OrdinaryBalancedReading M (ordinaryBalancedRaw w α))
    (B : OrdinaryBalancedReading Mopp (ordinaryBalancedRaw w α))
    (C : OrdinaryBalancedReading S (ordinaryBalancedRaw w α))
    (E : OrdinaryBalancedReading Sopp (ordinaryBalancedRaw w α))
    (ha : A.left = B.center) (hb : B.left = A.center)
    (hc : C.left = E.center) (he : E.left = C.center)
    (htL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (htZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse)
    (hfL : ordinaryCapTurn E.live.physicalInverse = C.live.physicalInverse)
    (hfZ : ordinaryCapTurn E.zero.physicalInverse = C.zero.physicalInverse)
    (hga : (A.gauge : PSp) = (directedMarkedCap D w : PSp))
    (hgb : (B.gauge : PSp) = (directedMarkedCap (rotate D) w : PSp))
    (hgc : (C.gauge : PSp) = (directedMarkedCap F w : PSp))
    (hge : (E.gauge : PSp) = (directedMarkedCap (rotate F) w : PSp))
    (hsa : A.slope = ordinaryMappedCapSlope D w)
    (hsb : B.slope = ordinaryMappedCapSlope (rotate D) w)
    (hsc : C.slope = ordinaryMappedCapSlope F w)
    (hse : E.slope = ordinaryMappedCapSlope (rotate F) w)
    (hqD : ∀ n ≤ w, (directedMarkedCapSlope D w *
      directedMarkedCapSlope (rotate D) w).coeff n = 0)
    (hqF : ∀ n ≤ w, (directedMarkedCapSlope F w *
      directedMarkedCapSlope (rotate F) w).coeff n = 0)
    (hcenters : BalancedCapBandEq w (A.center * B.center) (C.center * E.center))
    (hN : A.normalized A.cap.physicalInverse + B.normalized B.cap.physicalInverse =
      C.normalized C.cap.physicalInverse + E.normalized E.cap.physicalInverse) :
    A.normalized A.live.physicalInverse + B.normalized B.live.physicalInverse =
      C.normalized C.live.physicalInverse + E.normalized E.live.physicalInverse ∧
    A.normalized A.zero.physicalInverse + B.normalized B.zero.physicalInverse =
      C.normalized C.zero.physicalInverse + E.normalized E.zero.physicalInverse ∧
    (let Z := A.normalized A.zero.physicalInverse
     let J := A.normalized (ordinaryCapTurn B.cap.physicalInverse)
     A.normalized A.cap.physicalInverse = Z - Matrix.vecMulVec
         (Pi.single 0 1) (Pi.single 0 1 ᵥ* Z) ∧
       J = Z - Matrix.vecMulVec (Z *ᵥ Pi.single (Fin.last w) 1)
         (coframeRow w ((A.gauge : PSp) * (B.gauge : PSp))) ∧
       J *ᵥ Pi.single (Fin.last w) 1 = 0 ∧
       Pi.single 0 1 ᵥ* Z = coframeRow w (A.center * B.slope)) := by
  have hB : BalancedCapBandEq w ((A.gauge : PSp) * (B.gauge : PSp))
      ((C.gauge : PSp) * (E.gauge : PSp)) := by
    rw [hga, hgb, hgc, hge]
    intro n hn
    exact (ordinary_balanced_cap_product_of_original hF hD hwhole hFw
      hFl hFr hDl hDr n hn).symm
  have hz : ∀ n ≤ w, PowerSeries.coeff n (A.slope * B.slope) = 0 := by
    rw [hsa, hsb]
    exact mapped_ordinary_pinch_quad_zero hqD
  have hzo : ∀ n ≤ w, PowerSeries.coeff n (C.slope * E.slope) = 0 := by
    rw [hsc, hse]
    exact mapped_ordinary_pinch_quad_zero hqF
  obtain ⟨hLive, hZero⟩ := ordinary_balanced_paired_references A B C E
    (balanced_raw_ne_zero hw α) ha hb hc he htL htZ hfL hfZ hz hzo hB hcenters hN
  exact ⟨hLive, hZero,
    ordinary_balanced_EBC_of_original_pinch hw α A B hsa hsb ha hb htL htZ hqD⟩

/-- The split-zero source supplies the quadratic inputs of the balanced calibration
in both originals, at the physical precision including the degree of the mark. -/
theorem ordinary_balanced_actual_pinch_input {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) (hca : ω.case = .a) (hf : 2 ≤ ω.period)
    {s t : ℤ} (hph : ω.IsPhases s t) (hs : s < ω.widthZ) (ht : 0 < t)
    {A H : Diagram} (hA : IsConnectedSkew A) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (ω.compose A) = cellSchur H) (hnon : ¬ OrdinaryZeroSpans ω.W s t)
    (α : markedCapLowerField ω.width) :
    (∀ n ≤ ω.width, PowerSeries.coeff n
      (ordinaryMappedCapSlope (ω.compose A) ω.width *
        ordinaryMappedCapSlope (rotate (ω.compose A)) ω.width) = 0) ∧
    (∀ n ≤ ω.width, PowerSeries.coeff n
      (ordinaryMappedCapSlope H ω.width * ordinaryMappedCapSlope (rotate H) ω.width) = 0) := by
  have h := ordinary_two_tail_pinch_of_cellSchur_eq hω hca hf hph hs ht hA hH hwhole hnon α
  exact ⟨mapped_ordinary_pinch_quad_zero (fun n hn => (h n hn).1),
    mapped_ordinary_pinch_quad_zero (fun n hn => (h n hn).2)⟩

end ActualCap

section LiteralZero

open SkewRibbonPeriod.Response (flagI flagC)

variable {K : Type*} [Field K] {U : Diagram}
local notation "Seat" => Fin (span U + 1)
local notation "Mat" => Matrix Seat Seat K
private def balancedPosition {m : ℕ} (i : Fin m) : ℤ := i.val

private theorem balanced_prefix_count (S : Finset Seat) {k : ℤ} (hk : 0 ≤ k) :
    ((S.image balancedPosition).filter (· ≤ k)).card =
      (S.filter (fun i => i.val < k.toNat + 1)).card := by
  have he : (S.image balancedPosition).filter (· ≤ k) =
      (S.filter (fun i => i.val < k.toNat + 1)).image balancedPosition := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      change (i.val : ℤ) ≤ k at h
      exact ⟨i, ⟨hi, by omega⟩, rfl⟩
    · rintro ⟨i, ⟨hi, h⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, by
        change (i.val : ℤ) ≤ k
        omega⟩
  rw [he, Finset.card_image_of_injective _]
  exact fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)

/-- The actual nonspanning mark diagnosis is a physical zero-cut receipt,
or an actual missing endpoint if a literal erasure is extreme. -/
theorem balanced_zero_cut_of_actual_nonspanning {H : Mat}
    (hU : IsConnectedSkew U) (Z : OrdinaryGapBoard H) {s t : ℤ}
    (hs : s ∈ ordinaryFullRows U) (ht : t ∈ ordinaryFullCols U)
    (hnon : ¬ OrdinaryZeroSpans U s t)
    (hr : Z.rows.image balancedPosition = (ordinaryFullRows U).erase s)
    (hc : Z.cols.image balancedPosition = (ordinaryFullCols U).erase t)
    (hsq : Z.rows.card = Z.cols.card) :
    0 ∉ Z.cols ∨ Fin.last (span U) ∉ Z.rows ∨ Z.HasZeroCut := by
  by_cases hsw : s = (span U : ℤ)
  · right; left
    intro hm
    have hz : (span U : ℤ) ∈ Z.rows.image balancedPosition :=
      Finset.mem_image.mpr ⟨Fin.last (span U), hm, rfl⟩
    rw [hr] at hz
    exact (Finset.mem_erase.mp hz).1 hsw.symm
  by_cases ht0 : t = 0
  · left
    intro hm
    have hz : (0 : ℤ) ∈ Z.cols.image balancedPosition :=
      Finset.mem_image.mpr ⟨0, hm, rfl⟩
    rw [hc] at hz
    exact (Finset.mem_erase.mp hz).1 ht0.symm
  have hsi : s ∈ flagI U := (Finset.mem_insert.mp hs).resolve_left hsw
  have hti : t ∈ flagC U := (Finset.mem_insert.mp ht).resolve_left ht0
  obtain ⟨k, hk, hkw, _, _, _, hz⟩ := ordinary_nonspanning_zero_cut hU hsi hti hnon
  right; right
  apply Z.hasZeroCut_of_prefix_counts (L := k.toNat + 1) (by omega) (by omega) hsq
  rw [← balanced_prefix_count Z.rows hk, ← balanced_prefix_count Z.cols hk, hr, hc]
  unfold SkewRibbonPeriod.height at hz
  omega

/-- The cap-built candidate in the balanced live branch gets its physical zero
corner gate from the solved slopes and literal labels. No nonspanning or cut
premise on this candidate is needed. -/
theorem balanced_candidate_zero_cut_of_actual_slopes {F : Diagram} {H : Mat}
    (hF : IsConnectedSkew F) (hU : IsConnectedSkew U)
    (cF : HasPhysicalSquareCutBefore F (span U + 1))
    (cFr : HasPhysicalSquareCutBefore (rotate F) (span U + 1))
    {s t : ℤ} (hs : s ∈ ordinaryFullRows U) (ht : t ∈ ordinaryFullCols U)
    (labels : OrdinarySourceCapLabels F U s t)
    (hq : ∀ n ≤ span U,
      (directedMarkedCapSlope F (span U) * directedMarkedCapSlope (rotate F) (span U)).coeff n = 0)
    (Z : OrdinaryGapBoard H)
    (hr : Z.rows.image balancedPosition = (ordinaryFullRows U).erase s)
    (hc : Z.cols.image balancedPosition = (ordinaryFullCols U).erase t)
    (hsq : Z.rows.card = Z.cols.card) :
    0 ∉ Z.cols ∨ Fin.last (span U) ∉ Z.rows ∨ Z.HasZeroCut :=
  balanced_zero_cut_of_actual_nonspanning hU Z hs ht
    (ordinary_balanced_candidate_zero_nonspanning hF hU cF cFr hs ht labels hq) hr hc hsq

end LiteralZero



section OriginalProjection

noncomputable local instance (priority := 1100) balancedCalibrationIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

local notation "Whole[" N "]" => Matrix (Fin (N + 1)) (Fin (N + 1)) CohField

/-- At an original marked window the complete paired same-index identity restricts
before taking the first row. At the cap window it supplies the actual cap sum. -/
theorem balanced_original_same_index {r s N a w : ℕ} (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = ((N + 1 : ℕ) : ℤ)) (hH : H.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwhole : F.schur = H.schur) (ha : a + (w + 1) ≤ N + 1) :
    let cut (A : Whole[N]) := A.submatrix (strideWindow ha) (strideWindow ha)
    let Fm := (wholePhysicalCoframeCap F hF).normalized
    let Fp := (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized
    let Hm := (wholePhysicalCoframeCap H hH).normalized
    let Hp := (wholePhysicalCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized
    cut Hm + cut Hp = cut Fm + cut Fp ∧
      ∀ q : Fin (w + 1), cut Hm 0 q + cut Hp 0 q = cut Fm 0 q + cut Fp 0 q := by
  intro cut Fm Fp Hm Hp
  have he : cut Hm + cut Hp = cut Fm + cut Fp := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun A : Whole[N] => A (strideWindow ha i) (strideWindow ha j))
      (whole_global_normalized_sum F H hF hH hwhole).symm
  exact ⟨he, fun q => congrFun (congrFun he 0) q⟩

/-- The actual projected edge matrices agree before taking the trace. Both moving terms
use the original whole's driver column. The three cuts are on each of the four
specific original reads, not asserted for a hypothetical combined board. -/
theorem balanced_original_edge_matrix {r s N a d ell : ℕ} (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = ((N + 1 : ℕ) : ℤ)) (hH : H.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwhole : F.schur = H.schur) (u : Fin (N + 1)) (hu : 0 < u.val)
    (q : ℕ) (hraw : u.val = ell + q) (ha : a + d ≤ N + 1) (hb : a + ell + d ≤ N + 1) :
    let Fm := (wholePhysicalCoframeCap F hF).normalized
    let Fp := (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized
    let Hm := (wholePhysicalCoframeCap H hH).normalized
    let Hp := (wholePhysicalCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized
    let Cuts (Q : Whole[N]) :=
      ordinarySeatCut Q a ∧ ordinarySeatCut Q (a + ell + d) ∧ ordinarySeatCut Q ell
    let edge (Q : Whole[N]) :=
      pathEdge (ordinaryStrideShift CohField d q)
        (Shields.toeplitzLower (fun j => columnCoefficients (Q *ᵥ Pi.single u 1) (ell + j)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb))
    Cuts Hm → Cuts Hp → Cuts Fm → Cuts Fp →
      edge Hm + edge Hp = edge Fm + edge Fp := by
  intro Fm Fp Hm Hp Cuts edge hm hp fm fp
  have em : (matrixDerivative (rawLetterDerivation u.val) Hm).submatrix
      (strideWindow hb) (strideWindow ha) = edge Hm :=
    ordinary_whole_edge_projection H hH u hu q hraw ha hb hm.1 hm.2.1 hm.2.2
  have ep : (matrixDerivative (rawLetterDerivation u.val) Hp).submatrix
      (strideWindow hb) (strideWindow ha) = edge Hp :=
    ordinary_whole_edge_projection H.rotate ((profile_rotate_top H).trans hH)
      u hu q hraw ha hb hp.1 hp.2.1 hp.2.2
  have gm : (matrixDerivative (rawLetterDerivation u.val) Fm).submatrix
      (strideWindow hb) (strideWindow ha) = edge Fm :=
    ordinary_whole_edge_projection F hF u hu q hraw ha hb fm.1 fm.2.1 fm.2.2
  have gp : (matrixDerivative (rawLetterDerivation u.val) Fp).submatrix
      (strideWindow hb) (strideWindow ha) = edge Fp :=
    ordinary_whole_edge_projection F.rotate ((profile_rotate_top F).trans hF)
      u hu q hraw ha hb fp.1 fp.2.1 fp.2.2
  rw [← em, ← ep, ← gm, ← gp]
  apply Matrix.ext
  intro i j
  have h := congrArg (fun A : Whole[N] =>
    rawLetterDerivation u.val (A (strideWindow hb i) (strideWindow ha j)))
    (whole_global_normalized_sum F H hF hH hwhole).symm
  simpa only [matrixDerivative, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
    map_add] using h

/-- Combine the two exact projected raw identities for the EBE tangent. The coefficient
of the second derivative is applied afterwards; it is not differentiated. -/
theorem balanced_edge_tangent_trace {K : Type*} [Field K] {d : ℕ}
    (T : Matrix (Fin d) (Fin d) K) (ρ : K)
    {H₁ H₂ F₁ F₂ Hw₁ Hw₂ Fw₁ Fw₂ : Matrix (Fin d) (Fin d) K}
    (h : H₁ + H₂ = F₁ + F₂) (hw : Hw₁ + Hw₂ = Fw₁ + Fw₂) :
    Matrix.trace (T * ((H₁ - ρ • Hw₁) + (H₂ - ρ • Hw₂))) =
      Matrix.trace (T * ((F₁ - ρ • Fw₁) + (F₂ - ρ • Fw₂))) := by
  congr 1
  calc
    _ = T * ((H₁ + H₂) - ρ • (Hw₁ + Hw₂)) := by
      rw [smul_add]; congr 1; abel
    _ = _ := by rw [h, hw, smul_add]; congr 1; abel

/-- The exact remaining global input at the true padded endpoint for
`eq:two-cap-energy-EBE`: the four physical inverse motions and the paired whole sum
must be available on `0, …, N`, with `N` the actual top label. The existing
strictly-below-top profile wrapper does not supply this last seat. -/
def BalancedInclusiveWholeMotion {N : ℕ} (d : Derivation ℤ CohField CohField) (u : Fin (N + 1))
    (Fm Fp Hm Hp : Whole[N]) : Prop :=
  let motion (Q : Whole[N]) :=
    let W := Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single u 1)) (N + 1)
    matrixDerivative d Q = Q * ordinaryStrideShift CohField (N + 1) u.val * Q + Q * W - W * Q
  Hm + Hp = Fm + Fp ∧ motion Fm ∧ motion Fp ∧ motion Hm ∧ motion Hp

/-- Once the original inclusive derivative has been earned, the genuine terminal
edge follows from the same cut projection as every interior edge. `hb` is allowed
to be equality: the whole target window retains its terminal input seat. -/
theorem balanced_inclusive_projected_edge {N a k ell : ℕ} (u : Fin (N + 1)) (q : ℕ)
    (hraw : u.val = ell + q) (ha : a + k ≤ N + 1) (hb : a + ell + k ≤ N + 1)
    (Fm Fp Hm Hp : Whole[N])
    (h : BalancedInclusiveWholeMotion (rawLetterDerivation u.val) u Fm Fp Hm Hp) :
    let B (Q : Whole[N]) :=
      ordinarySeatCut Q a ∧ ordinarySeatCut Q (a + ell + k) ∧ ordinarySeatCut Q ell
    let edge (Q : Whole[N]) :=
      pathEdge (ordinaryStrideShift CohField k q)
        (Shields.toeplitzLower
          (fun j => columnCoefficients (Q *ᵥ Pi.single u 1) (ell + j)) k)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb))
    B Fm → B Fp → B Hm → B Hp → edge Hm + edge Hp = edge Fm + edge Fp := by
  intro B edge hf hf' hh hh'
  have hp (Q : Whole[N]) (hc : B Q)
      (hm : let W := Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single u 1)) (N + 1)
        matrixDerivative (rawLetterDerivation u.val) Q =
          Q * ordinaryStrideShift CohField (N + 1) u.val * Q + Q * W - W * Q) :
      (matrixDerivative (rawLetterDerivation u.val) Q).submatrix
        (strideWindow hb) (strideWindow ha) = edge Q := by
    rw [hm]
    apply ordinary_stride_project_driver Q u q ha hb hraw
    · intro j i hj
      apply hc.1 j (strideWindow ha i) hj
      change a ≤ a + i.val
      omega
    · intro i j hj
      apply hc.2.1 (strideWindow hb i) j _ hj
      change a + ell + i.val < a + ell + k
      exact Nat.add_lt_add_left i.isLt _
    · intro i hi
      apply hc.2.2 i u hi
      omega
  rw [← hp Hm hh h.2.2.2.1, ← hp Hp hh' h.2.2.2.2,
    ← hp Fm hf h.2.1, ← hp Fp hf' h.2.2.1]
  apply Matrix.ext
  intro i j
  have he := congrArg (fun Q : Whole[N] =>
    rawLetterDerivation u.val (Q (strideWindow hb i) (strideWindow ha j))) h.1
  simpa only [matrixDerivative, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
    map_add] using he

end OriginalProjection

end SkewRestorationBash
