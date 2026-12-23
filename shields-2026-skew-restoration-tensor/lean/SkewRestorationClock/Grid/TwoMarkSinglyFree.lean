/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkSinglyFree.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadAssemblyK
import SkewRestorationClock.Grid.LastHeadRows
import SkewRestorationClock.Grid.PrivateBands
import SkewRestorationClock.Compensation.TwoMarkPairTwoFrames
import SkewRestorationClock.Grid.TwoMarkNeutralCaps

/-!
# Singly free heads after calibration through the whole

In `sec:compensation`, subtract the covered member from the paired observation, on positive
projection rows and on nonpivot kernel columns. Both observations are at the same index in the
two reads. A physical component on the unturned board is reflected before using its whole block
in the turned read.
-/

namespace SkewRestorationClock.Grid

open SkewGluing PowerSeries Matrix
  SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip SkewRestorationClock.Probes

/-- On an internal head covered by a whole interval, the two gridded multipliers leave every
nonpivot column of the trial kernel unchanged. The head can be either endpoint of the interval. -/
theorem covered_kernel_nonpivot_of_grid {K : Type*} [Field K] {m p w M a l k : ℕ}
    {KH KT : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {S R : K⟦X⟧}
    (hp : 0 < p) (hwp : w < p) (hm : m = M * p + w)
    (ha : 1 ≤ a) (hfin : a + l < M) (hk : k ≤ l)
    (hK : blk KH (a * p) (a * p) (l * p + w + 1) =
      mulMat (l * p + w) S * blk KT (a * p) (a * p) (l * p + w + 1) * mulMat (l * p + w) R)
    (hS0 : coeff 0 S = 1) (hR0 : coeff 0 R = 1)
    (hS : GriddedBelow p (l * p + w + 1) S) (hR : GriddedBelow p (l * p + w + 1) R)
    (hcol : ∀ i c, m - c < M * p → c % p ≠ w → i < c / p * p → ext KT i c = 0)
    (i c : Fin (w + 1)) (hc : (c : ℕ) < w) :
    blk KH ((a + k) * p) ((a + k) * p) (w + 1) i c =
      blk KT ((a + k) * p) ((a + k) * p) (w + 1) i c := by
  have hi := i.isLt
  have hkl := Nat.mul_le_mul_right p hk
  have hx : k * p + (i : ℕ) < l * p + w + 1 := by omega
  have hy : k * p + (c : ℕ) < l * p + w + 1 := by omega
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p ha
  have hMp : 0 < M * p := Nat.mul_pos (by omega) hp
  have hwin : a * p + (l * p + w) < m + 1 := by
    have h := Nat.mul_le_mul_right p hfin.le
    rw [Nat.add_mul] at h
    omega
  rw [blk_entry, blk_entry, Nat.add_mul, add_assoc, add_assoc,
    ← ext_blk_shift (X := KH) (n := l * p + w) hx hy,
    ← ext_blk_shift (X := KT) (n := l * p + w) hx hy, hK]
  refine ext_conj_of_cross _ S R (p := p) (D := l * p + w + 1) (by omega) hS0 hR0 hx
    (by omega) hS hR ?_
  intro u v hu hv hvs hne hdu hdv
  rw [ext_blk_shift (by omega) (by omega)]
  obtain ⟨b, hb⟩ := hdv
  have ev : a * p + v = (a + k + b) * p + (c : ℕ) := by
    simp only [Nat.add_mul]
    rw [mul_comm b p]
    omega
  have hcp : (c : ℕ) < p := hc.trans hwp
  refine hcol _ _ (by omega) ?_ ?_
  · rw [ev, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcp]
    exact hc.ne
  · rw [ev, Nat.add_comm ((a + k + b) * p) (c : ℕ), Nat.add_mul_div_right _ _ hp,
      Nat.div_eq_of_lt hcp, zero_add]
    simp only [Nat.add_mul]
    rcases hne with hlu | hrv
    · have hpos : 0 < k * p + (i : ℕ) - u := by omega
      have hgap := Nat.le_of_dvd hpos hdu
      omega
    · have hpos : 0 < v - (k * p + (c : ℕ)) := by omega
      have hgap := Nat.le_of_dvd hpos (show p ∣ v - (k * p + (c : ℕ)) from ⟨b, hb⟩)
      rw [mul_comm b p]
      omega

private theorem head_mulMat_row {K : Type*} [Field K] {m a w : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (g : K⟦X⟧)
    (hw : a + (w + 1) ≤ m + 1) (i c : Fin (w + 1))
    (hrow : ∀ k, a + (w + 1) ≤ k → ext P (a + i) k = 0) :
    blk (P * mulMat m g) a a (w + 1) i c =
      (blk P a a (w + 1) * mulMat w g) i c := by
  change ext (P * mulMat m g) (a + i) (a + c) = _
  rw [ext_mul]
  have hsub : Finset.Ico a (a + (w + 1)) ⊆ Finset.range (m + 1) := by
    intro k hk
    have := (Finset.mem_Ico.mp hk).2
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub (fun k _ hk => ?_)]
  · rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range (fun k => ext P (a + i) (a + k) *
        ext (mulMat m g) (a + k) (a + c)) (w + 1), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← blk_mulMat_diag g hw]
    rfl
  · by_cases h : k < a
    · rw [ext_mulMat, if_neg (by omega), mul_zero]
    · have h' : a + (w + 1) ≤ k := by
        by_contra! hn
        exact hk (Finset.mem_Ico.mpr ⟨by omega, hn⟩)
      rw [hrow k h', zero_mul]

/-- The nonpivot columns of a head are determined by the positive rows of the projection at
the reflected window, provided those rows see no later input. There is no cut hypothesis at
the head itself. -/
theorem head_kernel_nonpivot_of_reflected_rows {K : Type*} [Field K] {m a b w : ℕ}
    {T P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {N : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {g : K⟦X⟧} (hab : a + (w + 1) + b = m + 1)
    (hT : antiT T = P * mulMat m g)
    (hrow : ∀ i : Fin (w + 1), i ≠ 0 → ∀ k, b + (w + 1) ≤ k → ext P (b + i) k = 0)
    (href : ∀ i : Fin (w + 1), i ≠ 0 → ∀ k, blk P b b (w + 1) i k = N i k)
    (i c : Fin (w + 1)) (hc : (c : ℕ) < w) :
    blk T a a (w + 1) i c = antiT (N * mulMat w g) i c := by
  have hc' : c.rev ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_rev, Fin.val_zero] at this
    omega
  have e := congrFun (congrFun (blk_antiT T hab) c.rev) i.rev
  rw [hT, head_mulMat_row P g (by omega) c.rev i.rev (hrow c.rev hc'),
    antiT_apply, Fin.rev_rev, Fin.rev_rev] at e
  rw [← e, antiT_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [href c.rev hc' k]

/-- The two board gauges are units when neither distinguished endpoint is selected. -/
theorem unitU_pair_ne_zero {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hlast : Fin.last m ∉ I) :
    constantCoeff (unitU m L jtSeries) ≠ 0 ∧ constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
  obtain ⟨hL', h0', _⟩ := board_antiT hL h0 hlast
  rw [unitU_const hL h0, unitU_const hL' h0']
  exact ⟨one_ne_zero, one_ne_zero⟩

/-- Transporting a proper board along its span preserves both gauge series. -/
theorem unitU_pair_cast_board {m n : ℕ} (PH : Profile n) (h : Prof.span PH = m) :
    unitU m (castBoard PH h) jtSeries = unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries ∧
      unitU m (antiT (castBoard PH h)) jtSeries =
        unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries := by
  subst m
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- Schur equality observes the whole paired exterior kernel, not just its block at cut heads.
The common Gram series is needed only through the board span. -/
theorem paired_kernel_sum_of_profiles {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hSchur : PF.schur = PH.schur)
    (hm0 : 0 < Prof.span PF) :
    let m := Prof.span PF
    let F := Prof.properPaddedInverse PF
    let H := castBoard PH hm
    kOp F (unitU m F jtSeries) (unitU m (antiT F) jtSeries) +
      kOp (antiT F) (unitU m (antiT F) jtSeries) (unitU m F jtSeries) =
    kOp H (unitU m H jtSeries) (unitU m (antiT H) jtSeries) +
      kOp (antiT H) (unitU m (antiT H) jtSeries) (unitU m H jtSeries) := by
  intro m F H
  obtain ⟨CH, IH, hH, h0H, hlastH⟩ := isPaddedInverse_cast PH (Prof.span PF) hm
  obtain ⟨hUF, hVF⟩ := unitU_pair_ne_zero (Prof.isPaddedInverse_properPaddedInverse PF)
    (Prof.properPadded_zero_notMem PF) (Prof.properPadded_last_notMem PF)
  obtain ⟨hUH, hVH⟩ := unitU_pair_ne_zero hH h0H hlastH
  have hh : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  set WF := wOf jtSeries (unitU m F jtSeries) (unitU m (antiT F) jtSeries)
  set WH := wOf jtSeries (unitU m H jtSeries) (unitU m (antiT H) jtSeries)
  have hW : AgreeBelow (m + 1) WH WF := by
    obtain ⟨eU, eV⟩ := unitU_pair_cast_board PH hm
    have hg : ∀ d ≤ m, coeff d (unitU m (antiT H) jtSeries * unitU m H jtSeries) =
        coeff d (unitU m (antiT F) jtSeries * unitU m F jtSeries) := by
      intro d hd
      change coeff d (unitU (Prof.span PF) (antiT (castBoard PH hm)) jtSeries *
        unitU (Prof.span PF) (castBoard PH hm) jtSeries) = _
      rw [eU, eV]
      exact common_G_of_schur_eq PF PH hm hSchur hm0 d hd
    intro d hd
    exact (by
      simpa only [WF, WH, wOf, mul_assoc] using coeff_W_eq_of_common_G jtSeries hg d (by omega))
  have hQ : mulMat m WH⁻¹ = mulMat m WF⁻¹ :=
    mulMat_congr fun d hd => (hW.inv (constantCoeff_wOf hh hUH hVH)
      (constantCoeff_wOf hh hUF hVF)) d (by omega)
  have hP : projOpOf F jtSeries (unitU m F jtSeries) +
      projOpOf (antiT F) jtSeries (unitU m (antiT F) jtSeries) =
      projOpOf H jtSeries (unitU m H jtSeries) +
        projOpOf (antiT H) jtSeries (unitU m (antiT H) jtSeries) := by
    have e := hsum_of_profiles' PF PH hm hSchur hm0 0 (m + 1)
    have full (D : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
        blk D 0 0 (m + 1) = D := by
      ext i c
      simpa only [Operators.blk, Matrix.of_apply, zero_add] using ext_fin D i c
    rw [full, full, full, full] at e
    exact e
  obtain ⟨eF, eF'⟩ := kOp_pair F (antiT F) hh hUF hVF
  obtain ⟨eH, eH'⟩ := kOp_pair H (antiT H) hh hUH hVH
  calc
    _ = (projOpOf F jtSeries (unitU m F jtSeries) +
        projOpOf (antiT F) jtSeries (unitU m (antiT F) jtSeries)) * mulMat m WF⁻¹ := by
      rw [Matrix.add_mul]
      exact (congrArg₂ (· + ·) eF eF').symm
    _ = (projOpOf H jtSeries (unitU m H jtSeries) +
        projOpOf (antiT H) jtSeries (unitU m (antiT H) jtSeries)) * mulMat m WH⁻¹ := by
      rw [hP, hQ]
    _ = _ := by
      rw [Matrix.add_mul]
      exact congrArg₂ (· + ·) eH eH'

private theorem free_action_of_nonpivot {K : Type*} [Field K] {w : ℕ}
    {H U V : K⟦X⟧} (hH : constantCoeff H ≠ 0) (hU : constantCoeff U ≠ 0)
    (hV : constantCoeff V ≠ 0) {B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hK : ∀ i c : Fin (w + 1), (c : ℕ) < w → kOp B U V i c = kOp A U V i c)
    (x : Fin (w + 1) → K) (hx : rhoRow w (wOf H U V) ⬝ᵥ x = 0) :
    projOpOf B H U *ᵥ x = projOpOf A H U *ᵥ x := by
  let W := wOf H U V
  have hW := constantCoeff_wOf hH hU hV
  have e (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
      projOpOf D H U = kOp D U V * mulMat w W := by
    rw [← projOpOf_mul_inv_wOf D hH hU hV, Matrix.mul_assoc, ← mulMat_mul,
      PowerSeries.inv_mul_cancel _ hW, Operators.mulMat_one, Matrix.mul_one]
  have hv : (mulMat w W *ᵥ x) (Fin.last w) = 0 := by
    rw [← hx]
    simp only [Matrix.mulVec, dotProduct, mulMat_apply, Fin.val_last, rhoRow]
    exact Finset.sum_congr rfl fun j _ => by rw [if_pos (Nat.lt_succ_iff.mp j.2)]
  rw [e B, e A, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases (Nat.lt_succ_iff.mp c.2).lt_or_eq with hc | hc
  · rw [hK i c hc]
  · have ec : c = Fin.last w := Fin.ext hc
    subst c
    change kOp B U V i (Fin.last w) * (mulMat w W *ᵥ x) (Fin.last w) =
      kOp A U V i (Fin.last w) * (mulMat w W *ᵥ x) (Fin.last w)
    rw [hv, mul_zero, mul_zero]

private noncomputable abbrev kPlus {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :=
  kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)

private noncomputable abbrev kMinus {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :=
  kOp (antiT L) (unitU m (antiT L) jtSeries) (unitU m L jtSeries)

private noncomputable abbrev pairedHeat {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :=
  wOf jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries)

private theorem heat_unit : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
  rw [constantCoeff_jtSeries]
  exact one_ne_zero

private theorem kernel_blk_cast {m m' : ℕ} (h : m' = m)
    (L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField) (b w : ℕ) :
    blk (kPlus (h ▸ L)) b b (w + 1) = blk (kPlus L) b b (w + 1) ∧
    blk (kMinus (h ▸ L)) b b (w + 1) = blk (kMinus L) b b (w + 1) := by
  subst m
  exact ⟨rfl, rfl⟩

private theorem reflect_head_arith {m p w M j : ℕ} (hm : m = M * p + w) (hj : j ≤ M) :
    j * p + (w + 1) + (M - j) * p = m + 1 := by
  have e : j * p + (M - j) * p = M * p := by
    rw [← Nat.add_mul, show j + (M - j) = M by omega]
  omega

/-- On the paired kernel observation of a chart mate, the nonpivot columns are determined by
the two initial projection blocks of the mate in their common heat gauge. The chart supplies
the reflected positive rows and their no-later-input bounds. -/
theorem paired_kernel_head_nonpivot_of_chart {r p M j w : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hw : χ.ω.width = w) (hM : span χ.D = M)
    (hm : Prof.span PF = M * p + w) (hmH : Prof.span PH = Prof.span PF)
    (hj1 : 1 ≤ j) (hjM : j < M) :
    let L := Prof.properPaddedInverse PH
    ∀ i c : Fin (w + 1), (c : ℕ) < w →
      (blk (kPlus L) (j * p) (j * p) (w + 1) + blk (kMinus L) (j * p) (j * p) (w + 1)) i c =
      antiT ((pB (Prof.span PH) L 0 w + pB (Prof.span PH) (antiT L) 0 w) *
        mulMat w (pairedHeat L)⁻¹) i c := by
  intro L i c hc
  let F := Prof.properPaddedInverse PF
  let m := Prof.span PF
  let a := j * p
  let b := (M - j) * p
  have hp : 0 < p := by have := (hχ.span_data hch).2.2.2.1; omega
  have hMp : 0 < M * p := Nat.mul_pos (by omega) hp
  have hm0 : 0 < m := by change 0 < Prof.span PF; omega
  have hwspan : w ≤ m := by change w ≤ Prof.span PF; omega
  have hmirror : 1 ≤ M - j := by omega
  have hmirrorM : M - j < span χ.D := by omega
  have ⟨hnP, hnM⟩ := chart_noLaterRows_any hχ hch PF 0 (by rw [SkewGluing.translate_zero]) hmirrorM
  have ⟨hrP, hrM⟩ := chart_rows_initial_any hχ hch PF 0 (by rw [SkewGluing.translate_zero])
    hmirror hmirrorM
  rw [hw] at hnP hnM hrP hrM
  obtain ⟨hUF, hVF⟩ := unitU_pair_ne_zero (Prof.isPaddedInverse_properPaddedInverse PF)
    (Prof.properPadded_zero_notMem PF) (Prof.properPadded_last_notMem PF)
  obtain ⟨hUH, hVH⟩ := unitU_pair_ne_zero (Prof.isPaddedInverse_properPaddedInverse PH)
    (Prof.properPadded_zero_notMem PH) (Prof.properPadded_last_notMem PH)
  have eK : blk (kPlus F + kMinus F) a a (w + 1) =
      blk (kPlus L + kMinus L) a a (w + 1) := by
    have h : kPlus F + kMinus F =
        kPlus (castBoard PH hmH) + kMinus (castBoard PH hmH) :=
      paired_kernel_sum_of_profiles PF PH hmH hS hm0
    calc
      _ = blk (kPlus (castBoard PH hmH) + kMinus (castBoard PH hmH)) a a (w + 1) :=
        congrArg (fun B => Operators.blk B a a (w + 1)) h
      _ = _ := by
        rw [blk_add, blk_add]
        exact congrArg₂ (· + ·) (kernel_blk_cast hmH L a w).1 (kernel_blk_cast hmH L a w).2
  have eP : pB (Prof.span PH) L 0 w + pB (Prof.span PH) (antiT L) 0 w =
      pB m F 0 w + pB m (antiT F) 0 w := by
    simpa only [PairedSumAt, Nat.zero_mul] using pairedSumAt_of_profiles hS hmH hm0 p w 0
  have eG : mulMat w (pairedHeat F)⁻¹ = mulMat w (pairedHeat L)⁻¹ := by
    have hW : AgreeBelow (w + 1) (pairedHeat L) (pairedHeat F) := by
      have hg d (hd : d ≤ w) := common_G_of_schur_eq PF PH hmH hS hm0 d (hd.trans hwspan)
      intro d hd
      simpa only [pairedHeat, wOf, mul_assoc] using coeff_W_eq_of_common_G jtSeries hg d (by omega)
    exact mulMat_congr fun d hd => (hW.symm.inv (constantCoeff_wOf heat_unit hUF hVF)
      (constantCoeff_wOf heat_unit hUH hVH)) d (by omega)
  have eFH : antiT (kPlus F + kMinus F) =
      (projOp m F jtSeries + projOp m (antiT F) jtSeries) * mulMat m (pairedHeat F)⁻¹ := by
    obtain ⟨ep, en⟩ := kOp_pair F (antiT F) heat_unit hUF hVF
    have etp : antiT (kPlus F) = kMinus F := antiT_kOp F _ _
    have etn : antiT (kMinus F) = kPlus F := by rw [← etp, Operators.antiT_antiT]
    calc
      _ = antiT (kPlus F) + antiT (kMinus F) := by ext u v; rfl
      _ = kMinus F + kPlus F := by rw [etp, etn]
      _ = _ := by
        change _ = (projOpOf F jtSeries (unitU m F jtSeries) +
          projOpOf (antiT F) jtSeries (unitU m (antiT F) jtSeries)) * mulMat m (pairedHeat F)⁻¹
        rw [Matrix.add_mul]
        exact (congrArg₂ (· + ·) en ep).symm.trans (add_comm _ _)
  have e := head_kernel_nonpivot_of_reflected_rows
    (N := pB m F 0 w + pB m (antiT F) 0 w)
    (reflect_head_arith hm hjM.le) eFH
    (fun u hu k hk => by
      rw [ext_add, hnP (b + u) k (by have := Fin.val_ne_of_ne hu; simp only [Fin.val_zero] at this; omega)
        (by have := u.2; omega) hk,
        hnM (b + u) k (by have := Fin.val_ne_of_ne hu; simp only [Fin.val_zero] at this; omega)
          (by have := u.2; omega) hk, add_zero])
    (fun u hu v => by rw [blk_add, Matrix.add_apply, Matrix.add_apply, hrP u hu v, hrM u hu v])
    i c hc
  rw [eG, ← eP, eK, blk_add] at e
  exact e

/-- Build the two local native tests from trial rows and paired subtraction at the same index.
`hKP` is the whole-interval transfer on nonpivot columns, not a native action hypothesis on
the free member. -/
theorem singly_free_native_lists_of_trial_axes {r p M j w : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hw : χ.ω.width = w) (hM : span χ.D = M)
    (hm : Prof.span PF = M * p + w) (hmH : Prof.span PH = Prof.span PF)
    (hj1 : 1 ≤ j) (hjM : j < M)
    (e0 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (e0' : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1))
    (eM : IsCut (Prof.properPaddedInverse PH) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hcap : CapTie PH p w M cs s t R C)
    (LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField)
    (hU : constantCoeff (unitU (Prof.span PH) LT jtSeries) ≠ 0)
    (hV : constantCoeff (unitU (Prof.span PH) (antiT LT) jtSeries) ≠ 0)
    (hWT : AgreeBelow (w + 1) (pairedHeat LT) (pairedHeat (Prof.properPaddedInverse PH)))
    (hinit : pB (Prof.span PH) LT 0 w = pB (Prof.span PH) (Prof.properPaddedInverse PH) 0 w)
    (hinit' : pB (Prof.span PH) (antiT LT) 0 w =
      pB (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) 0 w)
    (hdev : Cell.headDev (antiT LT) p w j = 0)
    (hdev' : Cell.headDev LT p w (M - j) = 0)
    (hNL : NoLaterRows (Prof.span PH) w ((M - j) * p) LT)
    (hPP : ∀ i c : Fin (w + 1), i ≠ 0 →
      pB (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) (j * p) w i c =
        pB (Prof.span PH) (antiT LT) (j * p) w i c)
    (hKP : ∀ i c : Fin (w + 1), (c : ℕ) < w →
      blk (kMinus (Prof.properPaddedInverse PH)) (j * p) (j * p) (w + 1) i c =
        blk (kMinus LT) (j * p) (j * p) (w + 1) i c) :
    headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 0 0 ∨
      headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 1 1 := by
  let m := Prof.span PH
  let L := Prof.properPaddedInverse PH
  let U := unitU m L jtSeries
  let V := unitU m (antiT L) jtSeries
  let W := pairedHeat L
  let a := j * p
  have hm' : m = M * p + w := hmH.trans hm
  obtain ⟨_, _, _, hp2, hwp⟩ := hχ.span_data hch
  rw [hw] at hwp
  have hp : 0 < p := by omega
  have hMp : 0 < M * p := Nat.mul_pos (by omega) hp
  have hm0 : 0 < Prof.span PF := by omega
  have hwin : a + (w + 1) ≤ m + 1 := by
    have := Nat.mul_le_mul_right p hjM.le
    omega
  obtain ⟨hUL, hVL⟩ := unitU_pair_ne_zero (Prof.isPaddedInverse_properPaddedInverse PH)
    (Prof.properPadded_zero_notMem PH) (Prof.properPadded_last_notMem PH)
  have hcov : Cell.headDev (antiT L) p w j = 0 := by
    rw [headDev_zero_iff_rows] at hdev ⊢
    intro i hi k
    rw [Matrix.sub_apply, sub_eq_zero]
    change pB m (antiT L) (j * p) w i k = pB m (antiT L) 0 w i k
    have ht : pB m (antiT LT) (j * p) w i k = pB m (antiT LT) 0 w i k :=
      sub_eq_zero.mp (by simpa only [Matrix.sub_apply] using (hdev i hi k))
    exact (hPP i k hi).trans (ht.trans (congrFun (congrFun hinit' i) k))
  obtain ⟨hFP, hFM⟩ := chart_rows_initial_any hχ hch PF 0 (by rw [SkewGluing.translate_zero])
    hj1 (by rw [hM]; exact hjM)
  rw [hw] at hFP hFM
  have hdevF : Cell.headDev (Prof.properPaddedInverse PF) p w j = 0 := by
    rw [headDev_zero_iff_rows]
    intro i hi k
    rw [Matrix.sub_apply, hFP i hi k, sub_self]
  have hdevFM : Cell.headDev (antiT (Prof.properPaddedInverse PF)) p w j = 0 := by
    rw [headDev_zero_iff_rows]
    intro i hi k
    rw [Matrix.sub_apply, hFM i hi k, sub_self]
  have hfree := headDev_zero_of_pairedSum (pairedSumAt_of_profiles hS hmH hm0 p w 0)
    (pairedSumAt_of_profiles hS hmH hm0 p w j) hdevF hdevFM hcov
  obtain ⟨hb, hI, hT, hs, ht, hR, hC⟩ := hcap
  refine freeHead_lists_native PH hp hwp hj1 hjM hm' e0 eM c1 c2 hb hs ht hR hC hI hT ?_ hfree
  intro Z hZ x hx
  have hZflags :
      ((Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1).image Fin.val,
       (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2).image Fin.val) =
        slotHead cs s t R C 0 0 := by
    have e (D : Finset ℕ) (hD : ∀ d ∈ D, d < w + 1) :
        (Finset.univ.filter fun d : Fin (w + 1) => (d : ℕ) ∈ D).image Fin.val = D := by
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk, hk'⟩ => hk' ▸ hk, fun hd => ⟨⟨d, hD d hd⟩, hd, rfl⟩⟩
    have hb₀ := (neutral_between hb).1
    have h₁ : ∀ d ∈ (slotHead cs s t R C 0 0).1, d < w + 1 := by
      intro d hd
      have := hb₀.2.1 hd
      rw [← hT] at this
      exact Finset.mem_range.mp (Finset.mem_filter.mp this).1
    have h₂ : ∀ d ∈ (slotHead cs s t R C 0 0).2, d < w + 1 := by
      intro d hd
      have := hb₀.2.2.2 hd
      rw [← hI] at this
      exact Finset.mem_range.mp (Finset.mem_filter.mp this).1
    rw [e _ h₁, e _ h₂]
  have hbetween := (neutral_between hb).1
  unfold SpanningSupportBetween at hbetween
  rw [← hI, ← hT, ← hZflags] at hbetween
  obtain ⟨hAp, hAm⟩ := paired_initial_caps_of_neutral_flags PH hm'.symm hMp e0 e0' hZ hbetween
  let A := projOpOf Z jtSeries U
  let B := projOpOf (antiT Z) jtSeries V
  have hAm' : InitialCap (pB m (antiT L) 0 w) B := by
    change InitialCap _ (adj (gram w (jtSeries * U * V)) A) at hAm
    rw [adj_projOpOf heat_unit hUL hVL] at hAm
    exact hAm
  have hKref : ∀ i c : Fin (w + 1), (c : ℕ) < w →
      (blk (kPlus L) a a (w + 1) + blk (kMinus L) a a (w + 1)) i c =
        (kOp Z U V + kOp (antiT Z) V U) i c := by
    intro i c hc
    rw [paired_kernel_head_nonpivot_of_chart hχ hch hS hw hM hm hmH hj1 hjM i c hc,
      antiT_apply, Matrix.mul_apply]
    have ec : c.rev ≠ 0 := by
      intro e
      have := congrArg Fin.val e
      simp only [Fin.val_rev, Fin.val_zero] at this
      omega
    have key : (pB m L 0 w + pB m (antiT L) 0 w) c.rev =
        (A + B) c.rev := by
      funext k
      simp only [Matrix.add_apply]
      exact congrArg₂ (· + ·) (hAp c.rev k ec).symm (hAm' c.rev k ec).symm
    rw [key, ← Matrix.mul_apply, Matrix.add_mul]
    obtain ⟨ep, en⟩ := kOp_pair Z (antiT Z) heat_unit hUL hVL
    change (A * mulMat w W⁻¹ + B * mulMat w W⁻¹) c.rev i.rev = _
    rw [ep, en]
    have e : antiT (kOp Z U V + kOp (antiT Z) V U) =
        kOp Z U V + kOp (antiT Z) V U := by
      calc
        _ = antiT (kOp Z U V) + antiT (kOp (antiT Z) V U) := by ext u v; rfl
        _ = _ := by
          rw [antiT_kOp, antiT_kOp, Operators.antiT_antiT]
          exact add_comm (kOp (antiT Z) V U) (kOp Z U V)
    exact (Operators.antiT_apply _ i c).symm.trans (congrFun (congrFun e i) c)
  have hKT : ∀ i c : Fin (w + 1), (c : ℕ) < w →
      blk (kMinus LT) a a (w + 1) i c = kOp (antiT Z) V U i c := by
    intro i c hc
    have et : antiT (kMinus LT) =
        projOp m LT jtSeries * mulMat m (pairedHeat LT)⁻¹ := by
      change antiT (kOp (antiT LT) (unitU m (antiT LT) jtSeries) (unitU m LT jtSeries)) = _
      rw [antiT_kOp, Operators.antiT_antiT, projOp]
      exact (projOpOf_mul_inv_wOf LT heat_unit hU hV).symm
    have et' : ∀ u : Fin (w + 1), u ≠ 0 → ∀ v, pB m LT ((M - j) * p) w u v = A u v := by
      rw [headDev_zero_iff_rows] at hdev'
      intro u hu v
      exact (sub_eq_zero.mp (by simpa only [pB, Matrix.sub_apply] using hdev' u hu v)).trans
        ((congrFun (congrFun hinit u) v).trans (hAp u v hu).symm)
    have e := head_kernel_nonpivot_of_reflected_rows (reflect_head_arith hm' hjM.le) et
      (fun u hu k hk => hNL _ k
        (by have := Fin.val_ne_of_ne hu; simp only [Fin.val_zero] at this; omega)
        (by have := u.2; omega) hk) et' i c hc
    have eg : mulMat w (pairedHeat LT)⁻¹ = mulMat w W⁻¹ :=
      mulMat_congr fun d hd => (hWT.inv (constantCoeff_wOf heat_unit hU hV)
        (constantCoeff_wOf heat_unit hUL hVL)) d (by omega)
    rw [eg, projOpOf_mul_inv_wOf Z heat_unit hUL hVL, antiT_kOp] at e
    exact e
  have hlocal : ∀ i c : Fin (w + 1), (c : ℕ) < w →
      kOp (blk L a a (w + 1)) U V i c = kOp Z U V i c := by
    intro i c hc
    have e := hKref i c hc
    rw [Matrix.add_apply, Matrix.add_apply, hKP i c hc, hKT i c hc,
      blk_kOp L U V hUL hwin c1 c2] at e
    exact add_right_cancel e
  have hxW : rhoRow w W ⬝ᵥ x = 0 := by
    have eq : rhoRow w W = rhoRow w (endGram PH w M p) := by
      funext k
      simpa only [rhoRow, W, pairedHeat, wOf, mul_assoc] using
        gram_low_agree PH hm'.symm e0 eM _ (Nat.sub_le w (k : ℕ))
    rwa [eq]
  have eg := unitU_blk_agree (H := jtSeries) L (w := w) (by omega) e0
  rw [← projOpOf_congr_gauge hUL eg (blk L a a (w + 1)), ← projOpOf_congr_gauge hUL eg Z]
  exact free_action_of_nonpivot heat_unit hUL hVL hlocal x hxW

private theorem grid_ratio_low {K : Type*} [Field K] {p w n : ℕ} {R : K⟦X⟧}
    (hw : w < p) (hn : w < n) (hR0 : constantCoeff R = 1) (hR : GriddedBelow p n R) :
    AgreeBelow (w + 1) R 1 := by
  intro d hd
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hR0, map_one]
  · have hnd : ¬ p ∣ d := fun h => (show ¬ p ≤ d by omega) (Nat.le_of_dvd hd0 h)
    rw [hR d (by omega) hnd, coeff_one, if_neg hd0.ne']

/-- For a free forward head opposite the covered head at the same index, grid support of both
ratios through the selected whole interval supplies the axes needed to recover the full lists.
All interval formulas here use the actual turned board, with the two ratios interchanged. -/
theorem singly_free_native_lists_of_gridded_whole {r p M j w a l : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hw : χ.ω.width = w) (hM : span χ.D = M)
    (hm : Prof.span PF = M * p + w) (hmH : Prof.span PH = Prof.span PF)
    (hj1 : 1 ≤ j) (hjM : j < M)
    (e0 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (e0' : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1))
    (eM : IsCut (Prof.properPaddedInverse PH) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hcap : CapTie PH p w M cs s t R C)
    {LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    (hUT : constantCoeff (unitU (Prof.span PH) LT jtSeries) ≠ 0)
    (hVT : constantCoeff (unitU (Prof.span PH) (antiT LT) jtSeries) ≠ 0)
    (hinit : pB (Prof.span PH) LT 0 w = pB (Prof.span PH) (Prof.properPaddedInverse PH) 0 w)
    (hinit' : pB (Prof.span PH) (antiT LT) 0 w =
      pB (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) 0 w)
    (hdevT : ∀ i, 1 ≤ i → i < M → Cell.headDev LT p w i = 0 ∧
      Cell.headDev (antiT LT) p w i = 0)
    (hNL : NoLaterRows (Prof.span PH) w ((M - j) * p) LT)
    (hL : LargeComp PH.rotate p w a l) (ha : a ≤ j) (hj : j ≤ a + l)
    {Rp Rm : LambdaField⟦X⟧} (hRp0 : constantCoeff Rp = 1) (hRm0 : constantCoeff Rm = 1)
    (hRp : GriddedBelow p (l * p + w + 1) Rp) (hRm : GriddedBelow p (l * p + w + 1) Rm)
    (hrp : unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries =
      Rp * unitU (Prof.span PH) LT jtSeries)
    (hrm : unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries =
      Rm * unitU (Prof.span PH) (antiT LT) jtSeries)
    (hcb : CoveredBlock (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      (projOp (Prof.span PH) (antiT LT) jtSeries) Rm⁻¹ Rm p a l w M)
    (hPR : PrivateReturn jtSeries
      (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      (unitU (Prof.span PH) (antiT LT) jtSeries)
      (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (unitU (Prof.span PH) LT jtSeries)
      Rm Rp (antiT (Prof.properPaddedInverse PH)) (antiT LT) p w (LargeComp PH.rotate p w))
    (hStrip : StripBounds (projOp (Prof.span PH) (antiT LT) jtSeries) (kMinus LT) p w M) :
    headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 0 0 ∨
      headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 1 1 := by
  let m := Prof.span PH
  let L := Prof.properPaddedInverse PH
  have hp := hcb.hp
  have hwp : w < p := hcb.hw
  have hm' : m = M * p + w := hmH.trans hm
  have hrot : Prof.span PH.rotate = M * p + w := (Domino.span_rotate_eq PH).trans hm'
  have hend := largeComp_end_lt hp hrot hL
  have hRp' := hRp.inv hp.ne' (by rw [hRp0]; exact one_ne_zero)
  have hRm' := hRm.inv hp.ne' (by rw [hRm0]; exact one_ne_zero)
  have hpc : coeff 0 Rp⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hRp0, inv_one]
  have hmc : coeff 0 Rm⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hRm0, inv_one]
  have hm0 : coeff 0 Rm = 1 := by rw [coeff_zero_eq_constantCoeff_apply, hRm0]
  have hW : AgreeBelow (w + 1) (pairedHeat LT) (pairedHeat L) := by
    have hpL : AgreeBelow (w + 1) (unitU m L jtSeries) (unitU m LT jtSeries) := by
      rw [hrp]
      simpa only [one_mul] using
        (grid_ratio_low hwp (by omega) hRp0 hRp).mul (AgreeBelow.refl (w + 1) (unitU m LT jtSeries))
    have hmL : AgreeBelow (w + 1) (unitU m (antiT L) jtSeries) (unitU m (antiT LT) jtSeries) := by
      rw [hrm]
      simpa only [one_mul] using (grid_ratio_low hwp (by omega) hRm0 hRm).mul
        (AgreeBelow.refl (w + 1) (unitU m (antiT LT) jtSeries))
    exact ((AgreeBelow.refl _ jtSeries).mul (hpL.mul hmL)).symm
  have hk : j - a ≤ l := by omega
  have ej : (a + (j - a)) * p = j * p := by rw [Nat.add_sub_of_le ha]
  have hPaxis : ∀ i c : Fin (w + 1), i ≠ 0 →
      pB m (antiT L) (j * p) w i c = pB m (antiT LT) (j * p) w i c := by
    intro i c hi
    have hi' : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
    have e := rows_eq_of_coveredBlock hcb hmc hm0 hRm' hRm hk
      (by omega : 1 ≤ (i : ℕ)) (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp c.2)
    change blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (w + 1) i c =
      blk (projOp m (antiT LT) jtSeries) (j * p) (j * p) (w + 1) i c
    rw [blk_entry, blk_entry, ← ej, Nat.add_mul, add_assoc, add_assoc]
    exact e
  have hKaxis : ∀ i c : Fin (w + 1), (c : ℕ) < w →
      blk (kMinus L) (j * p) (j * p) (w + 1) i c =
        blk (kMinus LT) (j * p) (j * p) (w + 1) i c := by
    intro i c hc
    have hwin : a * p + (l * p + w + 1) ≤ m + 1 := by
      have := Nat.mul_le_mul_right p hend.le
      rw [Nat.add_mul] at this
      omega
    have e := covered_kernel_nonpivot_of_grid hp hwp hm' hL.pos hend hk
      (hPR.kernel a l hL hwin) hmc hpc hRm' hRp' hStrip.colK i c hc
    simpa only [ej] using e
  exact singly_free_native_lists_of_trial_axes hχ hch hS hw hM hm hmH hj1 hjM e0 e0' eM c1 c2 hcap
    LT hUT hVT hW hinit hinit' (hdevT j hj1 hjM).2
    (hdevT (M - j) (by omega) (by omega)).1 hNL hPaxis hKaxis

end SkewRestorationClock.Grid
