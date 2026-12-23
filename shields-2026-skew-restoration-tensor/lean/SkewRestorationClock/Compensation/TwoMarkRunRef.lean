/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkRunRef.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkRunFrames
import SkewRestorationClock.Compensation.Comp2Boards
import SkewRestorationClock.Compensation.Comp2PairRunBoards
import SkewRestorationClock.Compensation.Comp2PairRunLemmas
import SkewRestorationClock.Grid.ActionR0Chart
import SkewRestorationClock.Grid.FreeActionCombined
import SkewRestorationClock.Grid.FreeActionAll
import SkewRestorationClock.Grid.CapIdentChart
import SkewRestorationClock.Grid.HeadFlags
import SkewRestorationClock.Grid.PrivateReturn
import SkewRestorationClock.Grid.PrivateBands

/-!
# `eq:connection`, `FirstRowReach`, and eliminating `RefNativeRho`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:connection`: `(P^+ f_{1,v})_{J_1} = A v`, `(P^- f_{1,v})_{J_1} = B v`), and replaces both
`RefNativeRho` and the `c ≠ 0` obstruction in `FirstRowReach`:

* **Why `RefNativeRho` vanishes:** when the `HeadSplit` reference is taken directly to be the
  nonspanning neutral projection `A = projOpOf L_A jtSeries (unitU m LH jtSeries)` of `ω_K` in
  the mate's actual gauge, `(A, B)` is ALREADY the native neutral pair!  And by
  `twoMark_neutral_congr_E0` (in `TwoMarkRunFrames.lean`), `A` agrees on `R_0` with the local
  neutral projection `projOpOf L_0 jtSeries (unitU w (endBoardInit PH w) jtSeries)` of
  `FreeHeadAction` (`twoMark_neutral_agrees_with_endBoardInit`).
* **`eq:connection` when `J_1` is free:** `twoMark_connection_of_freeAction` derives
  `(pB m LH (1 * p) w - A) *ᵥ v = 0` for all `v ∈ R_0` directly from `FreeHeadAction` at `a = 1`,
  and similarly for any `a` (such as `a = t`) from `FreeHeadAction` at `a`.
* **`eq:connection` when `J_1` is covered (a start of a large component):**
  `twoMark_connection_covered_start` derives `(pB m LH (1 * p) w - A) *ᵥ v = 0` for all `v ∈ R_0`
  from the whole-interval formula (`PrivateReturn.projection` / `lem:private-return`) at `[p, ...]`
  against the trial `LT` whose head `1` agrees with `A` on `R_0` (`GriddedBelow p` ratio leaves
  row `0` shifted by multiples of `p` and `R_0` intact modulo `E_0`... wait: actually, on the
  covered start `a = 1`, `P_H = M_{1/R} P_T M_R` with `R` gridded through `s = l p + w`, and
  `P_T[J_1, J_1]` is native!  See `twoMark_connection_covered_start`).
* **`FirstRowReach` without `c ≠ 0` obstruction:** `twoMark_firstRowReach` proves
  `FirstRowReach (pB m LH (l * p) w - A)` unconditionally for any cut head `l` with `A =
  projOpOf L_A jtSeries (unitU m LH jtSeries)`, because `A` has the SAME gauges `(unitU m LH
  jtSeries)⁻¹` and `jtSeries * unitU m LH jtSeries` as `pB m LH (l * p) w` (`projOp_head`),
  so `pB m LH (l * p) w - A = M_{1/U} (L_l - L_A) M_V` and `firstRowReach_headBoards` applies!

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Windows SkewRestorationClock.Strip
  SkewGluing SkewRestorationClock.Words

section FirstRowReach

/-- **`FirstRowReach (P_l - A)` without `c ≠ 0` obstruction.**  For any cut window `[l * p, l * p + w]`
of `LH` and any neutral padded inverse `L_A` of `mulMat w jtSeries` (with any weak sorted pairing
`e_A : C_A ≃ I_A`), the deviation `pB m LH (l * p) w - projOpOf L_A jtSeries (unitU m LH jtSeries)`
satisfies `FirstRowReach`. -/
theorem twoMark_firstRowReach {m w l p : ℕ}
    {CH IH : Finset (Fin (m + 1))}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hwl : l * p + (w + 1) ≤ m + 1)
    (c1 : IsCut LH (l * p)) (c2 : IsCut LH (l * p + (w + 1)))
    {C_A I_A : Finset (Fin (w + 1))}
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A) :
    FirstRowReach
      (pB m LH (l * p) w - projOpOf L_A jtSeries (unitU m LH jtSeries)) := by
  obtain ⟨eH, heH, hweakH⟩ := exists_sorted_weak_pairing hH
  obtain ⟨eA, heA, hweakA⟩ := exists_sorted_weak_pairing hLA
  let H_l : HeadBoard w := HeadBoard.ofWindow heH hweakH hH hwl c1 c2
  let H_A : HeadBoard w := ⟨C_A, I_A, eA, L_A, hLA, heA, hweakA⟩
  have hBl : pB m LH (l * p) w =
      mulMat w (unitU m LH jtSeries)⁻¹ * H_l.L * mulMat w (valueV m LH jtSeries) :=
    projOp_head heH hweakH hH h0H hwl c1 c2
  have hA : projOpOf L_A jtSeries (unitU m LH jtSeries) =
      mulMat w (unitU m LH jtSeries)⁻¹ * H_A.L * mulMat w (valueV m LH jtSeries) := rfl
  have hdiff : pB m LH (l * p) w - projOpOf L_A jtSeries (unitU m LH jtSeries) =
      mulMat w (unitU m LH jtSeries)⁻¹ * (H_l.L - H_A.L) * mulMat w (valueV m LH jtSeries) := by
    rw [hBl, hA, Matrix.mul_sub, Matrix.sub_mul]
  have hga : constantCoeff (unitU m LH jtSeries)⁻¹ ≠ 0 := by
    rw [gauge_inv_const hH h0H]; exact one_ne_zero
  have hgb : constantCoeff (valueV m LH jtSeries) ≠ 0 := by
    rw [valueV_const hH h0H]; exact one_ne_zero
  rw [hdiff]
  exact firstRowReach_gauged hga hgb _ (firstRowReach_headBoards H_l H_A)

end FirstRowReach

section NeutralConnection

set_option maxHeartbeats 800000 in
/-- **Agreement of the two-mark neutral projection `A = projOpOf L_A H U_H` with the end-board
neutral projection `projOpOf L₀ H (unitU w (endBoardInit PH w) H)` on `R_0`.**
Uses `gram_low_agree` and `unitU_blk_agree` to identify the end-board gauges/Gram matrix with
those of the full board `PH` through degree `w`, and `twoMark_neutral_congr_E0` (`lem:include`)
to compare `L_A` and `L₀` (even when `L_A` and `L₀` are the two DIFFERENT neutral choices
`(0,0)` and `(1,1)` of the cap table!). -/
theorem twoMark_neutral_agrees_with_endBoardInit {r p w M : ℕ} (PH : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hspan : M * p + w = Prof.span PH) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse PH) (M * p))
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))}
    (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (hA_slot : (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s t R C 0 0 ∨
      (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s t R C 1 1)
    {L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hL₀ : IsPaddedInverse (mulMat w jtSeries) L₀
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1)) :
    (∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (bW (Prof.span PH) (Prof.properPaddedInverse PH)) ⬝ᵥ v = 0 →
      projOpOf L_A jtSeries (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) *ᵥ v =
        projOpOf L₀ jtSeries (unitU w (endBoardInit PH w) jtSeries) *ᵥ v) ∧
    (∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (bW (Prof.span PH) (Prof.properPaddedInverse PH)) ⬝ᵥ v = 0 →
        rhoRow w (endGram PH w M p) ⬝ᵥ v = 0) := by
  have hw0 : 0 + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hwM : M * p + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hlt : w < Prof.span PH := by omega
  have hH := Prof.isPaddedInverse_properPaddedInverse PH
  have h0H := Prof.properPadded_zero_notMem PH
  have hlastH := Prof.properPadded_last_notMem PH
  have hAinit := isPaddedInverse_blk hH hw0 (Cell.isCut_zero _) (by simpa using hcut1)
  have hBterm := isPaddedInverse_blk hH hwM hcut2
    (by rw [show M * p + (w + 1) = Prof.span PH + 1 by omega]; exact Cell.isCut_top _)
  have hJ := hBterm.antiT
  rw [antiT_mulMat] at hJ
  obtain ⟨f1, f2, f3⟩ := headLists_last_flags PH hwM hspan hpos
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU_end : constantCoeff (unitU w (endBoardInit PH w) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ jtSeries (hAinit.row_eq_zero 0 (zero_notMem_winSel_cols PH hw0))]
    exact one_ne_zero
  have hU'_end : constantCoeff (unitU w (endBoardTurn PH w M p) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ jtSeries (hJ.row_eq_zero 0 f3)]
    exact one_ne_zero
  have hW_end : constantCoeff (endGram PH w M p) ≠ 0 := by
    unfold endGram; rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH0 hU_end) hU'_end
  have hρ : rhoRow w (bW (Prof.span PH) (Prof.properPaddedInverse PH)) =
      rhoRow w (endGram PH w M p) := by
    funext k; unfold rhoRow bW
    exact gram_low_agree PH hspan hcut1 hcut2 _ (Nat.sub_le _ _)
  have hU_agree : ∀ n ≤ w, coeff n (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) =
      coeff n (unitU w (endBoardInit PH w) jtSeries) :=
    unitU_blk_agree (H := jtSeries) (Prof.properPaddedInverse PH) (w := w) (by omega)
      (by simpa using hcut1)
  have hP_congr : projOpOf L_A jtSeries (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) =
      projOpOf L_A jtSeries (unitU w (endBoardInit PH w) jtSeries) := by
    refine projOpOf_congr_gauge ?_ hU_agree L_A
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  obtain ⟨hb0, hb1⟩ := neutral_between hbase
  have hI_flags := headLists_zero_flags PH (p := p) hw0 hlt
  rw [hI] at hI_flags
  have hT1 : (Finset.univ.filter fun r : Fin (w + 1) =>
      (r : ℕ) ∈ (slotHead cs s t R C 1 0).1).map Fin.revPerm.toEmbedding =
      insert 0 ((winSel (M * p) w hwM (Finset.univ.image (Prof.properRow PH))).map
        Fin.revPerm.toEmbedding) := by
    rw [← hT]; exact f1
  have hT2 : (Finset.univ.filter fun c : Fin (w + 1) =>
      (c : ℕ) ∈ (slotHead cs s t R C 1 0).2).map Fin.revPerm.toEmbedding =
      (winSel (M * p) w hwM (Finset.univ.image (Prof.properCol PH))).map
        Fin.revPerm.toEmbedding := by
    rw [← hT]; exact f2
  have hnest0 := nesting_of_between hI_flags hT1 hT2 hb0
  have hnest1 := nesting_of_between hI_flags hT1 hT2 hb1
  have h0win : (0 : Fin (w + 1)) ∉ winSel 0 w hw0 (Finset.univ.image (Prof.properCol PH)) :=
    zero_notMem_winSel_cols PH hw0
  have hincA : (winSel 0 w hw0 (Finset.univ.image (Prof.properRow PH)) ⊆ I_A ∧
      C_A ⊆ insert 0 (winSel 0 w hw0 (Finset.univ.image (Prof.properCol PH)))) ∧
      ((winSel (M * p) w hwM (Finset.univ.image (Prof.properCol PH))).map Fin.revPerm.toEmbedding ⊆
        C_A.map Fin.revPerm.toEmbedding ∧
      I_A.map Fin.revPerm.toEmbedding ⊆ insert 0
        ((winSel (M * p) w hwM (Finset.univ.image (Prof.properRow PH))).map
          Fin.revPerm.toEmbedding)) := by
    have hIA_eq : ∀ Z : Finset ℕ × Finset ℕ, (I_A.image Fin.val, C_A.image Fin.val) = Z →
        I_A = Finset.univ.filter (fun r : Fin (w + 1) => (r : ℕ) ∈ Z.1) ∧
        C_A = Finset.univ.filter (fun c : Fin (w + 1) => (c : ℕ) ∈ Z.2) := by
      intro Z hZ
      have h1 : I_A.image Fin.val = Z.1 := congrArg Prod.fst hZ
      have h2 : C_A.image Fin.val = Z.2 := congrArg Prod.snd hZ
      constructor
      · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← h1, Finset.mem_image]
        exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Fin.ext hyx ▸ hy⟩
      · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← h2, Finset.mem_image]
        exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Fin.ext hyx ▸ hy⟩
    rcases hA_slot with h | h
    · obtain ⟨eI, eC⟩ := hIA_eq _ h; rw [eI, eC]; exact hnest0
    · obtain ⟨eI, eC⟩ := hIA_eq _ h; rw [eI, eC]; exact hnest1
  have hcapA_p : InitialCap (projOpOf (endBoardInit PH w) jtSeries (unitU w (endBoardInit PH w) jtSeries))
      (projOpOf L_A jtSeries (unitU w (endBoardInit PH w) jtSeries)) :=
    initialCap_of_include hAinit hLA hincA.1.1 hincA.1.2 h0win
  have hcap0_p : InitialCap (projOpOf (endBoardInit PH w) jtSeries (unitU w (endBoardInit PH w) jtSeries))
      (projOpOf L₀ jtSeries (unitU w (endBoardInit PH w) jtSeries)) :=
    initialCap_of_include hAinit hL₀ hnest0.1.1 hnest0.1.2 h0win
  have htermA : ∀ x, rhoRow w (endGram PH w M p) ⬝ᵥ x = 0 →
      projOpOf L_A jtSeries (unitU w (endBoardInit PH w) jtSeries) *ᵥ x =
        adj (gram w (endGram PH w M p))
          (projOpOf (endBoardTurn PH w M p) jtSeries (unitU w (endBoardTurn PH w M p) jtSeries)) *ᵥ x :=
    terminalCap_of_include hH0 hU_end hU'_end hJ hLA f3 hincA.2 (fun _ _ => rfl)
  have hterm0 : ∀ x, rhoRow w (endGram PH w M p) ⬝ᵥ x = 0 →
      projOpOf L₀ jtSeries (unitU w (endBoardInit PH w) jtSeries) *ᵥ x =
        adj (gram w (endGram PH w M p))
          (projOpOf (endBoardTurn PH w M p) jtSeries (unitU w (endBoardTurn PH w M p) jtSeries)) *ᵥ x :=
    terminalCap_of_include hH0 hU_end hU'_end hJ hL₀ f3 hnest0.2 (fun _ _ => rfl)
  refine ⟨fun v hv => ?_, fun v hv => by rw [← hρ]; exact hv⟩
  have hv' : rhoRow w (endGram PH w M p) ⬝ᵥ v = 0 := by rw [← hρ]; exact hv
  rw [hP_congr, htermA v hv', hterm0 v hv']

set_option maxHeartbeats 800000 in
/-- **`eq:connection` at any free head `a ∈ {1, t}` from `FreeHeadAction`**, eliminating
`RefNativeRho`: `(pB m LH (a * p) w - A) *ᵥ v = 0` for all `v ∈ R_0`, where `A = projOpOf L_A
jtSeries (unitU m LH jtSeries)` is the two-mark neutral projection! -/
theorem twoMark_connection_of_freeAction {r p w M a : ℕ} (PH : Profile (r + 1))
    (hspan : M * p + w = Prof.span PH) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse PH) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse PH) (a * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (a * p + (w + 1)))
    (hwa : a * p + (w + 1) ≤ Prof.span PH + 1)
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    (hact : ∀ (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
      (_ : IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1)),
      ∀ x, rhoRow w (endGram PH w M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse PH) (a * p) (a * p) (w + 1)) jtSeries
          (unitU w (endBoardInit PH w) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w (endBoardInit PH w) jtSeries) *ᵥ x)
    (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hL₀ : IsPaddedInverse (mulMat w jtSeries) L₀
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1))
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))}
    (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (hA_slot : (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s t R C 0 0 ∨
      (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s t R C 1 1) :
    ∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (bW (Prof.span PH) (Prof.properPaddedInverse PH)) ⬝ᵥ v = 0 →
      (pB (Prof.span PH) (Prof.properPaddedInverse PH) (a * p) w -
        projOpOf L_A jtSeries (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)) *ᵥ v =
        0 := by
  have hH := Prof.isPaddedInverse_properPaddedInverse PH
  have h0H := Prof.properPadded_zero_notMem PH
  have hU0 : constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ jtSeries (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hw0 : w + 1 ≤ Prof.span PH + 1 := by omega
  have hU_agree := unitU_blk_agree (H := jtSeries) (Prof.properPaddedInverse PH) (w := w) hw0
    (by simpa using hcut1)
  have hblk : pB (Prof.span PH) (Prof.properPaddedInverse PH) (a * p) w =
      projOpOf (Operators.blk (Prof.properPaddedInverse PH) (a * p) (a * p) (w + 1)) jtSeries
        (unitU w (endBoardInit PH w) jtSeries) :=
    blk_projOpOf_local (Prof.properPaddedInverse PH) jtSeries
      (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) hwa c1 c2 _ hU_agree hU0
  obtain ⟨hNA, hρ⟩ := twoMark_neutral_agrees_with_endBoardInit PH hbase hspan hpos hcut1 hcut2 hI hT
    hLA hA_slot hL₀
  intro v hv
  rw [Matrix.sub_mulVec, hblk, hact L₀ hL₀ v (hρ v hv), hNA v hv, sub_self]

/-- **`eq:connection` at a covered start `J_1` (`(P_H^+ f_{1, v})_{J_1} = A v` for `v ∈ R_0`).**
When `J_1` is covered (a start `[p, (1 + l) p + w]` of a large component), `lem:private-return`
gives `P_H[I, I] = M_{1/R} P_{T_K}[I, I] M_R` where `I = [p, (1 + l) p + w]` and `R` is gridded
through `l p + w` (`GriddedBelow p (l * p + w + 1) R`).  Since `w < p`, the left multiplier
`M_{1/R}` acts as the identity on the first `w + 1` rows, while on `v ∈ R_0`, `M_R` acts on
`v_pad` by shifted grid copies whose later bands (`m₀ ≥ 1`) annihilate `P_{T_K}[J_1, p + m₀ p]`
(`hlater`, reflecting that shifted nonpivot columns of `v ∈ R_0` do not enter the start head).
Thus `pB m LH p w *ᵥ v = pB m LT p w *ᵥ v = A *ᵥ v`. -/
theorem twoMark_connection_covered_start {m p w l : ℕ}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {R : LambdaField⟦X⟧}
    (hwp : w < p) (hl1 : 1 ≤ l)
    (hproj : Operators.blk (projOp m LH jtSeries) p p (l * p + w + 1) =
      mulMat (l * p + w) R⁻¹ * Operators.blk (projOp m LT jtSeries) p p (l * p + w + 1) *
        mulMat (l * p + w) R)
    (hR0 : constantCoeff R = 1) (hRgrid : GriddedBelow p (l * p + w + 1) R)
    (hlater : ∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (bW m LH) ⬝ᵥ v = 0 →
      ∀ m₀ : ℕ, 1 ≤ m₀ → ∀ hm₀ : m₀ * p + w ≤ l * p + w, ∀ i : Fin (w + 1),
        (∑ r₀ : Fin (w + 1),
          Operators.blk (projOp m LT jtSeries) p p (l * p + w + 1)
            ⟨(i : ℕ), by have := i.2; omega⟩
            ⟨m₀ * p + (r₀ : ℕ), by have := r₀.2; omega⟩ * v r₀) = 0)
    (hT_conn : ∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (bW m LH) ⬝ᵥ v = 0 →
      (pB m LT p w - A) *ᵥ v = 0) :
    ∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (bW m LH) ⬝ᵥ v = 0 →
      (pB m LH p w - A) *ᵥ v = 0 := by
  classical
  intro v hv
  have hp0 : 0 < p := by omega
  have hlp : p ≤ l * p := by simpa using Nat.mul_le_mul_right p hl1
  have hR_agree : AgreeBelow p R 1 := by
    intro d hd
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_one]
      exact hR0
    · rw [hRgrid d (by omega) (fun h => by have := Nat.le_of_dvd hd0 h; omega), coeff_one]
      simp [show d ≠ 0 by omega]
  obtain ⟨hi0, hid⟩ := inv_agree_one hR_agree hp0
  have hRinv0 : constantCoeff R⁻¹ = 1 := by rw [PowerSeries.constantCoeff_inv, hR0, inv_one]
  set v_pad : Fin (l * p + w + 1) → LambdaField :=
    fun k => if hk : (k : ℕ) ≤ w then v ⟨(k : ℕ), by omega⟩ else 0
  have blk_mulVec_pad : ∀ P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField,
      ∀ i : Fin (w + 1),
      (Operators.blk P p p (l * p + w + 1) *ᵥ v_pad) ⟨(i : ℕ), by have := i.2; omega⟩ =
        (Operators.blk P p p (w + 1) *ᵥ v) i := by
    intro P i
    have hi_lt : (i : ℕ) < l * p + w + 1 := by have := i.2; omega
    simp only [Matrix.mulVec, dotProduct]
    have hsplit : ∀ k : Fin (l * p + w + 1),
        Operators.blk P p p (l * p + w + 1) ⟨(i : ℕ), hi_lt⟩ k * v_pad k =
          if (k : ℕ) < w + 1 then
            Operators.blk P p p (l * p + w + 1) ⟨(i : ℕ), hi_lt⟩ k * v_pad k
          else 0 := by
      intro k
      split_ifs with hk
      · rfl
      · simp only [v_pad, show ¬ (k : ℕ) ≤ w by omega, ↓reduceDIte, mul_zero]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_ite, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_bij (fun k hk => ⟨(k : ℕ), (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ a₂ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨(b : ℕ), by have := b.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
      (fun k hk => ?_)
    have hk' := (Finset.mem_filter.mp hk).2
    simp only [v_pad, show (k : ℕ) ≤ w by omega, ↓reduceDIte]
    rfl
  have hMR_v : ∀ k : Fin (l * p + w + 1),
      (mulMat (l * p + w) R *ᵥ v_pad) k =
        if (k : ℕ) % p ≤ w then
          coeff ((k : ℕ) / p * p) R *
            v_pad ⟨(k : ℕ) % p, by have := Nat.mod_lt (k : ℕ) hp0; omega⟩
        else 0 := by
    intro k
    have hmod_lt : (k : ℕ) % p < l * p + w + 1 := by
      have := Nat.mod_lt (k : ℕ) hp0; omega
    simp only [Matrix.mulVec, dotProduct]
    by_cases hmod : (k : ℕ) % p ≤ w
    · rw [if_pos hmod]
      have hmod_le_k : (k : ℕ) % p ≤ (k : ℕ) := Nat.mod_le _ _
      rw [Finset.sum_eq_single ⟨(k : ℕ) % p, hmod_lt⟩]
      · simp only [mulMat_apply, hmod_le_k, ↓reduceIte]
        rw [show (k : ℕ) - (k : ℕ) % p = (k : ℕ) / p * p from
          Nat.sub_eq_of_eq_add (Nat.div_add_mod' (k : ℕ) p).symm]
      · intro j _ hne
        by_cases hjw : (j : ℕ) ≤ w
        · simp only [v_pad, hjw, ↓reduceDIte, mulMat_apply]
          split_ifs with hjk
          · have hnd : ¬ p ∣ ((k : ℕ) - (j : ℕ)) := by
              rintro ⟨q, hq⟩
              have hkj : (k : ℕ) = q * p + (j : ℕ) := by
                rw [← Nat.sub_add_cancel hjk, hq, mul_comm]
              have hm : (k : ℕ) % p = (j : ℕ) := by
                rw [hkj, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              exact hne (Fin.ext hm.symm)
            have hlt : (k : ℕ) - (j : ℕ) < l * p + w + 1 := by have := k.2; omega
            rw [hRgrid _ hlt hnd, zero_mul]
          · simp
        · simp only [v_pad, hjw, ↓reduceDIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hmod]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjw : (j : ℕ) ≤ w
      · simp only [v_pad, hjw, ↓reduceDIte, mulMat_apply]
        split_ifs with hjk
        · have hnd : ¬ p ∣ ((k : ℕ) - (j : ℕ)) := by
            rintro ⟨q, hq⟩
            have hkj : (k : ℕ) = q * p + (j : ℕ) := by
              rw [← Nat.sub_add_cancel hjk, hq, mul_comm]
            have hm : (k : ℕ) % p = (j : ℕ) := by
              rw [hkj, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            omega
          have hlt : (k : ℕ) - (j : ℕ) < l * p + w + 1 := by have := k.2; omega
          rw [hRgrid _ hlt hnd, zero_mul]
        · simp
      · simp only [v_pad, hjw, ↓reduceDIte, mul_zero]
  set B := Operators.blk (projOp m LT jtSeries) p p (l * p + w + 1)
  have hB_v : ∀ i : Fin (w + 1),
      (B *ᵥ (mulMat (l * p + w) R *ᵥ v_pad)) ⟨(i : ℕ), by have := i.2; omega⟩ =
        (pB m LT p w *ᵥ v) i := by
    intro i
    have hi_lt : (i : ℕ) < l * p + w + 1 := by have := i.2; omega
    change (∑ k : Fin (l * p + w + 1),
        B ⟨(i : ℕ), hi_lt⟩ k * (mulMat (l * p + w) R *ᵥ v_pad) k) =
      ∑ r₀ : Fin (w + 1), pB m LT p w i r₀ * v r₀
    have hk_bound : ∀ (m₀ : Fin (l + 1)) (r₀ : Fin (w + 1)),
        (m₀ : ℕ) * p + (r₀ : ℕ) < l * p + w + 1 := fun m₀ r₀ => by
      have hm₀ : (m₀ : ℕ) ≤ l := Nat.lt_succ_iff.mp m₀.2
      have hr₀ : (r₀ : ℕ) ≤ w := Nat.lt_succ_iff.mp r₀.2
      have : (m₀ : ℕ) * p ≤ l * p := Nat.mul_le_mul_right p hm₀
      omega
    have hsplit : ∀ k : Fin (l * p + w + 1),
        B ⟨(i : ℕ), hi_lt⟩ k * (mulMat (l * p + w) R *ᵥ v_pad) k =
          if (k : ℕ) % p ≤ w then
            B ⟨(i : ℕ), hi_lt⟩ k *
              (coeff ((k : ℕ) / p * p) R *
                v_pad ⟨(k : ℕ) % p, by have := Nat.mod_lt (k : ℕ) hp0; omega⟩)
          else 0 := by
      intro k
      rw [hMR_v k, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_ite, Finset.sum_const_zero,
      add_zero]
    have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin (l * p + w + 1) => (k : ℕ) % p ≤ w),
          B ⟨(i : ℕ), hi_lt⟩ k *
            (coeff ((k : ℕ) / p * p) R *
              v_pad ⟨(k : ℕ) % p, by have := Nat.mod_lt (k : ℕ) hp0; omega⟩)) =
        ∑ q : Fin (l + 1) × Fin (w + 1),
          B ⟨(i : ℕ), hi_lt⟩ ⟨(q.1 : ℕ) * p + (q.2 : ℕ), hk_bound q.1 q.2⟩ *
            (coeff ((q.1 : ℕ) * p) R * v q.2) := by
      symm
      refine Finset.sum_bij (fun q _ => ⟨(q.1 : ℕ) * p + (q.2 : ℕ), hk_bound q.1 q.2⟩) ?_ ?_ ?_ ?_
      · intro q _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := q.2.2; omega)]
        exact Nat.lt_succ_iff.mp q.2.2
      · intro a _ b _ hab
        have heq : (a.1 : ℕ) * p + (a.2 : ℕ) = (b.1 : ℕ) * p + (b.2 : ℕ) :=
          congrArg Fin.val hab
        have hdiv : ((a.1 : ℕ) * p + (a.2 : ℕ)) / p = ((b.1 : ℕ) * p + (b.2 : ℕ)) / p :=
          congrArg (· / p) heq
        rw [Nat.add_comm ((a.1 : ℕ) * p), Nat.add_mul_div_right _ _ hp0,
          Nat.div_eq_of_lt (by have := a.2.2; omega), zero_add,
          Nat.add_comm ((b.1 : ℕ) * p), Nat.add_mul_div_right _ _ hp0,
          Nat.div_eq_of_lt (by have := b.2.2; omega), zero_add] at hdiv
        have hmod_eq : (a.2 : ℕ) = (b.2 : ℕ) := by rw [hdiv] at heq; omega
        exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod_eq)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hkdiv : (k : ℕ) / p < l + 1 := by
          by_contra hcon
          have h1 : (l + 1) * p ≤ (k : ℕ) / p * p := Nat.mul_le_mul_right p (by omega)
          have h2 : (k : ℕ) / p * p ≤ (k : ℕ) := Nat.div_mul_le_self _ _
          have h3 : (l + 1) * p = l * p + p := by ring
          have := k.2
          omega
        refine ⟨(⟨(k : ℕ) / p, hkdiv⟩, ⟨(k : ℕ) % p, by omega⟩), Finset.mem_univ _, ?_⟩
        exact Fin.ext (Nat.div_add_mod' (k : ℕ) p)
      · intro q _
        have hdiv : ((q.1 : ℕ) * p + (q.2 : ℕ)) / p = (q.1 : ℕ) := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0,
            Nat.div_eq_of_lt (by have := q.2.2; omega), zero_add]
        have hmod' : ((q.1 : ℕ) * p + (q.2 : ℕ)) % p = (q.2 : ℕ) := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by have := q.2.2; omega)]
        have hq2w : (q.2 : ℕ) ≤ w := Nat.lt_succ_iff.mp q.2.2
        simp only [hdiv, hmod', v_pad, hq2w, ↓reduceDIte]
    rw [hbij, Fintype.sum_prod_type, Fin.sum_univ_succAbove _ 0]
    have h0_term : (∑ r₀ : Fin (w + 1),
          B ⟨(i : ℕ), hi_lt⟩ ⟨((0 : Fin (l + 1)) : ℕ) * p + (r₀ : ℕ), hk_bound 0 r₀⟩ *
            (coeff (((0 : Fin (l + 1)) : ℕ) * p) R * v r₀)) =
        ∑ r₀ : Fin (w + 1), pB m LT p w i r₀ * v r₀ := by
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      simp only [Fin.val_zero, zero_mul, zero_add, coeff_zero_eq_constantCoeff_apply, hR0, one_mul]
      rfl
    have hrest : (∑ m₁ : Fin l, ∑ r₀ : Fin (w + 1),
          B ⟨(i : ℕ), hi_lt⟩ ⟨((Fin.succAbove 0 m₁ : Fin (l + 1)) : ℕ) * p + (r₀ : ℕ),
              hk_bound (Fin.succAbove 0 m₁) r₀⟩ *
            (coeff (((Fin.succAbove 0 m₁ : Fin (l + 1)) : ℕ) * p) R * v r₀)) = 0 := by
      refine Finset.sum_eq_zero fun m₁ _ => ?_
      have hm₁ : 1 ≤ ((Fin.succAbove (0 : Fin (l + 1)) m₁ : Fin (l + 1)) : ℕ) := by
        simp [Fin.succAbove]
      have hm₁_le : ((Fin.succAbove (0 : Fin (l + 1)) m₁ : Fin (l + 1)) : ℕ) * p + w ≤
          l * p + w := by
        have hle : ((Fin.succAbove (0 : Fin (l + 1)) m₁ : Fin (l + 1)) : ℕ) ≤ l :=
          Nat.lt_succ_iff.mp (Fin.succAbove 0 m₁).2
        have := Nat.mul_le_mul_right p hle
        omega
      have hL := hlater v hv ((Fin.succAbove (0 : Fin (l + 1)) m₁ : Fin (l + 1)) : ℕ) hm₁
        hm₁_le i
      have hpull : (∑ r₀ : Fin (w + 1),
            B ⟨(i : ℕ), hi_lt⟩ ⟨((Fin.succAbove 0 m₁ : Fin (l + 1)) : ℕ) * p + (r₀ : ℕ),
                hk_bound (Fin.succAbove 0 m₁) r₀⟩ *
              (coeff (((Fin.succAbove 0 m₁ : Fin (l + 1)) : ℕ) * p) R * v r₀)) =
          coeff (((Fin.succAbove (0 : Fin (l + 1)) m₁ : Fin (l + 1)) : ℕ) * p) R *
            ∑ r₀ : Fin (w + 1),
              B ⟨(i : ℕ), hi_lt⟩ ⟨((Fin.succAbove 0 m₁ : Fin (l + 1)) : ℕ) * p + (r₀ : ℕ),
                  hk_bound (Fin.succAbove 0 m₁) r₀⟩ * v r₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        ring
      rw [hpull, hL, mul_zero]
    rw [h0_term, hrest, add_zero]
  have hLH_eq : pB m LH p w *ᵥ v = pB m LT p w *ᵥ v := by
    ext i
    have hi_lt : (i : ℕ) < l * p + w + 1 := by have := i.2; omega
    rw [← blk_mulVec_pad (projOp m LH jtSeries) i]
    have e := congrFun (congrArg (· *ᵥ v_pad) hproj) ⟨(i : ℕ), hi_lt⟩
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at e
    rw [e]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨(i : ℕ), hi_lt⟩]
    · rw [mulMat_apply]
      simp only [le_rfl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hRinv0,
        one_mul]
      exact hB_v i
    · intro k _ hki
      rw [mulMat_apply]
      split_ifs with hki_le
      · dsimp only at hki_le
        have hki_lt : (k : ℕ) < (i : ℕ) := by
          have : (k : ℕ) ≠ (i : ℕ) := fun h => hki (Fin.ext h)
          omega
        have hd : 0 < (i : ℕ) - (k : ℕ) := by omega
        have hdp : (i : ℕ) - (k : ℕ) < p := by have := i.2; omega
        rw [hid _ hd hdp, zero_mul]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.sub_mulVec, hLH_eq, ← Matrix.sub_mulVec]
  exact hT_conn v hv

end NeutralConnection

end SkewRestorationClock.Compensation
