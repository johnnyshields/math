/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkCutRun.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadAssemblyK
import SkewRestorationClock.Grid.TwoMarkNeutralCaps
import SkewRestorationClock.Compensation.TwoMarkRunJt

/-!
# Last-column transport on a doubly free run

The reflection-closed set of doubly free heads determines a split on the actual boards.
This supplies the cut and corner data for `lem:last-column`. The same neutral flag data supply
the two initial caps and convert tied action at the start into annihilation on `R₀`.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Probes
  SkewRestorationClock.Words PowerSeries Matrix

set_option maxHeartbeats 1000000 in
/-- A doubly free, zero-corner run with a valid entrance and stop returns the reference
projections in both readings. The stop can be covered or native. -/
theorem head_eq_neutral_of_doubly_free_run {r p w M i k : ℕ}
    {PF PH : Profile (r + 1)} {χ : Chart} (hχ : χ.IsProperLegal) (hper : χ.period = p)
    (hch : χ.IsChartOf PF.cells) (hS : PF.schur = PH.schur)
    (hspan : Prof.span PH = Prof.span PF) (hmM : Prof.span PF = M * p + w)
    (hp : 2 ≤ p) (hwp : w < p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hi : 1 ≤ i) (hik : i < k) (hk : k < M)
    (hcuts : ∀ j, 1 ≤ j → j < M → IsDoublyFree PH p w j →
      IsCut (Prof.properPaddedInverse PH) (j * p) ∧
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (w + 1)))
    (hrun : ∀ j, i ≤ j → j < k → IsDoublyFree PH p w j ∧ BothCornersZeroAt PH p w j)
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hb : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))}
    (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (hfA : (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s t R C 0 0 ∨
      (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s t R C 1 1)
    (hcA : L_A 0 (Fin.last w) = 0) :
    let m := Prof.span PF
    let LH := castBoard PH hspan
    let W := bW m LH
    let A := projOpOf L_A jtSeries (unitU m LH jtSeries)
    FullDriverAgrees (Prof.properPaddedInverse PF) LH p A (adj (gram w W) A) →
    NoLaterRows m w (k * p) LH → NoLaterRows m w (k * p) (antiT LH) →
    (Cell.RowEq (pB m LH (k * p) w) (pB m LH 0 w) ∨
      Cell.RowEq (pB m (antiT LH) (k * p) w) (pB m (antiT LH) 0 w)) →
    (∀ S : HeadSplit w W M, S.A = A →
      (S.Bp i = pB m LH (i * p) w ∧ S.Bm i = pB m (antiT LH) (i * p) w) →
      (S.lamP i = 0 ∧ S.lamM i = 0) →
      InitialCap (pB m LH 0 w) S.A → InitialCap (pB m (antiT LH) 0 w) S.B →
      (IsCut LH (w + 1) ∧ IsCut (antiT LH) (w + 1)) →
      (IsCut LH (i * p) ∧ IsCut LH (i * p + (w + 1)) ∧
        IsCut (antiT LH) (i * p) ∧ IsCut (antiT LH) (i * p + (w + 1))) →
      (IsCut LH p ∧ IsCut (antiT LH) p) → IsCut LH (M * p) →
      EnteringEdgeEntrance S i) →
    pB m LH (i * p) w = A ∧
      pB m (antiT LH) (i * p) w = adj (gram w W) A ∧
      Cell.headDev (Prof.properPaddedInverse PH) p w i = 0 ∧
      Cell.headDev (Prof.properPaddedInverse PH.rotate) p w i = 0 := by
  intro m LH W A hact1 hrowsP hrowsM hcov henter
  have hspH : Prof.span PH = M * p + w := hspan.trans hmM
  have hJ : ∀ j, 1 ≤ j → j < M → IsDoublyFree PH p w j → IsDoublyFree PH p w (M - j) := by
    intro j hj1 hjM hfree
    refine ⟨(isFreeForward_rotate_iff hspH hjM.le).1 hfree.2, ?_⟩
    apply (isFreeForward_rotate_iff hspH (show M - j ≤ M by omega)).2
    simpa only [show M - (M - j) = j by omega] using hfree.1
  have hcastP : ∀ a, IsCut LH a ↔ IsCut (Prof.properPaddedInverse PH) a :=
    fun a => Compensation.isCut_cast hspan _ a
  have hcastM : ∀ a, IsCut (antiT LH) a ↔ IsCut (antiT (Prof.properPaddedInverse PH)) a := by
    intro a
    dsimp only [LH, castBoard]
    rw [Strip.antiT_cast, Compensation.isCut_cast]
  have hcutH : ∀ j, 1 ≤ j → j < M → IsDoublyFree PH p w j →
      IsCut LH (j * p) ∧ IsCut LH (j * p + (w + 1)) ∧
      IsCut (antiT LH) (j * p) ∧ IsCut (antiT LH) (j * p + (w + 1)) := by
    intro j hj1 hjM hfree
    obtain ⟨c, c', d, d'⟩ := hcuts j hj1 hjM hfree
    exact ⟨(hcastP _).mpr c, (hcastP _).mpr c', (hcastM _).mpr d, (hcastM _).mpr d'⟩
  have hsource : ∀ j, 1 ≤ j → j < M → IsDoublyFree PH p w j →
      IsCut (Prof.properPaddedInverse PF) (j * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (j * p) := by
    intro j hj1 hjM hfree
    obtain ⟨c, _, d, _⟩ := hcuts j hj1 hjM hfree
    exact mate_cuts_of_source_cuts PH PF hS.symm c d
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hspanF : span PF.cells = (M' + 1) * p + w :=
    (Prof.span_cells (P := PF)).trans (by rw [← hM']; exact hmM)
  obtain ⟨⟨f0, g0⟩, ⟨f1, g1⟩, _, _⟩ := chart_source_end_cuts_of_lt rfl hχ hch hper hwid hp
    (by omega) hwp hspanF
  obtain ⟨⟨h0, k0⟩, ⟨h1, k1⟩, _, ⟨hM, _⟩⟩ :=
    chart_source_end_cuts_of_lt hS hχ hch hper hwid hp (by omega) hwp hspanF
  rw [← hM'] at hM
  have hpos : 0 < M * p := Nat.mul_pos (by omega) (by omega)
  have hflags : BetweenCaps (headLists (wordX PH.cells) (wordY PH.cells) p w 0)
      (headLists (wordX PH.cells) (wordY PH.cells) p w M) (I_A.image Fin.val, C_A.image Fin.val) := by
    rw [hI, hT]
    rcases hfA with h | h
    · rw [h]; exact (neutral_between hb).1
    · rw [h]; exact (neutral_between hb).2
  have hcapCast (m' : ℕ) (e : Prof.span PH = m') :
      let L := castBoard PH e
      let A' := projOpOf L_A jtSeries (unitU m' L jtSeries)
      InitialCap (pB m' L 0 w) A' ∧
        InitialCap (pB m' (antiT L) 0 w) (adj (gram w (bW m' L)) A') := by
    subst m'
    exact paired_initial_caps_of_neutral_flags PH hspH.symm hpos h0 k0 hLA hflags
  obtain ⟨hAp, hAm⟩ := hcapCast m hspan
  obtain ⟨S, hSA, hSB, hX0, _, _⟩ := twoMark_headSplit hχ hper hch hS hspan hmM
    (by omega) (by omega) hwid hspD (IsDoublyFree PH p w) hJ hcutH A hAp hAm
  obtain ⟨_, _, _, hH, h0H, _, _, _⟩ := castBoardPair PH hspan
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := castBoard_weight_nonzero PH hspan
  have hA0 : corner S.A = 0 := by
    rw [hSA]
    change corner (projOpOf L_A jtSeries (unitU m LH jtSeries)) = 0
    rw [local_projOpOf_corner hU, corner, hcA, mul_zero]
  have hlam : ∀ j, 1 ≤ j → j < M → IsDoublyFree PH p w j → BothCornersZeroAt PH p w j →
      S.lamP j = 0 ∧ S.lamM j = 0 := by
    intro j hj1 hjM hfree hcor
    obtain ⟨hP, hM⟩ := hSB j hj1 hjM hfree
    obtain ⟨eP, eM⟩ := blk_projOp_cast hspan (Prof.properPaddedInverse PH) (j * p) (w + 1)
    constructor
    · apply lamP_eq_of_corners hW S j hA0
      rw [hP, corner]
      exact (congrArg (fun L => L 0 (Fin.last w)) eP).trans hcor.1
    · apply lamM_eq_of_corners hW S j hA0
      rw [hM, corner]
      exact (congrArg (fun L => L 0 (Fin.last w)) eM).trans hcor.2
  obtain ⟨hiFree, hiCorner⟩ := hrun i le_rfl hik
  have hBi := hSB i hi (by omega) hiFree
  have hli := hlam i hi (by omega) hiFree hiCorner
  have hap : InitialCap (pB m LH 0 w) S.A := by rw [hSA]; exact hAp
  have ham : InitialCap (pB m (antiT LH) 0 w) S.B := by
    change InitialCap _ (adj (gram w W) S.A)
    rw [hSA]; exact hAm
  have hcutA : IsCut LH (w + 1) ∧ IsCut (antiT LH) (w + 1) :=
    ⟨(hcastP _).mpr h0, (hcastM _).mpr k0⟩
  have hcut1 : IsCut LH p ∧ IsCut (antiT LH) p := ⟨(hcastP _).mpr h1, (hcastM _).mpr k1⟩
  have hent := henter S hSA hBi hli hap ham hcutA (hcutH i hi (by omega) hiFree) hcut1
    ((hcastP _).mpr hM)
  have hsum : i + (k - i) = k := by omega
  have hXi := twoMark_run_head_zero_of_coveredStop (i := i) (mr := k - i) hχ hper hch hS hspan hmM
    (by omega) hwp hwid hspD hi (by omega) (by omega)
    ⟨f0, g0, (hcastP _).mpr h0, (hcastM _).mpr k0⟩
    (by simpa only [one_mul] using f1) (by simpa only [one_mul] using g1)
    (fun j hj hjk => hsource j (by omega) (by omega) (hrun j hj (by omega)).1)
    ⟨(hcastP _).mpr (by simpa only [one_mul] using h1),
      (hcastM _).mpr (by simpa only [one_mul] using k1)⟩
    (fun j hj hjk => hcutH j (by omega) (by omega) (hrun j hj (by omega)).1)
    (by rw [hsum]; exact hrowsP) (by rw [hsum]; exact hrowsM) hLA S hSA hap ham
    (by change FullDriverAgrees _ LH p S.A (adj (gram w W) S.A); rw [hSA]; exact hact1)
    (fun j hj hjk => hSB j (by omega) (by omega) (hrun j hj (by omega)).1)
    (fun j hj hjk => hlam j (by omega) (by omega) (hrun j hj (by omega)).1 (hrun j hj (by omega)).2)
    hX0 hent (by rw [hsum]; exact hcov)
  have hp_i := S.plus i
  have hm_i := S.minus i
  rw [hBi.1, hli.1, hXi, zero_smul, add_zero, add_zero] at hp_i
  rw [hBi.2, hli.2, hXi, zero_smul, add_zero, sub_zero] at hm_i
  obtain ⟨rp, hrp⟩ := firstRow_diff_of_initialCap hap
  obtain ⟨rm, hrm⟩ := firstRow_diff_of_initialCap ham
  have hp' : pB m LH (i * p) w = S.A := hp_i
  have hm' : pB m (antiT LH) (i * p) w = S.B := hm_i
  have hdevP := headDev_of_firstRow LH p w i rp
    ((congrArg (fun L => L - pB m LH 0 w) hp').trans hrp)
  have hdevM := headDev_of_firstRow (antiT LH) p w i rm
    ((congrArg (fun L => L - pB m (antiT LH) 0 w) hm').trans hrm)
  change Cell.headDev (castBoard PH hspan) p w i = 0 at hdevP
  change Cell.headDev (antiT (castBoard PH hspan)) p w i = 0 at hdevM
  rw [castBoard, Compensation.headDev_cast] at hdevP
  rw [castBoard, Strip.antiT_cast, Compensation.headDev_cast] at hdevM
  refine ⟨hp'.trans hSA, ?_, hdevP, (headDev_rotate PH p w i).trans hdevM⟩
  rw [hm']
  change adj (gram w W) S.A = adj (gram w W) A
  rw [hSA]

/-- At a free head with tied action, its deviation on `R₀` supplies the entrance to
`head_eq_neutral_of_doubly_free_run`. -/
theorem headDev_zero_of_doubly_free_run {r p w M i k : ℕ}
    {PF PH : Profile (r + 1)} {χ : Chart} (hχ : χ.IsProperLegal) (hper : χ.period = p)
    (hch : χ.IsChartOf PF.cells) (hS : PF.schur = PH.schur)
    (hspan : Prof.span PH = Prof.span PF) (hmM : Prof.span PF = M * p + w)
    (hp : 2 ≤ p) (hwp : w < p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hi : 1 ≤ i) (hik : i < k) (hk : k < M)
    (hcuts : ∀ j, 1 ≤ j → j < M → IsDoublyFree PH p w j →
      IsCut (Prof.properPaddedInverse PH) (j * p) ∧
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (w + 1)))
    (hrun : ∀ j, i ≤ j → j < k → IsDoublyFree PH p w j ∧ BothCornersZeroAt PH p w j)
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hb : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    {L₀ L₁ L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C₀ I₀ C₁ I₁ C_A I_A : Finset (Fin (w + 1))}
    (hL₀ : IsPaddedInverse (mulMat w jtSeries) L₀ C₀ I₀)
    (hf₀ : (I₀.image Fin.val, C₀.image Fin.val) = slotHead cs s t R C 0 0)
    (hL₁ : IsPaddedInverse (mulMat w jtSeries) L₁ C₁ I₁)
    (hf₁ : (I₁.image Fin.val, C₁.image Fin.val) = slotHead cs s t R C 1 1)
    (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (hfA : (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s t R C 0 0 ∨
      (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s t R C 1 1)
    (hcA : L_A 0 (Fin.last w) = 0) (hacti : FreeHeadActionTied PH p M i w) :
    let m := Prof.span PF
    let LH := castBoard PH hspan
    let W := bW m LH
    let A := projOpOf L_A jtSeries (unitU m LH jtSeries)
    FullDriverAgrees (Prof.properPaddedInverse PF) LH p A (adj (gram w W) A) →
    NoLaterRows m w (k * p) LH → NoLaterRows m w (k * p) (antiT LH) →
    (Cell.RowEq (pB m LH (k * p) w) (pB m LH 0 w) ∨
      Cell.RowEq (pB m (antiT LH) (k * p) w) (pB m (antiT LH) 0 w)) →
    Cell.headDev (Prof.properPaddedInverse PH) p w i = 0 ∧
      Cell.headDev (Prof.properPaddedInverse PH.rotate) p w i = 0 := by
  intro m LH W A hdriver hrowsP hrowsM hcov
  refine (head_eq_neutral_of_doubly_free_run hχ hper hch hS hspan hmM hp hwp hwid hspD hi hik hk
    hcuts hrun hb hI hT hLA hfA hcA hdriver hrowsP hrowsM hcov ?_).2.2
  intro S hSA hBi hlam _ _ h0 hiCut _ hM
  have hspH : Prof.span PH = M * p + w := hspan.trans hmM
  have hpos : 0 < M * p := Nat.mul_pos (by omega) (by omega)
  have hwi : i * p + (w + 1) ≤ Prof.span PH + 1 := by
    have := Nat.mul_le_mul_right p (show i ≤ M by omega)
    omega
  have huncast (a : ℕ) : IsCut LH a → IsCut (Prof.properPaddedInverse PH) a :=
    (Compensation.isCut_cast hspan _ a).1
  have hactCast (m' : ℕ) (e : Prof.span PH = m') :
      let L := castBoard PH e
      let A' := projOpOf L_A jtSeries (unitU m' L jtSeries)
      ∀ x, rhoRow w (bW m' L) ⬝ᵥ x = 0 → (pB m' L (i * p) w - A') *ᵥ x = 0 := by
    subst m'
    exact neutral_connection_of_tied_action PH hspH.symm hpos (huncast _ h0.1)
      (huncast _ hM) (huncast _ hiCut.1) (huncast _ hiCut.2.1) hwi hb hI hT
      hL₀ hf₀ hL₁ hf₁ hLA hfA hacti
  have heq : pB m LH (i * p) w - A = S.X i := by
    have he := S.plus i
    rw [hBi.1, hSA, hlam.1, zero_smul, add_zero] at he
    rw [he]; abel
  apply entrance_first (castBoard_weight_nonzero PH hspan) S i
  intro x hx
  have h := hactCast m hspan x hx
  rwa [heq] at h

end SkewRestorationClock.Grid
