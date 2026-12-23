-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CoherentLeftTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CoherentLeftTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CoherentLeftTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CoherentLeft
import SkewRibbonRecognition.Cofaces.CoherentTop

/-!
# A coherent coface coordinate `G_k` is not mark-only

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:ordinary-zero`) over the coherent letter
field `CohField`: the coordinate `G_k` of the complete right coframe at a proper column `ζ_k` of a
profile, which is `±` the coherent Jacobi-Trudi determinant of the numerator board over that of
the lower block, lies in no letter field `ℚ(h_0, …, h_{L-1})` with `L ≤ ζ_k`.  On the rotated
profile this is the statement for the left coframe `C_{N_J - x}`: the coefficient at an actual row
`x < N_J - L` is not mark-only.

* `cofaceGcoh_not_mem_letterField`, `cofaceCcoh_not_mem_letterField`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap
open scoped Matrix

/-- **A coherent coordinate `G_k` is not mark-only.** -/
theorem cofaceGcoh_not_mem_letterField_aux {n : ℕ} (P : Profile n) (jk : Fin n) {L : ℕ}
    (hL : (L : ℤ) ≤ properCols P jk ∨ ∃ q : Fin n, jk < q ∧ (L : ℤ) ≤ properRows P q + 1) :
    cofaceGcoh P jk ∉ letterField L := by
  obtain ⟨c, hcjk, hcut, hin⟩ := exists_block_start (properRows_strictAnti P)
    (properCols_strictAnti P) jk
  have hjk := jk.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = c + (m + 1) := ⟨n - c - 1, by omega⟩
  set k : Fin (m + 1) := ⟨jk.val - c, by omega⟩ with hk
  have hjkk : Fin.natAdd c k = jk := Fin.ext (by simp [hk]; omega)
  set ξ := properRows P
  set ζ := properCols P
  have hξ : StrictAnti ξ := properRows_strictAnti P
  have hζ : StrictAnti ζ := properCols_strictAnti P
  have hle : ∀ i, ζ i ≤ ξ i := properCols_le_rows P
  set ξC : Fin (m + 1) → ℤ := fun i => ξ (Fin.natAdd c i) with hξC
  set ζC : Fin (m + 1) → ℤ := fun j => ζ (Fin.natAdd c j) with hζC
  have hlt : ∀ (i j : Fin (m + 1)), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
    Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
  have hξC' : StrictAnti ξC := fun i j hij => hξ (hlt i j hij)
  have hζC' : StrictAnti ζC := fun i j hij => hζ (hlt i j hij)
  have hleC : ∀ j, ζC j ≤ ξC j := fun j => hle _
  have hconn : ∀ j : Fin m, j.castSucc < k → ζC j.castSucc ≤ ξC j.succ := fun j hj => by
    have hj' := Fin.lt_def.mp hj
    simp only [hk, Fin.val_castSucc] at hj'
    have := hin (Fin.natAdd c j.castSucc) (by simp) (by simp; omega) (by simp; omega)
    have e : (⟨(Fin.natAdd c j.castSucc).val + 1, by simp; omega⟩ : Fin (c + (m + 1))) =
        Fin.natAdd c j.succ := Fin.ext (by simp; omega)
    simpa only [e] using this
  let BS := numeratorPair ξC ζC hξC' hζC' (fun j => properCols_pos P _) (P.xi_pos _) hleC k hconn
  have hlt'' : ∀ (i j : Fin c), i < j → Fin.castAdd (m + 1) i < Fin.castAdd (m + 1) j :=
    fun i j hij => Fin.lt_def.mpr (Fin.lt_def.mp hij)
  have hAdet : (jtG cohH (fun i => ξ (Fin.castAdd (m + 1) i))
      (fun j => ζ (Fin.castAdd (m + 1) j))).det ≠ 0 :=
    det_jtG_cohH_ne_zero (fun i j hij => hξ (hlt'' i j hij)) (fun i j hij => hζ (hlt'' i j hij))
      fun i => hle _
  have hCdet : (lowerBlockG cohH ξ ζ).det ≠ 0 := det_jtG_cohH_ne_zero hξC' hζC' hleC
  have hcoord := coframe_coordinate_G cohH cohH_neg hAdet hCdet
    (fun i j => hcut _ _ (by simp) (by simp)) k
  have e2 : (fun i => zeroColG cohH ξ (Fin.natAdd c i)) = zeroColG cohH ξC := rfl
  have e1 : lowerBlockG cohH ξ ζ = jtG cohH ξC ζC := rfl
  rw [e2, e1, det_updateCol_zeroCol_G] at hcoord
  have hnum : (jtG cohH ξC (dropAppendZero ζC k)).det ≠ 0 :=
    det_jtG_cohH_ne_zero BS.xi_strictAnti BS.zeta_strictAnti fun i => (BS.zeta_lt_xi i).le
  -- the head of the numerator board
  have hz0 : BS.zeta (Fin.last m) = 0 := BS.zeta_last
  have hξ0 : 0 < BS.xi 0 := by
    have := BS.zeta_lt_xi (Fin.last m); rw [hz0] at this; exact lt_of_lt_of_le this
      (BS.xi_strictAnti.antitone (Fin.zero_le _))
  obtain ⟨Hn, hHn⟩ : ∃ Hn : ℕ, (Hn : ℤ) = BS.xi 0 := ⟨(BS.xi 0).toNat, Int.toNat_of_nonneg hξ0.le⟩
  have hMtop : (Hn : ℤ) = BS.xi 0 - BS.zeta (Fin.last m) := by rw [hz0, hHn]; ring
  obtain ⟨hcornerMem, d, hdMem, hsplit⟩ := jtG_top_split BS.xi_strictAnti BS.zeta_strictAnti hMtop
  have hcorner0 : (jtG cohH (fun i => BS.xi i.succ) (fun j => BS.zeta j.castSucc)).det ≠ 0 :=
    det_jtG_cohH_ne_zero (fun i j hij => BS.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hij))
      (fun i j hij => BS.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hij))
      BS.zeta_le_xi_succ
  have hBSx : BS.xi = ξC := rfl
  have hLH : L ≤ Hn := by
    have h1 : ξC k ≤ ξC 0 := hξC'.antitone (Fin.zero_le _)
    have h2 : ζC k ≤ ξC k := hleC k
    have h3 : ζC k = ζ jk := congrArg ζ hjkk
    have : (L : ℤ) ≤ (Hn : ℤ) := by
      rw [hHn, hBSx]
      rcases hL with hL | ⟨q, hq, hLq⟩
      · omega
      · have hc0 : Fin.natAdd c (0 : Fin (m + 1)) < q := by
          rw [← hjkk] at hq
          refine lt_of_le_of_lt ?_ hq
          rw [Fin.le_def]; simp [hk]
        have : ξ q < ξ (Fin.natAdd c 0) := hξ hc0
        change (L : ℤ) ≤ ξ (Fin.natAdd c 0)
        have hq' : ξ q = properRows P q := rfl
        omega
    exact_mod_cast this
  have hdenMem : (lowerBlockG cohH ξ ζ).det ∈ letterField Hn := by
    refine det_mem_subfield _ _ fun i j => cohH_mem_letterField ?_
    have h1 : ξC i ≤ ξC 0 := hξC'.antitone (Fin.zero_le _)
    have h2 : 0 < ζC j := properCols_pos P _
    change ξC i - ζC j < (Hn : ℤ)
    rw [hHn, hBSx]; omega
  have hden0 : (jtG cohH ξC ζC).det ≠ 0 := hCdet
  have hu : (-((-1 : CohField) ^ (m - k.val)) = 1) ∨ (-((-1 : CohField) ^ (m - k.val)) = -1) := by
    rcases neg_one_pow_eq_or CohField (m - k.val) with h | h <;> rw [h] <;> simp
  unfold cofaceGcoh
  rw [← hjkk]
  change ¬ (-(((jtG cohH ξ ζ)⁻¹ *ᵥ zeroColG cohH ξ) (Fin.natAdd c k)) ∈ letterField L)
  rw [hcoord]
  have key := not_mem_letterField_of_top (L := L) (M := Hn) hLH (num := (jtG cohH BS.xi BS.zeta).det)
    (den := (lowerBlockG cohH ξ ζ).det)
    (corner := (-1 : CohField) ^ m * (jtG cohH (fun i => BS.xi i.succ) (fun j => BS.zeta j.castSucc)).det)
    (d := d) (u := -((-1 : CohField) ^ (m - k.val))) hdenMem hCdet
    (Subfield.mul_mem _ (Subfield.pow_mem _ (Subfield.neg_mem _ (Subfield.one_mem _)) _) hcornerMem)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) hcorner0) hdMem hu hsplit
  have e3 : -((-1 : CohField) ^ (m - k.val) * (jtG cohH ξC (dropAppendZero ζC k)).det /
      (jtG cohH ξC ζC).det) =
      -((-1 : CohField) ^ (m - k.val)) * (jtG cohH BS.xi BS.zeta).det /
        (lowerBlockG cohH ξ ζ).det := by
    change _ = _ * (jtG cohH ξC (dropAppendZero ζC k)).det / (jtG cohH ξC ζC).det
    ring
  rw [e3]; exact key

/-- **A coherent coordinate `G_k` is not mark-only.** -/
theorem cofaceGcoh_not_mem_letterField {n : ℕ} (P : Profile n) (jk : Fin n) {L : ℕ}
    (hL : (L : ℤ) ≤ properCols P jk) : cofaceGcoh P jk ∉ letterField L :=
  cofaceGcoh_not_mem_letterField_aux P jk (Or.inl hL)

/-- **The left coframe coordinate at a proper column of the rotated profile is not mark-only.** -/
theorem cofaceCcoh_not_mem_letterField {n : ℕ} (P : Profile n) (j : Fin n) {L : ℕ}
    (hL : (L : ℤ) ≤ properCols P.rotate j) : cofaceCcoh P j ∉ letterField L :=
  cofaceGcoh_not_mem_letterField P.rotate j hL

end SkewRibbonRecognition
