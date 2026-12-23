-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CoherentLeft.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CoherentLeft.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CoherentLeft.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CoherentTop

/-!
# The coherent coframe coordinates are nonzero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:mixed-native`) over the coherent letter field
`CohField`.

Every coordinate `G_k` of the complete right coframe at a proper column is `±` a ratio of two
nonzero coherent Jacobi-Trudi determinants, so it is nonzero.  On the rotated profile this is the
support statement of `ph:mixed-native`: the left coframe coefficient `C_{N_J - x}` is nonzero
exactly at an actual row `x` of `J` below the top, so "the coefficient `η C_{N_J+δ-i}` is nonzero
exactly when `i - δ` is an actual row".

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap
open scoped Matrix

/-- The coordinate `G_j = -(T⁻¹ b)_j` of the right coframe over the coherent letters. -/
noncomputable def cofaceGcoh {n : ℕ} (P : Profile n) (j : Fin n) : CohField :=
  -(((jtG cohH (properRows P) (properCols P))⁻¹ *ᵥ zeroColG cohH (properRows P)) j)

/-- **Every coherent coordinate `G_k` at a proper column is nonzero.** -/
theorem cofaceGcoh_ne_zero {n : ℕ} (P : Profile n) (jk : Fin n) : cofaceGcoh P jk ≠ 0 := by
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
  unfold cofaceGcoh
  rw [← hjkk]
  change -(((jtG cohH ξ ζ)⁻¹ *ᵥ zeroColG cohH ξ) (Fin.natAdd c k)) ≠ 0
  rw [hcoord, neg_ne_zero]
  rw [e1] at hCdet
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hnum) hCdet

/-- The left coframe coordinate at the proper column `j` of the rotated profile. -/
noncomputable def cofaceCcoh {n : ℕ} (P : Profile n) (j : Fin n) : CohField :=
  cofaceGcoh P.rotate j

/-- The proper columns of the rotated profile are the reflections `N_J - x` of the rows `x` of `J`
below the top. -/
theorem properCols_rotate {n : ℕ} (P : Profile n) (j : Fin n) :
    properCols P.rotate j = P.xi 0 - properRows P j.rev := by
  simp only [properCols, properRows, Profile.zeta_rotate, Fin.rev_castSucc]

/-- **The support of the left coframe** (`ph:mixed-native`).  At an actual row `x = i - δ` of `J`
below the top, the left coframe coordinate at `N_J + δ - i` is nonzero; so a vanishing response
`η C_{N_J+δ-i} = 0` with `η ≠ 0` forces `i - δ` to be absent from the rows below the top. -/
theorem row_absent_of_zero_response {n : ℕ} (J : Profile n) {δ i : ℤ} {η : CohField}
    (hη : η ≠ 0)
    (hzero : ∀ j : Fin n, properCols J.rotate j = J.xi 0 + δ - i → η * cofaceCcoh J j = 0) :
    ∀ x : Fin n, properRows J x ≠ i - δ := by
  intro x hx
  have h := hzero x.rev (by rw [properCols_rotate, Fin.rev_rev, hx]; ring)
  exact mul_ne_zero hη (cofaceGcoh_ne_zero J.rotate x.rev) h

end SkewRibbonRecognition
