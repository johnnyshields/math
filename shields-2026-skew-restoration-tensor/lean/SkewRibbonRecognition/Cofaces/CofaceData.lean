-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceData.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceData.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ColumnMove
import SkewRibbonRecognition.Charts.Corner
import CornerGluing.BetaTableau

/-!
# The coface coordinates `G_k` as quotients of skew Schur functions

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`), the closed form of `G_k`.

The proper matrix of a connected diagram `J` has rows `ξ_i = X_{i+1}` and columns `ζ_j = Y_j`.
A cut after the first `c` indices makes it block upper triangular.  For a column `k` in the lower
block with no cut before it inside that block, the coordinate `G_k = -(T⁻¹ b)_k` equals
`(-1)^{m-k}` times the Schur function of an actual connected diagram (the column `k` deleted and
the zero column appended) over the Schur function of the lower block, a product of connected
component functions.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing

variable {c m : ℕ}

/-- The beta pair of the numerator diagram: the lower block's rows, its columns with `k` deleted
and `0` appended. -/
def numeratorPair (ξC ζC : Fin (m + 1) → ℤ) (hξ : StrictAnti ξC) (hζ : StrictAnti ζC)
    (hζpos : ∀ j, 0 < ζC j) (hξpos : 0 < ξC (Fin.last m)) (hle : ∀ j, ζC j ≤ ξC j)
    (k : Fin (m + 1)) (hconn : ∀ j : Fin m, j.castSucc < k → ζC j.castSucc ≤ ξC j.succ) :
    Profile.BetaPair m where
  xi := ξC
  zeta := dropAppendZero ζC k
  xi_strictAnti := hξ
  zeta_strictAnti := by
    intro i j hij
    have hi : i.val < m := by have := j.isLt; have := Fin.lt_def.mp hij; omega
    unfold dropAppendZero
    rw [dif_pos hi]
    by_cases hj : j.val < m
    · rw [dif_pos hj]
      exact hζ (Fin.strictMono_succAbove k (Fin.lt_def.mpr (Fin.lt_def.mp hij)))
    · rw [dif_neg hj]; exact hζpos _
  zeta_last := by simp [dropAppendZero]
  zeta_le_xi_succ := by
    intro j
    unfold dropAppendZero
    rw [dif_pos (by simp)]
    simp only [Fin.val_castSucc]
    by_cases hjk : j.castSucc < k
    · have := hconn j hjk
      simpa [Fin.succAbove, hjk] using this
    · have h1 : ¬ (⟨j.val, by simp⟩ : Fin m).castSucc < k := by simpa using hjk
      have := hle j.succ
      simp only [Fin.succAbove, h1, if_false]
      exact (hle _).trans (hξ.antitone (le_refl _)) |>.trans (le_refl _)
  xi_last_pos := hξpos

/-- The Schur function of the lower block's diagram: `det (h_{ξ_i - ζ_j})` is the skew Schur
function of the beta cells (a product over their connected components). -/
theorem det_lowerBlock_eq_cellSchur {ξC ζC : Fin (m + 1) → ℤ} (hξ : StrictAnti ξC)
    (hζ : StrictAnti ζC) (hζpos : ∀ j, 0 < ζC j) (hle : ∀ j, ζC j ≤ ξC j) :
    (jtMatrix ξC ζC).det = cellSchur (CornerGluing.betaCells ξC ζC) := by
  have h := CornerGluing.betaDet_eq_cellSchur hξ hζ (fun j => (hζpos j).le) hle
  have hs : CornerGluing.IsSkew (CornerGluing.betaCells ξC ζC) := by
    rw [CornerGluing.betaCells_eq_skewDiagram hξ hζ (fun j => (hζpos j).le)]
    exact CornerGluing.isSkew_skewDiagram _ _
  rw [cellSchur_eq_corner_skew hs hs]
  exact (show (jtMatrix ξC ζC).det = CornerGluing.betaDet ξC ζC from rfl).trans h

/-- **`ph:coface-data`, the coordinates `G_k`.**  For the proper matrix of a connected diagram with
rows `ξ` and columns `ζ`, a cut after the first `c` indices, and a column `k` of the lower block
with no cut before it in that block, `G_k = -(T⁻¹ b)_k` is `(-1)^{m+1-k}` times the Schur function
of an actual connected diagram `S` (rows `ξ_C`, columns `ζ_C` with `k` deleted and `0` appended)
over the Schur function of the lower block `C`. -/
theorem coface_G {ξ ζ : Fin (c + (m + 1)) → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) (hζpos : ∀ j, 0 < ζ j) (hξpos : 0 < ξ (Fin.last (c + m)))
    (hcut : ∀ (i : Fin (m + 1)) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd (m + 1) j))
    (k : Fin (m + 1))
    (hconn : ∀ j : Fin m, j.castSucc < k →
      ζ (Fin.natAdd c j.castSucc) ≤ ξ (Fin.natAdd c j.succ)) :
    ∃ S : Profile m, IsConnectedSkew S.cells ∧
      S.xi = (fun i => ξ (Fin.natAdd c i)) ∧
      S.zeta = dropAppendZero (fun j => ζ (Fin.natAdd c j)) k ∧
      -(((jtF ξ ζ)⁻¹ *ᵥ zeroCol ξ) (Fin.natAdd c k)) =
        (-1) ^ (m + 1 - k.val) * algebraMap Lambda (FractionRing Lambda) (cellSchur S.cells) /
          algebraMap Lambda (FractionRing Lambda)
            (cellSchur (CornerGluing.betaCells (fun i => ξ (Fin.natAdd c i))
              fun j => ζ (Fin.natAdd c j))) := by
  set ξC : Fin (m + 1) → ℤ := fun i => ξ (Fin.natAdd c i) with hξC
  set ζC : Fin (m + 1) → ℤ := fun j => ζ (Fin.natAdd c j) with hζC
  have hξC' : StrictAnti ξC := fun i j hij => hξ (by
    have := Fin.lt_def.mp hij; exact Fin.lt_def.mpr (by rw [Fin.val_natAdd, Fin.val_natAdd]; omega))
  have hζC' : StrictAnti ζC := fun i j hij => hζ (by
    have := Fin.lt_def.mp hij; exact Fin.lt_def.mpr (by rw [Fin.val_natAdd, Fin.val_natAdd]; omega))
  have hleC : ∀ j, ζC j ≤ ξC j := fun j => hle _
  have hζposC : ∀ j, 0 < ζC j := fun j => hζpos _
  have hξposC : 0 < ξC (Fin.last m) := hξpos
  let BS := numeratorPair ξC ζC hξC' hζC' hζposC hξposC hleC k hconn
  refine ⟨Profile.ofBetaPair BS, Profile.isConnectedSkew_cells _, ?_, ?_, ?_⟩
  · exact congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv BS)
  · exact congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.right_inv BS)
  · have hx := congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv BS)
    have hz := congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.right_inv BS)
    have hSchur : cellSchur (Profile.ofBetaPair BS).cells =
        (jtMatrix ξC (dropAppendZero ζC k)).det := by
      rw [cellSchur_cells, schur_eq_det_jtMatrix]
      exact congrArg₂ (fun a b => (jtMatrix a b).det) hx hz
    have hcoord := coframe_coordinate hξ hζ hle hcut k
    have e1 : lowerBlock ξ ζ = jtF ξC ζC := rfl
    have e2 : (fun i => zeroCol ξ (Fin.natAdd c i)) = zeroCol ξC := rfl
    rw [e1, e2, det_updateCol_zeroCol] at hcoord
    have hden := det_lowerBlock_eq_cellSchur hξC' hζC' hζposC hleC
    have hdenF : (jtF ξC ζC).det ≠ 0 := det_jtF_ne_zero hξC' hζC' hleC
    have hpow : ((-1 : FractionRing Lambda)) ^ (m + 1 - k.val) =
        -(-1) ^ (m - k.val) := by
      rw [show m + 1 - k.val = (m - k.val) + 1 by have := k.isLt; omega, pow_succ]; ring
    rw [hSchur, ← hden, hpow, hcoord, det_jtF, det_jtF]
    rw [det_jtF] at hdenF
    field_simp
end SkewRibbonRecognition
