/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PhysicalBridge.lean (dependency closure of the cell admission)
import SkewRestorationClock.LiveCapFlags
import SkewRestorationClock.Operators.Projection
import SkewRestorationClock.Operators.Diagram

/-!
# The physical coefficient field is the field of the boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`): the residue and support steps are stated over the physical coefficient field
`PhysicalCoframeField = Frac Λ`, the boards of a mate over `LambdaField = Frac Λ`.

* `coeff_jtSeries_eq_letter`, `mulMat_jtSeries_eq_toeplitzLower`, `rawBeforePole_eq_mulMat`: the
  Jacobi--Trudi series has the physical letters as coefficients, so `mulMat w jtSeries` is the raw
  matrix `rawBeforePole w` of the true caps.
* `paddedHAB`, `paddedHBA`: a padded inverse `L` of `mulMat w jtSeries` with column set `C` and row
  set `I` restricts to the two-sided inverse `restrictPadded L` of the submatrix, the hypotheses
  `hAB`, `hBA` of `live_cap_flags_of_pole_coframes`.
* `live_cap_flags_of_padded`: that theorem with the true caps given as padded inverses of
  `mulMat w jtSeries`, the vocabulary of the boards.

The creation columns at the pole equal to the physical coframes of the heads (`hg`) and the paired
trace (`htrace`) stay hypotheses.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity.Coframe
open SkewRestorationClock.Operators PowerSeries

/-- The physical letters are the coefficients of the Jacobi--Trudi series. -/
theorem coeff_jtSeries_eq_letter (k : ℕ) :
    PowerSeries.coeff k jtSeries = physicalCoframeLetters k := by
  simp [jtSeries, physicalCoframeLetters, SkewGluing.hh, SkewGluing.hPos]

theorem mulMat_jtSeries_eq_toeplitzLower (w : ℕ) :
    mulMat w jtSeries = Shields.toeplitzLower physicalCoframeLetters (w + 1) := by
  ext i j
  simp only [mulMat, Matrix.of_apply, Shields.toeplitzLower_apply, coeff_jtSeries_eq_letter]

theorem rawBeforePole_eq_mulMat (w : ℕ) : (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1))
    PhysicalCoframeField) = mulMat w jtSeries := by
  rw [mulMat_jtSeries_eq_toeplitzLower]; rfl

/-- The inverse on the selected seats. -/
def restrictPadded {w : ℕ} (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (C I : Finset (Fin (w + 1))) : Matrix ↥C ↥I PhysicalCoframeField :=
  L.submatrix Subtype.val Subtype.val

theorem paddedHAB {w : ℕ} {L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (w + 1))} (h : IsPaddedInverse (mulMat w jtSeries) L C I) :
    (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField).submatrix
        (capFlag I) (capFlag C) * restrictPadded L C I = 1 := by
  rw [rawBeforePole_eq_mulMat]
  ext i i'
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, restrictPadded, capFlag,
    Function.Embedding.coeFn_mk, Matrix.one_apply]
  rw [Finset.sum_coe_sort C (fun c => mulMat w jtSeries (i : Fin (w + 1)) c * L c i'),
    h.right i i.2 i' i'.2]
  exact if_congr Subtype.coe_inj rfl rfl

theorem paddedHBA {w : ℕ} {L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (w + 1))} (h : IsPaddedInverse (mulMat w jtSeries) L C I) :
    restrictPadded L C I * (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1))
        PhysicalCoframeField).submatrix (capFlag I) (capFlag C) = 1 := by
  rw [rawBeforePole_eq_mulMat]
  ext c c'
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, restrictPadded, capFlag,
    Function.Embedding.coeFn_mk, Matrix.one_apply]
  rw [Finset.sum_coe_sort I (fun i => L (c : Fin (w + 1)) i * mulMat w jtSeries i c'),
    h.left c c.2 c' c'.2]
  exact if_congr Subtype.coe_inj rfl rfl

/-- **True cap flags from the pole coframes, for caps given as padded inverses of the raw
matrix.** -/
theorem live_cap_flags_of_padded {w r : ℕ}
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hw : ∀ σ, span (D σ) = w)
    (α : PhysicalCoframeField) (rows cols : Bool → Finset (Fin (w + 1)))
    (L : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (hz : ∀ σ, 0 ∉ cols σ)
    (hL : ∀ σ, IsPaddedInverse (mulMat w jtSeries) (L σ) (cols σ) (rows σ))
    (hg : ∀ σ, liveCapCreationAtPole α (restrictPadded (L σ) (cols σ) (rows σ)) =
      fun i => (physicalCoframe (D σ)).coeff i.val)
    (htrace : -Matrix.trace ((liveCapNormalized (restrictPadded (L false) (cols false)
        (rows false)) (hz false) + liveCapNormalized (restrictPadded (L true) (cols true)
        (rows true)) (hz true)) * rawBeforePole w) = ((r + r : ℕ) : PhysicalCoframeField)) :
    ∀ σ, (cols σ).map Fin.valEmbedding = colSet (D σ) ∧
      ∃ s ∈ insert w (rowSet (D σ)), s ∉ (rows σ).map Fin.valEmbedding ∧
        (rows σ).map Fin.valEmbedding = (insert w (rowSet (D σ))).erase s :=
  live_cap_flags_of_pole_coframes D hD hw α rows cols
    (fun σ => restrictPadded (L σ) (cols σ) (rows σ)) hz (fun σ => paddedHAB (hL σ))
    (fun σ => paddedHBA (hL σ)) hg htrace

end SkewRestorationClock.Compensation
