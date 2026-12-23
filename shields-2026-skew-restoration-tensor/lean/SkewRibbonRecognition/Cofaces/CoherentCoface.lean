-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CoherentCoface.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CoherentCoface.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CoherentCoface.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceGeneric
import SkewRibbonRecognition.Cofaces.CofaceP
import SkewCoframeRigidity.Coframe.Atlas
import SkewCoframeRigidity.FixedCap.BlockId

/-!
# The numerator coefficients `P_a` over the coherent letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`) over the coherent letter field `CohField`, in
which `H_0 = ϑ` is the coherent unit and `H_k`, `k ≥ 1`, are independent of it.

For the proper matrix of a connected flag pair with a closed cut after `c` indices and an
insertion value `a`, the coefficient `P_a = H_a - r T⁻¹ b` equals `(-1)^{m-p}` times the coherent
Jacobi-Trudi determinant of the actual sorted bordered board over that of the retained lower block.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
open scoped Matrix

/-- The coherent letter function `ℤ → CohField`. -/
noncomputable def cohH : ℤ → CohField := letterOf cohLetters

theorem cohH_neg : ∀ n < 0, cohH n = 0 := fun n hn => letterOf_of_neg cohLetters hn

theorem jtG_cohH_det {k : ℕ} (D : BetaDiagram k) :
    (jtG cohH D.row D.col).det = schurOf cohLetters D := rfl

theorem schurOf_cohLetters_ne_zero {k : ℕ} (D : BetaDiagram k) : schurOf cohLetters D ≠ 0 := by
  rw [← algebraMap_cohSchur]
  exact (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).mpr
    (SkewCoframeRigidity.FixedCap.cohSchur_ne_zero D)

/-- **`ph:coface-data`, the coefficients `P_a`, over the coherent letters.** -/
theorem coface_P_coh {c m : ℕ} {ξ ζ : Fin (c + m) → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hlt : ∀ i, ζ i < ξ i) (hζpos : ∀ j, 0 < ζ j) (hξpos : ∀ i, 0 < ξ i)
    (hcut : ∀ (i : Fin m) (j : Fin c), ξ (Fin.natAdd c i) < ζ (Fin.castAdd m j)) (a : ℤ)
    (ha0 : 0 < a) (hr : ∀ j : Fin c, a < ζ (Fin.castAdd m j)) (p : Fin (m + 1))
    (hp : ∀ i : Fin m, i.val < p.val ↔ a < ξ (Fin.natAdd c i))
    (hne : ∀ i : Fin m, ξ (Fin.natAdd c i) ≠ a)
    (E1 : ∀ j : Fin m, j.val + 1 = p.val → ζ (Fin.natAdd c j) ≤ a)
    (E2 : ∀ j : Fin m, ∀ hj : j.val + 1 < m, j.val + 1 < p.val →
      ζ (Fin.natAdd c j) ≤ ξ (Fin.natAdd c ⟨j.val + 1, hj⟩)) :
    ∃ (Dlow : BetaDiagram m) (Dnum : BetaDiagram (m + 1)),
      Dlow.row = (fun i => ξ (Fin.natAdd c i)) ∧ Dlow.col = (fun j => ζ (Fin.natAdd c j)) ∧
      Dnum.row = sortedRows (fun i => ξ (Fin.natAdd c i)) a p ∧
      Dnum.col = borderedCols (fun j => ζ (Fin.natAdd c j)) ∧
      cohH a - rowVecG cohH ζ a ⬝ᵥ ((jtG cohH ξ ζ)⁻¹ *ᵥ zeroColG cohH ξ) =
        (-1) ^ (m - p.val) * schurOf cohLetters Dnum / schurOf cohLetters Dlow := by
  have hlt' : ∀ (i j : Fin m), i < j → Fin.natAdd c i < Fin.natAdd c j := fun i j hij =>
    Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega)
  have hξC : StrictAnti (fun i : Fin m => ξ (Fin.natAdd c i)) := fun i j hij => hξ (hlt' i j hij)
  have hζC : StrictAnti (fun j : Fin m => ζ (Fin.natAdd c j)) := fun i j hij => hζ (hlt' i j hij)
  let Dlow : BetaDiagram m := ⟨fun i => ξ (Fin.natAdd c i), fun j => ζ (Fin.natAdd c j), hξC, hζC,
    fun i => hlt _⟩
  have hleC : ∀ j, ζ (Fin.natAdd c j) ≤ ξ (Fin.natAdd c j) := fun j => (hlt _).le
  let BS := numeratorPairA (fun i => ξ (Fin.natAdd c i)) (fun j => ζ (Fin.natAdd c j)) a p hξC hζC
    (fun j => hζpos _) (fun i => hξpos _) ha0 hp hne hleC E1 E2
  let Dnum : BetaDiagram (m + 1) := ⟨BS.xi, BS.zeta, BS.xi_strictAnti, BS.zeta_strictAnti,
    fun i => BS.zeta_lt_xi i⟩
  refine ⟨Dlow, Dnum, rfl, rfl, rfl, rfl, ?_⟩
  -- the upper block is a coherent Jacobi-Trudi matrix of a beta diagram
  have hlt'' : ∀ (i j : Fin c), i < j → Fin.castAdd m i < Fin.castAdd m j := fun i j hij =>
    Fin.lt_def.mpr (Fin.lt_def.mp hij)
  let Dup : BetaDiagram c := ⟨fun i => ξ (Fin.castAdd m i), fun j => ζ (Fin.castAdd m j),
    fun i j hij => hξ (hlt'' i j hij), fun i j hij => hζ (hlt'' i j hij), fun i => hlt _⟩
  have hAdet : (jtG cohH (fun i => ξ (Fin.castAdd m i)) (fun j => ζ (Fin.castAdd m j))).det ≠ 0 :=
    schurOf_cohLetters_ne_zero Dup
  have hCdet : (lowerBlockG cohH ξ ζ).det ≠ 0 := schurOf_cohLetters_ne_zero Dlow
  have hnum := numerator_coefficient_G cohH cohH_neg hAdet hCdet hcut a hr
  have hsort := det_bordered_sorted_G cohH (fun i : Fin m => ξ (Fin.natAdd c i)) 
    (fun j : Fin m => ζ (Fin.natAdd c j)) a p
  have hDn : (jtG cohH (sortedRows (fun i : Fin m => ξ (Fin.natAdd c i)) a p)
      (borderedCols (fun j : Fin m => ζ (Fin.natAdd c j)))).det = schurOf cohLetters Dnum := by
    rw [← jtG_cohH_det]
    have hx : BS.xi = sortedRows (fun i => ξ (Fin.natAdd c i)) a p := rfl
    have hz : BS.zeta = borderedCols (fun j => ζ (Fin.natAdd c j)) := rfl
    rfl
  have hDl : (lowerBlockG cohH ξ ζ).det = schurOf cohLetters Dlow := rfl
  rw [hnum, hsort, hDn, hDl]

end SkewRibbonRecognition
