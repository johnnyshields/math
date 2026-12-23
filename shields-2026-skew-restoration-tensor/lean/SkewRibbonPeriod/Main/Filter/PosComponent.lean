-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/PosComponent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/PosComponent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/PosComponent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.SpecSchur
import SkewRibbonPeriod.Main.Filter.RealBridge
import SkewRibbonPeriod.Poles.EndFilter.LocalSign
import SkewRibbonPeriod.Poles.EndFilter.LocalForcing

/-!
# The endpoint product of a component is positive at a specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, the sign assertion; `thm:end-filter`: "every nonempty
summand has a simultaneous strictly positive specialization").

`pos_component` is the sign assertion for the endpoint product `f_z g_z` of a component with rows
`ρ'` and columns `κ'` (labels measured from the bottom column), in the form the end filter reads:
the product, taken in `LamK` from the Schur complements of the core matrix, lies in the ring of the
specialization and has a strictly positive value there.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Matrix Contacts Finset

section Pos

variable {m : ℕ} (φ : Lambda →+* ℝ)

/-- The core matrix of a component over `Λ`. -/
noncomputable def coreMat (ρ' κ' : Fin m → ℤ) : Matrix (Fin m) (Fin m) Lambda :=
  Matrix.of fun j k => hh (ρ' j - κ' k)

/-- The Schur complement `f_z` of a component, in `LamK`. -/
noncomputable def schurF (ρ' κ' : Fin m → ℤ) (z : ℤ) : LamK :=
  iota (hh z) - (fun k => iota (hh (z - κ' k))) ⬝ᵥ
    ((iota.mapMatrix (coreMat ρ' κ'))⁻¹ *ᵥ fun j => iota (hh (ρ' j)))

/-- The Schur complement `g_z` of a component, in `LamK`. -/
noncomputable def schurG (ρ' κ' : Fin m → ℤ) (s z : ℤ) : LamK :=
  iota (hh (s - z)) - (fun k => iota (hh (s - κ' k))) ⬝ᵥ
    ((iota.mapMatrix (coreMat ρ' κ'))⁻¹ *ᵥ fun j => iota (hh (ρ' j - z)))

/-- **`lem:local-forcing`, the sign assertion, for the product `f_z g_z`.**  The labels `I`, `C` of
a component lie in `[1, s - 1]`, are disjoint, equinumerous and feasible, `z` is a unit label, and
the three determinants of the sign assertion carry their weak signs at the specialization. -/
theorem pos_component (ρ' κ' : Fin m → ℤ) (hρi : Function.Injective ρ')
    (hκi : Function.Injective κ') (I C : Finset ℤ) (hρI : ∀ j, ρ' j ∈ I) (hκC : ∀ k, κ' k ∈ C)
    (hmI : I.card = m) (hmC : C.card = m) (s z : ℤ)
    (hI : ∀ x ∈ I, 1 ≤ x ∧ x < s) (hC : ∀ x ∈ C, 1 ≤ x ∧ x < s) (hdisj : Disjoint I C)
    (hz0 : 0 < z) (hzs : z < s) (hzI : z ∉ I) (hzC : z ∉ C) (hF : Feas I C)
    (hd : 0 < (-1 : ℝ) ^ seta I C * sdet (fun x => φ (hh x)) I C)
    (hpA : 0 < (-1 : ℝ) ^ seta (numA I C 0 z).1 (numA I C 0 z).2 *
      sdet (fun x => φ (hh x)) (numA I C 0 z).1 (numA I C 0 z).2)
    (hpG : 0 < (-1 : ℝ) ^ seta (numG I C s z).1 (numG I C s z).2 *
      sdet (fun x => φ (hh x)) (numG I C s z).1 (numG I C s z).2)
    (hdT : sdet (fun x => φ (hh x)) I C ≠ 0) :
    ∃ hm : schurF ρ' κ' z * schurG ρ' κ' s z ∈ specRing φ,
      0 < specEv φ ⟨_, hm⟩ := by
  classical
  set hr : ℤ → ℝ := fun x => φ (hh x) with hrdef
  have h0I : (0 : ℤ) ∉ I := fun h => by have := (hI 0 h).1; omega
  have hsC : s ∉ C := fun h => by have := (hC s h).2; omega
  have hsI : s ∉ I := fun h => by have := (hI s h).2; omega
  have h0C : (0 : ℤ) ∉ C := fun h => by have := (hC 0 h).1; omega
  have hfA := feas_numA_of_feas hF h0C hzI hz0.le
  have hfG := feas_numG_of_feas hF hsI hzC hzs.le
  have non1 : nonanchor (insert s I) (insert 0 C) s 0 = ∅ := by
    ext a
    simp only [mem_nonanchor, mem_insert, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2 h3 h4
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h3 h1
    · exact h3 h1
    · exact h4 h2
    · exact Finset.disjoint_left.mp hdisj h1 h2
  have non2 : nonanchor (insert 0 C) (insert s I) 0 s = ∅ := by
    ext a
    simp only [mem_nonanchor, mem_insert, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2 h3 h4
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h3 h1
    · exact h3 h1
    · exact h4 h2
    · exact Finset.disjoint_left.mp hdisj h2 h1
  have r1 : anchorRows (insert s I) (insert 0 C) s 0 = I := by
    unfold anchorRows; rw [non1]; exact insert_sdiff_single hsI
  have c1 : anchorCols (insert s I) (insert 0 C) s 0 = C := by
    unfold anchorCols; rw [non1]; exact insert_sdiff_single h0C
  have r2 : anchorRows (insert 0 C) (insert s I) 0 s = C := by
    unfold anchorRows; rw [non2]; exact insert_sdiff_single h0C
  have c2 : anchorCols (insert 0 C) (insert s I) 0 s = I := by
    unfold anchorCols; rw [non2]; exact insert_sdiff_single hsI
  have hA : (anchorRows (insert s I) (insert 0 C) s 0).card = m := by rw [r1, hmI]
  have hB : (anchorCols (insert s I) (insert 0 C) s 0).card = m := by rw [c1, hmC]
  have hA' : (anchorRows (insert 0 C) (insert s I) 0 s).card = m := by rw [r2, hmC]
  have hB' : (anchorCols (insert 0 C) (insert s I) 0 s).card = m := by rw [c2, hmI]
  have det1 : (anchorFin (fun a b => hr (a - b)) (insert s I) (insert 0 C) s 0 hA hB).det =
      sdet hr I C := anchorFin_det_eq r1 c1
  have det2 : (anchorFin (fun a b => hr (b - a)) (insert 0 C) (insert s I) 0 s hA' hB').det =
      sdet hr I C := anchorFin_det_eq_T c2 r2
  have e1 := forcing_mul_det' (hr := hr) (hA := hA) (hB := hB) r1 c1 (by rw [det1]; exact hdT) hzI
  have e2 := forcing_mul_det_T' (hr := hr) (hA := hA') (hB := hB') c2 r2
    (by rw [det2]; exact hdT) hzC
  rw [det1] at e1
  rw [det2] at e2
  have hpos := local_product_pos hI hC (hmI.trans hmC.symm) hz0 hzs hzI hzC hr _ _ _ hd hdT hfA hfG
    e1 e2 hpA hpG
  -- the two labeled forcings are Schur complements
  have hτ1 : (0 : ℤ) ∉ anchorRows (insert s I) (insert 0 C) s 0 := by rw [r1]; exact h0I
  have hτ2 : s ∉ anchorRows (insert 0 C) (insert s I) 0 s := by rw [r2]; exact hsC
  have f1 : labelForcing (fun a b => hr (a - b)) (insert s I) (insert 0 C) s 0
      (anchorDinv (fun a b => hr (a - b)) (insert s I) (insert 0 C) s 0 hA hB) z =
      hr z - (fun k => hr (z - κ' k)) ⬝ᵥ
        ((Matrix.of fun j k => hr (ρ' j - κ' k))⁻¹ *ᵥ fun j => hr (ρ' j)) := by
    have := forcingZero_eq_schur_labels (fun a b => hr (a - b)) (insert s I) (insert 0 C) s 0 hA hB
      ρ' κ' hρi hκi (fun j => by rw [r1]; exact hρI j) (fun k => by rw [c1]; exact hκC k)
      (by rw [det1]; exact hdT) z
    simp only [labelForcing, hτ1, dif_neg, not_false_eq_true]
    rw [this]
    simp only [sub_zero]
  have f2 : labelForcing (fun a b => hr (b - a)) (insert 0 C) (insert s I) 0 s
      (anchorDinv (fun a b => hr (b - a)) (insert 0 C) (insert s I) 0 s hA' hB') z =
      hr (s - z) - (fun k => hr (ρ' k - z)) ⬝ᵥ
        ((Matrix.of fun j k => hr (ρ' j - κ' k))ᵀ⁻¹ *ᵥ fun j => hr (s - κ' j)) := by
    have := forcingZero_eq_schur_labels (fun a b => hr (b - a)) (insert 0 C) (insert s I) 0 s hA' hB'
      κ' ρ' hκi hρi (fun k => by rw [r2]; exact hκC k) (fun j => by rw [c2]; exact hρI j)
      (by rw [det2]; exact hdT) z
    simp only [labelForcing, hτ2, dif_neg, not_false_eq_true]
    rw [this]
    congr 3
  -- the Schur complements at the specialization
  have hdetK : φ (coreMat ρ' κ').det ≠ 0 := by
    intro h0
    have hmapped : (φ.mapMatrix (coreMat ρ' κ')) = Matrix.of fun j k => hr (ρ' j - κ' k) := by
      ext j k; simp [coreMat, hrdef]
    have hK0 : (Matrix.of fun j k => hr (ρ' j - κ' k)).det = 0 := by
      rw [← hmapped, ← RingHom.map_det]; exact h0
    exact enumBlock_det_ne_zero (fun a b => hr (a - b)) (insert s I) (insert 0 C) s 0 hA hB
      (rowEnum (insert s I) (insert 0 C) s 0 hA ρ' hρi (fun j => by rw [r1]; exact hρI j))
      (colEnum (insert s I) (insert 0 C) s 0 hB κ' hκi (fun k => by rw [c1]; exact hκC k))
      (by rw [det1]; exact hdT) hK0
  obtain ⟨hmF, hevF⟩ := schur_specEv φ (coreMat ρ' κ') hdetK (fun j => hh (ρ' j))
    (fun k => hh (z - κ' k)) (hh z)
  obtain ⟨hmG, hevG⟩ := schur_specEv φ (coreMat ρ' κ') hdetK (fun j => hh (ρ' j - z))
    (fun k => hh (s - κ' k)) (hh (s - z))
  have hmapped : (φ.mapMatrix (coreMat ρ' κ')) = Matrix.of fun j k => hr (ρ' j - κ' k) := by
    ext j k; simp [coreMat, hrdef]
  refine ⟨mul_mem hmF hmG, ?_⟩
  have hmul : specEv φ ⟨schurF ρ' κ' z * schurG ρ' κ' s z, mul_mem hmF hmG⟩ =
      specEv φ ⟨_, hmF⟩ * specEv φ ⟨_, hmG⟩ := by
    rw [← map_mul]; rfl
  rw [hmul, hevF, hevG, hmapped]
  have hG : (fun k => φ (hh (s - κ' k))) ⬝ᵥ
      ((Matrix.of fun j k => hr (ρ' j - κ' k))⁻¹ *ᵥ fun j => φ (hh (ρ' j - z))) =
      (fun k => hr (ρ' k - z)) ⬝ᵥ
        ((Matrix.of fun j k => hr (ρ' j - κ' k))ᵀ⁻¹ *ᵥ fun j => hr (s - κ' j)) := by
    rw [← Matrix.transpose_nonsing_inv, dotProduct_comm (fun k => hr (ρ' k - z)),
      ← SkewRibbonPeriod.LocalForcing.transpose_inv_mulVec_dot]
  rw [hG]
  rw [← f1, ← f2]
  exact hpos

end Pos

end SkewRibbonPeriod.Response
