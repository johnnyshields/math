-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/EndPos.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/EndPos.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/EndPos.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.EndSigns
import SkewRibbonPeriod.Main.Filter.AnchoredAssembly
import SkewRibbonPeriod.Main.Filter.EndAll

/-!
# The endpoint products of the two ends are positive at one specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`: "every nonempty summand has a simultaneous strictly
positive specialization"; `thm:end-filter`).

For the highest component `D` of a core setup, with labels measured from its bottom column, the
fresh value `f_z` (`compF`) and the endpoint value `g_z` (`gForce`) are the Schur complements
`schurF`, `schurG` of the core matrix over `Λ`.  `ends_positive` gives, for two ends, one
`Rl`, `ev` for which the product `f_z g_z` is an element of `Rl` with positive value for every unit
`z` above the bottom column, so the hypothesis `hA` of `end_filter_all` holds.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Contacts Finset Matrix

namespace TopData

variable {S : ProjSetup} {m : ℕ} {s : ℤ} (D : TopData S (Fin m) (lowerField s))

/-- The row labels of the component, measured from the bottom column. -/
def rowLab : Fin m → ℤ := fun j => (D.ρ j : ℤ) - D.b

/-- The column labels of the component, measured from the bottom column. -/
def colLab : Fin m → ℤ := fun k => (S.e (D.κ k) : ℤ) - D.b

variable {D}

theorem rowLab_pos (hg : TopGeom D) (j : Fin m) : 1 ≤ D.rowLab j := by
  have h1 := hg.ρ_ge j
  have h2 : (D.ρ j : ℤ) ≠ D.b := fun h => by
    have : (S.e D.ibot : ℤ) = D.ρ j := hg.e_ibot.trans h.symm
    exact Finset.disjoint_left.mp S.hIC (D.ρ j).2 (this ▸ (S.e D.ibot).2)
  unfold rowLab; omega

theorem rowLab_lt (j : Fin m) : D.rowLab j < (D.c : ℤ) - D.b := by
  have h1 := D.hI _ (D.ρ j).2
  have h2 : (D.ρ j : ℤ) ≠ D.c := fun h => D.hρc j (Subtype.ext h)
  unfold rowLab; omega

theorem colLab_pos (hg : TopGeom D) (k : Fin m) : 1 ≤ D.colLab k := by
  have := hg.κ_gt k
  rw [hg.e_ibot] at this
  unfold colLab; omega

theorem rowLab_inj (hg : TopGeom D) : Function.Injective D.rowLab := fun j k h => by
  unfold rowLab at h
  exact hg.ρ_inj (Subtype.ext (by omega))

theorem colLab_inj : Function.Injective D.colLab := fun j k h => by
  unfold colLab at h
  exact D.hκ (S.e.injective (Subtype.ext (by omega)))

theorem rowLab_ne_colLab (j k : Fin m) : D.rowLab j ≠ D.colLab k := fun h => by
  unfold rowLab colLab at h
  exact Finset.disjoint_left.mp S.hIC (D.ρ j).2 (by rw [show (D.ρ j : ℤ) = S.e (D.κ k) by omega]; exact (S.e _).2)

theorem compK_eq : S.compK D.ρ D.κ = iota.mapMatrix (coreMat D.rowLab D.colLab) := by
  ext j k
  have hne : (D.ρ j : ℤ) - S.e (D.κ k) ≠ 0 := fun h =>
    Finset.disjoint_left.mp S.hIC (D.ρ j).2
      (by rw [show (D.ρ j : ℤ) = S.e (D.κ k) by omega]; exact (S.e _).2)
  simp only [ProjSetup.compK, ProjSetup.A, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, coreMat]
  rw [hK_eq_iota hne]
  congr 2
  unfold rowLab colLab; ring

theorem compF_eq (hg : TopGeom D) (z : S.Z) (hz : D.b < (z : ℤ)) :
    S.compF D.ρ D.κ (ibot := D.ibot) z = schurF D.rowLab D.colLab ((z : ℤ) - D.b) := by
  have hb := hg.e_ibot
  have hzC : ∀ k, (z : ℤ) - S.e (D.κ k) ≠ 0 := fun k h =>
    Finset.disjoint_left.mp S.hCZ (S.e (D.κ k)).2 (by rw [show (S.e (D.κ k) : ℤ) = z by omega]; exact z.2)
  unfold ProjSetup.compF LocalForcing.freshF schurF
  rw [compK_eq]
  rw [show hK ((z : ℤ) - (S.e D.ibot : ℤ)) = iota (hh ((z : ℤ) - D.b)) by
    rw [hb]; exact hK_eq_iota (by omega)]
  congr 1
  congr 1
  · funext k
    unfold ProjSetup.compM
    rw [hK_eq_iota (hzC k)]
    congr 2
    unfold colLab; ring
  · congr 1
    funext j
    unfold ProjSetup.compB
    simp only [ProjSetup.A, Matrix.of_apply]
    rw [hK_eq_iota (by have := rowLab_pos hg j; unfold rowLab at this; rw [hb]; omega)]
    rw [hb]
    rfl

theorem gForce_eq (hg : TopGeom D) (z : S.Z) (hz : D.b < (z : ℤ)) :
    D.gForce (z : ℤ) = schurG D.rowLab D.colLab ((D.c : ℤ) - D.b) ((z : ℤ) - D.b) := by
  have hb := hg.e_ibot
  have hzc : (z : ℤ) < D.c := D.hZ z z.2
  have hzI : ∀ j, (D.ρ j : ℤ) - z ≠ 0 := fun j h =>
    Finset.disjoint_left.mp S.hIZ (D.ρ j).2 (by rw [show (D.ρ j : ℤ) = z by omega]; exact z.2)
  have hcC : ∀ k, (D.c : ℤ) - S.e (D.κ k) ≠ 0 := fun k h =>
    Finset.disjoint_left.mp S.hIC D.c.2 (by rw [show (D.c : ℤ) = S.e (D.κ k) by omega]; exact (S.e _).2)
  unfold gForce LocalForcing.localG schurG
  rw [compK_eq]
  rw [hK_eq_iota (by omega : (D.c : ℤ) - z ≠ 0)]
  congr 1
  · congr 2
    ring
  · congr 1
    · funext k
      unfold ProjSetup.compA0 ProjSetup.A
      simp only [Matrix.of_apply]
      rw [hK_eq_iota (hcC k)]
      congr 2
      unfold colLab; ring
    · congr 1
      funext j
      rw [hK_eq_iota (hzI j)]
      congr 2
      unfold rowLab; ring

/-- The label data of the highest component, for the units `A` above its bottom column. -/
noncomputable def toComp (hg : TopGeom D) (A : Finset S.Z) (hA : ∀ z ∈ A, D.b < (z : ℤ)) :
    Comp where
  I := Finset.univ.image D.rowLab
  C := Finset.univ.image D.colLab
  s := (D.c : ℤ) - D.b
  zs := A.image fun z : S.Z => (z : ℤ) - D.b
  hI := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨rowLab_pos hg j, rowLab_lt j⟩
  hC := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨colLab_pos hg k, ?_⟩
    have h := (hg.feas).2 (D.colLab k)
    have hpos : 0 < ((Finset.univ.image D.colLab).filter fun w => D.colLab k ≤ w).card :=
      Finset.card_pos.mpr ⟨D.colLab k, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), le_rfl⟩⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le hpos h)
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi1
    have := rowLab_lt (D := D) j
    unfold rowLab at this
    omega
  hdisj := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hy
    exact rowLab_ne_colLab j k hk.symm
  hz := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    have h1 := hA w hw
    have h2 := D.hZ w w.2
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro h
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      exact Finset.disjoint_left.mp S.hIZ (D.ρ j).2
        (by rw [show (D.ρ j : ℤ) = w by unfold rowLab at hj; omega]; exact w.2)
    · intro h
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      exact Finset.disjoint_left.mp S.hCZ (S.e (D.κ k)).2
        (by rw [show (S.e (D.κ k) : ℤ) = w by unfold colLab at hk; omega]; exact w.2)
  hF := hg.feas

/-- **The endpoint products of one end at a specialization.**  If the sorted-board determinants of
the component of `D` carry their weak signs at `φ`, then for every unit `z` of `A` the product
`f_z g_z` is an element of the ring of `φ` with positive value. -/
theorem pos_of_signs (hg : TopGeom D) (A : Finset S.Z) (hA : ∀ z ∈ A, D.b < (z : ℤ))
    (φ : Lambda →+* ℝ)
    (hd : 0 < (-1 : ℝ) ^ seta (D.toComp hg A hA).I (D.toComp hg A hA).C *
      sdet (fun x => φ (hh x)) (D.toComp hg A hA).I (D.toComp hg A hA).C)
    (hz : ∀ z ∈ (D.toComp hg A hA).zs,
      0 < (-1 : ℝ) ^ seta (numA (D.toComp hg A hA).I (D.toComp hg A hA).C 0 z).1
          (numA (D.toComp hg A hA).I (D.toComp hg A hA).C 0 z).2 *
        sdet (fun x => φ (hh x)) (numA (D.toComp hg A hA).I (D.toComp hg A hA).C 0 z).1
          (numA (D.toComp hg A hA).I (D.toComp hg A hA).C 0 z).2 ∧
      0 < (-1 : ℝ) ^ seta (numG (D.toComp hg A hA).I (D.toComp hg A hA).C
            (D.toComp hg A hA).s z).1
          (numG (D.toComp hg A hA).I (D.toComp hg A hA).C (D.toComp hg A hA).s z).2 *
        sdet (fun x => φ (hh x)) (numG (D.toComp hg A hA).I (D.toComp hg A hA).C
            (D.toComp hg A hA).s z).1
          (numG (D.toComp hg A hA).I (D.toComp hg A hA).C (D.toComp hg A hA).s z).2) :
    ∀ z ∈ A, ∃ x : specRing φ,
      (x : LamK) = S.compF D.ρ D.κ (ibot := D.ibot) z * D.gForce (z : ℤ) ∧ 0 < specEv φ x := by
  intro z hzA
  have hzmem : (z : ℤ) - D.b ∈ (D.toComp hg A hA).zs := Finset.mem_image_of_mem _ hzA
  obtain ⟨hpA, hpG⟩ := hz _ hzmem
  have hdT : sdet (fun x => φ (hh x)) (D.toComp hg A hA).I (D.toComp hg A hA).C ≠ 0 := fun h => by
    rw [h, mul_zero] at hd; exact lt_irrefl _ hd
  obtain ⟨hz0, hzs, hzI, hzC⟩ := (D.toComp hg A hA).hz _ hzmem
  obtain ⟨hm, hpos⟩ := pos_component φ D.rowLab D.colLab (rowLab_inj hg) colLab_inj
    (D.toComp hg A hA).I (D.toComp hg A hA).C
    (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k))
    ((Finset.card_image_of_injective _ (rowLab_inj hg)).trans (by simp))
    ((Finset.card_image_of_injective _ colLab_inj).trans (by simp))
    (D.toComp hg A hA).s ((z : ℤ) - D.b) (D.toComp hg A hA).hI (D.toComp hg A hA).hC
    (D.toComp hg A hA).hdisj hz0 hzs hzI hzC (D.toComp hg A hA).hF hd hpA hpG hdT
  refine ⟨⟨_, hm⟩, ?_, hpos⟩
  show schurF D.rowLab D.colLab ((z : ℤ) - D.b) *
      schurG D.rowLab D.colLab ((D.c : ℤ) - D.b) ((z : ℤ) - D.b) = _
  rw [compF_eq hg z (hA z hzA), gForce_eq hg z (hA z hzA)]

end TopData

open TopData in
/-- **`lem:local-forcing`, the sign assertion, for both ends at once.**  For the highest
components `D`, `D'` of two setups, one subring `Rl` of `LamK` and one `ev : Rl →+* ℝ` make every
endpoint product `f_z g_z` of a unit above the bottom column of either end an element of `Rl` with
strictly positive value. -/
theorem ends_positive {S S' : ProjSetup} {m m' : ℕ} {s s' : ℤ}
    (D : TopData S (Fin m) (lowerField s)) (D' : TopData S' (Fin m') (lowerField s'))
    (hg : TopGeom D) (hg' : TopGeom D') (A : Finset S.Z) (A' : Finset S'.Z)
    (hA : ∀ z ∈ A, D.b < (z : ℤ)) (hA' : ∀ z ∈ A', D'.b < (z : ℤ)) :
    ∃ (Rl : Subring LamK) (ev : Rl →+* ℝ) (P : S.Z → Rl) (P' : S'.Z → Rl),
      (∀ z ∈ A, (P z : LamK) = S.compF D.ρ D.κ (ibot := D.ibot) z * D.gForce (z : ℤ)) ∧
      (∀ z ∈ A, 0 < ev (P z)) ∧
      (∀ z ∈ A', (P' z : LamK) = S'.compF D'.ρ D'.κ (ibot := D'.ibot) z * D'.gForce (z : ℤ)) ∧
      (∀ z ∈ A', 0 < ev (P' z)) := by
  classical
  let E : Bool → Comp := fun k => Bool.rec (D'.toComp hg' A' hA') (D.toComp hg A hA) k
  obtain ⟨φ, hφ⟩ := Comp.comp_signs E
  obtain ⟨d1, z1⟩ := hφ true
  obtain ⟨d2, z2⟩ := hφ false
  have key := pos_of_signs hg A hA φ d1 z1
  have key' := pos_of_signs hg' A' hA' φ d2 z2
  refine ⟨specRing φ, specEv φ,
    fun z => if h : z ∈ A then Classical.choose (key z h) else 0,
    fun z => if h : z ∈ A' then Classical.choose (key' z h) else 0, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [dif_pos hz]
    exact (Classical.choose_spec (key z hz)).1
  · intro z hz
    simp only [dif_pos hz]
    exact (Classical.choose_spec (key z hz)).2
  · intro z hz
    simp only [dif_pos hz]
    exact (Classical.choose_spec (key' z hz)).1
  · intro z hz
    simp only [dif_pos hz]
    exact (Classical.choose_spec (key' z hz)).2

end SkewRibbonPeriod.Response
