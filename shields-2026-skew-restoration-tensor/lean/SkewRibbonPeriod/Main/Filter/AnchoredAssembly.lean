-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/AnchoredAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/AnchoredAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/AnchoredAssembly.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.AnchoredRestrict
import SkewRibbonPeriod.Main.Filter.ColumnDual
import SkewRibbonPeriod.Main.Filter.ActualSetup

/-!
# The anchored cap forcing on the highest component, in the hypotheses of the end filter

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, `eq:cap-pole-regular`: `G_z = g_z - F_D U_z`,
`U_z ∈ ℚ(h_1, …, h_{s-1})`).

For the highest component `D : TopData S (Fin m) (lowerField s)` of the return setup, with its
geometry (`TopGeom`), and a cap setup `P` whose rows and columns at or above `b` are those of the
component with one of the three anchors (`AnchorKind`), the limiting forcing of the cap vector at
a column `z ∈ (b, c)` is `g_z - F_D U_z` with `U_z` in the lower field
(`TopData.anchored_forcing`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix Finset

namespace TopData

variable {S : ProjSetup} {m : ℕ} {s : ℤ} (D : TopData S (Fin m) (lowerField s))

/-- The endpoint value `g_z = h_{c-z} - a₀ K⁻¹ M(I, z)` of the highest component. -/
noncomputable def gForce (z : ℤ) : LamK :=
  LocalForcing.localG (S.compK D.ρ D.κ) (S.compA0 D.κ D.c) (hK ((D.c : ℤ) - z))
    (fun j => hK ((D.ρ j : ℤ) - z))

/-- The core rows of the component other than the top row are the rows `ρ`. -/
theorem rows_hi (hg : TopGeom D) :
    (S.I₀.filter (fun i => D.b ≤ i)).erase (D.c : ℤ) = univ.image (fun j => (D.ρ j : ℤ)) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hic, hi, hb⟩
    obtain ⟨j, hj⟩ := hg.ρ_surj ⟨i, hi⟩ hb (fun h => hic (congrArg Subtype.val h))
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j, rfl⟩
    exact ⟨fun h => D.hρc j (Subtype.ext h), (D.ρ j).2, hg.ρ_ge j⟩

/-- The core columns at or above `b` are the bottom column and the columns `κ`. -/
theorem cols_hi (hg : TopGeom D) :
    S.C₀.filter (fun j => D.b ≤ j) =
      insert (S.e D.ibot : ℤ) (univ.image (fun k => (S.e (D.κ k) : ℤ))) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hy, hb⟩
    set i' := S.e.symm ⟨y, hy⟩ with hi'
    have hei : (S.e i' : ℤ) = y := by simp [hi']
    rcases D.hcol i' ((D.he i').mp (by rw [hei]; exact hb)) with h | ⟨k, hk⟩
    · left; rw [← hei, h]
    · right; exact ⟨k, by rw [hk, hei]⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨(S.e D.ibot).2, by rw [hg.e_ibot]⟩
    · exact ⟨(S.e (D.κ k)).2, by have := hg.κ_gt k; rw [hg.e_ibot] at this; omega⟩

theorem gForce_mem (hg : TopGeom D) (hR : (D.c : ℤ) - S.e D.ibot = s) {z : ℤ} (hz : D.b < z) :
    D.gForce z ∈ lowerField s := by
  unfold gForce LocalForcing.localG
  have hb := hg.e_ibot
  refine sub_mem (hK_mem_lowerField (by omega)) (dot_inv_mem _ (fun j k => D.hKm j k)
    (fun k => D.ha0 k) (fun j => hK_mem_lowerField ?_))
  have := (D.hI _ (D.ρ j).2); have := D.hρc j
  have : (D.ρ j : ℤ) ≠ D.c := fun h => D.hρc j (Subtype.ext h)
  omega

theorem vacancyU_mem (hg : TopGeom D) (hR : (D.c : ℤ) - S.e D.ibot = s) {σ z : ℤ}
    (hσc : σ < D.c) (hz : D.b < z) :
    LocalForcing.crossK (S.compK D.ρ D.κ) (fun k => hK (σ - (S.e (D.κ k) : ℤ)))
        (hK (σ - z)) (fun j => hK ((D.ρ j : ℤ) - z)) /
      LocalForcing.freshF (S.compK D.ρ D.κ) (S.compB D.ρ D.ibot)
        (fun k => hK (σ - (S.e (D.κ k) : ℤ))) (hK (σ - (S.e D.ibot : ℤ))) ∈ lowerField s := by
  have hb := hg.e_ibot
  have hMz : ∀ j, hK ((D.ρ j : ℤ) - z) ∈ lowerField s := fun j => by
    apply hK_mem_lowerField
    have := (D.hI _ (D.ρ j).2)
    have : (D.ρ j : ℤ) ≠ D.c := fun h => D.hρc j (Subtype.ext h)
    omega
  have hmσ : ∀ k, hK (σ - (S.e (D.κ k) : ℤ)) ∈ lowerField s := fun k => by
    apply hK_mem_lowerField
    have := hg.κ_gt k
    omega
  refine div_mem (sub_mem (hK_mem_lowerField (by omega)) (dot_inv_mem _ (fun j k => D.hKm j k)
    hmσ hMz)) (sub_mem (hK_mem_lowerField (by omega)) (dot_inv_mem _ (fun j k => D.hKm j k)
    hmσ (fun j => D.hb0 j)))

theorem coreU_mem (hg : TopGeom D) (hR : (D.c : ℤ) - S.e D.ibot = s) {z : ℤ} (k₀ : Fin m)
    (hz : D.b < z) :
    LocalForcing.coreU (S.compK D.ρ D.κ) (S.compB D.ρ D.ibot) k₀
      (fun j => hK ((D.ρ j : ℤ) - z)) ∈ lowerField s := by
  have hb := hg.e_ibot
  have hMz : ∀ j, hK ((D.ρ j : ℤ) - z) ∈ lowerField s := fun j => by
    apply hK_mem_lowerField
    have := (D.hI _ (D.ρ j).2)
    have : (D.ρ j : ℤ) ≠ D.c := fun h => D.hρc j (Subtype.ext h)
    omega
  have hsingle : ∀ w : Fin m → LamK, (∀ i, w i ∈ lowerField s) →
      ((S.compK D.ρ D.κ)⁻¹ *ᵥ w) k₀ ∈ lowerField s := fun w hw => by
    have := dot_inv_mem (lowerField s) (M := S.compK D.ρ D.κ) (v := Pi.single k₀ 1) (w := w)
      (fun j k => D.hKm j k)
      (fun i => by by_cases h : i = k₀ <;> simp [Pi.single_apply, h, one_mem]) hw
    rwa [single_one_dotProduct] at this
  unfold LocalForcing.coreU LocalForcing.coreD
  exact div_mem (hsingle _ hMz) (hsingle _ (fun j => D.hb0 j))

/-- **`eq:cap-pole-regular` for the three anchor kinds.**  The rows and columns of the cap setup `P`
at or above `b` are those of the component, with the anchor `σ` as an added row (vacancy), or a
removed column `κ k₀` (proper core column), or the removed bottom column.  The forcing of its limit
vector at a column `z > b` is `g_z - F_D U_z` with `U_z` in the lower field. -/
theorem anchored_forcing (hg : TopGeom D) (hs : 0 < s) (hR : (D.c : ℤ) - S.e D.ibot = s)
    (P : ProjSetup) (hP : P.A.det ≠ 0) (σ : ℤ) (hσc : σ < D.c)
    (hanch :
      (P.I₀.filter (fun i => D.b ≤ i) =
          insert σ ((S.I₀.filter (fun i => D.b ≤ i)).erase (D.c : ℤ)) ∧
        σ ∉ (S.I₀.filter (fun i => D.b ≤ i)).erase (D.c : ℤ) ∧
        P.C₀.filter (fun j => D.b ≤ j) = S.C₀.filter (fun j => D.b ≤ j)) ∨
      (P.I₀.filter (fun i => D.b ≤ i) = (S.I₀.filter (fun i => D.b ≤ i)).erase (D.c : ℤ) ∧
        ∃ k₀ : Fin m, P.C₀.filter (fun j => D.b ≤ j) =
          (S.C₀.filter (fun j => D.b ≤ j)).erase (S.e (D.κ k₀) : ℤ)) ∨
      (P.I₀.filter (fun i => D.b ≤ i) = (S.I₀.filter (fun i => D.b ≤ i)).erase (D.c : ℤ) ∧
        P.C₀.filter (fun j => D.b ≤ j) =
          (S.C₀.filter (fun j => D.b ≤ j)).erase (S.e D.ibot : ℤ)))
    {z : ℤ} (hbz : D.b < z) :
    ∃ U ∈ lowerField s, P.capG (D.c : ℤ) z = D.gForce z - (D.top - D.ω) * U := by
  have hFD : D.top - D.ω ≠ 0 := by
    have hx : Transcendental (lowerField s) D.top := by
      change Transcendental (lowerField s) (hK ((D.c : ℤ) - (S.e D.ibot : ℤ)))
      rw [hR]; exact transcendental_hK hs
    exact transc_sub_ne_zero _ hx D.ω_mem
  have hρi : Function.Injective (fun j => (D.ρ j : ℤ)) := fun j k h => hg.ρ_inj (Subtype.ext h)
  have hκi : Function.Injective (fun k => (S.e (D.κ k) : ℤ)) := fun j k h =>
    D.hκ (S.e.injective (Subtype.ext h))
  have hrowsD := D.rows_hi hg
  have hcolsD := D.cols_hi hg
  have hibκ : (S.e D.ibot : ℤ) ∉ univ.image (fun k => (S.e (D.κ k) : ℤ)) := by
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact D.hbot k (S.e.injective (Subtype.ext hk))
  rcases hanch with ⟨h1, h2, h3⟩ | ⟨h1, k₀, h3⟩ | ⟨h1, h3⟩
  · have key := P.anchored_vacancy hP (D.c : ℤ) D.b σ (S.e D.ibot : ℤ) (fun j => (D.ρ j : ℤ))
      (fun k => (S.e (D.κ k) : ℤ)) hρi (by rw [h1, hrowsD]) (by rw [← hrowsD]; exact h2)
      (by rw [h3, hcolsD]) D.hKu hFD hbz.le
    exact ⟨_, D.vacancyU_mem hg hR hσc hbz, key⟩
  · have key := P.anchored_coreColumn hP (D.c : ℤ) D.b (S.e D.ibot : ℤ) (fun j => (D.ρ j : ℤ))
      (fun k => (S.e (D.κ k) : ℤ)) hρi hκi k₀ (by rw [h1, hrowsD])
      (by rw [h3, hcolsD]) hibκ D.hKu hFD hbz.le
    exact ⟨_, D.coreU_mem hg hR k₀ hbz, key⟩
  · have key := P.anchored_bottom hP (D.c : ℤ) D.b (S.e D.ibot : ℤ) (fun j => (D.ρ j : ℤ))
      (fun k => (S.e (D.κ k) : ℤ)) hρi (by rw [h1, hrowsD])
      (by rw [h3, hcolsD, Finset.erase_insert hibκ]) D.hKu hbz.le
    exact ⟨0, zero_mem _, by rw [key, mul_zero, sub_zero]; rfl⟩

end TopData

end SkewRibbonPeriod.Response
