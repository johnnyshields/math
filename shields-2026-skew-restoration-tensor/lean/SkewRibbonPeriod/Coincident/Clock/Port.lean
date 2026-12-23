-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Port.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Port.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Port.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Affine
import SkewRibbonPeriod.Coincident.Entry.CapResidue

/-!
# The port cofactor and the two cap minors of the band blocks

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The actual cap cofactors have smaller span and are
`φ`-units", "`φ` is affine with nonzero coefficient in `h_u`".

`BandSetup` collects what the residue calculation reads from the band lists at the generator
`hr`: the structure of every band (`BandOK`), the common Schur class, and the nonvanishing, at
`hr`, of the three sorted boards the calculation divides by: the port cofactor of the cap band, and
the two cap minors.  From these:

* `adj_ne_zero`: the port cofactor `c` of the constant part `Nmat` of a band block is nonzero;
* `capRow_det_ne_zero`, `capCol_det_ne_zero`: the cap minors, as determinants of `Nmat` with the
  port row, respectively the port column, replaced by the border, are nonzero.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts HahnSeries Polynomial Matrix SkewGluing

/-- The row labels of a band without the port row. -/
def portRows {κ : ℕ} (J : Fin (κ + 1) → ℕ) : Finset ℤ :=
  univ.image fun t : Fin κ => ((J t.succ : ℕ) : ℤ)

/-- The column labels of a band without the port column. -/
def portCols {κ : ℕ} (K : Fin (κ + 1) → ℕ) : Finset ℤ :=
  univ.image fun t : Fin κ => ((K t.castSucc : ℕ) : ℤ)

/-- All row labels of a band. -/
def allRows {κ : ℕ} (J : Fin (κ + 1) → ℕ) : Finset ℤ := univ.image fun t => ((J t : ℕ) : ℤ)

/-- All column labels of a band. -/
def allCols {κ : ℕ} (K : Fin (κ + 1) → ℕ) : Finset ℤ := univ.image fun t => ((K t : ℕ) : ℤ)

/-- What the residue calculation reads from the band lists at the generator `hr`. -/
structure BandSetup (hr : ℤ → ℝ) (g u L τ κ : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ) (φ : Lambda) :
    Prop where
  hneg : ∀ k < 0, hr k = 0
  hug : u < g
  hu : 0 < u
  hL : 0 < L
  ok : ∀ a, BandOK u (Jv a) (Kv a)
  det_eq : ∀ a, betaDet (fun t => (Jv a t : ℤ)) (fun t => (Kv a t : ℤ)) = φ
  tau_pos : 0 < τ
  tau_lt : τ < u
  K0_ne : ∀ t, Kv 0 t ≠ τ
  JL_ne : ∀ t, Jv L t ≠ τ
  port : sdet hr (portRows (Jv 0)) (portCols (Kv 0)) ≠ 0
  capR : sdet hr (insert (τ : ℤ) (portRows (Jv L))) (allCols (Kv L)) ≠ 0
  capL : sdet hr (allRows (Jv 0)) (insert (τ : ℤ) (portCols (Kv 0))) ≠ 0

section Port

variable {κ u g L τ : ℕ} {hr : ℤ → ℝ} {Jv Kv : ℕ → Fin (κ + 1) → ℕ} {φ : Lambda}

theorem hgen_apply_ne {d : ℤ} (hd : d ≠ u) :
    hgen hr u d = algebraMap HF RF (nu⁻¹ * hSeries hr d) := by
  unfold hgen
  rw [if_neg hd, div_eq_inv_mul]

theorem Nmat_apply_ne {a : ℕ} {j k : Fin (κ + 1)} (h : ¬ ((Jv a j : ℕ) : ℤ) - Kv a k = u) :
    Nmat hr Jv Kv a (u := u) j k = nu⁻¹ * hSeries hr (((Jv a j : ℕ) : ℤ) - Kv a k) := by
  unfold Nmat
  rw [Matrix.of_apply, if_neg h, div_eq_inv_mul]

theorem image_update_zero (J : Fin (κ + 1) → ℕ) (τ : ℤ) :
    univ.image (Function.update (fun t => ((J t : ℕ) : ℤ)) 0 τ) = insert τ (portRows J) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert, portRows]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl (by simp)
    | succ i => exact Or.inr ⟨i, by simp [Function.update_of_ne (Fin.succ_ne_zero i)]⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨i.succ, by simp [Function.update_of_ne (Fin.succ_ne_zero i)]⟩

theorem image_update_last (K : Fin (κ + 1) → ℕ) (τ : ℤ) :
    univ.image (Function.update (fun t => ((K t : ℕ) : ℤ)) (Fin.last κ) τ) =
      insert τ (portCols K) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert, portCols]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.lastCases with
    | last => exact Or.inl (by simp)
    | cast i => exact Or.inr ⟨i, by simp [Function.update_of_ne (Fin.castSucc_lt_last i).ne]⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last κ, by simp⟩
    · exact ⟨i.castSucc, by simp [Function.update_of_ne (Fin.castSucc_lt_last i).ne]⟩

variable (S : BandSetup hr g u L τ κ Jv Kv φ)
include S

/-- **The port cofactor is nonzero.** -/
theorem adj_ne_zero {a : ℕ} (hs : sdet hr (portRows (Jv a)) (portCols (Kv a)) ≠ 0) :
    (Nmat hr Jv Kv a (u := u)).adjugate (Fin.last κ) 0 ≠ 0 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  have hok := S.ok a
  refine det_ne_zero_of_sdet hr (R := fun t : Fin κ => ((Jv a t.succ : ℕ) : ℤ))
    (C := fun t : Fin κ => ((Kv a t.castSucc : ℕ) : ℤ)) ?_ ?_ (inv_ne_zero nu_ne_zero) _ ?_ hs
  · intro s t h
    exact Fin.succ_injective _ (hok.J_anti.injective (Nat.cast_injective (R := ℤ) h))
  · intro s t h
    exact Fin.castSucc_injective _ (hok.K_anti.injective (Nat.cast_injective (R := ℤ) h))
  · intro i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last]
    exact Nmat_apply_ne (fun e => by
      have := ((hok.port_iff i.succ j.castSucc).mp e)
      exact absurd this.1 (Fin.succ_ne_zero i))

/-- **The top cap minor is nonzero.** -/
theorem capRow_det_ne_zero :
    ((Nmat hr Jv Kv L (u := u)).updateRow 0
      (fun k => nu⁻¹ * hSeries hr ((τ : ℤ) - Kv L k))).det ≠ 0 := by
  have hok := S.ok L
  have hτ : ∀ t, ((Jv L t : ℕ) : ℤ) ≠ τ := fun t e => S.JL_ne t (by exact_mod_cast e)
  refine det_ne_zero_of_sdet hr (R := Function.update (fun t => ((Jv L t : ℕ) : ℤ)) 0 (τ : ℤ))
    (C := fun t => ((Kv L t : ℕ) : ℤ)) ?_ ?_ (inv_ne_zero nu_ne_zero) _ ?_ ?_
  · intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · rw [ha, hb]
    · subst ha; simp only [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hτ b)
    · subst hb; simp only [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hτ a)
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hok.J_anti.injective (by exact_mod_cast hab)
  · intro a b h; exact hok.K_anti.injective (Nat.cast_injective (R := ℤ) h)
  · intro i j
    by_cases hi : i = 0
    · subst hi; simp
    · rw [Matrix.updateRow_ne hi, Function.update_of_ne hi]
      exact Nmat_apply_ne (fun e => hi (((hok.port_iff i j).mp e).1))
  · rw [image_update_zero]
    exact S.capR

/-- **The bottom cap minor is nonzero.** -/
theorem capCol_det_ne_zero :
    ((Nmat hr Jv Kv 0 (u := u)).updateCol (Fin.last κ)
      (fun j => nu⁻¹ * hSeries hr (((Jv 0 j : ℕ) : ℤ) - τ))).det ≠ 0 := by
  have hok := S.ok 0
  have hτ : ∀ t, ((Kv 0 t : ℕ) : ℤ) ≠ τ := fun t e => S.K0_ne t (by exact_mod_cast e)
  refine det_ne_zero_of_sdet hr (R := fun t => ((Jv 0 t : ℕ) : ℤ))
    (C := Function.update (fun t => ((Kv 0 t : ℕ) : ℤ)) (Fin.last κ) (τ : ℤ)) ?_ ?_
    (inv_ne_zero nu_ne_zero) _ ?_ ?_
  · intro a b h; exact hok.J_anti.injective (Nat.cast_injective (R := ℤ) h)
  · intro a b hab
    by_cases ha : a = Fin.last κ <;> by_cases hb : b = Fin.last κ
    · rw [ha, hb]
    · subst ha; simp only [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hτ b)
    · subst hb; simp only [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hτ a)
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hok.K_anti.injective (by exact_mod_cast hab)
  · intro i j
    by_cases hj : j = Fin.last κ
    · subst hj; simp
    · rw [Matrix.updateCol_ne hj, Function.update_of_ne hj]
      exact Nmat_apply_ne (fun e => hj (((hok.port_iff i j).mp e).2))
  · rw [image_update_last]
    exact S.capL

end Port

end SkewRibbonPeriod
