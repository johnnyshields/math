/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/JtInjective.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.Signal

/-!
# Injectivity of a dominated Jacobi--Trudi selection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): the
nonvanishing `a_0 b_0 ≠ 0` of the two port entries of a row strip.

For finite sets `S`, `T ⊆ ℕ` of equal cardinality such that every threshold `t` has at least as many
elements of `S` as of `T` above it, the matrix `(h_{i - c})_{i ∈ S, c ∈ T}` is injective on vectors
indexed by `T` (`jt_injective_of_dom`): its determinant is the Schur determinant of the pair of
decreasing enumerations, nonzero by `det_jtMatrix_ne_zero`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators Matrix

/-- The decreasing enumeration of a finite set of naturals, as integers. -/
noncomputable def decEnum (S : Finset ℕ) {n : ℕ} (h : S.card = n) : Fin n → ℤ :=
  fun a => ((S.orderEmbOfFin h (Fin.rev a) : ℕ) : ℤ)

theorem decEnum_strictAnti (S : Finset ℕ) {n : ℕ} (h : S.card = n) : StrictAnti (decEnum S h) := by
  intro a b hab
  have : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
  have := (S.orderEmbOfFin h).strictMono this
  simp only [decEnum]
  exact_mod_cast this

/-- Domination of the sorted sets from the threshold counts. -/
theorem orderEmb_le_of_dom {S T : Finset ℕ} {n : ℕ} (hS : S.card = n) (hT : T.card = n)
    (hdom : ∀ t : ℕ, (T.filter (t ≤ ·)).card ≤ (S.filter (t ≤ ·)).card) (c : Fin n) :
    T.orderEmbOfFin hT c ≤ S.orderEmbOfFin hS c := by
  by_contra hlt
  push_neg at hlt
  set eS := S.orderEmbOfFin hS
  set eT := T.orderEmbOfFin hT
  have h1 : ((Finset.Ici c).map eT.toEmbedding) ⊆ T.filter (eT c ≤ ·) := by
    intro x hx
    simp only [Finset.mem_map, Finset.mem_Ici, RelEmbedding.coe_toEmbedding] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    simp only [Finset.mem_filter]
    exact ⟨Finset.orderEmbOfFin_mem T hT b, eT.monotone hb⟩
  have h2 : S.filter (eT c ≤ ·) ⊆ (Finset.Ioi c).map eS.toEmbedding := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    have hx' : x ∈ Set.range eS := by rw [Finset.range_orderEmbOfFin]; exact hx.1
    obtain ⟨b, rfl⟩ := hx'
    simp only [Finset.mem_map, Finset.mem_Ioi, RelEmbedding.coe_toEmbedding]
    refine ⟨b, ?_, rfl⟩
    by_contra hbc
    push_neg at hbc
    have := eS.monotone hbc
    omega
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  rw [Finset.card_map, Fin.card_Ici] at c1
  rw [Finset.card_map, Fin.card_Ioi] at c2
  have := hdom (eT c)
  have hc := c.2
  omega

theorem decEnum_le_of_dom {S T : Finset ℕ} {n : ℕ} (hS : S.card = n) (hT : T.card = n)
    (hdom : ∀ t : ℕ, (T.filter (t ≤ ·)).card ≤ (S.filter (t ≤ ·)).card) (a : Fin n) :
    decEnum T hT a ≤ decEnum S hS a := by
  simp only [decEnum]
  exact_mod_cast orderEmb_le_of_dom hS hT hdom _

/-- **A dominated Jacobi--Trudi selection is injective.** -/
theorem jt_injective_of_dom {S T : Finset ℕ} (hc : S.card = T.card)
    (hdom : ∀ t : ℕ, (T.filter (t ≤ ·)).card ≤ (S.filter (t ≤ ·)).card)
    (v : ℕ → LambdaField)
    (hv : ∀ i ∈ S, ∑ c ∈ T, algebraMap Lambda LambdaField (hh ((i : ℤ) - c)) * v c = 0) :
    ∀ c ∈ T, v c = 0 := by
  have hS : S.card = T.card := hc
  have hT : T.card = T.card := rfl
  set n := T.card with hn
  set eS := S.orderEmbOfFin hS
  set eT := T.orderEmbOfFin hT
  have hdet : (jtMatrix (decEnum S hS) (decEnum T hT)).det ≠ 0 :=
    det_jtMatrix_ne_zero (decEnum_strictAnti S hS) (decEnum_strictAnti T hT)
      (fun a => decEnum_le_of_dom hS hT hdom a)
  have hdet' : ((algebraMap Lambda LambdaField).mapMatrix
      (jtMatrix (decEnum S hS) (decEnum T hT))).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    exact hdet ((IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm))
  set w : Fin n → LambdaField := fun b => v (eT (Fin.rev b)) with hw
  have hsumT : ∀ f : ℕ → LambdaField, ∑ c ∈ T, f c = ∑ b : Fin n, f (eT (Fin.rev b)) := by
    intro f
    have h1 : ∑ c ∈ T, f c = ∑ b : Fin n, f (eT b) := by
      rw [← Finset.map_orderEmbOfFin_univ T hT, Finset.sum_map]
      rfl
    rw [h1]
    exact (Equiv.sum_comp (Fin.revPerm) (fun b => f (eT b))).symm
  have hmul : ((algebraMap Lambda LambdaField).mapMatrix
      (jtMatrix (decEnum S hS) (decEnum T hT))) *ᵥ w = 0 := by
    ext a
    have := hv (eS (Fin.rev a)) (Finset.orderEmbOfFin_mem S hS _)
    rw [hsumT] at this
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, jtMatrix,
      Matrix.of_apply, decEnum, hw, Pi.zero_apply]
    exact this
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet' hmul
  intro c hcT
  have : c ∈ Set.range eT := by rw [Finset.range_orderEmbOfFin]; exact hcT
  obtain ⟨b, rfl⟩ := this
  have := congrFun h0 (Fin.rev b)
  simpa [hw] using this

end SkewRestorationClock.Grid
