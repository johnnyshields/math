/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Exchange.Setting
import SkewCoframeRigidity.Exchange.Flags
import SkewCoframeRigidity.Coframe.Coprime
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# The exact supports of `U_D` and `V_D`

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`), the opening paragraph: at a point of the graph, `U_D` is supported
exactly on `Y_D` and `V_D` exactly on `I ∖ X_D`.  At the generic point, the `M - 1` available
coordinates of `sc:atlas` (the native coefficients `G_s` and the free numerator coefficients `P_i`)
generate `E = ℚ(h₁, …, h_{M-1})`, hence form a transcendence basis, hence are nonzero; the field
embedding of the generic point carries the result to every point.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

section Algebraic

variable {σ : Type*}

/-- Every element of `ℚ(x_i)` is algebraic over a subalgebra containing the indeterminates. -/
theorem isAlgebraic_adjoin_of_generators (T : Set (FractionRing (MvPolynomial σ ℚ)))
    (hT : ∀ i : σ, algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))
      (MvPolynomial.X i) ∈ Algebra.adjoin ℚ T) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ T) (FractionRing (MvPolynomial σ ℚ)) := by
  have hmem : ∀ q : MvPolynomial σ ℚ, algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) q ∈ Algebra.adjoin ℚ T := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) (MvPolynomial.C c) = algebraMap ℚ (FractionRing (MvPolynomial σ ℚ)) c := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rw [this]; exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (hT i)
  refine ⟨fun a => ?_⟩
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℚ) a
  have hx : IsAlgebraic (Algebra.adjoin ℚ T) (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) x) :=
    isAlgebraic_algebraMap (⟨_, hmem x⟩ : Algebra.adjoin ℚ T)
  have hy' : IsAlgebraic (Algebra.adjoin ℚ T) (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) y) :=
    isAlgebraic_algebraMap (⟨_, hmem y⟩ : Algebra.adjoin ℚ T)
  rw [div_eq_mul_inv]
  exact hx.mul hy'.inv

end Algebraic

section Generic

variable {n : ℕ} (S : Setting n)

theorem genLetters_eq_algebraMap (i : Set.Ioo 0 S.M) :
    genLetters S i = algebraMap (GenRing S) (GenField S) (MvPolynomial.X i) := by
  rw [genLetters_low S i.2.2]
  simp [lowLetters, i.2.1, i.2.2]

/-- The `M - 1` coordinates of `sc:atlas` at the generic point: the native coefficients and the
free numerator coefficients. -/
noncomputable def supCoord (D : BetaDiagram (n + 1)) : Fin n ⊕ FreeRows D → GenField S :=
  Sum.elim (fun j => coframeVecOf (genericPoint S).h D j)
    (fun i => PowerSeries.coeff i.1 (PowerSeries.mk (genericPoint S).h *
      (coframeOf (genericPoint S).h D : PowerSeries (GenField S))))

theorem letters_mem_adjoin {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    ∀ k < S.M, (genericPoint S).h k ∈ Algebra.adjoin ℚ (Set.range (supCoord S D)) := by
  set B := Algebra.adjoin ℚ (Set.range (supCoord S D)) with hB
  set h := (genericPoint S).h with hh
  have hM := hD.span_eq
  have hU : ∀ j : ℕ, 0 < j → (coframeOf h D).coeff j ∈ B := by
    intro j hj
    rw [coframeOf_eq_uniPoly, uniPoly_coeff, ite_eq_right hj.ne', zero_add]
    refine Subalgebra.sum_mem _ fun t _ => ?_
    split_ifs
    · exact Algebra.subset_adjoin ⟨Sum.inl t, rfl⟩
    · exact Subalgebra.zero_mem _
  have hV : ∀ k, 0 < k → k < S.M →
      PowerSeries.coeff k (PowerSeries.mk h * (coframeOf h D : PowerSeries (GenField S))) ∈ B := by
    intro k hk0 hkM
    by_cases hk : k ∈ rowSet D
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
      have := coeff_rowPos_eq_zero h D _ (properMatrix_mulVec_coframeVecOf h D
        ((genericPoint S).properDet_ne_zero hD)) i
      rw [coframeOf_eq_uniPoly] at *
      rw [this]; exact Subalgebra.zero_mem _
    · exact Algebra.subset_adjoin ⟨Sum.inr ⟨k, hk0, by omega, hk⟩, rfl⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkM
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hh, (genericPoint S).h_zero]; exact Subalgebra.one_mem _
    · have h1 := hV k hk0 hkM
      rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr (show (k, 0).1 + (k, 0).2 = k by simp))] at h1
      simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_coframeOf_zero', mul_one] at h1
      have h2 : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0), h p.1 *
          (coframeOf h D).coeff p.2 ∈ B := by
        refine Subalgebra.sum_mem _ fun p hp => ?_
        have hp' := Finset.mem_erase.mp hp
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp'.2
        have hp2 : 0 < p.2 := by
          rcases Nat.eq_zero_or_pos p.2 with h0 | h0
          · exfalso; apply hp'.1; ext <;> simp <;> omega
          · exact h0
        exact Subalgebra.mul_mem _ (ih p.1 (by omega) (by omega)) (hU _ hp2)
      have h3 := Subalgebra.sub_mem _ h1 h2
      convert h3 using 1
      ring

theorem natCard_supCoord {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    Nat.card (Fin n ⊕ FreeRows D) = Nat.card (Set.Ioo 0 S.M) := by
  have hM := hD.span_eq
  have hsub : rowSet D ⊆ Finset.Ioo 0 S.M := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
    have := rowPos_pos D j
    have := rowPos_lt_span D j
    simp only [Finset.mem_Ioo]
    omega
  have e : FreeRows D ≃ ↥(Finset.Ioo 0 S.M \ rowSet D) :=
    Equiv.subtypeEquivRight (fun i => by simp only [Finset.mem_sdiff, Finset.mem_Ioo]; rw [hM]; tauto)
  have h1 : Nat.card (FreeRows D) = S.M - 1 - n := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_sdiff_of_subset hsub, Nat.card_Ioo, card_rowSet]
    omega
  have h2 : Nat.card (Set.Ioo 0 S.M) = S.M - 1 := by
    rw [← Finset.coe_Ioo, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Ioo]
    omega
  have hn : n ≤ S.M - 1 := by
    have := Finset.card_le_card hsub
    rw [card_rowSet, Nat.card_Ioo] at this
    omega
  haveI : Finite (FreeRows D) := Finite.of_equiv _ e.symm
  rw [Nat.card_sum, h1, h2, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
  omega

theorem finite_freeRows {D : BetaDiagram (n + 1)} : Finite (FreeRows D) :=
  Finite.of_injective (fun i : FreeRows D => (⟨i.1, i.2.2.1⟩ : Fin (span D)))
    (fun a b h => Subtype.ext (by simpa using h))

/-- The `M - 1` atlas coordinates at the generic point are algebraically independent. -/
theorem supCoord_independent {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    AlgebraicIndependent ℚ (supCoord S D) := by
  haveI : Finite (FreeRows D) := finite_freeRows
  haveI : Finite (Fin n ⊕ FreeRows D) := inferInstance
  have hgen : IsTranscendenceBasis ℚ (fun k : Set.Ioo 0 S.M => (genericPoint S).h k) := by
    refine ((genericPoint S).indep.isTranscendenceBasis_iff_isAlgebraic).mpr ?_
    exact isAlgebraic_adjoin_of_generators _ (fun i => by
      rw [← genLetters_eq_algebraMap]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hcard := hgen.cardinalMk_eq_trdeg
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (supCoord S D))) (GenField S) :=
    isAlgebraic_adjoin_of_generators _ (fun i => by
      rw [← genLetters_eq_algebraMap]
      exact letters_mem_adjoin S hD i i.2.2)
  have hle : Cardinal.mk (Fin n ⊕ FreeRows D) ≤ Algebra.trdeg ℚ (GenField S) := by
    rw [← hcard]
    haveI : Finite (Set.Ioo 0 S.M) := inferInstance
    obtain ⟨e⟩ := Finite.card_eq.mp (natCard_supCoord S hD)
    exact (Cardinal.mk_congr e).le
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ (supCoord S D) hle).1

theorem mem_flagY_iff {D : BetaDiagram (n + 1)} (hDn : D.col (Fin.last n) = 0) (x : ℕ) :
    x ∈ flagY D ↔ x = 0 ∨ x ∈ colSet D := by
  have h0 : ∀ i, 0 ≤ D.col i := fun i => hDn ▸ D.col_strictAnti.antitone (Fin.le_last i)
  have key : x ∈ flagY D ↔ (x : ℤ) ∈ Set.range D.col := by
    unfold flagY
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, -, hi⟩
      exact ⟨i, by have := h0 i; omega⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ _, by have := h0 i; omega⟩
  rw [key, mem_range_col D hDn]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by have : x = s := by exact_mod_cast h
                       rw [this]; exact hs)
  · rintro (h | h)
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr ⟨x, h, rfl⟩

theorem mem_flagX_iff {D : BetaDiagram (n + 1)} (hDn : D.col (Fin.last n) = 0) (x : ℕ) :
    x ∈ flagX D ↔ x = span D ∨ x ∈ rowSet D := by
  have h0 : ∀ i, 0 ≤ D.row i := fun i => by
    have := D.row_nonempty i
    have := D.col_strictAnti.antitone (Fin.le_last i)
    omega
  have key : x ∈ flagX D ↔ (x : ℤ) ∈ Set.range D.row := by
    unfold flagX
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, -, hi⟩
      exact ⟨i, by have := h0 i; omega⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ _, by have := h0 i; omega⟩
  rw [key, mem_range_row D hDn]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by have : x = s := by exact_mod_cast h
                       rw [this]; exact hs)
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨x, h, rfl⟩

theorem generic_U_ne_zero_iff {D : BetaDiagram (n + 1)} (hD : S.IsMember D) (s : ℕ) :
    ((genericPoint S).U D).coeff s ≠ 0 ↔ s ∈ flagY D := by
  rw [mem_flagY_iff hD.normalized]
  unfold Point.U
  by_cases hs : s = 0
  · subst hs
    simp [coeff_coframeOf_zero']
  · have hs' : 0 < s := Nat.pos_of_ne_zero hs
    by_cases hc : s ∈ colSet D
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
      rw [coframeOf_eq_uniPoly, uniPoly_coeff_apply _ _ (colPos_injective D) (colPos_pos D) j]
      exact iff_of_true ((supCoord_independent S hD).ne_zero (Sum.inl j))
        (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · have : (coframeOf (genericPoint S).h D).coeff s = 0 := by
        rw [coframeOf_eq_uniPoly]
        refine uniPoly_coeff_of_ne _ _ _ hs' fun j hj => hc ?_
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      rw [this]
      simp [hs, hc]

theorem generic_V_ne_zero_iff {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {i : ℕ}
    (hi : i ≤ S.M) : ((genericPoint S).V D).coeff i ≠ 0 ↔ i ∉ flagX D := by
  have hM := hD.span_eq
  rw [mem_flagX_iff hD.normalized, hM]
  have hV := (genericPoint S).coeff_V D hi
  rw [Polynomial.coeff_coe] at hV
  rw [hV]
  unfold Point.U
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [coframeOf_eq_uniPoly, coeff_series_mul_uniPoly]
    have : ∀ j : Fin n, letterOf (genericPoint S).h (((0 : ℕ) : ℤ) - colPos D j) = 0 :=
      fun j => letterOf_of_neg _ (by have := colPos_pos D j; omega)
    simp only [this, mul_zero, Finset.sum_const_zero, add_zero, (genericPoint S).h_zero]
    have h1 : (0 : ℕ) ≠ S.M := (M_pos S).ne
    have h2 : (0 : ℕ) ∉ rowSet D := fun h => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      have := rowPos_pos D j; omega
    simp [h1, h2]
  · rcases hi.lt_or_eq with hlt | rfl
    · by_cases hr : i ∈ rowSet D
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
        have := coeff_rowPos_eq_zero (genericPoint S).h D _ (properMatrix_mulVec_coframeVecOf
          (genericPoint S).h D ((genericPoint S).properDet_ne_zero hD)) j
        rw [coframeOf_eq_uniPoly] at *
        rw [this]
        simp [hr]
      · have hne : ¬ (i = S.M) := hlt.ne
        have := (supCoord_independent S hD).ne_zero (Sum.inr ⟨i, hi0, by omega, hr⟩)
        simp only [supCoord, Sum.elim_inr] at this
        exact iff_of_true this (by simp [hne, hr])
    · have := (genericPoint S).V_row_eq_zero hD 0
      have h0 : (D.row 0).toNat = S.M := by
        have := Coframe.row_zero_eq D hD.normalized
        omega
      rw [h0] at this
      unfold Point.V at this
      rw [PowerSeries.coeff_trunc, ite_eq_left (by omega)] at this
      unfold Point.U at this
      rw [this]
      simp

end Generic

namespace Point

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

theorem U_eq_map_generic {D : BetaDiagram (n + 1)} (hD : S.IsMember D) :
    p.U D = ((genericPoint S).U D).map p.embed := by
  rw [← (genericPoint S).U_map p.embed hD]
  exact ((genericPoint S).map p.embed).U_congr p (fun k hk => p.embed_low hk) hD |>.symm

/-- `U_D` is supported exactly on the column flags `Y_D`; in particular `[U_D]_0 = 1` and
`[U_D]_M = 0`.

**Differs from the paper's route.**  The paper reads the supports at the proper indices from
`sc:atlas-support` and obtains the free coefficients as independent from `sc:atlas-inverse` at
`h_0 = 1`.  Here the `M - 1` available coordinates at the generic point are shown to generate
`ℚ(h₁, …, h_{M-1})` and counted against its transcendence degree (`supCoord_independent`), so they
are independent and nonzero, and `Point.embed` transports the result to every point.  The coherent
atlas lemmas, which live over the field of all letters, do not specialize to `h_0 = 1`
directly. -/
theorem U_coeff_ne_zero_iff {D : BetaDiagram (n + 1)} (hD : S.IsMember D) (s : ℕ) :
    (p.U D).coeff s ≠ 0 ↔ s ∈ flagY D := by
  rw [p.U_eq_map_generic hD, Polynomial.coeff_map, Ne, map_eq_zero_iff _ p.embed.injective]
  exact generic_U_ne_zero_iff S hD s

theorem V_coeff_eq_map_generic {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {i : ℕ}
    (hi : i ≤ S.M) : (p.V D).coeff i = p.embed (((genericPoint S).V D).coeff i) := by
  have h1 := p.coeff_V D hi
  have h2 := (genericPoint S).coeff_V D hi
  rw [Polynomial.coeff_coe] at h1 h2
  have e : PowerSeries.map p.embed (PowerSeries.mk (genericPoint S).h *
      ((genericPoint S).U D : PowerSeries (GenField S))) =
      PowerSeries.mk (fun k => p.embed ((genericPoint S).h k)) * (p.U D : PowerSeries E) := by
    rw [_root_.map_mul (PowerSeries.map p.embed), ← Polynomial.polynomial_map_coe,
      ← p.U_eq_map_generic hD]
    congr 1
  rw [h1, h2, ← PowerSeries.coeff_map, e]
  apply coeff_mul_congr
  intro k hk
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact (p.embed_letter (by omega)).symm

/-- `V_D` is supported exactly on `I ∖ X_D` (and vanishes above `M`).

**Differs from the paper's route.**  The paper reads the supports at the proper indices from
`sc:atlas-support` and obtains the free coefficients as independent from `sc:atlas-inverse` at
`h_0 = 1`.  Here the `M - 1` available coordinates at the generic point are shown to generate
`ℚ(h₁, …, h_{M-1})` and counted against its transcendence degree (`supCoord_independent`), so they
are independent and nonzero, and `Point.embed` transports the result to every point.  The coherent
atlas lemmas, which live over the field of all letters, do not specialize to `h_0 = 1`
directly. -/
theorem V_coeff_ne_zero_iff {D : BetaDiagram (n + 1)} (hD : S.IsMember D) {i : ℕ} :
    (p.V D).coeff i ≠ 0 ↔ i ≤ S.M ∧ i ∉ flagX D := by
  by_cases hi : i ≤ S.M
  · rw [p.V_coeff_eq_map_generic hD hi, Ne, map_eq_zero_iff _ p.embed.injective]
    exact (generic_V_ne_zero_iff S hD hi).trans (and_iff_right hi).symm
  · have : (p.V D).coeff i = 0 := by
      unfold Point.V
      rw [PowerSeries.coeff_trunc, ite_eq_right_iff.mpr (fun h => by omega)]
    simp [this, hi]

end Point

end SkewCoframeRigidity.Exchange
