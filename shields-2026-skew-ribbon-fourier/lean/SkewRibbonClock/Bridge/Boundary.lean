/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Bridge/Boundary.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonAYB.MatrixRibbon

/-!
# The boundary series as the solution of a triangular system

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:boundary`
(`lem:boundary-product`, `eq:boundary-product`).

For a cut set `S ⊆ {1, …, N-1}` and a series `η` with constant term one, a series `R` is a
boundary solution (`IsBoundary N η S R`) when `R_0 = 1`, `R_i = 0` at every noncut `0 < i ≤ N`,
and `[z^k] (η R) = 0` at every cut `k ∈ S`.  Such an `R` is unique modulo `z^{N+1}`
(`IsBoundary.coeff_eq`), and the copied boundary vector `Rvec h U` is one for `η = ∑ h_j z^j`
and `S` the set of positions of the cut list `U` (`Rvec_isBoundary`).  Ring homomorphisms
preserve the notion (`IsBoundary.map`), and `serMul` is the coefficient of the product of the
series `ser` (`serMul_apply`).  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonClock

open SkewRibbonAYB SkewRibbonCoarsenings Finset

section Series

variable {K : Type*} [CommRing K]

/-- The coefficient column of a series modulo `z^{N+1}` as a power series. -/
noncomputable def ser {N : ℕ} (v : Fin (N + 1) → K) : PowerSeries K := PowerSeries.mk (serExt v)

theorem coeff_ser {N : ℕ} (v : Fin (N + 1) → K) (i : Fin (N + 1)) :
    PowerSeries.coeff (i : ℕ) (ser v) = v i := by
  simp [ser]

/-- The coefficient of a product depends only on the coefficients up to that degree. -/
theorem coeff_mul_congr {f f' g g' : PowerSeries K} (k : ℕ)
    (hf : ∀ j ≤ k, PowerSeries.coeff j f = PowerSeries.coeff j f')
    (hg : ∀ j ≤ k, PowerSeries.coeff j g = PowerSeries.coeff j g') :
    PowerSeries.coeff k (f * g) = PowerSeries.coeff k (f' * g') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

/-- The product of coefficient columns is the product of the series. -/
theorem serMul_apply {N : ℕ} (u v : Fin (N + 1) → K) (i : Fin (N + 1)) :
    serMul u v i = PowerSeries.coeff (i : ℕ) (ser u * ser v) := by
  rw [PowerSeries.coeff_mul]
  simp only [ser, PowerSeries.coeff_mk]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => serExt u b * serExt v a) i]
  unfold serMul
  simp only [Matrix.mulVec, dotProduct]
  have h1 : ∀ j : Fin (N + 1), mulMat u i j * v j =
      (fun m : ℕ => if m ≤ i then serExt u (i - m) * serExt v m else 0) j := by
    intro j
    simp only [mulMat_apply, serExt_fin]
    split_ifs with hj
    · rw [serExt_of_lt u (by omega)]
    · simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range
    (fun m : ℕ => if m ≤ i then serExt u (i - m) * serExt v m else 0) (N + 1)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  have := i.isLt
  omega

/-- A boundary solution for the cut set `S` and the series `η`: `R_0 = 1`, `R_i = 0` at the
noncuts `0 < i ≤ N`, and `[z^k] (η R) = 0` at the cuts `k ∈ S`. -/
structure IsBoundary (N : ℕ) (η : PowerSeries K) (S : Finset ℕ) (R : PowerSeries K) : Prop where
  zero : PowerSeries.coeff 0 R = 1
  proper : ∀ i, 0 < i → i ≤ N → i ∉ S → PowerSeries.coeff i R = 0
  cut : ∀ k ∈ S, PowerSeries.coeff k (η * R) = 0

/-- Splitting off the term of `η` at degree zero in a coefficient of a product. -/
theorem coeff_mul_eq_add {η T : PowerSeries K} (hη : PowerSeries.constantCoeff η = 1) (i : ℕ) :
    PowerSeries.coeff i (η * T) = PowerSeries.coeff i T +
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).erase (0, i),
        PowerSeries.coeff p.1 η * PowerSeries.coeff p.2 T := by
  rw [PowerSeries.coeff_mul,
    ← Finset.add_sum_erase _ _ (show (0, i) ∈ Finset.HasAntidiagonal.antidiagonal i by simp)]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hη]

/-- Uniqueness of the boundary solution modulo `z^{N+1}`: the system is triangular with unit
diagonal. -/
theorem IsBoundary.coeff_eq {N : ℕ} {η : PowerSeries K} {S : Finset ℕ} {R R' : PowerSeries K}
    (hη : PowerSeries.constantCoeff η = 1) (hR : IsBoundary N η S R) (hR' : IsBoundary N η S R') :
    ∀ i ≤ N, PowerSeries.coeff i R = PowerSeries.coeff i R' := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hR.zero, hR'.zero]
    · by_cases hiS : i ∈ S
      · have e1 := hR.cut i hiS
        have e2 := hR'.cut i hiS
        rw [coeff_mul_eq_add hη] at e1 e2
        have hsum : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).erase (0, i),
              PowerSeries.coeff p.1 η * PowerSeries.coeff p.2 R =
            ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).erase (0, i),
              PowerSeries.coeff p.1 η * PowerSeries.coeff p.2 R' := by
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
          have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
          have hlt : p.2 < i := by
            by_contra hge
            apply hne
            ext <;> simp <;> omega
          rw [ih p.2 hlt (by omega)]
        linear_combination e1 - e2 - hsum
      · rw [hR.proper i hpos hi hiS, hR'.proper i hpos hi hiS]

/-- Ring homomorphisms carry boundary solutions to boundary solutions. -/
theorem IsBoundary.map {K' : Type*} [CommRing K'] (f : K →+* K') {N : ℕ} {η : PowerSeries K}
    {S : Finset ℕ} {R : PowerSeries K} (h : IsBoundary N η S R) :
    IsBoundary N (PowerSeries.map f η) S (PowerSeries.map f R) where
  zero := by rw [PowerSeries.coeff_map, h.zero, map_one]
  proper := fun i h0 hi hS => by
    rw [PowerSeries.coeff_map, h.proper i h0 hi hS, map_zero]
  cut := fun k hk => by
    rw [← map_mul, PowerSeries.coeff_map, h.cut k hk, map_zero]

end Series

section Cuts

variable {N : ℕ}

/-- The positions of a cut list, as a set of natural numbers. -/
noncomputable def cutSetOf (U : CutList N) : Finset ℕ :=
  Finset.univ.image fun a => ((U.pos a : Fin (N + 1)) : ℕ)

theorem mem_cutSetOf {U : CutList N} {x : ℕ} :
    x ∈ cutSetOf U ↔ ∃ a, ((U.pos a : Fin (N + 1)) : ℕ) = x := by
  simp [cutSetOf]

theorem isCutSet_cutSetOf (U : CutList N) : IsCutSet N (cutSetOf U) := by
  intro x hx
  obtain ⟨a, rfl⟩ := mem_cutSetOf.mp hx
  exact Finset.mem_Ioo.mpr ⟨U.pos_pos a, U.pos_lt a⟩

theorem cutSetOf_ofFinset {S : Finset ℕ} (hS : IsCutSet N S) :
    cutSetOf (CutList.ofFinset N S hS) = S := by
  ext x
  rw [mem_cutSetOf]
  constructor
  · rintro ⟨a, rfl⟩
    exact CutList.mem_ofFinset hS a
  · intro hx
    have : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha⟩

theorem cutSetOf_rev (U : CutList N) : cutSetOf U.rev = revCuts N (cutSetOf U) := by
  ext x
  rw [mem_cutSetOf, revCuts, Finset.mem_image]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨((U.pos a.rev : Fin (N + 1)) : ℕ), mem_cutSetOf.mpr ⟨_, rfl⟩, ?_⟩
    simp
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := mem_cutSetOf.mp hy
    refine ⟨a.rev, ?_⟩
    simp

end Cuts

section Rvec

variable {K : Type*} [CommRing K] {N : ℕ}

/-- `(M_h R_U)` vanishes at every cut position. -/
theorem hMat_mulVec_Rvec_cut (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) (a : Fin U.size) :
    (hMat (N := N) h *ᵥ Rvec h U) (U.pos a) = 0 := by
  have hP := Pmat_mulVec_hMat_Rvec h h0 U
  generalize hMat (N := N) h *ᵥ Rvec h U = w at hP ⊢
  have hEE : (restrict U.emb : Matrix (Fin U.size) (Fin (N + 1)) K) *
      (restrict U.emb : Matrix (Fin U.size) (Fin (N + 1)) K).transpose = 1 := by
    have := restrict_mul_mul_transpose (K := K) U.emb (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    rw [Matrix.mul_one, Matrix.submatrix_one _ U.emb.injective] at this
    exact this
  have h1 : Pmat h U *ᵥ w = -((restrict U.emb : Matrix (Fin U.size) (Fin (N + 1)) K).transpose *ᵥ
      (Kinv h U *ᵥ (restrict U.emb *ᵥ w))) := by
    unfold Pmat properInverse
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h2 : Kinv h U *ᵥ (restrict U.emb *ᵥ w) = 0 := by
    have h4 : (restrict U.emb : Matrix (Fin U.size) (Fin (N + 1)) K) *ᵥ (Pmat h U *ᵥ w) =
        -(Kinv h U *ᵥ (restrict U.emb *ᵥ w)) := by
      rw [h1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hEE, Matrix.one_mulVec]
    rw [hP, Matrix.mulVec_zero] at h4
    exact neg_eq_zero.mp h4.symm
  have h3 : restrict U.emb *ᵥ w = 0 := by
    have h5 : Kmat h U *ᵥ (Kinv h U *ᵥ (restrict U.emb *ᵥ w)) = restrict U.emb *ᵥ w := by
      rw [Matrix.mulVec_mulVec, Kmat_mul_Kinv h h0 U, Matrix.one_mulVec]
    rw [← h5, h2, Matrix.mulVec_zero]
  have := congrFun h3 a
  rwa [restrict_mulVec] at this

/-- The boundary vector `R_U` is the boundary solution for the cut set of `U`. -/
theorem Rvec_isBoundary (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) :
    IsBoundary N (PowerSeries.mk h) (cutSetOf U) (ser (Rvec h U)) where
  zero := by
    rw [show (0 : ℕ) = ((0 : Fin (N + 1)) : ℕ) from rfl, coeff_ser, Rvec_zero]
  proper := by
    intro i hi hiN hiS
    have hlt : i < N + 1 := by omega
    have := coeff_ser (Rvec h U) ⟨i, hlt⟩
    simp only at this
    rw [this]
    unfold Rvec
    have hne : (⟨i, hlt⟩ : Fin (N + 1)) ≠ 0 := by
      intro h'; have := congrArg Fin.val h'; simp at this; omega
    have hP : ∀ j, Pmat h U ⟨i, hlt⟩ j = 0 := fun j =>
      Pmat_left_zero h U (fun a ha => hiS (mem_cutSetOf.mpr ⟨a, by rw [ha]⟩)) j
    simp [unitVec, hne, Matrix.mulVec, dotProduct, hP]
  cut := by
    intro k hk
    obtain ⟨a, rfl⟩ := mem_cutSetOf.mp hk
    have hk' : ((U.pos a : Fin (N + 1)) : ℕ) < N := U.pos_lt a
    have e1 : PowerSeries.coeff ((U.pos a : Fin (N + 1)) : ℕ) (PowerSeries.mk h * ser (Rvec h U)) =
        PowerSeries.coeff ((U.pos a : Fin (N + 1)) : ℕ)
          (ser (N := N) (hVec h) * ser (Rvec h U)) := by
      refine coeff_mul_congr _ (fun j hj => ?_) (fun j _ => rfl)
      have hjN : j < N := by omega
      simp [ser, serExt, hVec, hjN, show j < N + 1 by omega]
    rw [e1, ← serMul_apply]
    exact hMat_mulVec_Rvec_cut h h0 U a

end Rvec

end SkewRibbonClock
