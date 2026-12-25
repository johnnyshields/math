/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Cut.lean (cited clock)
import SkewRestorationClock.Domino.Equivariant

/-!
# A cut after position `p` splits the padded inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:strip`: "the strip has a cut after each band").

Let `M` be lower triangular and `L` a padded inverse of `M[I, C]`.  The square has a *cut after `p`*
when `I` and `C` have the same number of seats in `[0, p]`.  Then `M[I,C]` is block lower
triangular, and `L` has no entry `(c, i)` with `c ≤ p < i` (`padded_inverse_cut`).  For a strip
projection this makes row `p` free of the entries `(p, k + p)`, `k ≥ 1`
(`stripEquivariant_of_cut`), which is `StripEquivariant`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ}

/-- **The cut lemma.**  If `M` is lower triangular, `L` is a padded inverse of `M[I, C]`, and
`I`, `C` have the same number of seats in `[0, p]`, then `L c i = 0` for `c ≤ p < i`. -/
theorem padded_inverse_cut {M L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse M L C I) {p : ℕ}
    (hM : ∀ i c : Fin (m + 1), (i : ℕ) < c → M i c = 0)
    (hcut : (I.filter fun i : Fin (m + 1) => (i : ℕ) ≤ p).card =
      (C.filter fun c : Fin (m + 1) => (c : ℕ) ≤ p).card)
    {c b : Fin (m + 1)} (hc : c ∈ C) (hcp : (c : ℕ) ≤ p) (hb : b ∈ I) (hbp : p < (b : ℕ)) :
    L c b = 0 := by
  classical
  set A := I.filter fun i : Fin (m + 1) => (i : ℕ) ≤ p with hA
  set A' := C.filter fun c : Fin (m + 1) => (c : ℕ) ≤ p with hA'
  -- rows of the selected square are independent
  have indep : ∀ a : Fin (m + 1) → K, (∀ i, i ∉ I → a i = 0) →
      (∀ c ∈ C, ∑ i ∈ I, a i * M i c = 0) → ∀ i, a i = 0 := by
    intro a ha hsum i0
    by_cases hi0 : i0 ∈ I
    · have h1 : a i0 = ∑ i ∈ I, a i * (∑ c ∈ C, M i c * L c i0) := by
        rw [Finset.sum_eq_single i0]
        · rw [hL.right i0 hi0 i0 hi0, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
        · intro i hi hne
          rw [hL.right i hi i0 hi0, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
        · intro h; exact absurd hi0 h
      rw [h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c hc => ?_
      have : ∑ i ∈ I, a i * (M i c * L c i0) = (∑ i ∈ I, a i * M i c) * L c i0 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hsum c hc, zero_mul]
    · exact ha i0 hi0
  -- the square block `A × A'` is invertible
  have hcard : Fintype.card A = Fintype.card A' := by
    simpa [Fintype.card_coe] using hcut
  let e : A ≃ A' := Fintype.equivOfCardEq hcard
  let S2 : Matrix A A K := fun i j => M i.1 (e j).1
  have hS2 : IsUnit S2 := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
    intro g hg i
    let a : Fin (m + 1) → K := fun x => if h : x ∈ A then g ⟨x, h⟩ else 0
    have haI : ∀ x, x ∉ I → a x = 0 := by
      intro x hx
      have : x ∉ A := fun h => hx (Finset.mem_filter.mp h).1
      simp [a, this]
    have hasum : ∀ c ∈ C, ∑ x ∈ I, a x * M x c = 0 := by
      intro c hc
      have hAI : ∀ x ∈ I, x ∉ A → a x * M x c = 0 := by
        intro x _ hx; simp [a, hx]
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin (m + 1) => (i : ℕ) ≤ p) I)
        (fun x hx hxA => hAI x hx hxA)]
      by_cases hcp' : (c : ℕ) ≤ p
      · have hcA' : c ∈ A' := Finset.mem_filter.mpr ⟨hc, hcp'⟩
        have := congrFun hg (e.symm ⟨c, hcA'⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        rw [← Finset.sum_coe_sort A (fun x => a x * M x c)]
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this
        simp [a, S2, x.2, Matrix.row]
      · refine Finset.sum_eq_zero fun x hx => ?_
        have hxp : (x : ℕ) ≤ p := (Finset.mem_filter.mp hx).2
        rw [hM x c (by omega), mul_zero]
    have h0 := indep a haI hasum i.1
    simpa [a, i.2] using h0
  -- the vector `c ↦ L c b` on `A'` lies in the kernel of `S2`
  let v : A → K := fun j => L (e j).1 b
  have hv : S2 *ᵥ v = 0 := by
    ext i
    have hib : i.1 ≠ b := by
      intro h
      have := (Finset.mem_filter.mp i.2).2
      rw [h] at this; omega
    have h1 := hL.right i.1 (Finset.mem_filter.mp i.2).1 b hb
    rw [ite_eq_right_iff.mpr (fun h => absurd h hib)] at h1
    have h2 : ∑ c ∈ C, M i.1 c * L c b = ∑ c ∈ A', M i.1 c * L c b := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c hcC hcA => ?_
      have : ¬ (c : ℕ) ≤ p := fun h => hcA (Finset.mem_filter.mpr ⟨hcC, h⟩)
      rw [hM i.1 c (by have := (Finset.mem_filter.mp i.2).2; omega), zero_mul]
    rw [h2, ← Finset.sum_coe_sort A' (fun c => M i.1 c * L c b)] at h1
    rw [Pi.zero_apply, ← h1, Matrix.mulVec, dotProduct]
    exact Fintype.sum_equiv e _ _ (fun j => rfl)
  have hv0 : v = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hS2) (hv.trans (by simp))
  have := congrFun hv0 (e.symm ⟨c, Finset.mem_filter.mpr ⟨hc, hcp⟩⟩)
  simpa [v] using this

/-- **`StripEquivariant` from a cut after `p`.**  For a strip whose square has the same number of
row and column seats in `[0, p]` and `0 ∉ C`, row `p` of the projection `P = M_{1/U} L M_V` has no
entries `(p, k + p)`, `k ≥ 1`, and row `0` vanishes, so the projection is translation
equivariant. -/
theorem stripEquivariant_of_cut {p : ℕ} (hpm : p ≤ m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hcut : (I.filter fun i : Fin (m + 1) => (i : ℕ) ≤ p).card =
      (C.filter fun c : Fin (m + 1) => (c : ℕ) ≤ p).card) (U : K⟦X⟧) :
    StripEquivariant m p hpm (projOpOf L H U) := by
  refine stripEquivariant_of_fst hpm hL h0 U fun k hk hkp => ?_
  have hM : ∀ i c : Fin (m + 1), (i : ℕ) < c → mulMat m H i c = 0 := by
    intro i c h
    rw [mulMat_apply]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  unfold projOpOf
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : k + p ≤ (j : ℕ)
  · have : ((mulMat m U⁻¹ * L) ⟨p, by omega⟩ j) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : (c : ℕ) ≤ p
      · have hLc : L c j = 0 := by
          by_cases hcC : c ∈ C
          · by_cases hjI : j ∈ I
            · exact padded_inverse_cut hL hM hcut hcC hc hjI (by omega)
            · exact hL.col_eq_zero c j hjI
          · exact hL.row_eq_zero c hcC j
        rw [hLc, mul_zero]
      · rw [mulMat_apply]
        rw [ite_eq_right_iff.mpr fun h' => absurd h' (by simp only; omega), zero_mul]
    rw [this, zero_mul]
  · rw [mulMat_apply, ite_eq_right_iff.mpr fun h' => absurd h' hj]
    simp

end SkewRestorationClock.Domino
