/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionNestedUnit.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.FreeActionNested
import SkewRestorationClock.Operators.HeadBlocks

/-!
# The units of two boards with nested selections differ by the terminal value

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`, terminal head "by the vanishing correction and fixed monic").

Let `L_c` be the padded inverse (of size `S + 1`) of the board of a terminal outer `A` and `L_s` that
of a longer strip (size `m + 1`) with the cut after degree `S`, such that the selection of the strip
below `S` is the selection of `A` plus one row `r = S` and one column `cs`.
`nested_unit_diff`: for `k ≤ S`
`[z^k] U_s - [z^k] U_c = - χ_c · (L_s)_{k r}`, `χ_c = [z^S] (g U_c)` the terminal value of the board of
`A`.  So the two units agree modulo the prime exactly when `χ_c` is small there.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators Finset PowerSeries Matrix

variable {K : Type*} [Field K]

/-- The extension of a matrix of size `S + 1` by zero to size `m + 1`. -/
def extM {S m : ℕ} (hS : S ≤ m) (L : Matrix (Fin (S + 1)) (Fin (S + 1)) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  fun a b => if h : a.val ≤ S ∧ b.val ≤ S then L ⟨a, by omega⟩ ⟨b, by omega⟩ else 0

/-- The truncation of a matrix to the indices `≤ S`. -/
def truncM {m : ℕ} (S : ℕ) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  fun a b => if a.val ≤ S ∧ b.val ≤ S then L a b else 0

/-- The embedding of the indices `≤ S`. -/
def castE {S m : ℕ} (hS : S ≤ m) : Fin (S + 1) ↪ Fin (m + 1) := Fin.castLEEmb (by omega)

theorem castE_val {S m : ℕ} (hS : S ≤ m) (i : Fin (S + 1)) : (castE hS i : ℕ) = i := rfl

theorem mulMat_ext {S m : ℕ} (hS : S ≤ m) (g : K⟦X⟧) (i j : Fin (S + 1)) :
    mulMat m g (castE hS i) (castE hS j) = mulMat S g i j := by
  simp only [mulMat, Matrix.of_apply, castE_val]
  rfl

/-- **A padded inverse of size `S + 1` extends by zero.** -/
theorem extM_padded {S m : ℕ} (hS : S ≤ m) {g : K⟦X⟧}
    {L : Matrix (Fin (S + 1)) (Fin (S + 1)) K} {C I : Finset (Fin (S + 1))}
    (hL : IsPaddedInverse (mulMat S g) L C I) :
    IsPaddedInverse (mulMat m g) (extM hS L) (C.map (castE hS)) (I.map (castE hS)) := by
  have hext : ∀ i j : Fin (S + 1), extM hS L (castE hS i) (castE hS j) = L i j := by
    intro i j
    have hh : (i : ℕ) ≤ S ∧ (j : ℕ) ≤ S := ⟨Nat.lt_succ_iff.1 i.2, Nat.lt_succ_iff.1 j.2⟩
    simp [extM, castE_val, hh]
  refine ⟨fun c hc i => ?_, fun c i hi => ?_, fun c hc c' hc' => ?_, fun i hi i' hi' => ?_⟩
  · unfold extM
    split_ifs with h
    · have : (⟨c, by omega⟩ : Fin (S + 1)) ∉ C := fun h' =>
        hc (Finset.mem_map.2 ⟨_, h', Fin.ext rfl⟩)
      exact hL.row_eq_zero _ this _
    · rfl
  · unfold extM
    split_ifs with h
    · have : (⟨i, by omega⟩ : Fin (S + 1)) ∉ I := fun h' =>
        hi (Finset.mem_map.2 ⟨_, h', Fin.ext rfl⟩)
      exact hL.col_eq_zero _ _ this
    · rfl
  · obtain ⟨c0, hc0, rfl⟩ := Finset.mem_map.1 hc
    obtain ⟨c1, hc1, rfl⟩ := Finset.mem_map.1 hc'
    rw [Finset.sum_map]
    have := hL.left c0 hc0 c1 hc1
    simp only [hext, mulMat_ext]
    rw [this]
    simp [(castE hS).injective.eq_iff]
  · obtain ⟨i0, hi0, rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_map.1 hi'
    rw [Finset.sum_map]
    have := hL.right i0 hi0 i1 hi1
    simp only [hext, mulMat_ext]
    rw [this]
    simp [(castE hS).injective.eq_iff]

/-- **A padded inverse with the cut after `S` truncates to a padded inverse of the selection below
`S`.** -/
theorem truncM_padded {m : ℕ} (S : ℕ) {g : K⟦X⟧} {Ls : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {Cs Is : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m g) Ls Cs Is)
    (hcut : IsCut Ls (S + 1)) :
    IsPaddedInverse (mulMat m g) (truncM S Ls) (Cs.filter fun c => c.val ≤ S)
      (Is.filter fun i => i.val ≤ S) := by
  have hz : ∀ a b : Fin (m + 1), a.val ≤ S → S < b.val → Ls a b = 0 := by
    intro a b ha hb
    have := hcut a b (by omega) (by omega)
    rwa [ext_fin] at this
  refine ⟨fun c hc i => ?_, fun c i hi => ?_, fun c hc c' hc' => ?_, fun i hi i' hi' => ?_⟩
  · unfold truncM
    split_ifs with h
    · exact hL.row_eq_zero c (fun h' => hc (Finset.mem_filter.2 ⟨h', h.1⟩)) i
    · rfl
  · unfold truncM
    split_ifs with h
    · exact hL.col_eq_zero c i (fun h' => hi (Finset.mem_filter.2 ⟨h', h.2⟩))
    · rfl
  · have hc1 := Finset.mem_filter.1 hc
    have hc1' := Finset.mem_filter.1 hc'
    have h0 := hL.left c hc1.1 c' hc1'.1
    rw [← Finset.sum_filter_add_sum_filter_not Is (fun i => i.val ≤ S)] at h0
    have h1 : ∑ i ∈ Is.filter (fun i => ¬ i.val ≤ S), Ls c i * mulMat m g i c' = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hz c i hc1.2 (by have := (Finset.mem_filter.1 hi).2; omega), zero_mul]
    rw [h1, add_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 := Finset.mem_filter.1 hi
    simp only [truncM, if_pos (And.intro hc1.2 hi1.2)]
  · have hi1 := Finset.mem_filter.1 hi
    have hi1' := Finset.mem_filter.1 hi'
    have h0 := hL.right i hi1.1 i' hi1'.1
    rw [← Finset.sum_filter_add_sum_filter_not Cs (fun c => c.val ≤ S)] at h0
    have h1 : ∑ c ∈ Cs.filter (fun c => ¬ c.val ≤ S), mulMat m g i c * Ls c i' = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have : mulMat m g i c = 0 := by
          simp only [mulMat, Matrix.of_apply]
          rw [if_neg]
          have := (Finset.mem_filter.1 hc).2
          omega
        rw [this, zero_mul]
    rw [h1, add_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc1 := Finset.mem_filter.1 hc
    simp only [truncM, if_pos (And.intro hc1.2 hi1'.2)]

theorem sum_ext {S m : ℕ} (hS : S ≤ m) (F : Fin (m + 1) → K) (hF : ∀ j : Fin (m + 1), S < j.val → F j = 0) :
    ∑ j, F j = ∑ i : Fin (S + 1), F (castE hS i) := by
  rw [← Finset.sum_map Finset.univ (castE hS) F]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply hF
  by_contra h
  exact hj (Finset.mem_map.2 ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem coeff_unitU_vec {n : ℕ} (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (g : K⟦X⟧)
    (k : Fin (n + 1)) :
    coeff (k : ℕ) (unitU n L g) = (if (k : ℕ) = 0 then 1 else 0) - ∑ i, L k i * coeff (i : ℕ) g := by
  simp [unitU, coeff_ofVec_fin, coeff_one, Matrix.mulVec, dotProduct, coeffVec]

theorem extM_castE {S m : ℕ} (hS : S ≤ m) (L : Matrix (Fin (S + 1)) (Fin (S + 1)) K)
    (i j : Fin (S + 1)) : extM hS L (castE hS i) (castE hS j) = L i j := by
  have hh : (i : ℕ) ≤ S ∧ (j : ℕ) ≤ S := ⟨Nat.lt_succ_iff.1 i.2, Nat.lt_succ_iff.1 j.2⟩
  simp [extM, castE_val, hh]

theorem extM_zero_row {S m : ℕ} (hS : S ≤ m) (L : Matrix (Fin (S + 1)) (Fin (S + 1)) K)
    (j i : Fin (m + 1)) (h : S < j.val) : extM hS L j i = 0 := by
  unfold extM
  rw [dif_neg]
  omega

theorem extM_zero_col {S m : ℕ} (hS : S ≤ m) (L : Matrix (Fin (S + 1)) (Fin (S + 1)) K)
    (j i : Fin (m + 1)) (h : S < i.val) : extM hS L j i = 0 := by
  unfold extM
  rw [dif_neg]
  omega

/-- The product of the extension with the coefficient vector. -/
theorem extM_mulVec {S m : ℕ} (hS : S ≤ m) (L : Matrix (Fin (S + 1)) (Fin (S + 1)) K) (g : K⟦X⟧)
    (k : Fin (S + 1)) :
    (extM hS L *ᵥ coeffVec m g) (castE hS k) = (L *ᵥ coeffVec S g) k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_ext hS (fun j => extM hS L (castE hS k) j * coeffVec m g j)
    (fun j hj => by rw [extM_zero_col hS L _ _ hj, zero_mul])]
  exact Finset.sum_congr rfl fun i _ => by rw [extM_castE]; rfl

theorem extM_mulVec_zero {S m : ℕ} (hS : S ≤ m) (L : Matrix (Fin (S + 1)) (Fin (S + 1)) K)
    (g : K⟦X⟧) (j : Fin (m + 1)) (h : S < j.val) : (extM hS L *ᵥ coeffVec m g) j = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [extM_zero_row hS L _ _ h, zero_mul]

/-- The units of a matrix and of its truncation agree below `S` when the matrix has the cut after
`S`. -/
theorem coeff_unitU_trunc {m S : ℕ} {g : K⟦X⟧} {Ls : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hcut : IsCut Ls (S + 1)) (k : Fin (m + 1)) (hk : k.val ≤ S) :
    coeff (k : ℕ) (unitU m Ls g) = coeff (k : ℕ) (unitU m (truncM S Ls) g) := by
  rw [coeff_unitU_vec, coeff_unitU_vec]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ≤ S
  · simp [truncM, hk, hi]
  · have : Ls k i = 0 := by
      have := hcut k i (by omega) (by omega)
      rwa [ext_fin] at this
    simp [truncM, this]

/-- **The units of two boards with nested selections differ by the terminal value.** -/
theorem nested_unit_diff {m S : ℕ} (hS : S ≤ m) {g : K⟦X⟧}
    {Lc : Matrix (Fin (S + 1)) (Fin (S + 1)) K} {Cc Ic : Finset (Fin (S + 1))}
    (hLc : IsPaddedInverse (mulMat S g) Lc Cc Ic)
    {Ls : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {Cs Is : Finset (Fin (m + 1))}
    (hLs : IsPaddedInverse (mulMat m g) Ls Cs Is) (hcut : IsCut Ls (S + 1))
    {cs r : Fin (m + 1)} (hcs : cs ∉ Cc.map (castE hS)) (hr : r ∉ Ic.map (castE hS))
    (hrS : r.val = S)
    (hC : Cs.filter (fun c => c.val ≤ S) = insert cs (Cc.map (castE hS)))
    (hI : Is.filter (fun i => i.val ≤ S) = insert r (Ic.map (castE hS)))
    (k : Fin (m + 1)) (hk : k.val ≤ S) :
    coeff (k : ℕ) (unitU m Ls g) - coeff (k : ℕ) (unitU S Lc g) =
      -(coeff S (valueV S Lc g) * Ls k r) := by
  have hLe := extM_padded hS hLc
  have hLt := truncM_padded S hLs hcut
  rw [hC, hI] at hLt
  have hA := nested_padded_inverse hcs hr hLe hLt
  have hkS : k.val < S + 1 := by omega
  set Le := extM hS Lc with hLedef
  set Lt := truncM S Ls with hLtdef
  set k0 : Fin (S + 1) := ⟨k, hkS⟩ with hk0
  have hkk : castE hS k0 = k := Fin.ext rfl
  have hrr : castE hS ⟨S, Nat.lt_succ_self S⟩ = r := Fin.ext (by simp [castE_val, hrS])
  -- the three coefficient identities
  have e1 : coeff (k : ℕ) (unitU m Ls g) = coeff (k : ℕ) (unitU m Lt g) := by
    rw [coeff_unitU_vec, coeff_unitU_vec]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ S
    · simp [hLtdef, truncM, hk, hi]
    · have : Ls k i = 0 := by
        have := hcut k i (by omega) (by omega)
        rwa [ext_fin] at this
      simp [hLtdef, truncM, this]
  have e2 : coeff (k : ℕ) (unitU m Le g) = coeff (k : ℕ) (unitU S Lc g) := by
    have h0 := coeff_unitU_vec Le g k
    have h1 := coeff_unitU_vec Lc g k0
    rw [h0]
    have : ∑ i, Le k i * coeff (i : ℕ) g = ∑ i, Lc k0 i * coeff (i : ℕ) g := by
      rw [sum_ext hS (fun j => Le k j * coeff (j : ℕ) g)
        (fun j hj => by rw [hLedef, extM_zero_col hS Lc _ _ hj, zero_mul])]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hkk, hLedef, extM_castE]
      rfl
    rw [this]
    exact h1.symm
  have e3 : ∑ i, Lt k i * coeff (i : ℕ) g = ∑ i, Le k i * coeff (i : ℕ) g +
      Lt k r * ∑ i, wRow (mulMat m g) Le (Cc.map (castE hS)) r i * coeff (i : ℕ) g := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA k i]; ring
  have e4 : ∑ i, wRow (mulMat m g) Le (Cc.map (castE hS)) r i * coeff (i : ℕ) g =
      coeff S (valueV S Lc g) := by
    have hv : coeffVec S (valueV S Lc g) =
        coeffVec S g - mulMat S g *ᵥ (Lc *ᵥ coeffVec S g) := by
      have h1 : coeffVec S (valueV S Lc g) = mulMat S g *ᵥ coeffVec S (unitU S Lc g) := by
        rw [mulMat_mulVec]; rfl
      rw [h1]
      have h2 : coeffVec S (unitU S Lc g) = coeffVec S 1 - (Lc *ᵥ coeffVec S g) := by
        ext j; simp [unitU, coeff_ofVec_fin]
      rw [h2, Matrix.mulVec_sub, mulMat_mulVec, mul_one]
    have hS' := congrFun hv ⟨S, Nat.lt_succ_self S⟩
    simp only [coeffVec, Pi.sub_apply] at hS'
    rw [hS']
    -- the left side
    have hw1 : ∑ i, wRow (mulMat m g) Le (Cc.map (castE hS)) r i * coeff (i : ℕ) g =
        coeff S g - ∑ c' ∈ Cc.map (castE hS), mulMat m g r c' *
          (Le *ᵥ coeffVec m g) c' := by
      unfold wRow
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ r (fun i => coeff (i : ℕ) g), if_pos (Finset.mem_univ _),
        hrS]
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [Matrix.mulVec, dotProduct, coeffVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hw1]
    congr 1
    -- the sum over the selection is the matrix-vector product
    have hz : ∀ c' : Fin (m + 1), c' ∉ Cc.map (castE hS) → (Le *ᵥ coeffVec m g) c' = 0 := by
      intro c' hc'
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [hLe.row_eq_zero c' hc' i, zero_mul]
    rw [Finset.sum_subset (Finset.subset_univ _) (fun c' _ hc' => by rw [hz c' hc', mul_zero])]
    rw [sum_ext hS (fun c' => mulMat m g r c' * (Le *ᵥ coeffVec m g) c')
      (fun j hj => by rw [extM_mulVec_zero hS Lc g j hj, mul_zero])]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := extM_mulVec hS Lc g i
    simp only [Matrix.mulVec, dotProduct] at this
    rw [this, ← hrr, mulMat_ext]
  have e5 : Lt k r = Ls k r := by
    simp [hLtdef, truncM, hk, hrS]
  rw [e1, ← e2, coeff_unitU_vec, coeff_unitU_vec, e3, e4, e5]
  ring

end SkewRestorationClock.Grid
