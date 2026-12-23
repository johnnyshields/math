-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/SeamHighLong.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/SeamHighLong.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/SeamHighLong.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.BoardMatrix

/-!
# Discrete-source long high identities

Formalizes `shields-2026-skew-period-comparison.tex`, «Discrete-source entry and high identities»
(`sec:recovered-entry`, `lem:long-high-identity`), the source display
`V_{M-1} s_D = (-1)^{r_D-1} h_1^{t+1}` and `δ_{M-1} s_D = (-1)^{r_D-1} (1 - ι_D) h_1^{t+1}`.

A discrete source is a profile whose row gaps are zero or one (`gaps_le_one_of_discrete`); its
`t` positive seams are the gaps equal to one, so `t = ∑ g_j`.  Every section has area at least
three; the only consequences used are thickness (a one-row middle section has length at least
three) and that a one-row end section is not of length two.  The endpoint count `ι_D` is
`[r_0 = 1] + [r_last = 1]`.

**Differs from the paper's route.**  Instead of the seam expansion, the identities are read off
the marked-entry expansion of the derivations: at shift `M - 1` only the corner entry and the two
entries adjacent to it survive, and each of their cofactors is a triangular minor.

Covered: both source identities, for every connected profile with gaps in `{0, 1}`; the general
corner formula `V_{M-1} s = (-1)^n h_1 ∏ h_{g_j}` for thick profiles.  Not covered: the
substitution through the composition map and the candidate identity.

Sorry-free.
-/

namespace SkewPeriodComparison.SeamHigh

open SkewRibbonPeriod SkewJacobiNegative SkewGluing MvPolynomial

variable {n : ℕ}

/-- Every interior row is longer than the sum of its two incident gaps. -/
def Thick (P : Profile n) : Prop :=
  ∀ j k : Fin n, j.succ = k.castSucc → P.g j + P.g k < P.r j.succ

/-- Entries more than one step below the diagonal of the corner minor vanish. -/
theorem lower_neg {P : Profile n} (hP : Thick P) {i j : Fin n} (h : j < i) :
    P.xi i.succ - P.zeta j.castSucc < 0 := by
  have hji : j.val + 1 < n := by
    have := i.isLt
    have : j.val < i.val := h
    omega
  let k : Fin n := ⟨j.val + 1, hji⟩
  have hjk : j.succ = k.castSucc := Fin.ext rfl
  have hki : k.succ ≤ i.succ := Fin.succ_le_succ_iff.mpr (Fin.le_iff_val_le_val.mpr h)
  have hx := P.xi_strictAnti.antitone hki
  have hg := P.xi_succ_sub_zeta_castSucc k
  have hz := P.zeta_castSucc j
  have ht := hP j k hjk
  rw [hjk] at hz ht
  have ht' : (P.g j : ℤ) + P.g k < P.r k.castSucc := by exact_mod_cast ht
  omega

/-- The minor omitting the top row and the last column is triangular with diagonal `h_{g_j}`. -/
theorem det_minor_zero_last (P : Profile n) (hP : Thick P) :
    ((boardMat P.xi P.zeta).submatrix (0 : Fin (n + 1)).succAbove
      (Fin.last n).succAbove).det = ∏ j : Fin n, complete (P.g j) := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_zero,
      Fin.succAbove_last]
    rw [P.xi_succ_sub_zeta_castSucc]
  · intro i j hij
    simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_zero,
      Fin.succAbove_last]
    exact complete_of_neg (lower_neg hP hij)

/-- The corner cofactor of a thick profile. -/
theorem boardCof_zero_last (P : Profile n) (hP : Thick P) :
    boardCof P.xi P.zeta 0 (Fin.last n) = (-1) ^ n * ∏ j : Fin n, complete (P.g j) := by
  unfold boardCof
  rw [cof_eq_updateRow, ← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, Fin.val_last, zero_add]
  rw [det_minor_zero_last P hP]

/-- **Corner formula.**  For a thick profile of span `m ≥ 2`,
`V_{m-1} s = (-1)^n h_1 ∏ h_{g_j}`. -/
theorem weightDer_corner (P : Profile n) (hP : Thick P) {m : ℕ} (hm2 : 2 ≤ m)
    (hm : (m : ℤ) = P.xi 0 - P.zeta (Fin.last n)) :
    weightDer (m - 1) P.schur =
      (-1 : CompleteRing) ^ n * (∏ j : Fin n, complete (P.g j)) * X 1 := by
  have hL : 1 ≤ m - 1 := by omega
  rw [← boardDet_profile, weightDer_boardDet hL]
  have hz : ∀ i j : Fin (n + 1), (i ≠ 0 ∨ j ≠ Fin.last n) →
      (((P.xi i - P.zeta j - ((m - 1 : ℕ) : ℤ) : ℤ) : ℚ)) •
        (complete (P.xi i - P.zeta j - ((m - 1 : ℕ) : ℤ)) * boardCof P.xi P.zeta i j) = 0 := by
    intro i j hij
    have h1 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h2 : P.zeta (Fin.last n) ≤ P.zeta j := P.zeta_strictAnti.antitone (Fin.le_last j)
    by_cases hneg : P.xi i - P.zeta j - ((m - 1 : ℕ) : ℤ) < 0
    · rw [complete_of_neg hneg]; simp
    by_cases hz0 : P.xi i - P.zeta j - ((m - 1 : ℕ) : ℤ) = 0
    · rw [hz0]; simp
    exfalso
    have h3 : P.xi i = P.xi 0 ∧ P.zeta j = P.zeta (Fin.last n) := by omega
    rcases hij with hi | hj
    · exact hi (P.xi_strictAnti.injective h3.1)
    · exact hj (P.zeta_strictAnti.injective h3.2)
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [Finset.sum_eq_single (Fin.last n)]
    · have e : P.xi 0 - P.zeta (Fin.last n) - ((m - 1 : ℕ) : ℤ) = 1 := by omega
      rw [e, boardCof_zero_last P hP, complete_of_pos (by norm_num : (0 : ℤ) < 1)]
      simp only [Int.cast_one, one_smul]
      rw [mul_comm]
      rfl
    · intro j _ hj; exact hz 0 j (Or.inr hj)
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    exact hz i j (Or.inl hi)
  · simp

/-- With gaps in `{0, 1}` the gap product is `h_1^t`, `t = ∑ g_j`. -/
theorem prod_complete_gap (P : Profile n) (hg : ∀ j, P.g j ≤ 1) :
    ∏ j : Fin n, complete (P.g j) = X 1 ^ (∑ j, P.g j) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hg j) with h | h <;> rw [h]
  · simp
  · simpa using complete_nat 1

/-- **`lem:long-high-identity`, weighted source identity.**  For a discrete source (gaps in
`{0, 1}`, `t = ∑ g_j` positive seams) with thick profile and `M = N_D ≥ 2`,
`V_{M-1} s_D = (-1)^{r_D - 1} h_1^{t+1}`. -/
theorem weightDer_discrete_long (P : Profile n) (hg : ∀ j, P.g j ≤ 1) (hP : Thick P) {M : ℕ}
    (hM2 : 2 ≤ M) (hM : (M : ℤ) = P.xi 0 - P.zeta (Fin.last n)) :
    weightDer (M - 1) P.schur = (-1 : CompleteRing) ^ n * X 1 ^ (∑ j, P.g j + 1) := by
  rw [weightDer_corner P hP hM2 hM, prod_complete_gap P hg, pow_succ]
  ring

/-- Every row bounded on each side by a positive seam or by the end of the diagram, i.e. every
one-row section, has length at least three. -/
def SectionsAtLeastThree (P : Profile n) : Prop :=
  ∀ i : Fin (n + 1), (∀ j : Fin n, j.succ = i → P.g j = 1) →
    (∀ j : Fin n, j.castSucc = i → P.g j = 1) → 3 ≤ P.r i

/-- The number `ι_D` of singleton endpoint rows. -/
def endCount (P : Profile n) : ℕ :=
  (if P.r 0 = 1 then 1 else 0) + (if P.r (Fin.last n) = 1 then 1 else 0)

/-- With gaps in `{0, 1}`, sections of area at least three make the profile thick. -/
theorem thick_of_sections (P : Profile n) (hg : ∀ j, P.g j ≤ 1) (hS : SectionsAtLeastThree P) :
    Thick P := by
  intro j k hjk
  have h1 := P.g_lt_succ j
  have h2 := P.g_lt_castSucc k
  rw [← hjk] at h2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hg j) with hj | hj <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hg k) with hk | hk
  · have := P.r_pos j.succ; omega
  · omega
  · omega
  · have h3 := hS j.succ (fun j' hj' => by rw [Fin.succ_inj.mp hj']; exact hj)
      (fun k' hk' => by
        have : k' = k := Fin.castSucc_injective _ (hk'.trans hjk)
        rw [this]; exact hk)
    omega

/-- The cofactor of the entry `(1, last)`: deleting the second row and the last column leaves a
triangular minor with diagonal `h_{r_0}, h_{g_1}, …`. -/
theorem boardCof_one_last (P : Profile (n + 1)) (hP : Thick P) :
    boardCof P.xi P.zeta 1 (Fin.last (n + 1)) =
      (-1) ^ (n + 2) * (complete (P.r 0) * ∏ b : Fin n, complete (P.g b.succ)) := by
  unfold boardCof
  rw [cof_eq_updateRow, ← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hs : ((1 : Fin (n + 2)) : ℕ) + ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = n + 2 := by
    simp [Fin.val_last]; omega
  rw [hs, Matrix.det_of_isUpperTriangular, Fin.prod_univ_succ]
  · congr 2
    · simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_last,
        Fin.one_succAbove_zero, Fin.castSucc_zero]
      rw [P.xi_sub_zeta]
    · refine Finset.prod_congr rfl fun b _ => ?_
      simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_last,
        Fin.one_succAbove_succ]
      rw [show (b.succ.castSucc : Fin (n + 2)) = b.castSucc.succ from rfl,
        Fin.succ_castSucc, P.xi_succ_sub_zeta_castSucc]
  · intro a b hab
    simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_last]
    have ha : a ≠ 0 := by
      rintro rfl; exact absurd hab (Fin.not_lt_zero b)
    obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha
    rw [Fin.one_succAbove_succ]
    apply complete_of_neg
    exact lower_neg hP (show b < a'.succ from hab)

/-- The cofactor of the entry `(0, last - 1)`: deleting the top row and the next-to-last column
leaves a triangular minor with diagonal `h_{g_0}, …, h_{g_{n-1}}, h_{r_last}`. -/
theorem boardCof_zero_pen (P : Profile (n + 1)) (hP : Thick P) :
    boardCof P.xi P.zeta 0 (Fin.last n).castSucc =
      (-1) ^ n * ((∏ b : Fin n, complete (P.g b.castSucc)) *
        complete (P.r (Fin.last (n + 1)))) := by
  unfold boardCof
  rw [cof_eq_updateRow, ← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hs : ((0 : Fin (n + 2)) : ℕ) + (((Fin.last n).castSucc : Fin (n + 2)) : ℕ) = n := by
    simp
  have hc : ∀ b : Fin (n + 1), b < Fin.last n →
      (Fin.last n).castSucc.succAbove b = b.castSucc := fun b hb =>
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hb)
  have hl : (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
    rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.succ_last]
  rw [hs, Matrix.det_of_isUpperTriangular, Fin.prod_univ_castSucc]
  · congr 2
    · refine Finset.prod_congr rfl fun b _ => ?_
      simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_zero]
      rw [hc _ (Fin.castSucc_lt_last b), P.xi_succ_sub_zeta_castSucc]
    · simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_zero]
      rw [hl, Fin.succ_last, P.xi_sub_zeta]
  · intro a b hab
    simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_zero]
    rw [hc b (lt_of_lt_of_le hab (Fin.le_last a))]
    exact complete_of_neg (lower_neg hP hab)

/-- **`lem:long-high-identity`, Hall source identity.**  For a discrete source with at least two
rows whose sections have area at least three, with `M = N_D ≥ 2`,
`δ_{M-1} s_D = (-1)^{r_D - 1} (1 - ι_D) h_1^{t+1}`. -/
theorem hallDer_discrete_long (P : Profile (n + 1)) (hg : ∀ j, P.g j ≤ 1)
    (hS : SectionsAtLeastThree P) {M : ℕ} (hM2 : 2 ≤ M)
    (hM : (M : ℤ) = P.xi 0 - P.zeta (Fin.last (n + 1))) :
    hallDer (M - 1) P.schur =
      (-1 : CompleteRing) ^ (n + 1) * (1 - (endCount P : CompleteRing)) *
        X 1 ^ (∑ j, P.g j + 1) := by
  have hP := thick_of_sections P hg hS
  have hL : 1 ≤ M - 1 := by omega
  have hM1 : (((M - 1 : ℕ) : ℤ)) = M - 1 := by omega
  set c : Fin (n + 2) := (Fin.last n).castSucc with hcdef
  set l : Fin (n + 2) := Fin.last (n + 1) with hldef
  have hx01 : P.xi 0 - P.xi 1 = (P.r 0 : ℤ) - P.g 0 := by
    have h1 := P.xi_succ_sub_zeta_castSucc 0
    have h2 := P.xi_sub_zeta 0
    rw [Fin.succ_zero_eq_one, Fin.castSucc_zero] at h1
    omega
  have hycl : P.zeta c - P.zeta l = (P.r l : ℤ) - P.g (Fin.last n) := by
    have h1 : P.zeta c = P.zeta l + P.r l - P.g (Fin.last n) := P.zeta_castSucc (Fin.last n)
    omega
  -- the two singleton tests
  have hend0 : P.r 0 = 1 ∨ (2 : ℤ) ≤ (P.r 0 : ℤ) - P.g 0 := by
    have h1 := P.g_lt_castSucc 0
    rw [Fin.castSucc_zero] at h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hg 0) with h | h
    · have := P.r_pos 0; omega
    · have h3 := hS 0 (fun j hj => absurd hj (Fin.succ_ne_zero j))
        (fun j hj => by
          have : j = 0 := Fin.castSucc_injective _ (hj.trans Fin.castSucc_zero.symm)
          rw [this]; exact h)
      omega
  have hendl : P.r l = 1 ∨ (2 : ℤ) ≤ (P.r l : ℤ) - P.g (Fin.last n) := by
    have h1 := P.g_lt_succ (Fin.last n)
    rw [Fin.succ_last] at h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hg (Fin.last n)) with h | h
    · have := P.r_pos l; omega
    · have h3 := hS l
        (fun j hj => by
          have : j = Fin.last n := Fin.succ_injective _ (hj.trans (Fin.succ_last n).symm)
          rw [this]; exact h)
        (fun j hj => absurd hj (Fin.castSucc_ne_last j))
      omega
  rw [← boardDet_profile, hallDer_boardDet hL, ← Finset.sum_product', Finset.univ_product_univ]
  have hS3 : ({(0, l), (0, c), (1, l)} : Finset (Fin (n + 2) × Fin (n + 2))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hS3]
  · have hne1 : (0, l) ∉ ({(0, c), (1, l)} : Finset (Fin (n + 2) × Fin (n + 2))) := by
      simp [hcdef, hldef, Prod.ext_iff, Fin.ext_iff]
    have hne2 : (0, c) ∉ ({(1, l)} : Finset (Fin (n + 2) × Fin (n + 2))) := by
      simp [Prod.ext_iff, Fin.ext_iff]
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    simp only
    have e1 : P.xi 0 - P.zeta l - ((M - 1 : ℕ) : ℤ) = 1 := by omega
    have hX : complete 1 = (X 1 : CompleteRing) := by simpa using complete_nat 1
    rw [e1, hX, boardCof_zero_last P hP, boardCof_zero_pen P hP, boardCof_one_last P hP]
    have hG := prod_complete_gap P hg
    rw [Fin.prod_univ_castSucc] at hG
    have hG' := prod_complete_gap P hg
    rw [Fin.prod_univ_succ] at hG'
    unfold endCount
    rcases hend0 with h0 | h0 <;> rcases hendl with hl | hl
    · have hg0 : P.g 0 = 0 := by have := P.g_lt_castSucc 0; simp at this; omega
      have hgl : P.g (Fin.last n) = 0 := by
        have := P.g_lt_succ (Fin.last n); rw [Fin.succ_last, ← hldef] at this; omega
      have e2 : P.xi 0 - P.zeta c - ((M - 1 : ℕ) : ℤ) = 0 := by omega
      have e3 : P.xi 1 - P.zeta l - ((M - 1 : ℕ) : ℤ) = 0 := by omega
      rw [e2, e3, complete_zero, h0, ← hldef, hl]
      simp only [Nat.cast_one, hX]
      rw [hgl, Nat.cast_zero, complete_zero, mul_one] at hG
      rw [hg0, Nat.cast_zero, complete_zero, one_mul] at hG'
      rw [hG, hG']
      simp only [ite_true]
      rw [prod_complete_gap P hg]
      push_cast
      ring
    · have hg0 : P.g 0 = 0 := by have := P.g_lt_castSucc 0; simp at this; omega
      have e2 : P.xi 0 - P.zeta c - ((M - 1 : ℕ) : ℤ) < 0 := by omega
      have e3 : P.xi 1 - P.zeta l - ((M - 1 : ℕ) : ℤ) = 0 := by omega
      have hl' : P.r l ≠ 1 := by omega
      rw [complete_of_neg e2, e3, complete_zero, h0]
      simp only [Nat.cast_one, hX]
      rw [hg0, Nat.cast_zero, complete_zero, one_mul] at hG'
      rw [hG']
      have hl'' : P.r (Fin.last (n + 1)) ≠ 1 := hl'
      simp only [ite_true, hl'', ite_false]
      rw [prod_complete_gap P hg]
      push_cast
      ring
    · have hgl : P.g (Fin.last n) = 0 := by
        have := P.g_lt_succ (Fin.last n); rw [Fin.succ_last, ← hldef] at this; omega
      have e2 : P.xi 0 - P.zeta c - ((M - 1 : ℕ) : ℤ) = 0 := by omega
      have e3 : P.xi 1 - P.zeta l - ((M - 1 : ℕ) : ℤ) < 0 := by omega
      have h0' : P.r 0 ≠ 1 := by omega
      rw [complete_of_neg e3, e2, complete_zero, ← hldef, hl]
      simp only [Nat.cast_one, hX]
      rw [hgl, Nat.cast_zero, complete_zero, mul_one] at hG
      rw [hG]
      simp only [ite_true, h0', ite_false]
      rw [prod_complete_gap P hg]
      push_cast
      ring
    · have e2 : P.xi 0 - P.zeta c - ((M - 1 : ℕ) : ℤ) < 0 := by omega
      have e3 : P.xi 1 - P.zeta l - ((M - 1 : ℕ) : ℤ) < 0 := by omega
      have h0' : P.r 0 ≠ 1 := by omega
      have hl' : P.r (Fin.last (n + 1)) ≠ 1 := by rw [← hldef]; omega
      rw [complete_of_neg e2, complete_of_neg e3]
      simp only [h0', hl', ite_false]
      rw [prod_complete_gap P hg]
      push_cast
      ring
  · rintro ⟨i, j⟩ _ hij
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hij
    dsimp only
    apply mul_eq_zero_of_left
    apply complete_of_neg
    have hxi : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have hyj : P.zeta l ≤ P.zeta j := P.zeta_strictAnti.antitone (Fin.le_last j)
    have hx1 : P.xi 1 < P.xi 0 := P.xi_strictAnti (by simp)
    have hyc : P.zeta l < P.zeta c := P.zeta_strictAnti (by simp [hcdef, hldef, Fin.lt_def])
    by_cases hi0 : i = 0
    · subst hi0
      have hjl : j ≠ l := fun h => hij.1 ⟨rfl, h⟩
      have hjc : j ≠ c := fun h => hij.2.1 ⟨rfl, h⟩
      have hjlt : j < c := by
        have h1 := Fin.le_last j
        simp only [hcdef, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
        have h2 : j.val ≠ n + 1 := fun h => hjl (Fin.ext (by simp [hldef, h]))
        have h3 : j.val ≠ n := fun h => hjc (Fin.ext (by simp [hcdef, h]))
        have := j.isLt
        omega
      have := P.zeta_strictAnti hjlt
      omega
    · by_cases hi1 : i = 1
      · subst hi1
        have hjl : j ≠ l := fun h => hij.2.2 ⟨rfl, h⟩
        have : P.zeta l < P.zeta j := P.zeta_strictAnti (lt_of_le_of_ne (Fin.le_last j) hjl)
        omega
      · have h1i : (1 : Fin (n + 2)) < i := by
          rw [Fin.lt_def]
          have h2 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have h3 : i.val ≠ 1 := fun h => hi1 (Fin.ext (by simp [h]))
          simp only [Fin.val_one]
          omega
        have := P.xi_strictAnti h1i
        omega

end SkewPeriodComparison.SeamHigh
