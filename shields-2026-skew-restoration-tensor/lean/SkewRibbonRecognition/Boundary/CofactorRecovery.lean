-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/CofactorRecovery.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/CofactorRecovery.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/CofactorRecovery.lean (dependency closure of the cell admission)
import SkewGluing.Irreducibility
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The first-row cofactors recover the outer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the last paragraph of the proof: the zero-set test
reading the outer flags from its signed first-row cofactors.

Let `A = (h_{ξ_i - ζ_j})` be the Jacobi--Trudi matrix of a connected diagram with `n + 1` rows, top
row `ξ_0 = M`, and let `C_c` be its signed cofactor at the top row and the column of value `c`
(`topCof`, zero when `c` is not a column).

* `topCof_ne_zero_iff`: `C_c ≠ 0` exactly at the columns.
* `rowRep_eq_sum`: the top row replaced by `q` gives `∑_{c ≤ q} C_c h_{q - c}`.
* `rowRep_eq_zero_iff`: for `0 ≤ q < M` this vanishes exactly when `q` is a row; at an absent row
  the sorted board is feasible.
* `profile_eq_of_topCof`: two outers with the same row count and top row whose cofactors
  `C_c`, `c ≤ M - 2`, agree up to a common nonzero factor after an injective homomorphism are
  equal.  The read cofactors give the columns in `[0, M - 2]` and the rows in `[1, M - 2]`, and
  the row count gives the incidences at `M - 1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix Finset

variable {n : ℕ}

/-- The Jacobi--Trudi matrix of a profile. -/
noncomputable abbrev jtA (P : Profile n) : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  SkewGluing.jtMatrix P.xi P.zeta

/-- The Jacobi--Trudi determinant with its top row replaced by the row `q`. -/
noncomputable def rowRep (P : Profile n) (q : ℤ) : Lambda :=
  ((jtA P).updateRow 0 fun j => hh (q - P.zeta j)).det

/-- The signed cofactor at the top row and the column of value `c`; zero if `c` is no column. -/
noncomputable def topCof (P : Profile n) (c : ℤ) : Lambda :=
  ∑ j, if P.zeta j = c then adjugate (jtA P) j 0 else 0

theorem adjugate_top (P : Profile n) (j : Fin (n + 1)) :
    adjugate (jtA P) j 0 = (-1) ^ (j : ℕ) *
      (SkewGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ j.succAbove)).det := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.val_zero, zero_add, Fin.succAbove_zero]
  rfl

theorem det_minor_ne_zero (P : Profile n) (j : Fin (n + 1)) :
    (SkewGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ j.succAbove)).det ≠ 0 := by
  refine det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
    (P.zeta_strictAnti.comp_strictMono (Fin.strictMono_succAbove j)) fun i => ?_
  simp only [Function.comp]
  rcases Fin.castSucc_lt_or_lt_succ j i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]; exact P.zeta_le_xi_succ i
  · rw [Fin.succAbove_of_lt_succ _ _ h]
    have := P.xi_sub_zeta i.succ; have := P.r_pos i.succ; omega

theorem jtA_updateRow (P : Profile n) (q : ℤ) :
    (jtA P).updateRow 0 (fun j => hh (q - P.zeta j)) =
      SkewGluing.jtMatrix (Fin.cons q (P.xi ∘ Fin.succ)) P.zeta := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [SkewGluing.jtMatrix]
  · simp [SkewGluing.jtMatrix, Matrix.updateRow_ne (Fin.succ_ne_zero i)]

/-- The top row replaced by `q` is the first-row expansion against the cofactors. -/
theorem rowRep_eq_adj (P : Profile n) (q : ℤ) :
    rowRep P q = ∑ j, hh (q - P.zeta j) * adjugate (jtA P) j 0 := by
  rw [rowRep, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjugate_top]
  have : ((jtA P).updateRow 0 fun j => hh (q - P.zeta j)).submatrix Fin.succ j.succAbove =
      SkewGluing.jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ j.succAbove) := by
    ext a b; simp [SkewGluing.jtMatrix, Matrix.updateRow_ne (Fin.succ_ne_zero a)]
  rw [this, Matrix.updateRow_self]; ring

theorem topCof_eq_zero (P : Profile n) {c : ℤ} (hc : ∀ j, P.zeta j ≠ c) : topCof P c = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg (hc j)

theorem topCof_zeta (P : Profile n) (j : Fin (n + 1)) :
    topCof P (P.zeta j) = adjugate (jtA P) j 0 := by
  rw [topCof, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [if_neg (fun h => hi (P.zeta_strictAnti.injective h))]
  · simp

/-- **The column test.**  `C_c ≠ 0` exactly at the columns `c`. -/
theorem topCof_ne_zero_iff (P : Profile n) (c : ℤ) : topCof P c ≠ 0 ↔ ∃ j, P.zeta j = c := by
  constructor
  · intro h; by_contra hc; push Not at hc; exact h (topCof_eq_zero P hc)
  · rintro ⟨j, rfl⟩
    rw [topCof_zeta, adjugate_top]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (det_minor_ne_zero P j)

/-- The top row replaced by `q ≥ 0` reads only the cofactors at columns `c ≤ q`. -/
theorem rowRep_eq_sum (P : Profile n) {q : ℤ} (hq : 0 ≤ q) :
    rowRep P q = ∑ c ∈ Finset.Icc 0 q, topCof P c * hh (q - c) := by
  classical
  rw [rowRep_eq_adj]
  have e1 : ∑ j, hh (q - P.zeta j) * adjugate (jtA P) j 0 =
      ∑ c ∈ Finset.univ.image P.zeta, topCof P c * hh (q - c) := by
    rw [Finset.sum_image fun a _ b _ h => P.zeta_strictAnti.injective h]
    exact Finset.sum_congr rfl fun j _ => by rw [topCof_zeta]; ring
  rw [e1]
  refine (Finset.sum_subset_zero_on_sdiff Finset.subset_union_left ?_ fun _ _ => rfl).trans
    (Finset.sum_subset_zero_on_sdiff Finset.subset_union_right ?_ fun _ _ => rfl).symm
  · intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_sdiff.mp hc
    rcases Finset.mem_union.mp hc1 with h | h
    · exact absurd h hc2
    · rw [topCof_eq_zero P fun j hj => hc2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩),
        zero_mul]
  · intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_sdiff.mp hc
    rcases Finset.mem_union.mp hc1 with h | h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      have h0 := P.zeta_nonneg j
      have : q < P.zeta j := by
        by_contra hle; exact hc2 (Finset.mem_Icc.mpr ⟨h0, by omega⟩)
      rw [hh_of_neg (by omega), mul_zero]
    · exact absurd h hc2

/-- **The row test, present rows.**  A proper row duplicated at the top gives zero. -/
theorem rowRep_xi_succ (P : Profile n) (i : Fin n) : rowRep P (P.xi i.succ) = 0 := by
  rw [rowRep, jtA_updateRow]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm ?_
  ext j; simp [SkewGluing.jtMatrix]

/-- The proper rows above `q`: an initial segment of length `p`. -/
theorem lt_xi_succ_iff (P : Profile n) (q : ℤ) (i : Fin n) :
    q < P.xi i.succ ↔
      i.val < (Finset.univ.filter fun k : Fin n => q < P.xi k.succ).card := by
  classical
  set S := Finset.univ.filter fun k : Fin n => q < P.xi k.succ
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ S := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le h (P.xi_strictAnti.antitone (Fin.succ_le_succ_iff.mpr
        (Finset.mem_Iic.mp hk)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this; omega
  · intro h
    by_contra hq
    push Not at hq
    have hsub : S ⊆ Finset.Iio i := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_Iio]
      by_contra hki; push Not at hki
      have := P.xi_strictAnti.antitone (Fin.succ_le_succ_iff.mpr hki)
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this; omega

/-- **The row test, absent rows.**  For `q ≥ 0` not a proper row, the top row replaced by `q`
is a feasible weak determinant, hence nonzero. -/
theorem rowRep_ne_zero (P : Profile n) {q : ℤ} (hq : 0 ≤ q) (hx : ∀ i : Fin n, P.xi i.succ ≠ q) :
    rowRep P q ≠ 0 := by
  classical
  set p := (Finset.univ.filter fun k : Fin n => q < P.xi k.succ).card with hpdef
  have hpn : p ≤ n := by
    have := Finset.card_le_univ (Finset.univ.filter fun k : Fin n => q < P.xi k.succ)
    simpa using this
  have hS := lt_xi_succ_iff P q
  rw [← hpdef] at hS
  set σ := Fin.cycleRange (⟨p, by omega⟩ : Fin (n + 1))
  set w : Fin (n + 1) → ℤ := Fin.cons q (P.xi ∘ Fin.succ)
  have hw : ∀ k : Fin (n + 1), w (σ k) =
      if k.val < p then P.xi (k + 1) else if k.val = p then q else P.xi k := by
    intro k
    by_cases h1 : k.val < p
    · have hlt : k < (⟨p, by omega⟩ : Fin (n + 1)) := Fin.mk_lt_mk.mpr h1
      rw [if_pos h1, Fin.cycleRange_of_lt hlt]
      have : k + 1 = (⟨k.val, by omega⟩ : Fin n).succ := by
        ext; simp [Fin.val_add_one_of_lt (show k < Fin.last n by
          rw [Fin.lt_def, Fin.val_last]; omega)]
      rw [this]; rfl
    · by_cases h2 : k.val = p
      · rw [if_neg h1, if_pos h2, Fin.cycleRange_of_eq (Fin.ext h2)]; rfl
      · have hgt : (⟨p, by omega⟩ : Fin (n + 1)) < k := Fin.mk_lt_mk.mpr (by omega)
        rw [if_neg h1, if_neg h2, Fin.cycleRange_of_gt hgt]
        have : k = (⟨k.val - 1, by omega⟩ : Fin n).succ := by ext; simp; omega
        rw [this]; rfl
  have e1 : ∀ a : Fin (n + 1), a.val < n → ((a + 1 : Fin (n + 1)) : ℕ) = a.val + 1 :=
    fun a ha => Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact ha)
  have hxi := P.xi_strictAnti
  have hanti : StrictAnti (w ∘ σ) := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro k
    show w (σ k.succ) < w (σ k.castSucc)
    rw [hw, hw]
    simp only [Fin.coe_castSucc, Fin.val_succ]
    rcases Nat.lt_trichotomy (k.val + 1) p with hA | hA | hA
    · rw [if_pos hA, if_pos (by omega)]
      apply hxi
      rw [Fin.lt_def, e1 k.castSucc (by simp only [Fin.coe_castSucc]; omega), e1 k.succ (by simp only [Fin.val_succ]; omega)]
      simp
    · rw [if_neg (by omega), if_pos hA, if_pos (by omega)]
      rw [show k.castSucc + 1 = k.succ from Fin.ext (by rw [e1 k.castSucc (by simp only [Fin.coe_castSucc]; omega)]; simp)]
      exact (hS k).mpr (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases hk : k.val = p
      · rw [if_pos hk]
        have hn := mt (hS k).mp (by omega)
        push Not at hn
        exact lt_of_le_of_ne hn (hx k)
      · rw [if_neg hk]; exact hxi (Fin.castSucc_lt_succ (i := k))
  have hfeas : ∀ k, P.zeta k ≤ (w ∘ σ) k := by
    intro k
    simp only [Function.comp, hw]
    by_cases h1 : k.val < p
    · rw [if_pos h1]
      have hk : k = (⟨k.val, by omega⟩ : Fin n).castSucc := rfl
      have h := P.zeta_le_xi_succ ⟨k.val, by omega⟩
      rw [← hk] at h
      convert h using 2
      ext; simp [Fin.val_add_one_of_lt (show k < Fin.last n by rw [Fin.lt_def]; simp; omega)]
    by_cases h2 : k.val = p
    · rw [if_neg h1, if_pos h2]
      by_cases hpn' : p < n
      · have hk : k = (⟨p, hpn'⟩ : Fin n).castSucc := Fin.ext h2
        have h := P.zeta_le_xi_succ ⟨p, hpn'⟩
        have hn := mt (hS ⟨p, hpn'⟩).mp (by simp)
        push Not at hn
        rw [hk]; exact h.trans hn
      · have hk : k = Fin.last n := Fin.ext (by simp; omega)
        rw [hk, P.zeta_last]; exact hq
    · rw [if_neg h1, if_neg h2]
      have := P.xi_sub_zeta k; have := P.r_pos k; omega
  have hdet := det_jtMatrix_ne_zero hanti P.zeta_strictAnti hfeas
  have hsub : SkewGluing.jtMatrix (w ∘ σ) P.zeta =
      (SkewGluing.jtMatrix w P.zeta).submatrix σ id := by
    ext a b; rfl
  rw [hsub, Matrix.det_permute] at hdet
  rw [rowRep, jtA_updateRow]
  intro h0; rw [h0, mul_zero] at hdet; exact hdet rfl

/-- Two finite sets of the same size agreeing up to `t` and bounded by `t + 1` are equal. -/
theorem finset_eq_of_filter_le {A B : Finset ℤ} {t : ℤ} (hc : A.card = B.card)
    (hf : A.filter (· ≤ t) = B.filter (· ≤ t)) (hA : ∀ x ∈ A, x ≤ t + 1)
    (hB : ∀ x ∈ B, x ≤ t + 1) : A = B := by
  have hsA : A.filter (fun x => ¬ x ≤ t) ⊆ {t + 1} := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx; have := hA x h1
    exact Finset.mem_singleton.mpr (by omega)
  have hsB : B.filter (fun x => ¬ x ≤ t) ⊆ {t + 1} := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx; have := hB x h1
    exact Finset.mem_singleton.mpr (by omega)
  have cA := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x ≤ t)
  have cB := Finset.card_filter_add_card_filter_not (s := B) (p := fun x => x ≤ t)
  have hneg : A.filter (fun x => ¬ x ≤ t) = B.filter (fun x => ¬ x ≤ t) := by
    rcases Finset.subset_singleton_iff.mp hsA with h1 | h1 <;>
      rcases Finset.subset_singleton_iff.mp hsB with h2 | h2
    · rw [h1, h2]
    · rw [h1, hf] at cA; rw [h2] at cB; simp at cA cB; omega
    · rw [h1] at cA; rw [h2, ← hf] at cB; simp at cA cB; omega
    · rw [h1, h2]
  rw [← Finset.filter_union_filter_not_eq (fun x => x ≤ t) A,
    ← Finset.filter_union_filter_not_eq (fun x => x ≤ t) B, hf, hneg]

/-- **The zero-set test.**  Two outers with the same row count and the same top row `M`, whose
first-row cofactors `C_c`, `c ≤ M - 2`, agree up to a common sign, are equal. -/
theorem profile_eq_of_topCof {P Q : Profile n} (hM : P.xi 0 = Q.xi 0) {ε : Lambda}
    (hε : ε = 1 ∨ ε = -1)
    (h : ∀ c ≤ P.xi 0 - 2, topCof P c = ε * topCof Q c) : P = Q := by
  classical
  have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  set M := P.xi 0
  -- the columns
  have hzetaVal : ∀ (R : Profile n) j, 0 ≤ R.zeta j ∧ R.zeta j < R.xi 0 := by
    intro R j
    refine ⟨R.zeta_nonneg j, ?_⟩
    have h1 := R.zeta_strictAnti.antitone (Fin.zero_le j)
    have := R.xi_sub_zeta 0; have := R.r_pos 0; omega
  have hxiVal : ∀ (R : Profile n) i, 0 < R.xi i ∧ R.xi i ≤ R.xi 0 := fun R i =>
    ⟨R.xi_pos i, R.xi_strictAnti.antitone (Fin.zero_le i)⟩
  have hcol : ∀ c ≤ M - 2, (∃ j, P.zeta j = c) ↔ ∃ j, Q.zeta j = c := by
    intro c hc
    rw [← topCof_ne_zero_iff, ← topCof_ne_zero_iff, h c hc]
    exact ⟨fun h1 h2 => h1 (by rw [h2, mul_zero]), fun h1 => mul_ne_zero hεne h1⟩
  have hrep : ∀ q, 0 ≤ q → q ≤ M - 2 → rowRep P q = ε * rowRep Q q := by
    intro q hq0 hqM
    rw [rowRep_eq_sum P hq0, rowRep_eq_sum Q hq0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [h c (by have := (Finset.mem_Icc.mp hc).2; omega)]; ring
  have hrow : ∀ q, 1 ≤ q → q ≤ M - 2 → ((∃ i : Fin n, P.xi i.succ = q) ↔
      ∃ i : Fin n, Q.xi i.succ = q) := by
    intro q hq1 hqM
    have hPQ := hrep q (by omega) hqM
    constructor
    · rintro ⟨i, hi⟩
      by_contra hne; push Not at hne
      have := rowRep_ne_zero Q (by omega) hne
      rw [← hi, rowRep_xi_succ, hi] at hPQ
      exact this (by
        have := hPQ.symm; rw [mul_eq_zero] at this; exact this.resolve_left hεne)
    · rintro ⟨i, hi⟩
      by_contra hne; push Not at hne
      have := rowRep_ne_zero P (by omega) hne
      rw [hPQ, ← hi, rowRep_xi_succ, mul_zero] at this
      exact this rfl
  -- the remaining incidences at `M - 1` from the counts
  have cardP := Finset.card_image_of_injective Finset.univ P.zeta_strictAnti.injective
  have cardQ := Finset.card_image_of_injective Finset.univ Q.zeta_strictAnti.injective
  have hY : Finset.univ.image P.zeta = Finset.univ.image Q.zeta := by
    refine finset_eq_of_filter_le (t := M - 2) (by rw [cardP, cardQ]) ?_ ?_ ?_
    · ext c
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(hcol c h2).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hcol c h2).mpr h1, h2⟩⟩
    · intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      have := (hzetaVal P j).2; omega
    · intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      have := (hzetaVal Q j).2; rw [← hM] at this; omega
  have cardP' := Finset.card_image_of_injective Finset.univ P.xi_strictAnti.injective
  have cardQ' := Finset.card_image_of_injective Finset.univ Q.xi_strictAnti.injective
  have hMP : M ∈ Finset.univ.image P.xi := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hMQ : M ∈ Finset.univ.image Q.xi := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hM.symm⟩
  have hsucc : ∀ (R : Profile n), R.xi 0 = M → ∀ x, x ≠ M →
      (x ∈ Finset.univ.image R.xi ↔ ∃ i : Fin n, R.xi i.succ = x) := by
    intro R hR x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases (fun h => absurd hR h) (fun i _ => ⟨i, rfl⟩) i hx
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  have hX : Finset.univ.image P.xi = Finset.univ.image Q.xi := by
    rw [← Finset.insert_erase hMP, ← Finset.insert_erase hMQ]
    congr 1
    refine finset_eq_of_filter_le (t := M - 2)
      (by rw [Finset.card_erase_of_mem hMP, Finset.card_erase_of_mem hMQ, cardP', cardQ']) ?_ ?_ ?_
    · ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hxM, hx⟩, hle⟩
        have h1 := (hsucc P rfl x hxM).mp hx
        obtain ⟨i, hi⟩ := h1
        have := (hxiVal P i.succ).1
        exact ⟨⟨hxM, (hsucc Q hM.symm x hxM).mpr ((hrow x (by omega) hle).mp ⟨i, hi⟩)⟩, hle⟩
      · rintro ⟨⟨hxM, hx⟩, hle⟩
        obtain ⟨i, hi⟩ := (hsucc Q hM.symm x hxM).mp hx
        have := (hxiVal Q i.succ).1
        exact ⟨⟨hxM, (hsucc P rfl x hxM).mpr ((hrow x (by omega) hle).mpr ⟨i, hi⟩)⟩, hle⟩
    · intro x hx
      obtain ⟨hxM, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      have := (hxiVal P i).2; omega
    · intro x hx
      obtain ⟨hxM, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      have := (hxiVal Q i).2; rw [← hM] at this; omega
  have hxi : P.xi = Q.xi := by
    rw [← StrictAnti.range_inj_of_wellFoundedGT P.xi_strictAnti Q.xi_strictAnti]
    simpa [Finset.coe_image] using congrArg (fun s : Finset ℤ => (s : Set ℤ)) hX
  have hzeta : P.zeta = Q.zeta := by
    rw [← StrictAnti.range_inj_of_wellFoundedGT P.zeta_strictAnti Q.zeta_strictAnti]
    simpa [Finset.coe_image] using congrArg (fun s : Finset ℤ => (s : Set ℤ)) hY
  exact Profile.eq_of_beta_eq hxi hzeta

end SkewRibbonRecognition
