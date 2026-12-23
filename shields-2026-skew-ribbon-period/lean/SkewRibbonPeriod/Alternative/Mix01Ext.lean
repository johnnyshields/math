/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.ExtensionEx

/-!
# The row-extension lemma at a generator with prescribed boards nonvanishing

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `lem:column-extension`, its row-extension mirror): "Reflecting
labels by `x ↦ m - x`, transposing, and interchanging the vectors proves the row-extension
statement.  This combined transformation preserves the moment difference `x - y`."

`row_extension_ex` is `row_extension` for one generator function at which finitely many further
prescribed feasible sorted boards are also nonvanishing.  The reflection `x ↦ m - x` with
transposition reverses both the row order and the column order of a sorted board, so the sorted
determinant is unchanged (`sdet_refl`): the reversal sign appears once on the rows and once on the
columns and cancels.  The prescribed boards are transported with the pair `(R, C)` going to the pair
`(refl C, refl R)`, and feasibility is preserved (`feas_refl`).

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {X Y ZE ZF : Finset ℤ} {m r u : ℤ}

theorem card_refl (m : ℤ) (S : Finset ℤ) : (refl m S).card = S.card := by
  unfold refl
  exact card_image_of_injective _ (fun a b h => by simpa using h)

theorem desc_refl (m : ℤ) {S : Finset ℤ} {n : ℕ} (h : S.card = n) (h' : (refl m S).card = n)
    (i : Fin n) : desc (refl m S) h' i = m - desc S h (Fin.rev i) := by
  have := desc_unique h' (f := fun i : Fin n => m - desc S h (Fin.rev i))
    (fun a b hab => by
      have := desc_strictAnti h (Fin.rev_lt_rev.mpr hab)
      simp only
      omega)
    (fun i => mem_refl.mpr (by rw [sub_sub_cancel]; exact desc_mem h _))
  exact (congrFun this i).symm

/-- **The sorted determinant is unchanged by reflection and transposition.** -/
theorem sdet_refl (hr : ℤ → ℝ) (m : ℤ) {R C : Finset ℤ} (hc : C.card = R.card) :
    sdet hr (refl m C) (refl m R) = sdet hr R C := by
  have hR' : (refl m C).card = R.card := by rw [card_refl, hc]
  have hC' : (refl m R).card = R.card := card_refl m R
  rw [sdet_eq hr hR' hC', sdet_eq hr rfl hc]
  have e : board hr (desc (refl m C) hR') (desc (refl m R) hC') =
      ((board hr (desc R rfl) (desc C hc)).transpose).submatrix Fin.rev Fin.rev := by
    ext i j
    simp only [board, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [desc_refl m hc hR', desc_refl m rfl hC']
    congr 1
    ring
  rw [e]
  exact (Matrix.det_submatrix_equiv_self Fin.revPerm _).trans (Matrix.det_transpose _)

theorem feas_refl (m : ℤ) {R C : Finset ℤ} (h : Feas R C) : Feas (refl m C) (refl m R) := by
  obtain ⟨hc, hf⟩ := h
  refine ⟨by rw [card_refl, card_refl, hc], fun x => ?_⟩
  have key : ∀ S : Finset ℤ, ((refl m S).filter (fun y => x ≤ y)).card =
      (S.filter (fun y => y ≤ m - x)).card := by
    intro S
    unfold refl
    rw [Finset.filter_image, card_image_of_injective _ (fun a b h => by simpa using h)]
    congr 1
    ext s
    simp only [mem_filter]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
  have split : ∀ S : Finset ℤ, (S.filter (fun y => y ≤ m - x)).card +
      (S.filter (fun y => m - x + 1 ≤ y)).card = S.card := by
    intro S
    rw [← card_union_of_disjoint]
    · congr 1
      ext s
      simp only [mem_union, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        by_cases hk : s ≤ m - x
        · exact Or.inl ⟨h, hk⟩
        · exact Or.inr ⟨h, by omega⟩
    · rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [mem_filter] at h1 h2
      omega
  rw [key, key]
  have a1 := split R
  have a2 := split C
  have a3 := hf (m - x + 1)
  omega

/-- `lem:column-extension`, row-extension mirror, at one generator function for which finitely many
further prescribed feasible sorted boards are also nonvanishing. -/
theorem row_extension_ex (S : StandingF X Y ZE ZF m r 0) (hu0 : 0 ≤ u) (hur : u < r)
    (huX : u ∉ X) (huE : u ∉ ZE) (huF : u ∉ ZF) (hdom : ∀ z ∈ ZF \ ZE, u < z ∧ z < r)
    (Ex : Finset (Finset ℤ × Finset ℤ)) (hEx : ∀ q ∈ Ex, Feas q.1 q.2) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧ (∀ q ∈ Ex, sdet hr q.1 q.2 ≠ 0) ∧
      ∀ Lext RF : ℤ → HahnSeries ℤ ℝ,
        (∀ i, i ∉ insert u (X ∪ ZE) → Lext i = 0) →
        (∀ j ∈ Y ∪ ZE, leftImage (hSeries hr) (insert u (X ∪ ZE)) Lext j = 0) →
        Lext m = 1 →
        (∀ j, j ∉ Y ∪ ZF → RF j = 0) →
        (∀ i ∈ X ∪ ZF, i ≠ r → rightImage (hSeries hr) (Y ∪ ZF) RF i = 0) →
        RF 0 = 1 →
        (pairing (hSeries hr) (insert u ((X ∪ ZE) ∪ (X ∪ ZF))) ((Y ∪ ZE) ∪ (Y ∪ ZF)) Lext RF = 0
          ↔ ZF ⊆ ZE) := by
  have hr0 := S.tr
  have hrm := S.rm
  have hm1 : 1 ≤ m := by omega
  have S' : StandingF (refl m Y) (refl m X) (refl m ZE) (refl m ZF) m m (m - r) :=
    { H := S.H.reflect hm1
      dXY := refl_disjoint S.dXY.symm
      dE := by
        have := refl_disjoint (m := m) S.dE
        rwa [refl_union, Finset.union_comm] at this
      t0 := by omega
      tr := by omega
      rm := le_rfl
      rmem := by
        rcases mem_union.mp S.tmem with h | h
        · exact mem_union_left _ (mem_refl.mpr (by simpa using h))
        · exact mem_union_right _ (mem_refl.mpr (by simpa using h))
      tmem := by
        rcases mem_union.mp S.rmem with h | h
        · exact mem_union_left _ (mem_refl.mpr (by simpa using h))
        · exact mem_union_right _ (mem_refl.mpr (by simpa using h))
      dF := by
        have := refl_disjoint (m := m) S.dF
        rwa [refl_union, Finset.union_comm] at this
      rmemF := by
        rcases mem_union.mp S.tmemF with h | h
        · exact mem_union_left _ (mem_refl.mpr (by simpa using h))
        · exact mem_union_right _ (mem_refl.mpr (by simpa using h))
      tmemF := by
        rcases mem_union.mp S.rmemF with h | h
        · exact mem_union_left _ (mem_refl.mpr (by simpa using h))
        · exact mem_union_right _ (mem_refl.mpr (by simpa using h)) }
  have E' : ExtStanding (refl m Y) (refl m X) (refl m ZE) (refl m ZF) m (m - r) (m - u) :=
    { S := S'
      tv := by omega
      vm := by omega
      hvY := fun h => huX (by simpa using mem_refl.mp h)
      hvE := fun h => huE (by simpa using mem_refl.mp h)
      hvF := fun h => huF (by simpa using mem_refl.mp h) }
  obtain ⟨hr, hneg, hExnz, H⟩ := column_extension_ex E' (fun z hz => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
    have := hdom (m - z) (mem_sdiff.mpr ⟨mem_refl.mp h1, fun h => h2 (mem_refl.mpr h)⟩)
    omega)
    (Ex.image fun q => (refl m q.2, refl m q.1))
    (fun q hq => by
      obtain ⟨q0, hq0, rfl⟩ := mem_image.mp hq
      exact feas_refl m (hEx q0 hq0))
  refine ⟨hr, hneg, fun q hq => ?_, fun Lext RF hLs hLc hLm hRs hRr hR0 => ?_⟩
  · have := hExnz (refl m q.2, refl m q.1) (mem_image_of_mem _ hq)
    rwa [sdet_refl hr m (hEx q hq).1] at this
  have hsetE : insert (m - u) (refl m X ∪ refl m ZE) = refl m (insert u (X ∪ ZE)) := by
    rw [refl_insert, refl_union]
  have hbig : insert (m - u) ((refl m X ∪ refl m ZE) ∪ (refl m X ∪ refl m ZF)) =
      refl m (insert u ((X ∪ ZE) ∪ (X ∪ ZF))) := by
    rw [refl_insert, refl_union, refl_union, refl_union]
  have hrowsE : refl m Y ∪ refl m ZE = refl m (Y ∪ ZE) := (refl_union _ _).symm
  have hrowsF : refl m X ∪ refl m ZF = refl m (X ∪ ZF) := (refl_union _ _).symm
  have hrowsFY : refl m Y ∪ refl m ZF = refl m (Y ∪ ZF) := (refl_union _ _).symm
  have hrows : (refl m Y ∪ refl m ZE) ∪ (refl m Y ∪ refl m ZF) =
      refl m ((Y ∪ ZE) ∪ (Y ∪ ZF)) := by rw [refl_union, refl_union, refl_union]
  have key := H (fun j => Lext (m - j)) (fun i => RF (m - i))
    (fun j hj => hLs _ (by rw [hsetE, mem_refl] at hj; exact hj))
    (fun i hi => by
      rw [hrowsE, mem_refl] at hi
      have := hLc (m - i) hi
      unfold leftImage at this
      unfold rightImage
      rw [hsetE, sum_refl, ← this]
      refine sum_congr rfl fun b _ => ?_
      have e : i - (m - b) = b - (m - i) := by ring
      simp only [sub_sub_cancel]
      rw [e, mul_comm])
    (by simpa using hLm)
    (fun i hi => hRs _ (fun h => hi (by rw [hrowsFY, mem_refl]; exact h)))
    (fun j hj hne => by
      rw [hrowsF, mem_refl] at hj
      have hne' : m - j ≠ r := fun h => hne (by omega)
      have := hRr (m - j) hj hne'
      unfold rightImage at this
      unfold leftImage
      rw [hrowsFY, sum_refl, ← this]
      refine sum_congr rfl fun k _ => ?_
      have e : m - k - j = (m - j) - k := by ring
      simp only [sub_sub_cancel]
      rw [e, mul_comm])
    (by simpa using hR0)
  have hpair : pairing (hSeries hr) ((refl m Y ∪ refl m ZE) ∪ (refl m Y ∪ refl m ZF))
      (insert (m - u) ((refl m X ∪ refl m ZE) ∪ (refl m X ∪ refl m ZF)))
      (fun i => RF (m - i)) (fun j => Lext (m - j)) =
      pairing (hSeries hr) (insert u ((X ∪ ZE) ∪ (X ∪ ZF))) ((Y ∪ ZE) ∪ (Y ∪ ZF)) Lext RF := by
    unfold pairing
    rw [hrows, hbig]
    simp only [sum_refl]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
    have e : m - k - (m - b) = b - k := by ring
    simp only [sub_sub_cancel]
    rw [e]
    ring
  have hsub : refl m ZF ⊆ refl m ZE ↔ ZF ⊆ ZE := by
    constructor
    · intro h x hx
      have h1 : m - x ∈ refl m ZF := mem_refl.mpr (by rw [sub_sub_cancel]; exact hx)
      have := mem_refl.mp (h h1)
      rwa [sub_sub_cancel] at this
    · intro h x hx
      exact mem_refl.mpr (h (mem_refl.mp hx))
  rw [hpair, hsub] at key
  exact key

end Contacts

end SkewRibbonPeriod
