-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/RowExtension.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.Leading.Extension

/-!
# The row-extension mirror of the column-extension lemma

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `lem:column-extension`, its row-extension mirror).

Reflecting labels by `x ↦ m - x` and transposing preserves the moment differences and interchanges
rows with columns, the global row `m` with the global column `0`, and the contact `(m, t)` with
`(r, 0)`.  `row_extension` is `column_extension` transported along this reflection: `L_ext` is the
vector on the rows of `E` and an extra row `u` that annihilates every column of `E`, normalized at
the row `m`, and `R_F^r` is the row-`r` contact vector of `F`, normalized at the column `0`.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {X Y ZE ZF : Finset ℤ} {m r u : ℤ}

/-- Reflection of a finite set of labels, `x ↦ m - x`. -/
def refl (m : ℤ) (S : Finset ℤ) : Finset ℤ := S.image fun x => m - x

theorem mem_refl {m : ℤ} {S : Finset ℤ} {x : ℤ} : x ∈ refl m S ↔ m - x ∈ S := by
  unfold refl
  simp only [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · intro h
    exact ⟨m - x, h, by ring⟩

theorem refl_union {m : ℤ} (S T : Finset ℤ) : refl m (S ∪ T) = refl m S ∪ refl m T := by
  ext x; simp [mem_refl]

theorem refl_insert {m : ℤ} (a : ℤ) (S : Finset ℤ) : refl m (insert a S) = insert (m - a) (refl m S) := by
  ext x
  simp only [mem_refl, mem_insert]
  have : (m - x = a) ↔ (x = m - a) := by omega
  rw [this]

theorem sum_refl {m : ℤ} (S : Finset ℤ) (F : ℤ → HahnSeries ℤ ℝ) :
    ∑ x ∈ refl m S, F x = ∑ x ∈ S, F (m - x) := by
  unfold refl
  rw [sum_image]
  intro a _ b _ h
  simpa using h

theorem refl_disjoint {m : ℤ} {S T : Finset ℤ} (h : Disjoint S T) : Disjoint (refl m S) (refl m T) := by
  rw [Finset.disjoint_left] at h ⊢
  intro a ha hb
  rw [mem_refl] at ha hb
  exact h ha hb

theorem Heights.reflect {X Y : Finset ℤ} {m : ℤ} (H : Heights X Y m) (hm : 1 ≤ m) :
    Heights (refl m Y) (refl m X) m := by
  have hYm : ∀ y ∈ Y, y ≤ m - 1 := by
    intro y hy
    by_contra hh
    have hyy : y = m := by have := (H.Y_sub y hy).2; omega
    have hp := H.pos m hm le_rfl
    have e1 : cnt X m ≤ 1 := by
      unfold cnt
      refine (card_le_one.mpr fun a ha b hb => ?_)
      simp only [mem_filter] at ha hb
      have := (H.X_sub a ha.1).2
      have := (H.X_sub b hb.1).2
      omega
    have e2 : 1 ≤ cnt Y m := by
      unfold cnt
      exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, by omega⟩⟩
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold refl
    rw [card_image_of_injective _ (fun a b h => by simpa using h),
      card_image_of_injective _ (fun a b h => by simpa using h)]
    exact H.card_eq.symm
  · intro x hx
    rw [mem_refl] at hx
    have := H.Y_sub _ hx
    have := hYm _ hx
    omega
  · intro y hy
    rw [mem_refl] at hy
    have := H.X_sub _ hy
    omega
  · intro x hx1 hxm
    have hcard : ∀ S : Finset ℤ, ∀ k : ℤ, (S.filter (fun y => k ≤ y)).card +
        (S.filter (fun y => y < k)).card = S.card := fun S k => by
      rw [← card_union_of_disjoint]
      · congr 1
        ext s
        simp only [mem_union, mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro h; by_cases hk : k ≤ s
          · exact Or.inl ⟨h, hk⟩
          · exact Or.inr ⟨h, by omega⟩
      · rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [mem_filter] at h1 h2
        omega
    have key := H.pos (m - x + 1) (by omega) (by omega)
    have hc : ∀ S : Finset ℤ, cnt (refl m S) x = (S.filter (fun y => y ≤ m - x)).card := by
      intro S
      unfold cnt refl
      rw [Finset.filter_image, card_image_of_injective _ (fun a b h => by simpa using h)]
      congr 1
      ext s
      simp only [mem_filter]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    have hl : ∀ S : Finset ℤ, (S.filter (fun y => y < m - x + 1)) = S.filter (fun y => y ≤ m - x) := by
      intro S; ext s; simp only [mem_filter]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    rw [hc, hc]
    have a1 := hcard X (m - x + 1)
    have a2 := hcard Y (m - x + 1)
    rw [hl] at a1 a2
    have := H.card_eq
    unfold cnt at key
    omega

/-- `lem:column-extension`, row-extension mirror. -/
theorem row_extension (S : StandingF X Y ZE ZF m r 0) (hu0 : 0 ≤ u) (hur : u < r)
    (huX : u ∉ X) (huE : u ∉ ZE) (huF : u ∉ ZF) (hdom : ∀ z ∈ ZF \ ZE, u < z ∧ z < r) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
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
  obtain ⟨hr, hneg, H⟩ := column_extension E' (fun z hz => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
    have := hdom (m - z) (mem_sdiff.mpr ⟨mem_refl.mp h1, fun h => h2 (mem_refl.mpr h)⟩)
    omega)
  refine ⟨hr, hneg, fun Lext RF hLs hLc hLm hRs hRr hR0 => ?_⟩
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
