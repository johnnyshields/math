-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/RibbonBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/RibbonBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/RibbonBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.Ribbon

/-!
# The ribbon polynomial in row-boundary coordinates

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:cell-coarsenings`.

A ribbon with row boundaries `P` (`P 0 = 0`, strictly increasing) and `n` rows has area `P n` and
cut set `{P k : 0 < k < n}`.  `ribQ_image_eq` rewrites its coarsening polynomial as the signed sum,
over the contiguous partitions of the rows, of the products of `H_{P a - P b}` over the blocks.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

/-- The product of `H_{P a - P b}` over consecutive pairs of a descending cut list. -/
noncomputable def boundaryProd (P : ℕ → ℤ) (l : List ℕ) : CompleteRing :=
  ((l.zip l.tail).map fun p => complete (P p.1 - P p.2)).prod

theorem boundaryProd_cutList_insert (P : ℕ → ℤ) (n i : ℕ) (K : Finset ℕ) (hK : ∀ k ∈ K, k < i) :
    boundaryProd P (cutList (insert i K) n) = complete (P n - P i) * boundaryProd P (cutList K i) := by
  have hi : i ∉ K := fun h => lt_irrefl _ (hK i h)
  unfold boundaryProd cutList
  rw [Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (hK b hb).le) hi]
  simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.map_cons, List.prod_cons]

theorem P_nonneg {P : ℕ → ℤ} (hP : StrictMono P) (hP0 : P 0 = 0) (k : ℕ) : 0 ≤ P k := by
  rw [← hP0]; exact hP.monotone (Nat.zero_le k)

theorem ribMon_image {P : ℕ → ℤ} (hP : StrictMono P) (hP0 : P 0 = 0) :
    ∀ (K : Finset ℕ) (n : ℕ), (∀ k ∈ K, 0 < k ∧ k < n) →
      ribMon (P n).toNat (K.image fun k => (P k).toNat) = boundaryProd P (cutList K n) := by
  intro K
  induction K using Finset.induction_on_max with
  | empty =>
    intro n _
    have h := Int.toNat_of_nonneg (P_nonneg hP hP0 n)
    rw [Finset.image_empty, ribMon_empty]
    unfold boundaryProd cutList
    simp [hP0, h]
  | insert a s hlt ih =>
    intro n hK
    have ha := hK a (Finset.mem_insert_self _ _)
    have hs : ∀ k ∈ s, k < a := hlt
    have hlt' : ∀ x ∈ s.image (fun k => (P k).toNat), x < (P a).toNat := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have h1 := hP (hs k hk)
      have h2 := P_nonneg hP hP0 k
      omega
    rw [Finset.image_insert, ribMon_insert _ _ _ hlt',
      boundaryProd_cutList_insert P n a s hs,
      ih a (fun k hk => ⟨(hK k (Finset.mem_insert_of_mem hk)).1, hs k hk⟩)]
    have e1 := Int.toNat_of_nonneg (P_nonneg hP hP0 n)
    have e2 := Int.toNat_of_nonneg (P_nonneg hP hP0 a)
    congr 2
    omega

/-- **The ribbon polynomial in row-boundary coordinates.** -/
theorem ribQ_image_eq {P : ℕ → ℤ} (hP : StrictMono P) (hP0 : P 0 = 0) (n : ℕ) :
    ribQ ((Ioo 0 n).image fun k => (P k).toNat) (P n).toNat =
      ∑ K ∈ (Ioo 0 n).powerset, (-1 : CompleteRing) ^ K.card * boundaryProd P (cutList K n) := by
  unfold ribQ
  have hf : (Ioo 0 (P n).toNat).filter (· ∈ (Ioo 0 n).image fun k => (P k).toNat) =
      (Ioo 0 n).image fun k => (P k).toNat := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have h1 := hP hk1
      have h2 := hP hk2
      have h3 := P_nonneg hP hP0 k
      refine ⟨⟨?_, ?_⟩, k, ⟨hk1, hk2⟩, rfl⟩ <;> omega
  have hinj : Function.Injective (fun k : ℕ => (P k).toNat) := by
    intro x y hxy
    have h1 := P_nonneg hP hP0 x
    have h2 := P_nonneg hP hP0 y
    have : P x = P y := by simp only at hxy; omega
    exact hP.injective this
  rw [hf, Finset.powerset_image, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro K hK
    rw [Finset.mem_powerset] at hK
    rw [Finset.card_image_of_injective _ hinj,
      ribMon_image hP hP0 K n (fun k hk => Finset.mem_Ioo.mp (hK hk))]
  · intro A _ B _ h
    exact Finset.image_injective hinj h

end SkewRibbonPeriod
