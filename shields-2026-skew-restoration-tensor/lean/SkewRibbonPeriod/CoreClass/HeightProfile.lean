-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CoreClass/HeightProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CoreClass/HeightProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CoreClass/HeightProfile.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.BetaHeights
import SkewGluing.CellProfile

/-!
# The height of a cell diagram is read from its beta lists

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Marked charts, boundary words, and
Jacobi-Trudi data" (`sec:charts`, `eq:height-beta`).

For a profile `P` and a content `k` with `0 ≤ k < ξ_0`, the number of cells on the content-`k`
diagonal of the actual cell diagram `P.cells` is `#{y ∈ Y : y ≤ k} - #{x ∈ X : x ≤ k}`, where `X`
and `Y` are the sets of the beta lists `ξ`, `ζ`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

variable {n : ℕ}

/-- The rows of the content-`k` diagonal of a profile are those with `ζ_i ≤ k < ξ_i`. -/
theorem diagRows_cells (P : Profile n) (k : ℤ) :
    diagRows P.cells k =
      Finset.image (fun i : Fin (n + 1) => ((i : ℕ) : ℤ))
      (Finset.univ.filter fun i : Fin (n + 1) => P.zeta i ≤ k ∧ k < P.xi i) := by
  ext a
  simp only [mem_diagRows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨i, hi, h1, h2⟩ := Profile.mem_cells.1 h
    exact ⟨i, ⟨by omega, by omega⟩, hi⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact Profile.mem_cells.2 ⟨i, rfl, by omega, by omega⟩

/-- A finite set of integers without gaps has `max - min + 1` elements. -/
theorem card_of_gapless (T : Finset ℤ) (hT : T.Nonempty)
    (hg : ∀ x ∈ T, ∀ y ∈ T, ∀ z, x ≤ z → z ≤ y → z ∈ T) :
    (T.card : ℤ) = T.max' hT - T.min' hT + 1 := by
  have : T = Finset.Icc (T.min' hT) (T.max' hT) := by
    ext z
    simp only [Finset.mem_Icc]
    exact ⟨fun h => ⟨T.min'_le z h, T.le_max' z h⟩, fun h =>
      hg _ (T.min'_mem hT) _ (T.max'_mem hT) z h.1 h.2⟩
  conv_lhs => rw [this]
  rw [Int.card_Icc]
  have := T.min'_le _ (T.max'_mem hT)
  omega

/-- `eq:height-beta`: the height of the cell diagram of a profile at a content `0 ≤ k < ξ_0` is
read from the beta lists. -/
theorem height_cells (P : Profile n) {k : ℤ} (hk0 : 0 ≤ k) (hk : k < P.xi 0) :
    SkewGluing.height P.cells k =
      height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) k := by
  set S := Finset.univ.filter fun i : Fin (n + 1) => P.zeta i ≤ k ∧ k < P.xi i with hS
  have hlt : ∀ i, P.zeta i < P.xi i := fun i => by
    have := P.xi_sub_zeta i; have := P.r_pos i; omega
  have hcount : ∀ f : Fin (n + 1) → ℤ, StrictAnti f →
      (((Finset.univ.image f).filter (· ≤ k)).card : ℤ) =
        (Finset.univ.filter fun i : Fin (n + 1) => f i ≤ k).card := by
    intro f hf
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  have hcard : (S.card : ℤ) =
      ((Finset.univ.filter fun i : Fin (n + 1) => P.zeta i ≤ k).card : ℤ) -
        (Finset.univ.filter fun i : Fin (n + 1) => P.xi i ≤ k).card := by
    have hsplit : (Finset.univ.filter fun i : Fin (n + 1) => P.zeta i ≤ k) =
        S ∪ Finset.univ.filter fun i : Fin (n + 1) => P.xi i ≤ k := by
      ext i
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have := hlt i
      omega
    have hdisj : Disjoint S (Finset.univ.filter fun i : Fin (n + 1) => P.xi i ≤ k) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  -- nonemptiness of the diagonal
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    -- the last row with xi > k has zeta > k, so the row below it has xi ≤ k yet xi ≥ zeta > k
    let b := (Finset.univ.filter fun i : Fin (n + 1) => k < P.xi i).max'
      ⟨0, by simp [hk]⟩
    have hb : k < P.xi b := by
      have := Finset.max'_mem (Finset.univ.filter fun i : Fin (n + 1) => k < P.xi i)
        ⟨0, by simp [hk]⟩
      simpa using this
    have hzb : k < P.zeta b := by
      by_contra h
      exact (Finset.notMem_empty b) (hemp ▸ Finset.mem_filter.2
        ⟨Finset.mem_univ _, by omega, hb⟩)
    have hbn : b ≠ Fin.last n := by
      intro h
      rw [h, P.zeta_last] at hzb
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j.castSucc = b := by
      refine ⟨b.castPred hbn, ?_⟩; simp
    have h1 := P.zeta_le_xi_succ j
    rw [hj] at h1
    have h2 : ¬ k < P.xi j.succ := by
      intro h
      have : j.succ ≤ b := Finset.le_max' _ _ (by simpa using h)
      rw [← hj] at this
      exact absurd this (by simp [Fin.le_def])
    omega
  have hgap : ∀ x ∈ diagRows P.cells k, ∀ y ∈ diagRows P.cells k, ∀ z, x ≤ z → z ≤ y →
      z ∈ diagRows P.cells k := by
    intro x hx y hy z hxz hzy
    rw [diagRows_cells] at hx hy ⊢
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hx
    obtain ⟨l, ⟨hl1, hl2⟩, rfl⟩ := hy
    have hz0 : 0 ≤ z := by have := i.isLt; omega
    have hzn : z < n + 1 := by have := l.isLt; omega
    refine ⟨⟨z.toNat, by omega⟩, ⟨?_, ?_⟩, by simp; omega⟩
    · have : i ≤ (⟨z.toNat, by omega⟩ : Fin (n + 1)) := by
        rw [Fin.le_def]; simp only; omega
      exact (P.zeta_strictAnti.antitone this).trans hi1
    · have : (⟨z.toNat, by omega⟩ : Fin (n + 1)) ≤ l := by
        rw [Fin.le_def]; simp only; omega
      exact lt_of_lt_of_le hl2 (P.xi_strictAnti.antitone this)
  have hrows : (diagRows P.cells k).Nonempty := by
    rw [diagRows_cells]; exact hne.image _
  have hc := card_of_gapless _ hrows hgap
  have hcardrows : (diagRows P.cells k).card = S.card := by
    have hinj : Function.Injective fun i : Fin (n + 1) => ((i : ℕ) : ℤ) :=
      fun a b h => Fin.ext (by simpa using h)
    rw [diagRows_cells, Finset.card_image_of_injective _ hinj]
  unfold SkewGluing.height diagHi diagLo height
  rw [dif_pos hrows, dif_pos hrows, ← hc, hcardrows, hcount _ P.zeta_strictAnti,
    hcount _ P.xi_strictAnti, hcard]

end SkewRibbonPeriod
