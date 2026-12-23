/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SkewCount.lean (spanning ribbon head inclusions)
import Shields.Combinatorics.Young.JacobiTrudi
import Shields.Combinatorics.Young.LGVTableau

/-!
# Standard fillings give many tableaux

Formalizes the lower bound used for the exponential specialization in
`shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "distinct entries give the standard tableaux times `C(L, m)`".

`choose_le_card_skew`: for a skew shape `λ/μ` with `m` cells, the number of semistandard tableaux
with entries below `b` is at least `C(b, m)`: the row-major (lexicographic) order of the cells is a
standard filling, and an `m`-subset of `[b]` is assigned to the cells in that order.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Shields Finset

/-- The lexicographic order on cells (rows first). -/
def lexLt (c d : ℕ × ℕ) : Prop := c.1 < d.1 ∨ (c.1 = d.1 ∧ c.2 < d.2)

theorem lexLt_trans {a b c : ℕ × ℕ} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  unfold lexLt at *; omega

theorem lexLt_irrefl (a : ℕ × ℕ) : ¬ lexLt a a := by unfold lexLt; omega

theorem lexLt_total {a b : ℕ × ℕ} (h : a ≠ b) : lexLt a b ∨ lexLt b a := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold lexLt
  simp only [ne_eq, Prod.mk.injEq, not_and] at h
  simp only
  omega

/-- The row-major rank of a cell in a finite set of cells. -/
noncomputable def cellRank (C : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : ℕ := by
  classical
  exact (C.filter fun d => lexLt d c).card

theorem cellRank_lt {C : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ C) : cellRank C c < C.card := by
  classical
  unfold cellRank
  have hsub : (C.filter fun d => lexLt d c) ⊆ C.erase c := fun d hd => by
    obtain ⟨hdC, hdl⟩ := mem_filter.mp hd
    exact mem_erase.mpr ⟨fun h => lexLt_irrefl c (h ▸ hdl), hdC⟩
  have := card_le_card hsub
  rw [card_erase_of_mem hc] at this
  have : 0 < C.card := card_pos.mpr ⟨c, hc⟩
  omega

theorem cellRank_strictMono {C : Finset (ℕ × ℕ)} {c d : ℕ × ℕ} (hc : c ∈ C) (h : lexLt c d) :
    cellRank C c < cellRank C d := by
  classical
  unfold cellRank
  refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · obtain ⟨hxC, hxl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxC, lexLt_trans hxl h⟩
  · have := hsub (mem_filter.mpr ⟨hc, h⟩)
    exact lexLt_irrefl c (mem_filter.mp this).2

theorem cellRank_injOn (C : Finset (ℕ × ℕ)) : Set.InjOn (cellRank C) ↑C := by
  intro c hc d hd h
  by_contra hne
  rcases lexLt_total hne with h1 | h1
  · exact absurd h (cellRank_strictMono hc h1).ne
  · exact absurd h.symm (cellRank_strictMono hd h1).ne

theorem exists_cell_rank (C : Finset (ℕ × ℕ)) {t : ℕ} (ht : t < C.card) :
    ∃ c ∈ C, cellRank C c = t := by
  classical
  have himg : C.image (cellRank C) = range C.card := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (cellRank_lt hc)
    · rw [card_image_of_injOn (cellRank_injOn C), card_range]
  have : t ∈ C.image (cellRank C) := by rw [himg]; exact mem_range.mpr ht
  obtain ⟨c, hc, h⟩ := mem_image.mp this
  exact ⟨c, hc, h⟩

/-- The tableau of `λ/μ` that fills the cells, in row-major order, with the increasing
enumeration of an `m`-subset of `[b]`. -/
noncomputable def skewOfSubset (lam mu : YoungDiagram) {b : ℕ} (S : Finset ℕ)
    (hS : S.card = (skewCells lam mu).card) (hb : S ⊆ range b) : BoundedSkewSSYT lam mu b := by
  classical
  refine ⟨⟨fun i j => if h : (i, j) ∈ skewCells lam mu then
      S.orderEmbOfFin hS ⟨cellRank (skewCells lam mu) (i, j), cellRank_lt h⟩ else 0,
    fun {i j₁ j₂} h12 hlam hmu => ?_, fun {i₁ i₂ j} h12 hlam hmu => ?_, fun {i j} h => ?_⟩, ?_⟩
  · obtain ⟨c1, c2⟩ := mem_skewCells_of_row h12 hlam hmu
    simp only [dif_pos c1, dif_pos c2]
    exact (S.orderEmbOfFin hS).monotone
      (show (⟨_, cellRank_lt c1⟩ : Fin _) ≤ ⟨_, cellRank_lt c2⟩ from
      (cellRank_strictMono (c := (i, j₁)) (d := (i, j₂)) c1 (Or.inr ⟨rfl, h12⟩)).le)
  · obtain ⟨c1, c2⟩ := mem_skewCells_of_col h12 hlam hmu
    simp only [dif_pos c1, dif_pos c2]
    exact (S.orderEmbOfFin hS).strictMono
      (show (⟨_, cellRank_lt c1⟩ : Fin _) < ⟨_, cellRank_lt c2⟩ from
      cellRank_strictMono (c := (i₁, j)) (d := (i₂, j)) c1 (Or.inl h12))
  · exact dif_neg h
  · intro i j hc
    change (if h : (i, j) ∈ skewCells lam mu then
      S.orderEmbOfFin hS ⟨cellRank (skewCells lam mu) (i, j), cellRank_lt h⟩ else 0) < b
    rw [dif_pos hc]
    exact mem_range.mp (hb (S.orderEmbOfFin_mem hS _))

theorem skewOfSubset_apply (lam mu : YoungDiagram) {b : ℕ} (S : Finset ℕ)
    (hS : S.card = (skewCells lam mu).card) (hb : S ⊆ range b) {i j : ℕ}
    (hc : (i, j) ∈ skewCells lam mu) :
    skewOfSubset lam mu S hS hb i j =
      S.orderEmbOfFin hS ⟨cellRank (skewCells lam mu) (i, j), cellRank_lt hc⟩ := by
  classical
  show (if h : (i, j) ∈ skewCells lam mu then _ else 0) = _
  rw [dif_pos hc]

theorem choose_le_card_skew (lam mu : YoungDiagram) (b : ℕ) :
    Nat.choose b (skewCells lam mu).card ≤ Fintype.card (BoundedSkewSSYT lam mu b) := by
  classical
  set m := (skewCells lam mu).card with hm
  let F : {S // S ∈ powersetCard m (range b)} → BoundedSkewSSYT lam mu b := fun S =>
    skewOfSubset lam mu S.1 (mem_powersetCard.mp S.2).2 (mem_powersetCard.mp S.2).1
  have hinj : Function.Injective F := by
    intro S S' h
    apply Subtype.ext
    have e : ∀ t (ht : t < m), S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2 ⟨t, ht⟩ =
        S'.1.orderEmbOfFin (mem_powersetCard.mp S'.2).2 ⟨t, ht⟩ := fun t ht => by
      obtain ⟨c, hc, hrc⟩ := exists_cell_rank (skewCells lam mu) ht
      have := congrArg (fun T : BoundedSkewSSYT lam mu b => T.1 c.1 c.2) h
      simp only [F, skewOfSubset_apply _ _ _ _ _
        (show (c.1, c.2) ∈ skewCells lam mu from hc)] at this
      simpa [hrc] using this
    have r1 := Finset.range_orderEmbOfFin S.1 (mem_powersetCard.mp S.2).2
    have r2 := Finset.range_orderEmbOfFin S'.1 (mem_powersetCard.mp S'.2).2
    apply Finset.coe_injective
    rw [← r1, ← r2]
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, (e j j.2).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, (e j j.2)⟩
  have := Fintype.card_le_of_injective F hinj
  simpa [Fintype.card_coe, card_powersetCard] using this

end SkewRestorationClock.Domino
