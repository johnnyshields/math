/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowEquiv.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowSystem
import SkewRestorationClock.Ribbon.Dominance

/-!
# The pairing of the eliminated rows and columns of a window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "Keep each selected opening column and closing
row, eliminating all other proper seats."

In a window of blocks the eliminated columns are the columns other than the two opening seats and
the eliminated rows the rows other than the two closing seats.  Since each seat pair lies in one
block, every block has as many eliminated columns as eliminated rows, so a bijection between them
preserves the block (`exists_window_equiv`).  The square matrix `A` of `window_relation` is the
selected submatrix paired by this bijection; it is lower block triangular.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Finset SkewGluing

section Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- The number of elements of a block of a set with two distinguished elements removed. -/
theorem card_filter_erase_two (W : Finset α) (blk : α → ℕ) (p q : α) (hp : p ∈ W) (hq : q ∈ W)
    (hpq : p ≠ q) (β : ℕ) :
    ((W.filter fun x => x ≠ p ∧ x ≠ q).filter fun x => blk x = β).card +
      (if blk p = β then 1 else 0) + (if blk q = β then 1 else 0) =
      (W.filter fun x => blk x = β).card := by
  have h1 : (W.filter fun x => blk x = β) =
      ((W.filter fun x => x ≠ p ∧ x ≠ q).filter fun x => blk x = β) ∪
        (({p, q} : Finset α).filter fun x => blk x = β) := by
    ext x
    simp only [mem_filter, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, hb⟩
      by_cases h : x = p ∨ x = q
      · exact Or.inr ⟨h, hb⟩
      · push Not at h; exact Or.inl ⟨⟨hx, h⟩, hb⟩
    · rintro (⟨⟨hx, -⟩, hb⟩ | ⟨h, hb⟩)
      · exact ⟨hx, hb⟩
      · rcases h with rfl | rfl
        · exact ⟨hp, hb⟩
        · exact ⟨hq, hb⟩
  have h2 : Disjoint ((W.filter fun x => x ≠ p ∧ x ≠ q).filter fun x => blk x = β)
      (({p, q} : Finset α).filter fun x => blk x = β) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_insert, mem_singleton] at hx hx'
    rcases hx'.1 with rfl | rfl
    · exact hx.1.2.1 rfl
    · exact hx.1.2.2 rfl
  have hB : (({p, q} : Finset α).filter fun x => blk x = β).card =
      (if blk p = β then 1 else 0) + (if blk q = β then 1 else 0) := by
    by_cases hbp : blk p = β <;> by_cases hbq : blk q = β <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hbp, hbq, hpq]
  rw [h1, Finset.card_union_of_disjoint h2, hB]
  ring

/-- **A block-preserving pairing of the eliminated columns and rows.** -/
theorem exists_window_equiv (blk : α → ℕ) (W : Finset α) (cl cκ rl rκ : α)
    (hcl : cl ∈ W) (hcκ : cκ ∈ W) (hrl : rl ∈ W) (hrκ : rκ ∈ W) (hc : cl ≠ cκ) (hr : rl ≠ rκ)
    (hl : blk cl = blk rl) (hκ : blk cκ = blk rκ) :
    ∃ τ : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} ≃ {x // x ∈ W.filter fun x => x ≠ rl ∧ x ≠ rκ},
      ∀ x, blk (τ x).1 = blk x.1 := by
  classical
  set Ec := W.filter fun x => x ≠ cl ∧ x ≠ cκ with hEc
  set Er := W.filter fun x => x ≠ rl ∧ x ≠ rκ with hEr
  have hcard : ∀ β : ℕ, Fintype.card {x : Ec // blk x.1 = β} =
      Fintype.card {x : Er // blk x.1 = β} := by
    intro β
    have e1 : Fintype.card {x : Ec // blk x.1 = β} = (Ec.filter fun x => blk x = β).card := by
      rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ Ec)
        (fun x => blk x = β))]
      rw [Fintype.card_subtype]
      congr 1
      ext x; simp [mem_filter]
    have e2 : Fintype.card {x : Er // blk x.1 = β} = (Er.filter fun x => blk x = β).card := by
      rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ Er)
        (fun x => blk x = β))]
      rw [Fintype.card_subtype]
      congr 1
      ext x; simp [mem_filter]
    have a1 : (Ec.filter fun x => blk x = β).card + (if blk cl = β then 1 else 0) +
        (if blk cκ = β then 1 else 0) = (W.filter fun x => blk x = β).card :=
      card_filter_erase_two W blk cl cκ hcl hcκ hc β
    have a2 : (Er.filter fun x => blk x = β).card + (if blk rl = β then 1 else 0) +
        (if blk rκ = β then 1 else 0) = (W.filter fun x => blk x = β).card :=
      card_filter_erase_two W blk rl rκ hrl hrκ hr β
    rw [e1, e2]
    have : (if blk cl = β then 1 else 0) + (if blk cκ = β then 1 else 0) =
        (if blk rl = β then 1 else 0) + (if blk rκ = β then 1 else 0) := by
      rw [hl, hκ]
    omega
  refine ⟨Equiv.ofFiberEquiv (f := fun x : Ec => blk x.1) (g := fun x : Er => blk x.1)
    (fun β => Fintype.equivOfCardEq (hcard β)), fun x => ?_⟩
  exact Equiv.ofFiberEquiv_map (f := fun x : Ec => blk x.1) (g := fun x : Er => blk x.1) _ x

end Equiv

section Det

open Matrix

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **A block lower triangular matrix has nonzero value at the pole when its diagonal blocks do.** -/
theorem evalAt_det_ne_zero {b : ℕ+} {c₀ : KK} (A : Matrix E E Lambda) (β : E → ℕ)
    (hA : ∀ x y, β x < β y → A x y = 0)
    (hfib : ∀ a ∈ Finset.univ.image (fun x => OrderDual.toDual (β x)),
      evalAt b c₀ (A.toSquareBlock (fun x => OrderDual.toDual (β x)) a).det ≠ 0) :
    evalAt b c₀ A.det ≠ 0 := by
  have hbt : A.BlockTriangular (fun x => OrderDual.toDual (β x)) := fun x y h =>
    hA x y (OrderDual.toDual_lt_toDual.mp h)
  rw [hbt.det, map_prod]
  exact Finset.prod_ne_zero_iff.mpr hfib

/-- The determinant of a fiber that contains a whole block, up to the sign of a permutation. -/
theorem evalAt_det_fiber_full {b : ℕ+} {c₀ : KK} {α : Type*} [Fintype α] [DecidableEq α]
    (blk : α → ℕ) (MatΛ : Matrix α α Lambda) (κ' ρ : E → α) (hκinj : Function.Injective κ')
    (hρinj : Function.Injective ρ) (hblk : ∀ x, blk (ρ x) = blk (κ' x)) (k : ℕ)
    (hκsurj : ∀ c, blk c = k → ∃ x, κ' x = c) (hρsurj : ∀ c, blk c = k → ∃ x, ρ x = c)
    (hdet : evalAt b c₀ (MatΛ.toSquareBlock blk k).det ≠ 0) :
    evalAt b c₀ ((Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).toSquareBlock
      (fun x => OrderDual.toDual (blk (κ' x))) (OrderDual.toDual k)).det ≠ 0 := by
  classical
  let F := {x : E // OrderDual.toDual (blk (κ' x)) = OrderDual.toDual k}
  let B := {c : α // blk c = k}
  have hF : ∀ x : F, blk (κ' x.1) = k := fun x => OrderDual.toDual.injective x.2
  let κk : F ≃ B := Equiv.ofBijective (fun x => ⟨κ' x.1, hF x⟩) ⟨fun x y h => Subtype.ext
    (hκinj (congrArg Subtype.val h)), fun c => by
      obtain ⟨x, hx⟩ := hκsurj c.1 c.2
      exact ⟨⟨x, by rw [hx]; exact congrArg OrderDual.toDual c.2⟩, Subtype.ext hx⟩⟩
  let ρk : F ≃ B := Equiv.ofBijective (fun x => ⟨ρ x.1, by rw [hblk]; exact hF x⟩)
    ⟨fun x y h => Subtype.ext (hρinj (congrArg Subtype.val h)), fun c => by
      obtain ⟨x, hx⟩ := hρsurj c.1 c.2
      exact ⟨⟨x, by rw [← hblk, hx]; exact congrArg OrderDual.toDual c.2⟩, Subtype.ext hx⟩⟩
  let σ : Equiv.Perm B := κk.symm.trans ρk
  have hAk : (Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).toSquareBlock
      (fun x => OrderDual.toDual (blk (κ' x))) (OrderDual.toDual k) =
      ((MatΛ.toSquareBlock blk k).submatrix σ id).submatrix κk κk := by
    refine Matrix.ext fun x y => ?_
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply, id_eq, σ,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [hAk, Matrix.det_submatrix_equiv_self, Matrix.det_permute, map_mul]
  refine mul_ne_zero ?_ hdet
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end Det

end SkewRestorationClock.Ribbon
