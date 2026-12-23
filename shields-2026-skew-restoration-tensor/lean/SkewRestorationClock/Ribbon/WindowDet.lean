/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowDet.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowBlocks
import SkewRestorationClock.Ribbon.ColorOrder

/-!
# The eliminated square of a window is invertible

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "The eliminated diagonal blocks ... invertible".

`window_det_ne_zero`: let `Mat` be a square matrix over a field with a left inverse `Lm` that is lower
block triangular, and take a window of blocks with two seat columns `cl`, `cκ` and two seat rows
`rl`, `rκ`, with `Lm[cl, rl] ≠ 0`, `Lm[cκ, rκ] ≠ 0` and `cl` in an earlier block than `rκ`.  The
square `A` of the rows and columns of the window other than the seats, paired by any bijection, has
nonzero determinant.  (A null vector of `A`, extended by zero at the seats and outside the window,
is mapped by `Mat` to a vector supported on the two seat rows and the later blocks; applying `Lm`
and reading the seat columns gives zero, since `Lm` is triangular.)

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Matrix

section Det

variable {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]

theorem window_det_ne_zero (blk : α → ℕ) (Mat Lm : Matrix α α K) (hLM : Lm * Mat = 1)
    (hlow : ∀ r c, blk r < blk c → Mat r c = 0)
    (hLlow : ∀ c r, blk c < blk r → Lm c r = 0) {lo hi : ℕ} (cl cκ rl rκ : α)
    (hcl : lo ≤ blk cl ∧ blk cl ≤ hi) (hcκ : lo ≤ blk cκ ∧ blk cκ ≤ hi)
    (hrl : lo ≤ blk rl ∧ blk rl ≤ hi) (hrκ : lo ≤ blk rκ ∧ blk rκ ≤ hi)
    (hlκ : blk cl < blk rκ) (hrne : rl ≠ rκ) (hLl : Lm cl rl ≠ 0) (hLκ : Lm cκ rκ ≠ 0)
    {E : Type*} [Fintype E] [DecidableEq E] (κ' ρ : E → α) (hκinj : Function.Injective κ')
    (hρinj : Function.Injective ρ)
    (hκrange : ∀ c, (lo ≤ blk c ∧ blk c ≤ hi ∧ c ≠ cl ∧ c ≠ cκ) ↔ ∃ e, κ' e = c)
    (hρrange : ∀ r, (lo ≤ blk r ∧ blk r ≤ hi ∧ r ≠ rl ∧ r ≠ rκ) ↔ ∃ e, ρ e = r) :
    (Matrix.of fun e e' => Mat (ρ e) (κ' e')).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set w : α → K := Function.extend κ' v 0 with hw
  have hwκ : ∀ e, w (κ' e) = v e := fun e => hκinj.extend_apply v 0 e
  have hwout : ∀ c, (¬ ∃ e, κ' e = c) → w c = 0 := fun c hc => by
    rw [hw, Function.extend_apply' _ _ _ hc]; rfl
  -- the image of `w`
  set t : α → K := Mat *ᵥ w with ht
  have hrow : ∀ e, t (ρ e) = 0 := by
    intro e
    have : t (ρ e) = ∑ c, Mat (ρ e) c * w c := rfl
    rw [this, ← Fintype.sum_of_injective κ' hκinj (fun e' => Mat (ρ e) (κ' e') * v e')
      (fun c => Mat (ρ e) c * w c) (fun c hc => by
        rw [hwout c (fun ⟨e', h⟩ => hc ⟨e', h⟩), mul_zero]) (fun e' => by rw [hwκ])]
    have := congrFun hv e
    simpa [Matrix.mulVec, dotProduct] using this
  have hearly : ∀ r, blk r < lo → t r = 0 := by
    intro r hr
    have : t r = ∑ c, Mat r c * w c := rfl
    rw [this]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : ∃ e, κ' e = c
    · obtain ⟨e, rfl⟩ := hc
      have := ((hκrange (κ' e)).mpr ⟨e, rfl⟩).1
      rw [hlow r (κ' e) (by omega), zero_mul]
    · rw [hwout c hc, mul_zero]
  have hrepr : ∀ c, w c = ∑ r, Lm c r * t r := by
    intro c
    have := congrFun (congrArg (fun M => M *ᵥ w) hLM) c
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at this
    rw [← this]; rfl
  have hwin : ∀ c, lo ≤ blk c → blk c ≤ hi →
      w c = Lm c rl * t rl + Lm c rκ * t rκ := by
    intro c hc1 hc2
    rw [hrepr c, ← Finset.sum_subset (Finset.subset_univ ({rl, rκ} : Finset α))]
    · rw [Finset.sum_pair hrne]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      by_cases h1 : blk r < lo
      · rw [hearly r h1, mul_zero]
      · by_cases h2 : hi < blk r
        · rw [hLlow c r (by omega), zero_mul]
        · obtain ⟨e, he⟩ := (hρrange r).mp ⟨by omega, by omega, hr.1, hr.2⟩
          rw [← he, hrow e, mul_zero]
  have hwcl : w cl = 0 := hwout cl (fun ⟨e, h⟩ => ((hκrange cl).mpr ⟨e, h⟩).2.2.1 rfl)
  have hwcκ : w cκ = 0 := hwout cκ (fun ⟨e, h⟩ => ((hκrange cκ).mpr ⟨e, h⟩).2.2.2 rfl)
  have h1 := hwin cl hcl.1 hcl.2
  rw [hwcl, hLlow cl rκ hlκ, zero_mul, add_zero] at h1
  have htl : t rl = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hLl
    · exact h
  have h2 := hwin cκ hcκ.1 hcκ.2
  rw [hwcκ, htl, mul_zero, zero_add] at h2
  have htκ : t rκ = 0 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact absurd h hLκ
    · exact h
  apply hv0
  funext e
  have := hwin (κ' e) ((hκrange (κ' e)).mpr ⟨e, rfl⟩).1 ((hκrange (κ' e)).mpr ⟨e, rfl⟩).2.1
  rw [hwκ, htl, htκ] at this
  simpa using this


end Det

section Fiber

open SkewGluing

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **A fiber determinant from the determinant of a block triangular matrix.**  If `det A ≠ 0` and
the entries of the fiber are free of the pole letter, the fiber determinant has nonzero value at
the pole. -/
theorem evalAt_det_fiber_of_det (b : ℕ+) (c : KK) (A : Matrix E E Lambda) (β : E → ℕ)
    (hA : ∀ x y, β x < β y → A x y = 0) (hD : A.det ≠ 0) (k : ℕ)
    (hfree : ∀ x y, β x = k → β y = k → b ∉ (A x y).vars) :
    evalAt b c (A.toSquareBlock (fun x => OrderDual.toDual (β x)) (OrderDual.toDual k)).det ≠ 0 := by
  classical
  have hbt : A.BlockTriangular (fun x => OrderDual.toDual (β x)) := fun x y h =>
    hA x y (OrderDual.toDual_lt_toDual.mp h)
  by_cases hk : OrderDual.toDual k ∈ Finset.univ.image (fun x => OrderDual.toDual (β x))
  · have hne : (A.toSquareBlock (fun x => OrderDual.toDual (β x)) (OrderDual.toDual k)).det ≠ 0 := by
      rw [hbt.det] at hD
      exact (Finset.prod_ne_zero_iff.mp hD) _ hk
    refine evalAt_det_fiber_free b c A (fun x => OrderDual.toDual (β x)) (OrderDual.toDual k)
      (fun x y hx hy => hfree x y (OrderDual.toDual.injective hx) (OrderDual.toDual.injective hy)) hne
  · have hemp : IsEmpty {x // OrderDual.toDual (β x) = OrderDual.toDual k} := ⟨fun x => hk
      (Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, x.2⟩)⟩
    rw [Matrix.det_isEmpty, map_one]
    exact one_ne_zero

end Fiber

end SkewRestorationClock.Ribbon
