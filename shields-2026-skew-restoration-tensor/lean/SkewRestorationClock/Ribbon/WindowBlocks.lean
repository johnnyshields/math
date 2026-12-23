/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowBlocks.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowEquiv

/-!
# The reduced relation of a window from the facts about its blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "The eliminated diagonal blocks are proper parts of
the selected color and full nonselected components, regular and invertible on the normal by
irreducibility."

`window_relation_blocks` is `window_relation` with its analytic hypotheses replaced by facts about
the blocks of the window.  The eliminated equations are paired with the eliminated columns by a
block-preserving bijection `τ` (`exists_window_equiv`).  The facts used:

* the entries of the window other than the corner `(rκ, cl)` are in the letters below `h_j`,
  and the corner is `h_j`;
* every window block other than the two seat blocks has a determinant with nonzero value at the
  pole (`hfull`), and so has each seat block with its two seats removed (`hseat`);
* the unit forcing at the seat row `rκ` has a solution `y`, supported on the blocks from the
  window on and vanishing at the left seat column, with `ι(y_{cκ}) = T⁻¹` (`hext`: the extreme
  entry of the seat block, `extreme_expansion`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open HahnSeries SkewGluing SkewRestorationClock.Operators Matrix Finset

section Blocks

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The reduced relation of a window.** -/
theorem window_relation_blocks {b j : ℕ+} {c₀ : KK} (hc₀ : c₀ ∈ lowSub b j) (hjb : j ≠ b)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c₀ p)
    (blk : α → ℕ) (MatΛ : Matrix α α Lambda)
    (hlow : ∀ r c, blk r < blk c → MatΛ r c = 0) (u f : α → LambdaField)
    (hsolve : ∀ r, ∑ c, algebraMap Lambda LambdaField (MatΛ r c) * u c = f r)
    {lo hi : ℕ} (W : Finset α) (hW : ∀ c, c ∈ W ↔ lo ≤ blk c ∧ blk c ≤ hi)
    (cl cκ rl rκ : α) (hcl : lo ≤ blk cl ∧ blk cl ≤ hi)
    (hcκ : lo ≤ blk cκ ∧ blk cκ ≤ hi) (hrκ : lo ≤ blk rκ ∧ blk rκ ≤ hi) (hne : cl ≠ cκ)
    (hbl : blk cl = blk rl) (hbκ : blk cκ = blk rκ)
    (τ : {x // x ∈ W.filter
        fun x => x ≠ cl ∧ x ≠ cκ} ≃
      {x // x ∈ W.filter
        fun x => x ≠ rl ∧ x ≠ rκ})
    (hτ : ∀ x, blk (τ x).1 = blk x.1)
    (hdl : MatΛ rκ cl = MvPolynomial.X j)
    (hvars : ∀ r c, lo ≤ blk r → blk r ≤ hi → lo ≤ blk c → blk c ≤ hi → ¬ (r = rκ ∧ c = cl) →
      ∀ k ∈ (MatΛ r c).vars, k < j)
    (hfull : ∀ k, lo ≤ k → k ≤ hi → k ≠ blk cl → k ≠ blk cκ → (∃ c, blk c = k) →
      evalAt b c₀ (MatΛ.toSquareBlock blk k).det ≠ 0)
    (hseat : ∀ k, (k = blk cl ∨ k = blk cκ) →
      evalAt b c₀ ((Matrix.of fun e e' => MatΛ (τ e).1 e'.1).toSquareBlock
        (fun x => OrderDual.toDual (blk x.1)) (OrderDual.toDual k)).det ≠ 0)
    (y : α → LambdaField)
    (hy : ∀ r, ∑ c, algebraMap Lambda LambdaField (MatΛ r c) * y c = if r = rκ then 1 else 0)
    (hylow : ∀ c, blk c < lo → y c = 0) (hyl : y cl = 0)
    (hext : ι (y cκ) = HahnSeries.single (-1 : ℤ) (1 : KK)) {a : ℤ}
    (hFr : PoleLE (ι (f rκ - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo),
      algebraMap Lambda LambdaField (MatΛ rκ c) * u c)) a)
    (hFE : ∀ e : {x // x ∈ W.filter
        fun x => x ≠ cl ∧ x ≠ cκ},
      PoleLE (ι (f (τ e).1 - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo),
        algebraMap Lambda LambdaField (MatΛ (τ e).1 c) * u c)) a) :
    ∃ s g : LaurentSeries KK,
      (∃ σ : PowerSeries KK, s = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ) ∧
      PoleLE g a ∧ s * ι (u cl) + HahnSeries.single (1 : ℤ) (1 : KK) * ι (u cκ) = g := by
  classical
  have hmemW := hW
  let κ' : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} → α := fun x => x.1
  let ρ : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} → α := fun x => (τ x).1
  have hκinj : Function.Injective κ' := Subtype.val_injective
  have hρinj : Function.Injective ρ := fun x y h => τ.injective (Subtype.ext h)
  have hmemE : ∀ x : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ},
      lo ≤ blk x.1 ∧ blk x.1 ≤ hi ∧ x.1 ≠ cl ∧ x.1 ≠ cκ := fun x => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp x.2
    exact ⟨((hmemW _).mp h1).1, ((hmemW _).mp h1).2, h2, h3⟩
  have hmemR : ∀ x : {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ},
      lo ≤ blk (τ x).1 ∧ blk (τ x).1 ≤ hi ∧ (τ x).1 ≠ rl ∧ (τ x).1 ≠ rκ := fun x => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp (τ x).2
    exact ⟨((hmemW _).mp h1).1, ((hmemW _).mp h1).2, h2, h3⟩
  have hrange : ∀ c, (lo ≤ blk c ∧ blk c ≤ hi ∧ c ≠ cl ∧ c ≠ cκ) ↔ ∃ e, κ' e = c := by
    intro c
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨c, Finset.mem_filter.mpr ⟨(hmemW c).mpr ⟨h1, h2⟩, h3, h4⟩⟩, rfl⟩
    · rintro ⟨e, rfl⟩; exact hmemE e
  set A : Matrix {x // x ∈ W.filter fun x => x ≠ cl ∧ x ≠ cκ} {x // x ∈ W.filter
      fun x => x ≠ cl ∧ x ≠ cκ} Lambda := Matrix.of fun e e' => MatΛ (ρ e) (κ' e') with hA
  -- the eliminated determinant
  have hD0 : (expandHom b c₀ A.det).coeff 0 ≠ 0 := by
    rw [coeff_expandHom_zero']
    refine evalAt_det_ne_zero A (fun x => blk x.1) (fun x y h => ?_) ?_
    · have : blk (τ x).1 < blk y.1 := by rw [hτ]; exact h
      exact hlow _ _ this
    · intro a' ha'
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha'
      by_cases hk : blk x.1 = blk cl ∨ blk x.1 = blk cκ
      · exact hseat _ hk
      · push Not at hk
        have hx := hmemE x
        refine evalAt_det_fiber_full (b := b) (c₀ := c₀) blk MatΛ κ' ρ hκinj hρinj
          (fun z => hτ z) (blk x.1) ?_ ?_ (hfull _ hx.1 hx.2.1 hk.1 hk.2 ⟨x.1, rfl⟩)
        · intro c hc
          refine ⟨⟨c, Finset.mem_filter.mpr ⟨(hmemW c).mpr ⟨by omega, by omega⟩, ?_, ?_⟩⟩, rfl⟩
          · intro h; rw [h] at hc; exact hk.1 hc.symm
          · intro h; rw [h] at hc; exact hk.2 hc.symm
        · intro c hc
          have hcW : c ∈ W := (hmemW c).mpr ⟨by omega, by omega⟩
          have hcR : c ∈ W.filter fun x => x ≠ rl ∧ x ≠ rκ := by
            refine Finset.mem_filter.mpr ⟨hcW, ?_, ?_⟩
            · intro h; rw [h] at hc; exact hk.1 (hc.symm.trans hbl.symm)
            · intro h; rw [h] at hc; exact hk.2 (hc.symm.trans hbκ.symm)
          refine ⟨τ.symm ⟨c, hcR⟩, ?_⟩
          simp [ρ]
  -- the Schur coefficient of the right seat
  have hκ : expandHom b c₀ (A.det * MatΛ rκ cκ -
      (fun e => MatΛ rκ (κ' e)) ⬝ᵥ (A.adjugate *ᵥ fun e => MatΛ (ρ e) cκ)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * expandHom b c₀ A.det := by
    refine expand_of_unit_forcing ι hι _ _ (y cκ) ?_ hext
    exact window_kappa (j := j) blk MatΛ hlow y cl cκ rκ hy hne hcl hcκ hrκ.2 κ' ρ hκinj hrange
      (fun e => (hmemR e).2.1) hdl hylow hyl (fun e => (hmemR e).2.2.2)
  refine window_relation hc₀ hjb ι hι blk MatΛ hlow u f hsolve cl cκ rκ hne hcl hcκ hrκ.2 κ' ρ
    hκinj hrange (fun e => (hmemR e).2.1) hdl ?_ ?_ ?_ hD0 hκ hFr hFE
  · intro e e'
    exact hvars _ _ (hmemR e).1 (hmemR e).2.1 (hmemE e').1 (hmemE e').2.1
      (fun h => (hmemE e').2.2.1 h.2)
  · intro e
    exact hvars _ _ (hmemR e).1 (hmemR e).2.1 hcl.1 hcl.2 (fun h => (hmemR e).2.2.2 h.1)
  · intro e
    exact hvars _ _ hrκ.1 hrκ.2 (hmemE e).1 (hmemE e).2.1 (fun h => (hmemE e).2.2.1 h.2)

end Blocks

end SkewRestorationClock.Ribbon
