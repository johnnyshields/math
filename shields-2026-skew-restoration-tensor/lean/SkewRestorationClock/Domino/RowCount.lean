/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/RowCount.lean (spanning ribbon head inclusions)
import Shields.Combinatorics.Young.JacobiTrudi
import Shields.Combinatorics.Young.LGVTableau
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Two-sided bounds for the one-row count

Formalizes the specialization of the complete homogeneous function `h_k` at `b` equal variables
`1` (the number of one-row semistandard tableaux with entries below `b`) used for the exponential
specialization in `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch
cycle» (`sec:shifts`, `lem:order-two`, "specializes to its number of standard tableaux divided by
`m!`").

`choose_le_card_row`, `card_row_le_choose`:
`C(b, k) ≤ |BoundedSSYT (rect 1 k) b| ≤ C(b + k - 1, k)`.
`completeHom_one_eq_card`: `h_k(1^b)` is that number.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Shields Finset

theorem completeHom_one_eq_card (b k : ℕ) :
    completeHom b k (fun _ => (1 : ℝ)) = Fintype.card (BoundedSSYT (rect 1 k) b) := by
  rw [completeHom, skewSchur_bot, schur]
  simp

/-- The strictly increasing shifted word of a one-row tableau. -/
def shiftedWord {b k : ℕ} (T : BoundedSSYT (rect 1 k) b) : Finset ℕ :=
  (range k).image fun j => T 0 j + j

theorem shiftedWord_strictMono {b k : ℕ} (T : BoundedSSYT (rect 1 k) b) :
    ∀ j₁ j₂, j₁ < j₂ → j₂ < k → T 0 j₁ + j₁ < T 0 j₂ + j₂ := fun j₁ j₂ h h2 => by
  have := boundedSSYT_row_mono T h.le h2
  omega

theorem card_shiftedWord {b k : ℕ} (T : BoundedSSYT (rect 1 k) b) : (shiftedWord T).card = k := by
  unfold shiftedWord
  rw [card_image_of_injOn, card_range]
  intro j₁ hj₁ j₂ hj₂ h
  simp only [coe_range, Set.mem_Iio] at hj₁ hj₂
  have h' : T 0 j₁ + j₁ = T 0 j₂ + j₂ := h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := shiftedWord_strictMono T j₁ j₂ hlt hj₂; omega
  · have := shiftedWord_strictMono T j₂ j₁ hlt hj₁; omega

theorem shiftedWord_subset {b k : ℕ} (hb : 1 ≤ b) (T : BoundedSSYT (rect 1 k) b) :
    shiftedWord T ⊆ range (b + k - 1) := by
  intro x hx
  unfold shiftedWord at hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  rw [mem_range] at hj ⊢
  have := T.lt (mem_rect.mpr ⟨Nat.zero_lt_one, hj⟩)
  omega

theorem shiftedWord_injective {b k : ℕ} : Function.Injective (shiftedWord (b := b) (k := k)) := by
  intro T T' h
  have hs := card_shiftedWord T
  have key : ∀ j (hj : j < k), T 0 j + j = T' 0 j + j := by
    let g : Fin k → ℕ := fun j => T 0 j + j
    let g' : Fin k → ℕ := fun j => T' 0 j + j
    have hm : StrictMono g := fun a c hac => shiftedWord_strictMono T a c hac c.2
    have hm' : StrictMono g' := fun a c hac => shiftedWord_strictMono T' a c hac c.2
    have h1 : g = (shiftedWord T).orderEmbOfFin hs := by
      refine Finset.orderEmbOfFin_unique hs (fun x => ?_) hm
      unfold shiftedWord; exact mem_image.mpr ⟨x, mem_range.mpr x.2, rfl⟩
    have h2 : g' = (shiftedWord T).orderEmbOfFin hs := by
      refine Finset.orderEmbOfFin_unique hs (fun x => ?_) hm'
      rw [h]; unfold shiftedWord; exact mem_image.mpr ⟨x, mem_range.mpr x.2, rfl⟩
    intro j hj
    have := congrFun (h1.trans h2.symm) ⟨j, hj⟩
    simpa [g, g'] using this
  refine BoundedSSYT.ext fun i j => ?_
  by_cases hc : (i, j) ∈ rect 1 k
  · obtain ⟨hi, hj⟩ := mem_rect.mp hc
    have : i = 0 := by omega
    subst this
    have := key j hj
    omega
  · rw [BoundedSSYT.zeros T hc, BoundedSSYT.zeros T' hc]

theorem card_row_le_choose {b k : ℕ} (hb : 1 ≤ b) :
    Fintype.card (BoundedSSYT (rect 1 k) b) ≤ Nat.choose (b + k - 1) k := by
  classical
  have hinj : Function.Injective fun T : BoundedSSYT (rect 1 k) b =>
      (⟨shiftedWord T, mem_powersetCard.mpr ⟨shiftedWord_subset hb T, card_shiftedWord T⟩⟩ :
        {S // S ∈ powersetCard k (range (b + k - 1))}) := by
    intro T T' h
    exact shiftedWord_injective (congrArg Subtype.val h)
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_coe, card_powersetCard] using this

/-- The one-row tableau whose row is the increasing enumeration of a `k`-subset of `[b]`. -/
noncomputable def rowOfSubset {b k : ℕ} (S : Finset ℕ) (hS : S.card = k) (hb : S ⊆ range b) :
    BoundedSSYT (rect 1 k) b :=
  ⟨⟨fun i j => if h : i = 0 ∧ j < k then S.orderEmbOfFin hS ⟨j, h.2⟩ else 0,
    fun {i j₁ j₂} h12 hc => by
      obtain ⟨hi, hj₂⟩ := mem_rect.mp hc
      have hi0 : i = 0 := by omega
      subst hi0
      rw [dif_pos ⟨rfl, lt_trans h12 hj₂⟩, dif_pos ⟨rfl, hj₂⟩]
      exact ((S.orderEmbOfFin hS).monotone (show (⟨j₁, lt_trans h12 hj₂⟩ : Fin k) ≤ ⟨j₂, hj₂⟩ from
        le_of_lt h12)),
    fun {i₁ i₂ j} h12 hc => by
      obtain ⟨hi, -⟩ := mem_rect.mp hc
      omega,
    fun {i j} hc => by
      simp only [dite_eq_right_iff]
      intro h
      exact absurd (mem_rect.mpr ⟨by omega, h.2⟩) hc⟩,
  fun i j hc => by
    obtain ⟨hi, hj⟩ := mem_rect.mp hc
    have hi0 : i = 0 := by omega
    subst hi0
    show (if h : (0 : ℕ) = 0 ∧ j < k then S.orderEmbOfFin hS ⟨j, h.2⟩ else 0) < b
    rw [dif_pos ⟨rfl, hj⟩]
    exact mem_range.mp (hb (S.orderEmbOfFin_mem hS ⟨j, hj⟩))⟩

theorem rowOfSubset_apply {b k : ℕ} (S : Finset ℕ) (hS : S.card = k) (hb : S ⊆ range b)
    {j : ℕ} (hj : j < k) : rowOfSubset S hS hb 0 j = S.orderEmbOfFin hS ⟨j, hj⟩ := by
  show (if h : (0 : ℕ) = 0 ∧ j < k then S.orderEmbOfFin hS ⟨j, h.2⟩ else 0) = _
  rw [dif_pos ⟨rfl, hj⟩]

theorem choose_le_card_row {b k : ℕ} :
    Nat.choose b k ≤ Fintype.card (BoundedSSYT (rect 1 k) b) := by
  classical
  let F : {S // S ∈ powersetCard k (range b)} → BoundedSSYT (rect 1 k) b := fun S =>
    rowOfSubset S.1 (mem_powersetCard.mp S.2).2 (mem_powersetCard.mp S.2).1
  have hinj : Function.Injective F := by
    intro S S' h
    apply Subtype.ext
    have e : ∀ j (hj : j < k), S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2 ⟨j, hj⟩ =
        S'.1.orderEmbOfFin (mem_powersetCard.mp S'.2).2 ⟨j, hj⟩ := fun j hj => by
      have := congrArg (fun T : BoundedSSYT (rect 1 k) b => T 0 j) h
      simpa only [F, rowOfSubset_apply _ _ _ hj] using this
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

open Filter Topology in
theorem tendsto_choose_div (k j : ℕ) :
    Tendsto (fun b : ℕ => (((b + j).choose k : ℕ) : ℝ) / (b : ℝ) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
  have hev : ∀ᶠ b : ℕ in atTop, (((b + j).choose k : ℕ) : ℝ) / (b : ℝ) ^ k =
      (1 / (k.factorial : ℝ)) * ∏ i ∈ range k, (1 + ((j : ℝ) - i) / b) := by
    filter_upwards [eventually_gt_atTop k] with b hb
    have hb0 : (b : ℝ) ≠ 0 := by
      have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      exact this.ne'
    have h1 : ((b + j).descFactorial k : ℝ) = (k.factorial : ℝ) * (((b + j).choose k : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (b + j) k
    have h2 : (((b + j).choose k : ℕ) : ℝ) = ((b + j).descFactorial k : ℝ) / k.factorial := by
      rw [h1]; field_simp
    have h3 : ((b + j).descFactorial k : ℝ) = ∏ i ∈ range k, ((b : ℝ) + j - i) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      refine prod_congr rfl fun i hi => ?_
      have : i ≤ b + j := by have := mem_range.mp hi; omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [h2, h3]
    have h4 : ∏ i ∈ range k, (1 + ((j : ℝ) - i) / b) =
        (∏ i ∈ range k, ((b : ℝ) + j - i)) / (b : ℝ) ^ k := by
      have e : ∀ i : ℕ, 1 + ((j : ℝ) - i) / b = ((b : ℝ) + j - i) / b := fun i => by
        field_simp; ring
      simp_rw [e]
      rw [prod_div_distrib, prod_const, card_range]
    rw [h4]
    field_simp
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have : Tendsto (fun b : ℕ => ∏ i ∈ range k, (1 + ((j : ℝ) - i) / b)) atTop (𝓝 1) := by
    have := tendsto_finsetProd (range k) (f := fun (i : ℕ) (b : ℕ) => 1 + ((j : ℝ) - i) / b)
      (a := fun _ => (1 : ℝ))
      (fun i _ => by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_div_atTop_nhds_zero_nat ((j : ℝ) - i)))
    simpa using this
  simpa using (tendsto_const_nhds (x := 1 / (k.factorial : ℝ))).mul this

open Filter Topology in
/-- `h_k(1^b) / b^k → 1 / k!` as `b → ∞`. -/
theorem tendsto_completeHom_scaled (k : ℕ) :
    Tendsto (fun b : ℕ => completeHom b k (fun _ => (1 : ℝ)) / (b : ℝ) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
  have hlow := tendsto_choose_div k 0
  have hup : Tendsto (fun b : ℕ => (((b + (k - 1)).choose k : ℕ) : ℝ) / (b : ℝ) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := tendsto_choose_div k (k - 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlow) hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    have hbp : (0 : ℝ) < (b : ℝ) ^ k := by positivity
    rw [completeHom_one_eq_card]
    refine div_le_div_of_nonneg_right ?_ hbp.le
    simpa using (Nat.cast_le (α := ℝ)).mpr (choose_le_card_row (b := b) (k := k))
  · filter_upwards [eventually_gt_atTop 0] with b hb
    have hbp : (0 : ℝ) < (b : ℝ) ^ k := by positivity
    rw [completeHom_one_eq_card]
    refine div_le_div_of_nonneg_right ?_ hbp.le
    have := card_row_le_choose (b := b) (k := k) hb
    have h2 : (b + k - 1).choose k ≤ (b + (k - 1)).choose k := by
      rcases k with _ | k
      · simp
      · have e : b + (k + 1) - 1 = b + (k + 1 - 1) := by omega
        rw [e]
    exact_mod_cast this.trans h2

end SkewRestorationClock.Domino
