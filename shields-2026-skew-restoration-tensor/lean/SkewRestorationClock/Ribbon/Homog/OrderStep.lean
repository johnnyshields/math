/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/OrderStep.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PoleChain

/-!
# Pole orders of a block lower triangular system

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold` at span zero): "Positive whole blocks stay invertible generically at
`ν = 0` ... The only singular diagonal blocks there are isolated units."

An abstract statement.  Let `N` be a square matrix of regular Laurent series indexed by `ι`, block
lower triangular for a block index `ρ : ι → ℕ`, and `w` a solution of `N w = f` with regular forcing
`f`.  If every unit block is a single index with diagonal entry `T` and every other block has a
regular left inverse, then `w_i` has pole order at most the number of unit blocks `≤ ρ i`
(`order_propagation`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of unit blocks `≤ k`. -/
def unitCount (unit : ℕ → Prop) [DecidablePred unit] (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter unit).card

theorem order_propagation (ρ : ι → ℕ) (unit : ℕ → Prop) [DecidablePred unit]
    (N : Matrix ι ι (LaurentSeries KK)) (w f : ι → LaurentSeries KK)
    (hsol : ∀ i, ∑ j, N i j * w j = f i) (hf : ∀ i, PoleLE (f i) 0)
    (hlow : ∀ i j, ρ i < ρ j → N i j = 0) (hreg : ∀ i j, Regular (N i j))
    (hunit : ∀ i, unit (ρ i) → (∀ j, ρ j = ρ i → j = i) ∧
      N i i = HahnSeries.single (1 : ℤ) (1 : KK))
    (hpos : ∀ k, ¬ unit k → ∃ R : ι → ι → LaurentSeries KK, (∀ j l, Regular (R j l)) ∧
      ∀ l j, ρ l = k → ρ j = k →
        ∑ m ∈ Finset.univ.filter (fun m => ρ m = k), R l m * N m j = if l = j then 1 else 0) :
    ∀ i, PoleLE (w i) (unitCount unit (ρ i) : ℤ) := by
  classical
  have key : ∀ k, ∀ i, ρ i = k → PoleLE (w i) (unitCount unit k : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      -- the earlier unknowns
      have hlt : ∀ m, ρ m < k → PoleLE (w m) (((Finset.range k).filter unit).card : ℤ) := by
        intro m hm
        refine (ih (ρ m) hm m rfl).mono ?_
        have : (Finset.range (ρ m + 1)).filter unit ⊆ (Finset.range k).filter unit := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact ⟨by omega, hx.2⟩
        exact_mod_cast Finset.card_le_card this
      set c0 : ℤ := (((Finset.range k).filter unit).card : ℤ) with hc0
      have hc0nn : 0 ≤ c0 := by positivity
      let g : ι → LaurentSeries KK := fun j =>
        f j - ∑ m ∈ Finset.univ.filter (fun m => ρ m < k), N j m * w m
      have hg : ∀ j, PoleLE (g j) c0 := by
        intro j
        refine PoleLE.sub ((hf j).mono hc0nn) (PoleLE.sum _ _ fun m hm => ?_)
        have hm' := (Finset.mem_filter.mp hm).2
        have := (Regular.poleLE (hreg j m)).mul (hlt m hm')
        rwa [zero_add] at this
      have hsplit : ∀ j, ρ j = k → ∑ m ∈ Finset.univ.filter (fun m => ρ m = k), N j m * w m =
          g j := by
        intro j hj
        have h1 := hsol j
        have hsum : ∑ m, N j m * w m =
            ∑ m ∈ Finset.univ.filter (fun m => ρ m < k), N j m * w m +
              ∑ m ∈ Finset.univ.filter (fun m => ρ m = k), N j m * w m := by
          have hpt : ∀ m, N j m * w m = (if ρ m < k then N j m * w m else 0) +
              (if ρ m = k then N j m * w m else 0) := by
            intro m
            rcases lt_trichotomy (ρ m) k with h | h | h
            · simp [h, h.ne]
            · simp [h]
            · rw [hlow j m (by omega), zero_mul]; simp [h.ne', not_lt.mpr h.le]
          rw [Finset.sum_congr rfl fun m _ => hpt m, Finset.sum_add_distrib, ← Finset.sum_filter,
            ← Finset.sum_filter]
        simp only [g]
        rw [hsum] at h1
        linear_combination h1
      by_cases hu : unit k
      · obtain ⟨hone, hdiag⟩ := hunit i (by rw [hi]; exact hu)
        have hblock : ∑ m ∈ Finset.univ.filter (fun m => ρ m = k), N i m * w m = N i i * w i := by
          rw [Finset.sum_eq_single i]
          · intro m hm hne
            exact absurd (hone m (by rw [hi]; exact (Finset.mem_filter.mp hm).2)) hne
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h
        have h1 := hsplit i hi
        rw [hblock, hdiag] at h1
        have hw : w i = HahnSeries.single (-1 : ℤ) (1 : KK) * g i := by
          have : HahnSeries.single (-1 : ℤ) (1 : KK) * (HahnSeries.single (1 : ℤ) (1 : KK) * w i) =
              w i := by
            rw [← mul_assoc, HahnSeries.single_mul_single]
            simp
          rw [← h1, this]
        have hcard : unitCount unit k = ((Finset.range k).filter unit).card + 1 := by
          unfold unitCount
          rw [Finset.range_add_one, Finset.filter_insert, if_pos hu,
            Finset.card_insert_of_notMem (by simp)]
        rw [hw, hcard]
        have := hg i
        unfold PoleLE at this ⊢
        have e : HahnSeries.single ((((Finset.range k).filter unit).card + 1 : ℕ) : ℤ) (1 : KK) *
            (HahnSeries.single (-1 : ℤ) (1 : KK) * g i) =
            HahnSeries.single c0 (1 : KK) * g i := by
          rw [← mul_assoc, HahnSeries.single_mul_single]
          congr 2 <;> simp [hc0]
        rw [e]; exact this
      · obtain ⟨R, hRreg, hRinv⟩ := hpos k hu
        have hcard : unitCount unit k = ((Finset.range k).filter unit).card := by
          unfold unitCount
          rw [Finset.range_add_one, Finset.filter_insert, if_neg hu]
        have hw : w i = ∑ m ∈ Finset.univ.filter (fun m => ρ m = k), R i m * g m := by
          have h1 : ∑ m ∈ Finset.univ.filter (fun m => ρ m = k), R i m * g m =
              ∑ m ∈ Finset.univ.filter (fun m => ρ m = k), R i m *
                ∑ m' ∈ Finset.univ.filter (fun m' => ρ m' = k), N m m' * w m' :=
            Finset.sum_congr rfl fun m hm => by
              rw [hsplit m (Finset.mem_filter.mp hm).2]
          rw [h1]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have : ∀ m' ∈ Finset.univ.filter (fun m' => ρ m' = k),
              ∑ m ∈ Finset.univ.filter (fun m => ρ m = k), R i m * (N m m' * w m') =
                if i = m' then w m' else 0 := by
            intro m' hm'
            have := hRinv i m' hi (Finset.mem_filter.mp hm').2
            calc _ = (∑ m ∈ Finset.univ.filter (fun m => ρ m = k), R i m * N m m') * w m' := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [this]; split_ifs <;> simp
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
          simp [hi]
        rw [hw, hcard]
        refine PoleLE.sum _ _ fun m _ => ?_
        have := (Regular.poleLE (hRreg i m)).mul (hg m)
        rwa [zero_add] at this
  exact fun i => key (ρ i) i rfl

end SkewRestorationClock.Ribbon.Homog
