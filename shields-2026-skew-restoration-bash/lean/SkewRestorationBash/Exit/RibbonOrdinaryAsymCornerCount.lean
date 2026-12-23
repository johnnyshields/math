/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerBits

/-!
# The number of occupied corners at a pin

If the mate's corner bits at a pin equal the source's, in the same or the reversed order, the
number of occupied mate corners is the number of occupied source corners.
-/

namespace SkewRestorationBash

/-- The number of `true` values of a function on `Bool`. -/
theorem card_filter_bool_true (b : Bool → Bool) :
    (Finset.univ.filter fun σ : Bool => b σ = true).card =
      (if b false = true then 1 else 0) + (if b true = true then 1 else 0) := by
  rw [Finset.card_filter, Fintype.sum_bool, add_comm]

/-- Matching bit pairs have the same number of `true` values. -/
theorem card_true_of_bit_match (b bF : Bool → Bool)
    (h : (∀ σ, b σ = bF σ) ∨ (∀ σ, b σ = bF (!σ))) :
    (Finset.univ.filter fun σ : Bool => b σ = true).card =
      (if bF false = true then 1 else 0) + (if bF true = true then 1 else 0) := by
  rw [card_filter_bool_true]
  rcases h with h | h
  · rw [h false, h true]
  · rw [h false, h true]
    simp only [Bool.not_false, Bool.not_true]
    omega

open Classical in
/-- The number of occupied mate corners at the pin `k` is the number of occupied source corners. -/
theorem corner_card_eq {n n' : ℕ} (read : Bool → NoTailRead n) (readF : Bool → NoTailRead n')
    (p w M k : ℕ) (hk : 0 < k) (hkM : k < M)
    (hm : OrdinaryBitPairsMatch M (readingCornerBits read p w) (readingCornerBits readF p w)) :
    (Finset.univ.filter fun σ : Bool => oneTailBand (read σ) p w k 0 (Fin.last w) ≠ 0).card =
      (if cornerBit (readF false) p w k = true then 1 else 0) +
        (if cornerBit (readF true) p w k = true then 1 else 0) := by
  have h := card_true_of_bit_match (fun σ => cornerBit (read σ) p w k)
    (fun σ => cornerBit (readF σ) p w k) (hm k hk hkM)
  have e : (Finset.univ.filter fun σ : Bool => oneTailBand (read σ) p w k 0 (Fin.last w) ≠ 0) =
      Finset.univ.filter fun σ : Bool => cornerBit (read σ) p w k = true := by
    ext σ
    simp [cornerBit]
  rw [e]
  exact h

end SkewRestorationBash
