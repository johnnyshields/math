/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ContactsWindow
import SkewRibbonCuts.ObstructionPeriod
import SkewRibbonCuts.UnitSums

/-!
# The obstruction triple of the fitted form

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `prop:obstruction` with the triple of `eq:fitted`.

`obstruction_fitted` is `prop:obstruction` with the triple `fitB` of
`SkewRibbonCuts.ContactsWindow`: the triple of `contacts_fitted` at the first birth at which the windows differ, with the bound on
the number of parts from `2 ^ ℓ(M_t) ≤ t + 1`.

Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- The conclusion of `prop:obstruction` with the triple of `eq:fitted`: a blank residue `r`, a
colored `v` with `γ_{r+v} ≠ γ_v` and `r + v < d`, and `0 ≤ u < n - t`, with
`B = {r + u d, v + (n - t - 1 - u) d, d - r - v}`, of total `m = d (n - t)`, off the `d`-grid, whose
whole-ribbon difference has absolute value one or two and whose multiset `d M_t ⊔ B` has at most
`3 + ⌊log₂ (n - 1)⌋` parts. -/
def FittedObstruction (d n : ℕ) (F H : Finset ℕ) (t : ℕ) (γ : ZMod d → ℤ) : Prop :=
  ∃ r v u, FitParams d γ r v ∧ u < n - t ∧
    (r + u * d) + (v + (n - t - 1 - u) * d) + (d - r - v) = d * (n - t) ∧
    OffGridSub d (d * (n - t)) (fitB d (n - t) r v u) ∧
    (|(mult (d * n) F (insertionLengths d n F H t (fitB d (n - t) r v u)) : ℤ) -
        (mult (d * n) H (insertionLengths d n F H t (fitB d (n - t) r v u)) : ℤ)| = 1 ∨
      |(mult (d * n) F (insertionLengths d n F H t (fitB d (n - t) r v u)) : ℤ) -
        (mult (d * n) H (insertionLengths d n F H t (fitB d (n - t) r v u)) : ℤ)| = 2) ∧
    Multiset.card (insertionLengths d n F H t (fitB d (n - t) r v u)) ≤ 3 + Nat.log 2 (n - 1)

/-- `prop:obstruction`, with the triple of `eq:fitted`. -/
theorem obstruction_fitted {d n : ℕ} {F H : Finset ℕ} {γ : ZMod d → ℤ} (h : LiftHyp d n F H)
    (hγ : ProfileWord d (d * n) F γ) {t : ℕ} (ht : FirstDiffBirth d n F H t) :
    FittedObstruction d n F H t γ := by
  classical
  have hnc : ¬ (∀ i i', 0 < i → i < d * (n - t) → 0 < i' → i' < d * (n - t) → ¬ d ∣ i →
      i % d = i' % d → bit F i - bit F (d * t + i) = bit F i' - bit F (d * t + i')) :=
    fun hc => not_column_const h ht hc
  have htb := births_subset ht.1
  -- the window has at least two lifts
  have hlift : 2 ≤ n - t := by
    by_contra hlt
    apply hnc
    intro i i' _ hi _ hi' _ him
    have h1 : n - t = 1 := by omega
    rw [h1, Nat.mul_one] at hi hi'
    have : i = i' := by
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at him
      exact him
    rw [this]
  rcases contacts_fitted h hγ ht with ⟨r, v, u, hpar, huk, hoff, hdiff⟩ | hconst
  · refine ⟨r, v, u, hpar, huk, fitB_sum hpar.2.2.1 huk, hoff, hdiff, ?_⟩
    have hpow := two_pow_card_le (mem_births_self ht.1)
    have hB3 : Multiset.card (fitB d (n - t) r v u) = 3 := by simp [fitB]
    have hcard : Multiset.card (insertionLengths d n F H t (fitB d (n - t) r v u)) =
        Multiset.card (birthData (sampleCuts d n F) (sampleCuts d n H) t).1 + 3 := by
      unfold insertionLengths
      rw [Multiset.card_add, Multiset.card_map, hB3]
    rw [hcard]
    have : Multiset.card (birthData (sampleCuts d n F) (sampleCuts d n H) t).1 ≤
        Nat.log 2 (n - 1) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  · exact (hnc hconst).elim

/-- `prop:obstruction` with the triple of `eq:fitted`, from the existence of the odd word. -/
theorem obstruction_fitted_of_profile {d n : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H)
    (hp : HasProfile d (d * n) F) {t : ℕ} (ht : FirstDiffBirth d n F H t) :
    ∃ γ : ZMod d → ℤ, ProfileWord d (d * n) F γ ∧ FittedObstruction d n F H t γ := by
  obtain ⟨γ, hγ⟩ := hp
  exact ⟨γ, hγ, obstruction_fitted h hγ ht⟩

end SkewRibbonCuts
