/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapNarrowIndependent

/-! # Projected overlap support through the lag

The earlier overlap recursion supplies periods on the final table, but its band field is
only through `N - R`. The regular split and the private mean of `eq:projected-band`
continue that support through `t`, without a period assumption at `t`.
-/

namespace SkewExistenceAyb.TermWindows

open SkewGluing SkewExistenceAyb SkewExistenceAyb.Terminal

variable {K : Type*} [Field K] {X Y X' Y' : ℕ → ℕ → K}
  {n e H δ d t p L Q N : ℕ} {f : ZMod d → K} {F : ZMod L → K}

/-- On the final overlap table, continue the actual support from `N - R` up to the lag.
At `s=t` the regular split alone suffices because the lag is divisible by `d`. -/
theorem Stage.projected_band_through_lag_signed [CharZero K]
    (G : Stage X Y X' Y' n e H δ d t p L Q N f F (N + 1))
    (tN : t ≤ N) (dp : d ∣ p)
    (low : ∀ a b, a + b < n → Y a b = 0)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0)
    (post : PostRows Y' n e d t) : ∀ s ≤ t, BandAt Y' n d t s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s earlier =>
    intro st
    have ih : ∀ u < s, BandAt Y' n d t u := fun u hu => earlier u hu (by omega)
    by_cases base : s + (H - δ) ≤ N
    · exact G.band s (by omega) base
    rcases Nat.eq_zero_or_pos s with rfl | s0
    · exact G.band0
    rcases st.lt_or_eq with lt | eq
    · exact G.support_below_lag s0 lt (by omega) (by omega) dp low grid grades
        (post.upTo (by omega)) ih (fun es => G.Cper s (by omega) es (by omega) (by omega))
    · subst s
      have B := G.cycle.band
      exact bandAt_of_gridded B (by omega) (B.regular (B.lower_of_bandAt ih)
        (post t (by omega) ih)) (fun off => (off B.d_t).elim)

open PowerSeries

/-- The first line of `eq:projected-band` at the signed overlap `H<t`, on a physically
reached word table. The exceptional skipped period at `t` is not a premise. -/
theorem Cycle.projected_band_through_lag_words_signed
    {A B : Diagram} (h : Coequal A B (n + e)) {φ : PowerSeries HField}
    {X : ℕ → ℕ → HField} {f : ZMod d → HField} {F : ZMod L → HField}
    (S : Cycle X (substXY φ (ent h.turn.xM)) n e H δ d t p L f F)
    (T : Sites X n H p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {v : ZMod ((n - H) / p) | ∃ a, a < (n - H) / p ∧
        X (n - H - a * p) (a * p) ≠ 0 ∧ (a : ZMod ((n - H) / p)) = v} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt (substXY φ (ent h.turn.xM)) n d t 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC (substXY φ (ent h.turn.xM)) n s i = 0)
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : constantCoeff φ = 0) (linear : coeff 1 φ = 1) :
    ∃ X' Y' : ℕ → ℕ → HField,
      Stage X (substXY φ (ent h.turn.xM)) X' Y' n e H δ d t p L Q (t + e) f F (t + e + 1) ∧
        ∀ s ≤ t, BandAt Y' n d t s := by
  have Ht := S.Ht
  obtain ⟨X', Y', G⟩ := S.stages_of_physical_words_signed h T dp gen grid band0
    (by omega) le_rfl grades lag_low lag_ne constant linear
  have post := S.postRows_of_reached_physical_words_signed h G.reached band0 grades
    lag_low lag_ne constant linear
  exact ⟨X', Y', G, G.projected_band_through_lag_signed (by omega) dp S.band.Y_low grid grades post⟩

/-- On the final overlap table of height `d`, continue the actual support to the lag. -/
theorem Stage.projected_band_through_lag [CharZero K]
    (G : Stage X Y X' Y' n e d δ d t p L Q N f F (N + 1))
    (tN : t ≤ N) (dp : d ∣ p)
    (low : ∀ a b, a + b < n → Y a b = 0)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0)
    (post : PostRows Y' n e d t) : ∀ s ≤ t, BandAt Y' n d t s :=
  G.projected_band_through_lag_signed tN dp low grid grades post

/-- The first line of `eq:projected-band` at overlap height `d` on a reached word table. -/
theorem Cycle.projected_band_through_lag_words
    {A B : Diagram} (h : Coequal A B (n + e)) {φ : PowerSeries HField}
    {X : ℕ → ℕ → HField} {f : ZMod d → HField} {F : ZMod L → HField}
    (S : Cycle X (substXY φ (ent h.turn.xM)) n e d δ d t p L f F)
    (T : Sites X n d p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {v : ZMod ((n - d) / p) | ∃ a, a < (n - d) / p ∧
        X (n - d - a * p) (a * p) ≠ 0 ∧ (a : ZMod ((n - d) / p)) = v} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt (substXY φ (ent h.turn.xM)) n d t 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC (substXY φ (ent h.turn.xM)) n s i = 0)
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : constantCoeff φ = 0) (linear : coeff 1 φ = 1) :
    ∃ X' Y' : ℕ → ℕ → HField,
      Stage X (substXY φ (ent h.turn.xM)) X' Y' n e d δ d t p L Q (t + e) f F (t + e + 1) ∧
        ∀ s ≤ t, BandAt Y' n d t s :=
  S.projected_band_through_lag_words_signed h T dp gen grid band0 grades lag_low lag_ne
    constant linear

end SkewExistenceAyb.TermWindows
