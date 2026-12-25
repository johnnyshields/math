/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeChange

/-!
# The profile of an entry, and the settled grades on an entry

`Profile` of the leading diagonal of the second array at an entry with `n < m`
(`profile_of_entry`), and the combination of `exists_negative_data` with `Data.exists_good`.
-/

namespace SkewExistenceAyb.Induction

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

/-- **The leading profile at an entry**: on any array `Y` agreeing with the second diagonal of the
entry, the profile `W` of `lem:lowest` satisfies `Profile`. -/
theorem profile_of_entry {F B : Diagram} {N m n Q t D q₀ p l₀ : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l₀ W) (tl : t < l₀) (q0l : q₀ ∣ l₀)
    {Y : ℕ → ℕ → HField} (diag : ∀ i j, i + j = n → Y i j = ent h.turn.xM i j) :
    Profile Y m n p q₀ t l₀ W := by
  obtain ⟨qH, qn, qt, bound⟩ := higherData_bounds data nm LD tl q0l
  have p0 := LD.p_pos
  have pm := LD.p_dvd
  have l0p : l₀ ≤ p := Nat.le_of_dvd p0 LD.l_dvd
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have nN := data.nN
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun z => data.activeY ?_
    rw [z]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_row _, rfl]
  have tn : t < n := by
    refine lt_of_le_of_ne ?_ fun c => data.activeY ?_
    · by_contra c
      refine data.activeY ?_
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
      unfold ent
      split_ifs
      exacts [h.turn.xM_zero_col _, rfl]
    · rw [c, Nat.sub_self]
      unfold ent
      split_ifs
      exacts [h.turn.xM_zero_col _, rfl]
  have q00 : 0 < q₀ := Nat.pos_of_dvd_of_pos q0l LD.l_pos
  have pn : ¬p ∣ n := by
    intro d
    have h1 : p ∣ m - n := Nat.dvd_sub pm d
    have := Nat.le_of_dvd (by omega) h1
    omega
  have val : ∀ j : ℕ, j ≤ n → intList (diagList (ent h.turn.xM) n) j
      = ent h.turn.xM j (n - j) := fun j jn => by
    rw [intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast, diagList, ite_eq_left jn]
  have dW : ∀ j : ℕ, 0 < j → j < n → Y j (n - j) = W j := fun j j0 jn => by
    rw [diag j (n - j) (by omega), ← val j jn.le]
    exact LD.free pn j (by exact_mod_cast j0) (by exact_mod_cast jn)
  exact
    { per := LD.periodic
      odd := LD.odd
      blank := fun i i1 i2 => LD.short nm i i1 i2
      diag := dW
      perd := LD.least_periodic
      least := LD.least
      qd := q0l
      dp := LD.l_dvd
      d0 := LD.l_pos
      bound := bound
      low := fun j j0 jt => by
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg j0.le⟩
        have k0 : 0 < k := by exact_mod_cast j0
        have kt : k < t := by exact_mod_cast jt
        rw [← dW k k0 (by omega), diag k (n - k) (by omega)]
        exact data.minY k kt }

/-- **The settled grades on an entry** with `n < m` (`subsec:negative-ages`): after further common
changes of variable above the cost `r > 0`, the arrays satisfy `Data` once `N - m - r < l`, and
every grade `w < q₀` with `l ∤ r + w` is settled (`Good`): `T^w` has period `q₀` and the pairs of
`Y` give periods of the lower lists.  The arrays agree with the given ones below the totals
`m + r` and `n + r`. -/
theorem exists_negative_good {F B : Diagram} {N m n Q t D q₀ p l₀ r k : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l₀ W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m) (tl : t < l₀)
    (q0l : q₀ ∣ l₀) {X' Y' : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    {f : ℤ → HField} (per : Periodic f k) (kq : k ∣ q₀) (rt : r + t < p) (mr : m + r ≤ N)
    (r0 : 0 < r)
    (lower : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0)
    (slice : ∀ u w : ℕ, 0 < u → u < m + r → u + w = m + r → X' u w = f (-u)) :
    ∃ (X'' Y'' : ℕ → ℕ → HField) (l : ℕ), Changed (ent h.xM) (ent h.turn.xM) X'' Y'' ∧
      (∀ i j, i + j ≤ m + r → X'' i j = X' i j) ∧ (∀ i j, i + j ≤ n + r → Y'' i j = Y' i j) ∧
      Negative X'' Y'' m n p q₀ l r t N ∧
      (N < m + r + l → ∃ X₃ Y₃ : ℕ → ℕ → HField,
        Changed (ent h.xM) (ent h.turn.xM) X₃ Y₃ ∧
        (∀ i j, i + j < m + r → X₃ i j = X'' i j) ∧ (∀ i j, i + j < n + r → Y₃ i j = Y'' i j) ∧
        Data X₃ Y₃ m n p q₀ l r t N ∧
        ∀ w < q₀, ¬l ∣ r + w → Data.Good X₃ Y₃ m n q₀ l r N w) := by
  obtain ⟨X'', Y'', l, c, eX, eY, N', hD⟩ :=
    exists_negative_data data nm LD pQ room tl q0l ch per kq rt mr lower slice
  refine ⟨X'', Y'', l, c, eX, eY, N', fun eta => ?_⟩
  have D'' := hD eta
  have diag : ∀ i j, i + j = n → Y'' i j = ent h.turn.xM i j := by
    clear N' eX eY eta hD D''
    induction c with
    | refl => exact fun _ _ _ => rfl
    | step θ r' hr c' ih =>
      intro i j e
      have h0 := constantCoeff_shift θ r'
      have h1 := coeff_one_shift θ hr
      rw [substXY_diag h0 h1
        (changed_keeps (v := 0) data c' (fun i hi => by omega)).2.2.2.2.2.1 e]
      exact ih i j e
  have P := profile_of_entry data nm LD tl q0l diag
  obtain ⟨X₃, Y₃, D₃, a1, a2, ch₃, good⟩ := D''.exists_good P r0
  exact ⟨X₃, Y₃, ch₃ _ _ c, a1, a2, D₃, good⟩

end SkewExistenceAyb.Induction
