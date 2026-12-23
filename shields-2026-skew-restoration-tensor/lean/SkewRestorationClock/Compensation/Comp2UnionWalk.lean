/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2UnionWalk.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2WeakSquare

/-!
# The permanent rises of the union walk

`prop:private-period`: "The bilateral height walk of the union has positive excess per period `m'`
and strictly positive prefixes from zero.  Its steps have size at most one.  Each integer level has
a last visit, followed by a rise after which the walk stays strictly above that level.  Call these
steps permanent rises.  Their positions increase with the level and shift by `d` when the level
shifts by `m'`.  Thus there are exactly `m'` per period, one at zero."

For `W : ℕ → ℤ` with `W 0 = 0`, steps of size at most one, `W (n + d) = W n + M` and `W n ≥ 1` for
`n ≥ 1`, with `IsRise W k := ∀ j > k, W k < W j` (the last visit of the level `W k`):

* `isRise_add_period`: a rise at `k + d` is a rise at `k`;
* `zero_isRise`: `0` is a rise;
* `exists_lastVisit`: every level `0 ≤ ℓ < W N`, with the walk above `ℓ` from `N` on, has a rise;
* `rises_period_count`: exactly `M = W d` rises in every window of length `d`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Finset

section Walk

variable (W : ℕ → ℤ)

/-- A permanent rise: the last visit of the level `W k`. -/
def IsRise (k : ℕ) : Prop := ∀ j, k < j → W k < W j

variable {W} {d : ℕ} {M : ℤ}
  (hstep : ∀ k, W (k + 1) ≤ W k + 1 ∧ W k - 1 ≤ W (k + 1))
  (hper : ∀ n, W (n + d) = W n + M)

include hper in
theorem isRise_add_period {k : ℕ} : IsRise W (k + d) ↔ IsRise W k := by
  constructor
  · intro h j hj
    have := h (j + d) (by omega)
    rw [hper, hper] at this
    linarith
  · intro h j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + d := ⟨j - d, by omega⟩
    rw [hper, hper]
    have := h j' (by omega)
    linarith

theorem zero_isRise (h0 : W 0 = 0) (hpos : ∀ n, 1 ≤ n → 1 ≤ W n) : IsRise W 0 := by
  intro j hj
  have := hpos j hj
  omega

include hstep in
/-- Discrete intermediate value theorem for a walk with steps of size at most one. -/
theorem walk_ivt {k0 N : ℕ} (hk : k0 ≤ N) {ℓ : ℤ} (h1 : W k0 ≤ ℓ) (h2 : ℓ ≤ W N) :
    ∃ k, k0 ≤ k ∧ k ≤ N ∧ W k = ℓ := by
  induction N, hk using Nat.le_induction with
  | base => exact ⟨k0, le_rfl, le_rfl, by omega⟩
  | succ N hk ih =>
    by_cases h : ℓ ≤ W N
    · obtain ⟨k, hk1, hk2, hk3⟩ := ih h
      exact ⟨k, hk1, by omega, hk3⟩
    · have := (hstep N).1
      exact ⟨N + 1, by omega, le_rfl, by omega⟩

include hstep in
/-- **Every level that the walk leaves for good has a permanent rise.** -/
theorem exists_lastVisit (h0 : W 0 = 0) {ℓ : ℤ} (hℓ : 0 ≤ ℓ) {N : ℕ} (hN : ∀ j, N ≤ j → ℓ < W j) :
    ∃ k, k < N ∧ W k = ℓ ∧ IsRise W k := by
  classical
  obtain ⟨k0, -, hk0N, hk0⟩ := walk_ivt hstep (Nat.zero_le N) (show W 0 ≤ ℓ by omega)
    (show ℓ ≤ W N from (hN N le_rfl).le)
  have hk0lt : k0 < N := by
    rcases Nat.lt_or_ge k0 N with h | h
    · exact h
    · exfalso; have : k0 = N := le_antisymm hk0N h
      subst this; have := hN k0 le_rfl; omega
  set S := (Finset.range N).filter fun k => W k = ℓ with hS
  have hne : S.Nonempty := ⟨k0, by simp [hS, hk0lt, hk0]⟩
  refine ⟨S.max' hne, ?_, ?_, ?_⟩
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (S.max'_mem hne)).1
  · exact (Finset.mem_filter.mp (S.max'_mem hne)).2
  · intro j hj
    have hmem := Finset.mem_filter.mp (S.max'_mem hne)
    rw [hmem.2]
    by_cases hjN : N ≤ j
    · exact hN j hjN
    · by_contra hle
      push_neg at hle
      have hjlt : j < N := by omega
      have hne' : W j ≠ ℓ := by
        intro he
        have : j ∈ S := by simp [hS, hjlt, he]
        have := S.le_max' j this
        omega
      have hjl : W j < ℓ := lt_of_le_of_ne (by omega) hne'
      obtain ⟨k, hk1, hk2, hk3⟩ := walk_ivt hstep (show j ≤ N by omega) hjl.le
        (show ℓ ≤ W N from (hN N le_rfl).le)
      have hkN : k < N := by
        rcases Nat.lt_or_ge k N with h | h
        · exact h
        · exfalso; have : k = N := le_antisymm hk2 h
          subst this; have := hN k le_rfl; omega
      have : k ∈ S := by simp [hS, hkN, hk3]
      have := S.le_max' k this
      omega

theorem isRise_injOn {k k' : ℕ} (h : IsRise W k) (h' : IsRise W k') (he : W k = W k') : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · have := h k' hlt; omega
  · exact heq
  · have := h' k hgt; omega

include hper in
theorem walk_add_mul (n q : ℕ) : W (n + q * d) = W n + q * M := by
  induction q with
  | zero => simp
  | succ q ih =>
    have : n + (q + 1) * d = (n + q * d) + d := by ring
    rw [this, hper, ih]; push_cast; ring

open Classical in
include hstep hper in
/-- **Exactly `M = W d` permanent rises in the first period.** -/
theorem rises_first_period (h0 : W 0 = 0) (hpos : ∀ n, 1 ≤ n → 1 ≤ W n) (hd : 0 < d) :
    ((Finset.range d).filter fun k => IsRise W k).card = (W d).toNat := by
  have hMd : W d = M := by have := hper 0; rw [h0] at this; simpa using this
  have hM1 : 1 ≤ M := by have := hpos d hd; omega
  apply le_antisymm
  · have h1 := rises_card_le W hpos d
    refine le_trans (Finset.card_le_card ?_) h1
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨hk.1, ?_, fun j hj => ?_⟩
    · have := hk.2 (k + 1) (by omega)
      have := (hstep k).1
      omega
    · have h2 := hk.2 j (by omega)
      have := (hstep k).1
      omega
  · -- lower bound: one rise per level 0 ≤ ℓ < M
    have hex : ∀ ℓ : ℕ, ℓ < M.toNat → ∃ k, k < d ∧ W k = ℓ ∧ IsRise W k := by
      intro ℓ hℓ
      refine exists_lastVisit hstep h0 (by positivity) (fun j hj => ?_)
      obtain ⟨r, q, hr, hq, rfl⟩ : ∃ r q, r < d ∧ 1 ≤ q ∧ j = r + q * d :=
        ⟨j % d, j / d, Nat.mod_lt _ hd, by
          have : d ≤ j := hj
          exact (Nat.le_div_iff_mul_le hd).mpr (by omega), by rw [mul_comm]; exact (Nat.mod_add_div j d).symm⟩
      rw [walk_add_mul hper]
      have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
      by_cases hr0 : r = 0
      · subst hr0
        simp only [zero_add, h0]
        have : (ℓ : ℤ) < M := by omega
        nlinarith
      · have := hpos r (by omega)
        have : (ℓ : ℤ) < M := by omega
        nlinarith
    set T := (Finset.range d).filter fun k => IsRise W k with hT
    have hsub : Finset.Ico (0 : ℤ) M ⊆ T.image W := by
      intro ℓ hℓ
      simp only [Finset.mem_Ico] at hℓ
      obtain ⟨k, hk, hk2, hk3⟩ := hex ℓ.toNat (by omega)
      simp only [Finset.mem_image, hT, Finset.mem_filter, Finset.mem_range]
      exact ⟨k, ⟨hk, hk3⟩, by rw [hk2]; omega⟩
    have hinj : Set.InjOn W T := by
      intro k hk k' hk' he
      simp only [hT, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk hk'
      exact isRise_injOn hk.2 hk'.2 he
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Int.card_Ico] at this
    rw [hMd]
    omega

open Classical in
include hstep hper in
/-- **Exactly `M` permanent rises in every window of length `d`.** -/
theorem rises_window_count (h0 : W 0 = 0) (hpos : ∀ n, 1 ≤ n → 1 ≤ W n) (hd : 0 < d) (a : ℕ) :
    ((Finset.range d).filter fun i => IsRise W (a + i)).card = (W d).toNat := by
  induction a with
  | zero =>
    simpa using rises_first_period hstep hper h0 hpos hd
  | succ a ih =>
    rw [← ih]
    rw [Finset.card_filter, Finset.card_filter]
    have h1 : ∑ i ∈ Finset.range (d + 1), (if IsRise W (a + i) then 1 else 0) =
        ∑ i ∈ Finset.range d, (if IsRise W (a + (i + 1)) then 1 else 0) +
          (if IsRise W (a + 0) then 1 else 0) := Finset.sum_range_succ' _ _
    have h2 : ∑ i ∈ Finset.range (d + 1), (if IsRise W (a + i) then 1 else 0) =
        ∑ i ∈ Finset.range d, (if IsRise W (a + i) then 1 else 0) +
          (if IsRise W (a + d) then 1 else 0) := Finset.sum_range_succ _ _
    have h3 : (if IsRise W (a + d) then 1 else 0) = (if IsRise W (a + 0) then 1 else 0) := by
      simp only [add_zero]
      exact if_congr (isRise_add_period hper) rfl rfl
    have h4 : ∀ i, a + 1 + i = a + (i + 1) := fun i => by ring
    simp only [h4]
    omega

/-- At a rise the step is `+1`, and the walk stays at or above the new level. -/
theorem IsRise.step_one (hstep : ∀ k, W (k + 1) ≤ W k + 1 ∧ W k - 1 ≤ W (k + 1)) {k : ℕ}
    (h : IsRise W k) : W (k + 1) = W k + 1 := by
  have := h (k + 1) (by omega)
  have := (hstep k).1
  omega

theorem IsRise.stays (hstep : ∀ k, W (k + 1) ≤ W k + 1 ∧ W k - 1 ≤ W (k + 1)) {k : ℕ}
    (h : IsRise W k) {j : ℕ} (hj : k + 1 ≤ j) : W (k + 1) ≤ W j := by
  have := IsRise.step_one hstep h
  by_cases hjk : j = k + 1
  · subst hjk; exact le_rfl
  · have := h j (by omega); omega

/-- The positions of the rises increase with the level. -/
theorem IsRise.lt_of_level_lt {k k' : ℕ} (h : IsRise W k) (h' : IsRise W k') (hl : W k < W k') :
    k < k' := by
  by_contra hge
  push_neg at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · subst heq; omega
  · have := h' k hlt
    omega

end Walk

section Masks

open Classical

/-- The step of the union walk at position `k`: `a_k + b_k - 1`, `a`, `b` the indicators of the
residues `A`, `B` modulo `d`. -/
noncomputable def stepW (d : ℕ) (A B : Finset ℕ) (k : ℕ) : ℤ :=
  (if k % d ∈ A then 1 else 0) + (if k % d ∈ B then 1 else 0) - 1

/-- The height walk of the union. -/
noncomputable def walkW (d : ℕ) (A B : Finset ℕ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, stepW d A B k

variable (d : ℕ) (A B : Finset ℕ)

theorem walkW_zero : walkW d A B 0 = 0 := by simp [walkW]

theorem walkW_succ (n : ℕ) : walkW d A B (n + 1) = walkW d A B n + stepW d A B n := by
  simp [walkW, Finset.sum_range_succ]

theorem walkW_step_le (n : ℕ) :
    walkW d A B (n + 1) ≤ walkW d A B n + 1 ∧ walkW d A B n - 1 ≤ walkW d A B (n + 1) := by
  rw [walkW_succ]
  unfold stepW
  split_ifs <;> omega

theorem stepW_add_period (hd : 0 < d) (k : ℕ) : stepW d A B (k + d) = stepW d A B k := by
  simp [stepW, Nat.add_mod_right]

theorem walkW_add_period (hd : 0 < d) (n : ℕ) :
    walkW d A B (n + d) = walkW d A B n + walkW d A B d := by
  induction n with
  | zero => simp [walkW_zero]
  | succ n ih =>
    rw [show n + 1 + d = (n + d) + 1 by ring, walkW_succ, ih, walkW_succ, stepW_add_period d A B hd]
    ring

/-- The walk is the number of occupied bits minus the length. -/
theorem walkW_eq (n : ℕ) :
    walkW d A B n = (((Finset.range n).filter fun j => j % d ∈ A).card : ℤ) +
      (((Finset.range n).filter fun j => j % d ∈ B).card : ℤ) - n := by
  induction n with
  | zero => simp [walkW_zero]
  | succ n ih =>
    rw [walkW_succ, ih]
    unfold stepW
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases h1 : n % d ∈ A <;> by_cases h2 : n % d ∈ B <;> simp [h1, h2] <;> ring

/-- Positivity of the walk from its first period. -/
theorem walkW_pos_of_first (hd : 0 < d) (hfirst : ∀ r, 1 ≤ r → r ≤ d → 1 ≤ walkW d A B r) :
    ∀ n, 1 ≤ n → 1 ≤ walkW d A B n := by
  intro n hn
  have hM : 1 ≤ walkW d A B d := hfirst d hd le_rfl
  obtain ⟨r, q, hr1, hr2, rfl⟩ : ∃ r q, 1 ≤ r ∧ r ≤ d ∧ n = r + q * d :=
    ⟨(n - 1) % d + 1, (n - 1) / d, by omega, by have := Nat.mod_lt (n - 1) hd; omega, by
      have := Nat.div_add_mod (n - 1) d
      have h2 : d * ((n - 1) / d) = (n - 1) / d * d := mul_comm _ _
      omega⟩
  have hperW : ∀ m, walkW d A B (m + d) = walkW d A B m + walkW d A B d := walkW_add_period d A B hd
  rw [walk_add_mul hperW]
  have := hfirst r hr1 hr2
  have hq : (0 : ℤ) ≤ q := by positivity
  nlinarith

end Masks

end SkewRestorationClock.Compensation
