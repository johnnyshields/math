/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The period steps of `lem:cap-period`

The cycle of `lem:cap-period` and the two statements its proof draws from the motion of the pitch
`f`: the least period `d` of the cycle and `f` divide one another, and when `f` is a proper
divisor of `d` the reflection center `r₀` lies on `f` and the sampled cycle has least period
`d / f`.

The motion (`Moves`: a shift of output and input by `f` preserves the derivative on the rows off
`f` below `J f`) comes from the strip and period-motion identities and is a hypothesis, as is the
size bound `2d + f ≤ J f` (`eq:center-size`).
-/

namespace SkewExistenceAyb.ClosingColumn

variable {K : Type*} [Field K] {d e f J : ℕ} {r₀ : ℤ} {B : ZMod d → K}

/-- The repeated derivatives of `lem:cap-period`: a cycle of least period `d`, odd about `r₀`,
blank on `[-e, -1]`. -/
structure CapCycle (d e : ℕ) (r₀ : ℤ) (B : ZMod d → K) : Prop where
  e_lt : e < d
  odd : ∀ s, B (r₀ - s) = -B s
  least : ∀ l : ℕ, (∀ s, B (s + l) = B s) → d ∣ l
  blank : ∀ i : ℕ, 1 ≤ i → i ≤ e → B (-(i : ZMod d)) = 0

/-- The motion of the pitch `f` on the rows off `f` below `J f`. -/
def Moves (e f J : ℕ) (B : ZMod d → K) : Prop :=
  ∀ i : ℕ, 0 < i → ¬f ∣ i → i + e + f < J * f → B ((i : ZMod d) + f) = B i

/-- A shift preserving every nonzero value of a function on a cycle is a period. -/
lemma periodic_of_support [NeZero d] {t : ZMod d} (h : ∀ s, B s ≠ 0 → B (s + t) = B s) :
    ∀ s, B (s + t) = B s := by
  classical
  intro s
  by_cases hs : B s = 0
  swap
  · exact h s hs
  set S := Finset.univ.filter fun s => B s ≠ 0 with hS
  have himg : S.image (fun s => s + t) = S := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_)
      (Finset.card_image_of_injective _ (add_left_injective t)).ge
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hx' := (Finset.mem_filter.1 hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [h x hx']⟩
  rw [hs]
  by_contra hne
  have : s + t ∈ S.image (fun s => s + t) := by
    rw [himg]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
  obtain ⟨x, hx, hxs⟩ := Finset.mem_image.1 this
  rw [add_left_injective t hxs] at hx
  exact (Finset.mem_filter.1 hx).2 hs

/-- **The pitch and the period divide one another.** -/
theorem dvd_or_dvd_of_moves (hB : CapCycle d e r₀ B) (hm : Moves e f J B)
    (size : 2 * d + f ≤ J * f) : d ∣ f ∨ f ∣ d := by
  by_cases hfd : f ∣ d
  · exact Or.inr hfd
  left
  have hed := hB.e_lt
  have : NeZero d := ⟨by omega⟩
  refine hB.least f (periodic_of_support fun s hs => ?_)
  have hv := ZMod.val_lt s
  have hcast : (s.val : ZMod d) = s := ZMod.natCast_zmod_val s
  have hblank : s.val + e < d := by
    by_contra h
    refine hs ?_
    have h1 := hB.blank (d - s.val) (by omega) (by omega)
    rwa [Nat.cast_sub hv.le, ZMod.natCast_self, zero_sub, neg_neg, hcast] at h1
  obtain ⟨i, hi0, hif, hie, hic⟩ :
      ∃ i : ℕ, 0 < i ∧ ¬f ∣ i ∧ i + e < 2 * d ∧ (i : ZMod d) = s := by
    rcases Nat.eq_zero_or_pos s.val with h0 | h0
    · exact ⟨d, by omega, hfd, by omega, by rw [ZMod.natCast_self, ← hcast, h0, Nat.cast_zero]⟩
    by_cases h1 : f ∣ s.val
    · refine ⟨s.val + d, by omega, fun h => hfd ?_, by omega, ?_⟩
      · exact (Nat.dvd_add_right h1).1 h
      · rw [Nat.cast_add, ZMod.natCast_self, add_zero, hcast]
    · exact ⟨s.val, h0, h1, by omega, hcast⟩
  rw [← hic]
  exact hm i hi0 hif (by omega)

/-- **A proper pitch.**  If `f ∣ d` and `f ≠ d`, then `f ∣ r₀` and the sampled cycle
`i ↦ B (i f)` is nonzero with least period `d / f`. -/
theorem sampled_of_moves (hB : CapCycle d e r₀ B) (hm : Moves e f J B)
    (size : 2 * d + f ≤ J * f) (hfd : f ∣ d) (hne : f ≠ d) :
    (f : ℤ) ∣ r₀ ∧ (∃ m : ℕ, B ((m * f : ℕ) : ZMod d) ≠ 0) ∧
      ∀ g : ℕ, (∀ m : ℕ, B (((m + g) * f : ℕ) : ZMod d) = B ((m * f : ℕ) : ZMod d)) →
        d / f ∣ g := by
  have hed := hB.e_lt
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfd hd0
  have hfd' : f < d := lt_of_le_of_ne (Nat.le_of_dvd hd0 hfd) hne
  set π := ZMod.castHom hfd (ZMod f) with hπ
  have piv : ∀ s : ZMod d, π s = (s.val : ZMod f) := fun s => by
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    rw [map_natCast]
  -- every residue off `f` moves
  have off : ∀ s : ZMod d, π s ≠ 0 → B (s + f) = B s := by
    intro s hs
    have hv := ZMod.val_lt s
    have hsf : ¬f ∣ s.val := fun h => hs (by rw [piv, ZMod.natCast_eq_zero_iff]; exact h)
    have hs0 : 0 < s.val := Nat.pos_of_ne_zero fun h => hsf (h ▸ dvd_zero _)
    have := hm s.val hs0 hsf (by omega)
    rwa [ZMod.natCast_zmod_val] at this
  have notper : ¬∀ s, B (s + f) = B s := fun h => by
    have := Nat.le_of_dvd hf0 (hB.least f h)
    omega
  have hfr : (f : ℤ) ∣ r₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra hr
    refine notper fun s => ?_
    by_cases hs : π s = 0
    swap
    · exact off s hs
    have h1 : π (r₀ - s - f) ≠ 0 := by
      rw [map_sub, map_sub, map_intCast, map_natCast, hs, ZMod.natCast_self, sub_zero, sub_zero]
      exact hr
    have h2 := off _ h1
    rw [sub_add_cancel, hB.odd] at h2
    have h3 := hB.odd (s + f)
    rw [show (r₀ : ZMod d) - (s + f) = r₀ - s - f by ring, ← h2, neg_inj] at h3
    exact h3.symm
  -- an `f`-residue is `m f`
  have grid : ∀ s : ZMod d, π s = 0 → ∃ m : ℕ, ((m * f : ℕ) : ZMod d) = s := by
    intro s hs
    rw [piv, ZMod.natCast_eq_zero_iff] at hs
    exact ⟨s.val / f, by rw [Nat.div_mul_cancel hs, ZMod.natCast_zmod_val]⟩
  refine ⟨hfr, ?_, fun g hg => ?_⟩
  · by_contra h
    push Not at h
    refine notper fun s => ?_
    by_cases hs : π s = 0
    swap
    · exact off s hs
    obtain ⟨m, rfl⟩ := grid s hs
    rw [h m, ← Nat.cast_add, show m * f + f = (m + 1) * f by ring, h]
  have offmul : ∀ s : ZMod d, π s ≠ 0 → ∀ n : ℕ, B (s + (n * f : ℕ)) = B s := by
    intro s hs n
    induction n with
    | zero => simp
    | succ n ih =>
      have : π (s + (n * f : ℕ)) ≠ 0 := by
        rwa [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      rw [show s + (((n + 1) * f : ℕ) : ZMod d) = s + (n * f : ℕ) + f by push_cast; ring,
        off _ this, ih]
  have per : ∀ s, B (s + ((g * f : ℕ) : ZMod d)) = B s := by
    intro s
    by_cases hs : π s = 0
    swap
    · exact offmul s hs g
    obtain ⟨m, rfl⟩ := grid s hs
    rw [← Nat.cast_add, ← add_mul, hg]
  have := hB.least _ per
  exact (Nat.div_dvd_iff_dvd_mul hfd hf0).2 (by rwa [mul_comm])

/-! ### A proper pitch occurs -/

/-- The cycle `(1, 0, -1, 0)` on `ZMod 4`. -/
def capWitness (s : ZMod 4) : ℚ := ![1, 0, -1, 0] s

/-- The hypotheses hold with a proper pitch: `d = 4`, `f = 2`, `r₀ = 2`, `e = 0`, `J = 5`. -/
theorem capCycle_nonvacuous :
    CapCycle 4 0 2 capWitness ∧ Moves 0 2 5 capWitness ∧ 2 * 4 + 2 ≤ 5 * 2 ∧ 2 ∣ 4 := by
  have odd : ∀ s : ZMod 4, capWitness (((2 : ℤ) : ZMod 4) - s) = -capWitness s := by
    decide +kernel
  have least : ∀ l : ZMod 4, (∀ s, capWitness (s + l) = capWitness s) → l = 0 := by
    decide +kernel
  have move : ∀ i : ZMod 4, i = 1 ∨ i = 3 → capWitness (i + 2) = capWitness i := by
    decide +kernel
  refine ⟨⟨by norm_num, odd, fun l hl => ?_, fun i h1 h2 => by omega⟩,
    fun i _ hi _ => ?_, by norm_num, by norm_num⟩
  · exact (ZMod.natCast_eq_zero_iff l 4).1 (least _ hl)
  · have h : i % 4 = 1 ∨ i % 4 = 3 := by omega
    refine move _ (h.imp (fun h => ?_) fun h => ?_)
    · rw [← ZMod.natCast_mod, h, Nat.cast_one]
    · rw [← ZMod.natCast_mod, h, Nat.cast_ofNat]

end SkewExistenceAyb.ClosingColumn
