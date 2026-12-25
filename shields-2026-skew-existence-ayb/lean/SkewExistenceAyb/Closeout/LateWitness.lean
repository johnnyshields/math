/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.LateCarrier

/-!
# A matrix instance of `lem:late-extension` with a nonzero new list

The data of `LateCarrierWitness` with an alternating diagonal of total `15` added to the first
array.  The added diagonal satisfies `eq:polarized` on its own with the second array, and it
makes `W_i = -1` at `i = 0` and at every safe date, so the conclusion of the lemma is the
nonzero assertion `W_i = -1` at the unsafe dates.  The arrays are not those of a coequal pair.
-/

namespace SkewExistenceAyb.Closeout

open Finset SkewExistenceAyb.Layers

/-- The added diagonal. -/
private def alt (u v : ℕ) : ℤ :=
  if u + v = 15 ∧ 0 < u ∧ 0 < v then (if u % 2 = 1 then 1 else -1) else 0

private def yi (u v : ℕ) : ℤ :=
  if u + v = 14 ∧ 0 < v ∧ v < 14 then (if v % 4 = 0 then 1 else if v % 4 = 2 then -1 else 0) else 0

private theorem alt_skew (u v : ℕ) : alt u v = -alt v u := by
  unfold alt
  split_ifs <;> omega

private theorem yi_skew (u v : ℕ) : yi u v = -yi v u := by
  unfold yi
  split_ifs <;> omega

private def one (a b c : ℕ) : ℤ :=
  if a ≤ 15 ∧ 15 - a ≤ b then alt a (15 - a) * yi (b - (15 - a)) c else 0

private theorem conv (a b c : ℕ) : ∑ q ∈ range (b + 1), alt a q * yi (b - q) c = one a b c := by
  unfold one
  split_ifs with h
  · rw [sum_eq_single (15 - a)]
    · intro q _ hne
      unfold alt
      rw [ite_eq_right (by omega), zero_mul]
    · intro hq
      exact absurd (mem_range.2 (by omega)) hq
  · refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    unfold alt
    rw [ite_eq_right (by omega), zero_mul]

private theorem table : ∀ a < 16, ∀ b < 16, 29 - a - b < 16 → a + b ≤ 29 →
    (one a b (29 - a - b) + one b a (29 - a - b)) + (one b (29 - a - b) a + one (29 - a - b) b a)
      + (one (29 - a - b) a b + one a (29 - a - b) b) = 0 := by
  decide +kernel

private theorem polarized_alt (a : ℕ) (ha : a ≤ 15) (b : ℕ) (hb : b ≤ 15) (c : ℕ) (hc : c ≤ 15) :
    (∑ q ∈ range (b + 1), (alt a q : ℚ) * yi (b - q) c
        + ∑ q ∈ range (a + 1), (alt q b : ℚ) * yi c (a - q))
      + (∑ q ∈ range (c + 1), (alt b q : ℚ) * yi (c - q) a
        + ∑ q ∈ range (b + 1), (alt q c : ℚ) * yi a (b - q))
      + (∑ q ∈ range (a + 1), (alt c q : ℚ) * yi (a - q) b
        + ∑ q ∈ range (c + 1), (alt q a : ℚ) * yi b (c - q))
      = 0 := by
  have second : ∀ a b c : ℕ, ∑ q ∈ range (a + 1), alt q b * yi c (a - q) = one b a c := by
    intro a b c
    rw [← conv]
    exact sum_congr rfl fun q _ => by rw [alt_skew, yi_skew c]; ring
  have key : (one a b c + one b a c) + (one b c a + one c b a) + (one c a b + one a c b) = 0 := by
    by_cases h : a + b + c = 29
    · have := table a (by omega) b (by omega) (by omega) (by omega)
      rwa [show 29 - a - b = c by omega] at this
    have z : ∀ u v w : ℕ, u + v + w ≠ 29 → one u v w = 0 := by
      intro u v w h
      unfold one yi
      split_ifs <;> omega
    rw [z a b c h, z b a c (by omega), z b c a (by omega), z c b a (by omega),
      z c a b (by omega), z a c b (by omega)]
    rfl
  rw [← conv, ← second, ← conv, ← second, ← conv, ← second] at key
  exact_mod_cast key

private theorem Y_eq (u v : ℕ) : LateCarrierWitness.carrier.Y u v = (yi u v : ℚ) := rfl

/-- The carrier of the instance. -/
noncomputable def lateCarrier : LateCarrier ℚ :=
  { LateCarrierWitness.carrier with
    X := fun u v => LateCarrierWitness.carrier.X u v + (alt u v : ℚ)
    X_skew := fun u v => by
      rw [LateCarrierWitness.carrier.X_skew u v, alt_skew u v]
      push_cast
      ring
    X_row := fun v => by
      rw [LateCarrierWitness.carrier.X_row v, show alt 0 v = 0 by simp [alt]]
      simp
    polarized := fun a ha b hb c hc => by
      have h1 := LateCarrierWitness.carrier.polarized a ha b hb c hc
      have h2 := polarized_alt a ha b hb c hc
      simp only [Y_eq] at h1 ⊢
      simp only [add_mul, sum_add_distrib]
      linear_combination h1 + h2
    X_below := fun i j (h : i + j < 12) => by
      rw [LateCarrierWitness.carrier.X_below i j h,
        show alt i j = 0 by unfold alt; rw [ite_eq_right (by omega)]]
      simp
    a_supp := fun i j (h : i + j = 12) h' => by
      rw [show alt i j = 0 by unfold alt; rw [ite_eq_right (by omega)], Int.cast_zero,
        add_zero] at h'
      exact LateCarrierWitness.carrier.a_supp i j h h'
    aQ := by
      change LateCarrierWitness.carrier.X 4 (12 - 4) + (alt 4 8 : ℚ) ≠ 0
      rw [show alt 4 8 = 0 by decide, Int.cast_zero, add_zero]
      exact LateCarrierWitness.carrier.aQ
    X_layers := fun i j (h1 : 12 ≤ i + j) (h2 : i + j < 14) h' => by
      rw [show alt i j = 0 by unfold alt; rw [ite_eq_right (by omega)], Int.cast_zero,
        add_zero] at h'
      exact LateCarrierWitness.carrier.X_layers i j h1 h2 h' }

/-- The new list: `W_i = -1` for every even `i` in `[0, 14)`. -/
theorem lateCarrier_W {i : ℕ} (hi : i < 14) (he : i % 2 = 0) : lateCarrier.W i = -1 := by
  have e1 : lateCarrier.W i = lateCarrier.X (14 - i) (i + 1) := by
    unfold LateCarrier.W
    change lateCarrier.ext lateCarrier.X ((12 : ℤ) + 2 - i) (i + 2 + 1 - 2) = _
    rw [show (12 : ℤ) + 2 - i = ((14 - i : ℕ) : ℤ) by omega,
      show (i : ℤ) + 2 + 1 - 2 = ((i + 1 : ℕ) : ℤ) by push_cast; ring]
    refine lateCarrier.ext_nat _ _ _ (show 14 - i ≤ 12 + 2 + 1 by omega)
      (show i + 1 ≤ 12 + 2 + 1 by omega)
  have xi0 : LateCarrierWitness.carrier.X (14 - i) (i + 1) = 0 := by
    by_contra h
    have h2 : 12 ≤ (14 - i) + (i + 1) ∧ (14 - i) + (i + 1) = 15 := by omega
    refine h ?_
    change (((if 14 - i + (i + 1) = 12 then
      (if 14 - i = 8 then 1 else if 14 - i = 4 then -1 else 0) else 0 : ℤ)) : ℚ) = 0
    rw [ite_eq_right (by omega), Int.cast_zero]
  have a1 : alt (14 - i) (i + 1) = -1 := by
    unfold alt
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  rw [e1]
  change LateCarrierWitness.carrier.X (14 - i) (i + 1) + (alt (14 - i) (i + 1) : ℚ) = -1
  rw [xi0, a1]
  simp

theorem lateCarrier_inputs : lateCarrier.Inputs :=
  { C_step := LateCarrierWitness.inputs.C_step
    probe := LateCarrierWitness.inputs.probe
    hβ := LateCarrierWitness.inputs.hβ
    safe := fun i (h0 : 0 < i) (h1 : i < 14) (hb : (2 : ℤ) ∣ i) _ => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
      change lateCarrier.W (n : ℤ) = lateCarrier.W ((0 : ℕ) : ℤ)
      rw [lateCarrier_W (by omega) (by omega), lateCarrier_W (by omega) rfl] }

/-- **A nondegenerate instance of `lem:late-extension`**: the hypotheses hold, `W_0 ≠ 0`, and the
conclusion at the unsafe date `2` reads `W_2 = W_0 = -1`, `W_{11} = -W_0 = 1` for the changed
carrier. -/
theorem late_extension_instance :
    ∃ S : LateCarrier ℚ, S.Inputs ∧ S.W 0 = -1 ∧
      ∃ S' : LateCarrier ℚ, Changed S.X S.Y S'.X S'.Y ∧ S'.W 2 = -1 ∧ S'.W 11 = 1 := by
  have w0 : lateCarrier.W 0 = -1 := lateCarrier_W (i := 0) (by omega) rfl
  obtain ⟨S', ch, ⟨em, eH, -, eR, ev⟩, -, -, e0, -, h⟩ :=
    late_extension_carrier lateCarrier lateCarrier_inputs
  have h2 := h 2 (by norm_num) (show (2 : ℤ) < (12 : ℕ) + (2 : ℕ) by norm_num)
    (show ((4 : ℕ) : ℤ) ∣ 2 - (2 : ℕ) by norm_num)
  refine ⟨_, lateCarrier_inputs, w0, S', ch, ?_, ?_⟩
  · rw [h2.1, e0, w0]
  · have h11 := h2.2
    change S'.W ((12 : ℕ) + (2 : ℕ) - ((2 : ℕ) + (1 : ℕ) - (2 : ℕ)) - 2) = -S'.W 0 at h11
    rw [show ((12 : ℕ) : ℤ) + (2 : ℕ) - ((2 : ℕ) + (1 : ℕ) - (2 : ℕ)) - 2 = 11 by norm_num,
      e0, w0, neg_neg] at h11
    exact h11

end SkewExistenceAyb.Closeout
