/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.Assembly
import SkewExistenceAyb.SortForm.Connected

/-!
# The hypotheses of the sorts are satisfiable by sorts which move a bit

Both sorts take `A = B`, a word of span six.  The directed sort (`p = 4`, short residue `3`,
full residue `1`) moves the bit at `3` to `5`; the same-horizon sort (`p = 3`) moves the bit at
`2` to `1`.

`staticForm_witness`: the hypotheses of `exists_staticForm` hold for a word of span four over a
one-box outer (one age); with zero lists `eq:inverse-sort` holds too.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

/-- A word of span six with `Y` occupied at `0`, `a`, `3`, and `X` at `4`, `5`, `6`. -/
theorem exists_six {a : ℕ} (ha : a = 1 ∨ a = 2) :
    ∃ A : Diagram, ∃ hA : IsConnectedSkew A, span A = 6 ∧
      (∀ k ≤ 6, bit A .Y k = if k = 0 ∨ k = a ∨ k = 3 then 1 else 0) ∧
      (∀ n < 6, 0 < wordHeight (wordX A) (wordY A) n) ∧
      (∀ n, 3 ≤ n → n < 5 → 1 < wordHeight (wordX A) (wordY A) n) ∧ ratio hA hA = 1 := by
  set X : ℕ → ℤ := fun k => if 4 ≤ k then 1 else 0 with hX
  set Y : ℕ → ℤ := fun k => if k = 0 ∨ k = a ∨ k = 3 then 1 else 0 with hY
  have low : ∀ n < 6, 0 < wordHeight X Y n := fun n hn => by
    obtain rfl | rfl := ha <;> interval_cases n <;> simp only [wordHeight, hX, hY] <;> decide
  have mid : ∀ n, 3 ≤ n → n < 5 → 1 < wordHeight X Y n := fun n h3 hn => by
    obtain rfl | rfl := ha <;> interval_cases n <;> simp only [wordHeight, hX, hY] <;> decide
  have closed : ClosedWord 6 X Y := by
    refine ⟨by omega, by obtain rfl | rfl := ha <;> simp [hX, hY],
      by obtain rfl | rfl := ha <;> simp [hX, hY], fun k _ _ => ?_, low, ?_⟩
    · simp only [hX, hY]
      split_ifs <;> simp
    · obtain rfl | rfl := ha <;> simp only [wordHeight, hX, hY] <;> decide
  obtain ⟨A, hA, sA, wA, -⟩ := exists_connectedSkew_of_closedWord closed
  have height : ∀ n < 7, wordHeight (wordX A) (wordY A) n = wordHeight X Y n := fun n hn => by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [(wA i (by omega)).1, (wA i (by omega)).2]
  refine ⟨A, hA, sA, fun k hk => ?_, fun n hn => ?_, fun n h3 hn => ?_, ?_⟩
  · exact (wA k hk).2
  · rw [height n (by omega)]
    exact low n hn
  · rw [height n (by omega)]
    exact mid n h3 hn
  · rw [ratio, PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]
      exact one_ne_zero)]

theorem coeff_one_grid {p j : ℕ} (hj : ¬p ∣ j) : coeff j (1 : PowerSeries HField) = 0 := by
  rw [coeff_one, ite_eq_right fun c => hj (by rw [c]; exact dvd_zero p)]

/-- **A directed sort which moves a bit**: the hypotheses of `exists_sort` with `e = 1`. -/
theorem directed_sort_witness : ∃ A D E : Diagram, ∃ (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E), IsConnectedSkew A ∧ span D = 6 ∧ bit A .Y 3 = 1 ∧
      bit A .Y 5 = 0 ∧ bit D .Y 3 = 0 ∧ bit D .Y 5 = 1 ∧ cellSchur D = cellSchur E ∧
      ∀ j ≤ 6, ¬4 ∣ j → coeff j (ratio hD hE) = 0 := by
  obtain ⟨A, hA, sA, bits, low, mid, one⟩ := exists_six (a := 1) (.inl rfl)
  have y3 : bit A .Y 3 = 1 := by rw [bits 3 (by omega)]; simp
  have y5 : bit A .Y 5 = 0 := by rw [bits 5 (by omega)]; simp
  have room : ∀ n < 6, ((straddle A 4 3 1 1 n).card : ℤ) < wordHeight (wordX A) (wordY A) n := by
    intro n hn
    have sub : straddle A 4 3 1 1 n ⊆ if 3 ≤ n ∧ n < 5 then {3} else ∅ := by
      intro k hk
      simp only [straddle, mem_filter, mem_range] at hk
      obtain ⟨k1, k2, k3, k4, -⟩ := hk
      rw [bits k (by omega)] at k4
      have : k = 3 := by
        split_ifs at k4 with c
        · omega
        · exact absurd k4 (by omega)
      subst this
      rw [ite_eq_left (by omega)]
      exact mem_singleton_self _
    have c := card_le_card sub
    split_ifs at c with h
    · have := mid n h.1 h.2
      rw [card_singleton] at c
      omega
    · have := low n hn
      rw [card_empty] at c
      omega
  obtain ⟨D, E, hD, hE, sD, -, -, -, DY, -, co, grid⟩ := exists_sort hA hA rfl (N := 6)
    (p := 4) (r₁ := 3) (r₂ := 1) (e := 1) sA (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun t => by omega)
    (fun j _ hj => by rw [one]; exact coeff_one_grid hj) room room
  have d3 : bit D .Y 3 = 0 := by
    rw [DY 3 (by omega), ite_eq_left (by omega), show (3 / 4 + 1) * 4 + 1 = 5 from rfl, y3, y5]
    rfl
  have d5 : bit D .Y 5 = 1 := by
    rw [DY 5 (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (5 / 4 - 1) * 4 + 3 = 3 from rfl, y3, y5]
    rfl
  exact ⟨A, D, E, hD, hE, hA, sD, y3, y5, d3, d5, co, grid⟩

/-- **A same-horizon sort which moves a bit**: the hypotheses of `sort_same_horizon`. -/
theorem same_horizon_witness : ∃ A D E : Diagram, ∃ (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E), IsConnectedSkew A ∧ span D = 6 ∧ bit A .Y 1 = 0 ∧
      bit A .Y 2 = 1 ∧ bit D .Y 1 = 1 ∧ bit D .Y 2 = 0 ∧ cellSchur D = cellSchur E ∧
      ∀ j ≤ 6, ¬3 ∣ j → coeff j (ratio hD hE) = 0 := by
  obtain ⟨A, hA, sA, bits, -, -, one⟩ := exists_six (a := 2) (.inr rfl)
  have y1 : bit A .Y 1 = 0 := by rw [bits 1 (by omega)]; simp
  have y2 : bit A .Y 2 = 1 := by rw [bits 2 (by omega)]; simp
  obtain ⟨D, E, hD, hE, sD, -, -, -, DY, -, co, grid⟩ := sort_same_horizon hA hA rfl (N := 6)
    (p := 3) (r₁ := 2) (r₂ := 1) sA (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun t => by omega) (fun j _ hj => by rw [one]; exact coeff_one_grid hj)
  have d1 : bit D .Y 1 = 1 := by
    rw [DY 1 (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 1 / 3 * 3 + 2 = 2 from rfl, y1, y2]
    rfl
  have d2 : bit D .Y 2 = 0 := by
    rw [DY 2 (by omega), ite_eq_left (by omega), show 2 / 3 * 3 + 1 = 1 from rfl, y1, y2]
    rfl
  exact ⟨A, D, E, hD, hE, hA, sD, y1, y2, d1, d2, co, grid⟩

/-- **The hypotheses of `exists_staticForm` are satisfiable**, on one age: `A = B` of span four,
pitch `4`, donor slot `(Y, 2)`, receiver residue `1`; with zero lists `eq:inverse-sort` holds, so
the bundle `StaticForm` is produced from actual signals. -/
theorem staticForm_witness : ∃ S : PowerSeries HField,
    Nonempty (StaticForm ({0} : Finset ℕ) 0 S 0 0 0 0 0 0) := by
  -- the word of span four and the one-box outer
  have word : ∀ (N : ℕ) (X Y : ℕ → ℤ), ClosedWord N X Y →
      ∃ A : Diagram, IsConnectedSkew A ∧ span A = N ∧
        (∀ k ≤ N, bit A .Y k = Y k) ∧ ∀ k ≤ N, bit A .X k = 1 - X k := by
    intro N X Y closed
    obtain ⟨A, hA, sA, wA, -⟩ := exists_connectedSkew_of_closedWord closed
    refine ⟨A, hA, sA, fun k hk => (wA k hk).2, fun k hk => ?_⟩
    change 1 - wordX A k = 1 - X k
    rw [(wA k hk).1]
  obtain ⟨A, hA, sA, AY, AX⟩ := word 4 (fun k => if 3 ≤ k then 1 else 0)
    (fun k => if k = 0 ∨ k = 2 then 1 else 0)
    ⟨by omega, by simp, by simp, fun k _ _ => by split_ifs <;> simp,
      fun n hn => by interval_cases n <;> (simp only [wordHeight]; decide),
      by (simp only [wordHeight]; decide)⟩
  obtain ⟨D, hD, sD, DY, DX⟩ := word 1 (fun k => if 1 ≤ k then 1 else 0)
    (fun k => if k = 0 then 1 else 0)
    ⟨by omega, by simp, by simp, fun k _ _ => by omega,
      fun n hn => by interval_cases n; simp only [wordHeight]; decide,
      by (simp only [wordHeight]; decide)⟩
  have hR := isConnectedSkew_rotate hA
  have sR : span (rotate A) = 4 := span_rotate.trans sA
  have port : ∀ j ≤ 1, bit A .Y (j * 4 + 0) = bit D .Y j ∧
      bit A .X (j * 4 + 0) = bit D .X j := by
    intro j hj
    rw [AY _ (by omega), AX _ (by omega), DY j hj, DX j hj]
    interval_cases j <;> simp
  have constant : ∀ (l : Label) (r : ℕ), 0 < r → r < 4 → ∃ c : ℤ,
      ∀ k ≤ 1 * 4 + 0, k % 4 = r → bit A l k = c := fun l r r0 r4 =>
    ⟨bit A l r, fun k hk h => by rw [show k = r by omega]⟩
  have y2 : bit A .Y (0 * 4 + 2) = 1 := by rw [AY _ (by omega)]; simp
  have vne : vA hR 1 ≠ 0 := by
    refine signal_ne_zero_of_bit hR (l := .X) (k := 1) (by omega) ?_
    rw [bit_rotate hA (by omega), sA, show Label.X.swap = Label.Y from rfl, AY _ (by omega)]
    simp
  obtain ⟨S, Q, Φ, -, -, -, -, -, form⟩ := exists_staticForm hA hA hD hD rfl (f := 4) (w := 0)
    (M := 1) (by omega) (by omega) sA sA sD sD rfl (pY := (.Y, 0)) (pX := (.X, 0)) le_rfl le_rfl
    (by simp) ⟨0, rfl⟩ ⟨0, rfl⟩ port port
    (fun l r r4 nY nX => by
      have r0 : 0 < r := Nat.pos_of_ne_zero fun c => by
        subst c
        cases l
        exacts [nX rfl, nY rfl]
      obtain ⟨c, hc⟩ := constant l r r0 r4
      exact ⟨c, fun k hk h => ⟨hc k hk h, hc k hk h⟩⟩)
    (fun l r r4 odd => by
      obtain ⟨c, hc⟩ := constant l r odd.pos r4
      exact ⟨c, fun k hk h => hc k (by omega) h⟩)
    hR sR (fun _ _ => ⟨rfl, rfl⟩)
    (fun j hj _ a ha => by
      rw [sR] at ha
      obtain rfl : a = 0 := by omega
      rwa [Nat.zero_mul, Nat.zero_add])
    (fun s hs h0 a ha => by
      rw [sR] at ha
      rcases Nat.eq_zero_or_pos a with rfl | a0
      · rwa [Nat.zero_mul, Nat.zero_add]
      · have s0 : s = 0 := by
          have := Nat.mul_le_mul_right 4 a0
          omega
        rw [s0, wordY_zero] at h0
        exact absurd h0 one_ne_zero)
    (Γ := ({0} : Finset ℕ)) (γ₀ := 0) (mem_singleton_self 0) (fun _ => (.Y, 2))
    (fun a ha b hb _ => by
      rw [coe_singleton, Set.mem_singleton_iff] at ha hb
      rw [ha, hb])
    (fun _ _ => ⟨Nat.zero_lt_two, by decide, even_two, by simp, by simp⟩)
    (fun c hc => by
      obtain rfl : c = 0 := by omega
      exact y2)
    (fun _ => 1) 1 (by simp) vne (ps := (.Y, 0)) (.inl rfl) 0 0 0 (by simp) 0 0 0
  refine ⟨S, form ?_⟩
  have zero : ∀ x : PowerSeries HField, sortOp S 0 0 x = 0 := fun x => by
    ext n
    rw [coeff_sortOp]
    simp
  simp [inverseSum, zero]

end SkewExistenceAyb.PhaseCoords.SortForm
