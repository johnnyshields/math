/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Flat
import SkewExistenceAyb.Induction.Quotient
import SkewExistenceAyb.Grids.SeparateTransport

/-!
# A rectangular turn with a nonempty carried set

The ribbon composition `α ∘ (2)`, `α` the ribbon with steps `1100`, and its half-turn
`α* ∘ (2)`.  The multiplier of the turn is a series in `z²`, so the five odd positions, which lie
in the first port and not in the second, are carried separately: all hypotheses of
`lem:rectangular-turn` hold with `B = {1, 3, 5, 7, 9}` and a multiplier different from one.
-/

namespace SkewExistenceAyb.Closeout

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Flat
open PowerSeries (coeff X)

private theorem words {A : Diagram} {N : ℕ} {R : Finset ℕ} (f : IsFlat A N R) (N0 : 0 < N)
    {k : ℕ} (hk : k ≤ N) :
    wordX A k = (if k = N then 1 else if k = 0 then 0 else if k ∈ R then 1 else 0) ∧
      wordY A k = (if k = 0 then 1 else if k = N then 0 else if k ∈ R then 1 else 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · simp [wordX_zero, wordY_zero, N0.ne]
  rcases hk.lt_or_eq with q | rfl
  · obtain ⟨h1, h2⟩ := f.letters k k0 q
    rw [h1, h2, ite_eq_right q.ne, ite_eq_right k0.ne', ite_eq_right k0.ne', ite_eq_right q.ne]
    exact ⟨rfl, rfl⟩
  · have a := wordX_span f.connected
    have b := wordY_span f.connected
    rw [f.span_eq] at a b
    simp [a, b, k0.ne']

/-- **A nondegenerate instance of `lem:rectangular-turn`.** -/
theorem rectangular_turn_instance :
    ∃ (D E : Diagram) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (B : Finset ℕ),
      cellSchur D = cellSchur E ∧ IsTranslate (rotate D) E ∧ B.Nonempty ∧
      (∀ b ∈ B, 0 < b ∧ b < span D ∧ Grids.bit D .Y b = 1 ∧ Grids.bit D .X b = 0) ∧
      (∀ j ≤ span D, span D - j ∉ B →
        ∑ i ∈ B.filter (· ≤ j), coeff (j - i) (Grids.ratio hD hE) * uA hD i = 0) ∧
      (∀ b ∈ B, coeff (span D - b)
        (Grids.ratio hD hE * PowerSeries.mk (fun i => if i ∈ B then 0 else uA hD i)) = 0) ∧
      ∃ s, 0 < s ∧ coeff s (Grids.ratio hD hE) ≠ 0 := by
  obtain ⟨D, fD⟩ := exists_isFlat (N := 10) (S := {1, 2, 3, 4, 5, 7, 9}) (by omega) (by decide)
  obtain ⟨α, fα⟩ := exists_isFlat (N := 5) (S := {1, 2}) (by omega) (by decide)
  have fE := fD.rot
  have fβ := fα.rot
  rw [show ({1, 2, 3, 4, 5, 7, 9} : Finset ℕ).image (10 - ·) = {1, 3, 5, 6, 7, 8, 9} by decide]
    at fE
  rw [show ({1, 2} : Finset ℕ).image (5 - ·) = {3, 4} by decide] at fβ
  set E := rotate D with hEdef
  have hD := fD.connected
  have hE := fE.connected
  set B : Finset ℕ := {1, 3, 5, 7, 9} with hB
  have co : cellSchur D = cellSchur E := (cellSchur_rotate D).symm
  -- the ports of the two compositions
  have port : ∀ {A A' : Diagram} {R T : Finset ℕ} (f : IsFlat A 10 R) (g : IsFlat A' 5 T),
      (∀ j ≤ 5, (2 * j ∈ R ↔ j ∈ T)) → (0 ∉ R ∧ 10 ∉ R ∧ 0 ∉ T ∧ 5 ∉ T) →
      ∀ j ≤ 5, support (wordX A) (wordY A) .Y (j * 2 + 0)
          = support (wordX A') (wordY A') .Y j ∧
        support (wordX A) (wordY A) .X (j * 2 + 0) = support (wordX A') (wordY A') .X j := by
    intro A A' R T f g m n j hj
    obtain ⟨x1, y1⟩ := words f (by omega) (show j * 2 + 0 ≤ 10 by omega)
    obtain ⟨x2, y2⟩ := words g (by omega) hj
    have e : j * 2 + 0 = 2 * j := by omega
    have m1 := m j hj
    obtain ⟨n1, n2, n3, n4⟩ := n
    rw [e] at x1 y1 ⊢
    simp only [support, x1, x2, y1, y2]
    have a0 : (2 * j = 0) ↔ j = 0 := by omega
    have a5 : (2 * j = 10) ↔ j = 5 := by omega
    simp only [a0, a5]
    by_cases c0 : j = 0
    · subst c0
      simp_all
    by_cases c5 : j = 5
    · subst c5
      simp_all
    simp [c0, c5, m1]
  have odd : ∀ {A : Diagram} {R : Finset ℕ} (f : IsFlat A 10 R),
      (∀ k < 10, k % 2 = 1 → k ∈ R) → ∀ (l : Label) (k : ℕ), k ≤ 10 → k % 2 = 1 →
        support (wordX A) (wordY A) l k = if l = Label.Y then 1 else 0 := by
    intro A R f m l k hk kr
    have k10 : k ≠ 10 := fun c => by omega
    have k0 : k ≠ 0 := fun c => by omega
    obtain ⟨x1, y1⟩ := words f (by omega) hk
    have mk := m k (by omega) kr
    cases l <;> simp [support, x1, y1, k10, k0, mk]
  obtain ⟨S, -, rel, -⟩ := Induction.port_quotient (F := D) (G := E) (D := α) (D' := rotate α)
    hD hE fα.connected fβ.connected (b := 2) (w := 0) (M := 5) (by omega) (by omega)
    fD.span_eq fE.span_eq fα.span_eq fβ.span_eq (cellSchur_rotate α).symm
    (pY := (.Y, 0)) (pX := (.X, 0)) le_rfl le_rfl (by simp)
    (port fD fα (by decide) (by decide)) (port fE fβ (by decide) (by decide))
    (fun l r hr h1 h2 => by
      have r1 : r = 1 := by
        have r0 : r ≠ 0 := by
          rintro rfl
          cases l
          · exact h2 rfl
          · exact h1 rfl
        omega
      subst r1
      exact ⟨_, fun k hk kr =>
        ⟨odd fD (by decide) l k (by omega) kr, odd fE (by decide) l k (by omega) kr⟩⟩)
  -- the multiplier has no odd term below the span
  set R := Grids.ratio hD hE with hR
  have unit : PowerSeries.constantCoeff (PowerSeries.mk (uA hD)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, uA_zero]
    exact one_ne_zero
  have mul : R * PowerSeries.mk (uA hD) = PowerSeries.mk (uA hE) := by
    rw [hR, Grids.ratio, mul_assoc, PowerSeries.inv_mul_cancel _ unit, mul_one]
  have trunc : X ^ 10 ∣ R - PowerSeries.expand 2 two_ne_zero S := by
    have d : X ^ 10 ∣ (R - PowerSeries.expand 2 two_ne_zero S) * PowerSeries.mk (uA hD) := by
      rw [sub_mul, mul]
      refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
      rw [map_sub, PowerSeries.coeff_mk, rel k (by omega)]
      exact sub_self _
    exact (IsUnit.dvd_mul_right (PowerSeries.isUnit_iff_constantCoeff.2
      (isUnit_iff_ne_zero.2 unit))).1 d
  have even : ∀ k < 10, k % 2 = 1 → coeff k R = 0 := by
    intro k hk k1
    have h := PowerSeries.X_pow_dvd_iff.1 trunc k hk
    rwa [map_sub, PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega), sub_zero] at h
  have sD : span D = 10 := fD.span_eq
  have memB : ∀ i, i ∈ B ↔ i < 10 ∧ i % 2 = 1 := by
    intro i
    rw [hB]
    simp only [mem_insert, mem_singleton]
    omega
  refine ⟨D, E, hD, hE, B, co, ⟨0, by simp [hEdef, SkewGluing.translate]⟩,
    ⟨1, by decide⟩, fun b hb => ?_, fun j hj hjB => ?_, fun b hb => ?_, ?_⟩
  · obtain ⟨b10, b1⟩ := (memB b).1 hb
    have mem : b ∈ ({1, 2, 3, 4, 5, 7, 9} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]
      omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · exact odd fD (by decide) .Y b (by omega) b1
    · exact odd fD (by decide) .X b (by omega) b1
  · rw [sD] at hj hjB
    rw [memB] at hjB
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨hiB, hij⟩ := mem_filter.1 hi
    obtain ⟨i10, i1⟩ := (memB i).1 hiB
    rw [even (j - i) (by omega) (by omega), zero_mul]
  · obtain ⟨b10, b1⟩ := (memB b).1 hb
    rw [sD, PowerSeries.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [PowerSeries.coeff_mk]
    split_ifs with h
    · rw [mul_zero]
    · rw [memB] at h
      rw [even x.1 (by omega) (by omega), zero_mul]
  · by_contra none
    push Not at none
    have one : R = 1 := by
      ext s
      rcases Nat.eq_zero_or_pos s with rfl | s0
      · have h := congrArg (coeff 0) mul
        rw [PowerSeries.coeff_mul, show antidiagonal 0 = {((0 : ℕ), 0)} by decide, sum_singleton,
          PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, uA_zero, uA_zero, mul_one] at h
        rw [h, PowerSeries.coeff_one, ite_eq_left rfl]
      · rw [none s s0, PowerSeries.coeff_one, ite_eq_right s0.ne']
    rw [one, one_mul] at mul
    have h := congrArg (coeff 2) mul
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h
    have nD : uA hD 2 ≠ 0 := (uA_ne_zero_iff hD).2 (by
      rw [boundaryY, mem_filter, mem_range, sD]
      exact ⟨by omega, (words fD (by omega) (by omega)).2.trans (by decide)⟩)
    have nE : uA hE 2 = 0 := by
      by_contra c
      have m := (uA_ne_zero_iff hE).1 c
      rw [boundaryY, mem_filter] at m
      rw [(words fE (by omega) (by omega)).2] at m
      exact absurd m.2 (by decide)
    exact nD (h.trans nE)

/-- `lem:rectangular-turn` applied to the instance: a nonempty reflection invariant set. -/
theorem rectangular_turn_applied :
    ∃ (D : Diagram) (B : Finset ℕ), B.Nonempty ∧ ∀ b ∈ B, span D - b ∈ B := by
  obtain ⟨D, E, hD, hE, B, co, turn, ne, hmem, hsep, hrest, -⟩ := rectangular_turn_instance
  exact ⟨D, B, ne, (Grids.rectangular_turn hD hE co turn B hmem hsep hrest).1⟩

end SkewExistenceAyb.Closeout
