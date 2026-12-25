/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Simultaneous
import SkewExistenceAyb.Placements.CellSimultaneous
import SkewExistenceAyb.FullDiagonal.CutWords

/-!
# The repeats of the second word

`shields-2026-skew-existence-ayb.tex`, `subsec:full-read`.  The companion pair has the ratios of
the pair inverted, so the signal statement holds for it, and the word of the second diagram
repeats at distance `q`.

* `coeff_ratio_inv`: a vanishing coefficient passes to the inverse ratio.
* `companion_repeats`: the repeats of the second word and of its turn.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset
open PowerSeries (coeff)

/-- For two unit series agreeing below `q`, a vanishing coefficient of `V/U` below `2q` is one of
`U/V`. -/
theorem coeff_ratio_inv {U V : PowerSeries HField} (cU : PowerSeries.constantCoeff U = 1)
    (cV : PowerSeries.constantCoeff V = 1) {q s : ℕ} (low : ∀ i < q, coeff i U = coeff i V)
    (s0 : 0 < s) (sq : s < q) (z : coeff (q + s) (V * U⁻¹) = 0) :
    coeff (q + s) (U * V⁻¹) = 0 := by
  have iU : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cU]; exact one_ne_zero)
  have iV : V * V⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cV]; exact one_ne_zero)
  have d : (PowerSeries.X : PowerSeries HField) ^ q ∣ V - U :=
    PowerSeries.X_pow_dvd_iff.2 fun m hm => by rw [map_sub, low m hm, sub_self]
  have d1 : (PowerSeries.X : PowerSeries HField) ^ q ∣ V * U⁻¹ - 1 := by
    rw [show V * U⁻¹ - 1 = (V - U) * U⁻¹ by rw [sub_mul, iU]]
    exact d.mul_right _
  have d2 : (PowerSeries.X : PowerSeries HField) ^ q ∣ U * V⁻¹ - 1 := by
    rw [show U * V⁻¹ - 1 = -((V - U) * V⁻¹) by rw [sub_mul, iV]; ring]
    exact (d.mul_right _).neg_right
  have one : V * U⁻¹ * (U * V⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc U⁻¹, mul_comm U⁻¹, iU, one_mul, iV]
  have e : U * V⁻¹ = 1 + 1 - V * U⁻¹ - (V * U⁻¹ - 1) * (U * V⁻¹ - 1) := by
    linear_combination one
  have big : coeff (q + s) ((V * U⁻¹ - 1) * (U * V⁻¹ - 1)) = 0 := by
    have := mul_dvd_mul d1 d2
    rw [← pow_add] at this
    exact PowerSeries.X_pow_dvd_iff.1 this _ (by omega)
  have c1 : coeff (q + s) (1 : PowerSeries HField) = 0 := by
    rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
  rw [e, map_sub, map_sub, map_add, big, z, c1]
  ring

/-- **The repeats of the second word** and of its turn. -/
theorem companion_repeats {N g q P : ℕ} {F B : Diagram} {h : Coequal F B N}
    (H : ActiveFirst h q) (hPq : P ∣ q) (grid : ∀ i ≤ N, h.diagK i ≠ 0 → P ∣ i) (g0 : 0 < g)
    (gP : g ≤ P)
    (sig : ∀ s, 0 < s → s < g → coeff (q + s) h.ratio = 0 ∧ coeff (q + s) h.rot.ratio = 0) :
    (∃ L, Repeats (rotate B) N q g L) ∧ ∃ L, Repeats (rotate (rotate B)) N q g L := by
  have gq : g ≤ q := le_trans gP (Nat.le_of_dvd H.pos hPq)
  have Hc : ActiveFirst (companionPair h) q :=
    ⟨fun i j ij jN => by rw [companion_xM h]; exact H.lower i j ij jN, H.pos,
      fun i iq => by unfold Coequal.diagK; rw [companion_xM h]; exact H.first i iq,
      by unfold Coequal.diagK; rw [companion_xM h]; exact H.active⟩
  have gridc : ∀ i ≤ N, (companionPair h).diagK i ≠ 0 → P ∣ i := fun i hi c => by
    refine grid i hi ?_
    unfold Coequal.diagK at c ⊢
    rwa [companion_xM h] at c
  have one : ∀ {X : Diagram} (hX : IsConnectedSkew X),
      PowerSeries.constantCoeff (uS hX) = 1 := fun hX => by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have units : ∀ {X Y : Diagram} {hX : IsConnectedSkew X} {hY : IsConnectedSkew Y},
      (∀ i < q, uA hX i = uA hY i) → ∀ i < q, coeff i (uS hX) = coeff i (uS hY) := by
    intro X Y hX hY e i iq
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, e i iq]
  have s1 : ∀ s, 0 < s → s < g → coeff (q + s) (companionPair h).ratio = 0 := fun s s0 sg => by
    have z := (sig s s0 sg).2
    unfold Coequal.ratio at z ⊢
    exact coeff_ratio_inv (one _) (one _) (units H.rot.lag.2.1) s0 (by omega) z
  have s2 : ∀ s, 0 < s → s < g → coeff (q + s) (companionPair h).rot.ratio = 0 := fun s s0 sg => by
    have z := (sig s s0 sg).1
    unfold Coequal.ratio at z ⊢
    rw [rotate_rotate_uS h.right, rotate_rotate_uS h.left]
    exact coeff_ratio_inv (one _) (one _) (units H.lag.2.1) s0 (by omega) z
  obtain ⟨L, gL, LN, cutL, words, cq, cq1⟩ := Cut.exists_shift Hc hPq gridc g0 gP s1
  obtain ⟨L', gL', LN', cutL', words', cq', cq1'⟩ :=
    Cut.exists_shift Hc.rot hPq
      (fun i hi c => gridc i hi (by rwa [(companionPair h).diagK_rot, neg_ne_zero] at c)) g0 gP s2
  exact ⟨⟨L, gL, LN, cutL, words, cq, cq1⟩, ⟨L', gL', LN', cutL', words', cq', cq1'⟩⟩

end SkewExistenceAyb.WideCross
