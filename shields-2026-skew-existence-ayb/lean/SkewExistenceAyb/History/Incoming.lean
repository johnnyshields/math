/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Separation
import SkewExistenceAyb.Forces.Lines
import SkewExistenceAyb.History.ShortWindowReflection

/-!
# `lem:short-window-row`: the two comparisons from the weak solutions

The columns of the two placements on the gaps are solutions of weak squares.

* `incoming_of_same_load`: at a mask of total excess one, two solutions of one load differ by a
  multiple of the initial unit, which left division by that unit removes from the positive rows.
* `forward_of_rows`: at a distance `w` where both touched wholes end before the column `t`, the
  scalar equation `(H_T(w) - H_S(w)) f = 0` makes the two continuations of a common load agree.
* `short_window_row_of_solutions`: `lem:short-window-row` from the identification of the
  placement entries with these solutions.

That the placement entries are such solutions, that the touched wholes end before `t`, and the
scalar equation on the force are hypotheses, as is the reflection of the increment
(`increment_reflect` for skew periodic entries).
-/

namespace SkewExistenceAyb.History

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The incoming comparison.**  `S`, `P` a weak mask of total excess one, `u` the initial unit
with its column in `V(S, P)`.  Two inputs on `S` with the same outputs on `P` have, after left
division by `u`, the same positive rows. -/
theorem incoming_of_same_load {S P : Finset (Fin (n + 1))} (total : S.card = P.card + 1)
    (weak : ∀ k, (P.filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card) (u : PowerSeries HField)
    (u0 : coeff 0 u = 1) (hu : vec n u ∈ homog S P) (y₁ y₂ : Fin (n + 1) → HField)
    (s₁ : ∀ x, x ∉ S → y₁ x = 0) (s₂ : ∀ x, x ∉ S → y₂ x = 0)
    (load : ∀ p ∈ P, (heatSquare n *ᵥ y₁) p = (heatSquare n *ᵥ y₂) p)
    (k : Fin (n + 1)) (hk : k ≠ 0) :
    (toep n u⁻¹ *ᵥ y₁) k = (toep n u⁻¹ *ᵥ y₂) k := by
  have hd : y₁ - y₂ ∈ homog S P := mem_homog.2
    ⟨fun x hx => by rw [Pi.sub_apply, s₁ x hx, s₂ x hx, sub_zero],
      fun p hp => by rw [mulVec_sub, Pi.sub_apply, load p hp, sub_self]⟩
  obtain ⟨v, _, _, line⟩ := homog_line total weak
  obtain ⟨a, ha⟩ := line _ hu
  obtain ⟨d, hd'⟩ := line _ hd
  have a0 : a ≠ 0 := by
    intro h
    have := congrFun ha 0
    simp [h, vec, u0] at this
  have e : y₁ - y₂ = (d * a⁻¹) • vec n u := by
    rw [hd', ha, smul_smul, inv_mul_cancel_right₀ a0]
  have unit : toep n u⁻¹ *ᵥ vec n u = vec n 1 := by
    rw [toep_mulVec_vec, PowerSeries.inv_mul_cancel]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
    exact one_ne_zero
  have hk' : k.val ≠ 0 := fun h => hk (Fin.ext h)
  have z : (toep n u⁻¹ *ᵥ (y₁ - y₂)) k = 0 := by
    rw [e, mulVec_smul, unit]
    simp [vec, PowerSeries.coeff_one, hk']
  rwa [mulVec_sub, Pi.sub_apply, sub_eq_zero] at z

/-- **The forward comparison.**  Both wholes touching `w` end before `t` and the scalar equation
holds: the two continuations `-L_Z g` of a common load have the same normalized row `w`. -/
theorem forward_of_rows (T S : WeakMask n) {t : ℕ} (t0 : 0 < t) (U₀ : PowerSeries HField)
    (u0 : coeff 0 U₀ = 1) (hu : ∀ k < t, coeff k U₀ ∈ lettersBefore t) (w : Fin (n + 1))
    (wt : w.val < t) (hT : (T.stopFrom w).val < t) (hS : (S.stopFrom w).val < t)
    (scalar : ∑ l, (T.stopPostRow U₀ w 0 l - S.stopPostRow U₀ w 0 l) * postForce U₀ t l.val
      = 0) (g : Fin (n + 1) → HField) :
    (toep n U₀⁻¹ *ᵥ -(T.inverse *ᵥ g)) w = (toep n U₀⁻¹ *ᵥ -(S.inverse *ᵥ g)) w :=
  coefficient_eq_of_rows T S U₀ w
    (short_window_rows_eq_of_stops T S t0 U₀ u0 hu w wt hT hS scalar) g

/-- The placement entries of `eq:column-lists` as weak solutions.  `T`, `S` are the two gaps from
the fresh distance `n = t - R`, `U` the unit. -/
structure SlabSolutions (C : ℤ → ℤ → HField) (A b e t R i : ℤ) (n : ℕ) (T S : WeakMask n)
    (U : PowerSeries HField) : Prop where
  /-- Before the fresh date both placements solve one square under one load. -/
  incoming : ∀ x p : ℤ, R < x → x < t → 0 < p → p < t - R →
    ∃ (m : ℕ) (Sₘ Pₘ : Finset (Fin (m + 1))) (u : PowerSeries HField)
      (y₁ y₂ : Fin (m + 1) → HField) (k : Fin (m + 1)),
      Sₘ.card = Pₘ.card + 1 ∧
      (∀ j, (Pₘ.filter (· ≤ j)).card ≤ (Sₘ.filter (· ≤ j)).card) ∧
      coeff 0 u = 1 ∧ vec m u ∈ homog Sₘ Pₘ ∧
      (∀ z, z ∉ Sₘ → y₁ z = 0) ∧ (∀ z, z ∉ Sₘ → y₂ z = 0) ∧
      (∀ q ∈ Pₘ, (heatSquare m *ᵥ y₁) q = (heatSquare m *ᵥ y₂) q) ∧ k ≠ 0 ∧
      C (A + x) (A - p) = (toep m u⁻¹ *ᵥ y₁) k ∧ C (b + x) (b - p) = (toep m u⁻¹ *ᵥ y₂) k
  /-- After the fresh date the placements continue one load on the two gaps, with a common earlier
  term `a`. -/
  forward : ∀ w : Fin (n + 1), 0 < (w.val : ℤ) → (w.val : ℤ) < i → e < i - w.val →
    i - w.val ≠ t - R + e → ∃ (g : Fin (n + 1) → HField) (a : HField),
      C (A + (t + w.val)) (A - (i - w.val - e))
        = (toep n U⁻¹ *ᵥ -(T.inverse *ᵥ g)) w + a ∧
      C (b + (t + w.val)) (b - (i - w.val - e))
        = (toep n U⁻¹ *ᵥ -(S.inverse *ᵥ g)) w + a

/-- **`lem:short-window-row`, conditional** on `SlabSolutions`, the bounds of the touched wholes
and the scalar equations. -/
theorem short_window_row_of_solutions (C : ℤ → ℤ → HField) (b c d e t R i : ℤ) {n : ℕ}
    (T S : WeakMask n) (U : PowerSeries HField)
    (reflected : ∀ j, e < j → j < t - R + i →
      C (c - R - (t - R + i + e - j) + (t + i)) (c - R - (t - R + i + e - j) + e)
          - C (b - (t - R + i + e - j) + (t + i)) (b - (t - R + i + e - j) + e)
        = C (c - R - j + (t + i)) (c - R - j + e) - C (b - j + (t + i)) (b - j + e))
    (sol : SlabSolutions C (c - R) b e t R i n T S U) {τ : ℕ} (τ0 : 0 < τ)
    (u0 : coeff 0 U = 1) (hu : ∀ k < τ, coeff k U ∈ lettersBefore τ) (iτ : i ≤ τ)
    (iN : i ≤ n + 1)
    (wholes : ∀ w : Fin (n + 1), (w.val : ℤ) < i →
      (T.stopFrom w).val < τ ∧ (S.stopFrom w).val < τ)
    (scalar : ∀ w : Fin (n + 1), 0 < w.val → (w.val : ℤ) < i →
      ∑ l, (T.stopPostRow U w 0 l - S.stopPostRow U w 0 l) * postForce U τ l.val = 0)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) :
    C (c - R - j + (t + i)) (c - R - j + e) = C (b - j + (t + i)) (b - j + e) := by
  refine sub_eq_zero.1 (short_window_row_of_forward C (c - R) b d e t R i
    (fun k => C (c - R - k + (t + i)) (c - R - k + e) - C (b - k + (t + i)) (b - k + e))
    (fun _ => rfl) reflected ?_ ?_ he lower upper off center)
  · intro x p hx hxt hp hpn
    obtain ⟨m, Sm, Pm, u, y₁, y₂, k, total, weak, hu0, hmem, s₁, s₂, load, hk, e₁, e₂⟩ :=
      sol.incoming x p hx hxt hp hpn
    rw [placementDiff, e₁, e₂, incoming_of_same_load total weak u hu0 hmem y₁ y₂ s₁ s₂ load k hk,
      sub_self]
  · intro w w0 wi hew hwn
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, w = v := ⟨w.toNat, (Int.toNat_of_nonneg w0.le).symm⟩
    have vn : v < n + 1 := by omega
    obtain ⟨g, a, e₁, e₂⟩ := sol.forward ⟨v, vn⟩ w0 wi hew hwn
    obtain ⟨hT, hS⟩ := wholes ⟨v, vn⟩ wi
    have h := forward_of_rows T S τ0 U u0 hu ⟨v, vn⟩ (show v < τ by omega) hT hS
      (scalar ⟨v, vn⟩ (show 0 < v by omega) wi) g
    rw [placementDiff, e₁, e₂, h, sub_self]

/-- `SlabSolutions` is satisfiable (by the zero entries and empty gaps). -/
example : SlabSolutions 0 0 0 0 3 0 2 3 ⟨∅, ∅, rfl, fun _ => le_rfl⟩ ⟨∅, ∅, rfl, fun _ => le_rfl⟩
    1 := by
  constructor
  · intro x p _ _ _ _
    refine ⟨1, {0}, ∅, 1, 0, 0, 1, rfl, fun _ => by simp, by simp, ?_, by simp, by simp,
      by simp, by decide, by simp, by simp⟩
    refine mem_homog.2 ⟨fun z hz => ?_, by simp⟩
    have : z.val ≠ 0 := fun h => hz (by simpa using Fin.ext h)
    simp [vec, PowerSeries.coeff_one, this]
  · intro w _ _ _ _
    exact ⟨0, 0, by simp, by simp⟩

end SkewExistenceAyb.History
