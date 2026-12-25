/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.LagTests
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# The first angular error against an intrinsic ratio

`eq:child-power` of `subsec:clock-angle` of `shields-2026-skew-existence-ayb.tex`.  `M` is the
table of the direct reading, `φ = z θ` the change of variable and `b₀ = N - P₀ - Ω` the second
exponent of the entry `A = [G]_{P₀, P₀+Ω}`, of total `N - Ω`.  If `θ = 1` below order `j`, the
normalized entry at `(P₀ + j, b₀)`, of total `N - Ω + j`, is
`M (P₀+j) b₀ + P₀ θ[j] A + (b₀ - j) θ[j] M (P₀+j) (b₀-j)`.
With the unshifted and the second-shift entries zero and the normalized entry zero, `θ[j] = 0`.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset SkewGluing SkewExistenceAyb
open PowerSeries (coeff)

variable {φ : PowerSeries HField} {M : ℕ → ℕ → HField} {N Ω P₀ : ℕ}

/-- **`eq:child-power`.**  The normalized entry at the first angular error `j`. -/
theorem angle_error_entry (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1) {j : ℕ}
    (j0 : 0 < j) (flat : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0) (fit : P₀ + Ω + j ≤ N)
    (below : ∀ p q, p + q < N - Ω → M p q = 0) :
    substXY φ M (P₀ + j) (N - P₀ - Ω)
      = M (P₀ + j) (N - P₀ - Ω) + P₀ * coeff (j + 1) φ * M P₀ (N - P₀ - Ω)
        + (N - P₀ - Ω - j : ℕ) * coeff (j + 1) φ * M (P₀ + j) (N - P₀ - Ω - j) := by
  set a := P₀ + j with ha
  set b := N - P₀ - Ω with hb
  set θ := coeff (j + 1) φ with hθ
  have jb : j ≤ b := by omega
  -- the coefficient `r` steps below the diagonal
  have near : ∀ n r, r ≤ j → r ≤ n →
      powC φ n (n - r) = (if r = 0 then 1 else 0) + if r = j then ((n - r : ℕ) : HField) * θ
        else 0 := by
    intro n r rj rn
    have := Coefficient.powC_near h0 h1 j0 flat (n - r) r rj
    rwa [show n - r + r = n by omega] at this
  have term : ∀ r s, r ≤ a → s ≤ b →
      powC φ a (a - r) * powC φ b (b - s) * M (a - r) (b - s)
        = (if r = 0 ∧ s = 0 then M a b else 0) + (if r = j ∧ s = 0 then P₀ * θ * M P₀ b else 0)
          + if r = 0 ∧ s = j then ((b - j : ℕ) : HField) * θ * M a (b - j) else 0 := by
    intro r s ra sb
    by_cases rs : r + s ≤ j
    swap
    · rw [below (a - r) (b - s) (by omega), mul_zero, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
    rw [near a r (by omega) ra, near b s (by omega) sb]
    by_cases r0 : r = 0
    · subst r0
      by_cases s0 : s = 0
      · subst s0
        simp [j0.ne]
      by_cases sj : s = j
      · subst sj
        simp [j0.ne, j0.ne']
      simp [s0, sj, j0.ne]
    by_cases rj : r = j
    · obtain rfl : s = 0 := by omega
      have e : a - r = P₀ := by omega
      rw [ite_eq_right r0, ite_eq_left rj, ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_right j0.ne,
        ite_eq_right (fun h => r0 h.1), ite_eq_left ⟨rj, rfl⟩, ite_eq_right (fun h => r0 h.1), e,
        Nat.sub_zero]
      ring
    by_cases s0 : s = 0
    · subst s0
      simp [r0, rj]
    · have sj : s ≠ j := by omega
      simp [r0, rj, s0, sj]
  have flip : ∀ (n : ℕ) (F : ℕ → HField),
      ∑ p ∈ range (n + 1), F p = ∑ r ∈ range (n + 1), F (n - r) := fun n F =>
    (sum_range_reflect F (n + 1)).symm.trans (sum_congr rfl fun r _ => by
      rw [show n + 1 - 1 - r = n - r by omega])
  unfold substXY
  rw [flip a]
  rw [sum_congr rfl fun r _ => flip b _]
  rw [sum_congr rfl fun r hr => sum_congr rfl fun s hs => term r s
    (by have := mem_range.1 hr; omega) (by have := mem_range.1 hs; omega)]
  have pick : ∀ (r₀ s₀ : ℕ) (c : HField), r₀ ≤ a → s₀ ≤ b →
      ∑ r ∈ range (a + 1), ∑ s ∈ range (b + 1), (if r = r₀ ∧ s = s₀ then c else 0) = c := by
    intro r₀ s₀ c hr hs
    rw [sum_eq_single r₀, sum_eq_single s₀]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · exact fun s _ ne => ite_eq_right fun h => ne h.2
    · exact fun n => absurd (mem_range.2 (by omega)) n
    · exact fun r _ ne => sum_eq_zero fun s _ => ite_eq_right fun h => ne h.1
    · exact fun n => absurd (mem_range.2 (by omega)) n
  simp only [sum_add_distrib]
  rw [pick 0 0 _ (by omega) (by omega), pick j 0 _ (by omega) (by omega),
    pick 0 j _ (by omega) jb]

/-- **The angle is trivial through every order whose tests vanish.**  For `0 < j < L` the
unshifted entry is zero (intrinsic ratio), the second-shift entry is zero (no level of that reach
on the row) and the normalized entry is zero (visible grid).  Then `θ = 1 mod z^L`. -/
theorem angle_flat (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1) {L : ℕ}
    (P0 : 0 < P₀) (fit : P₀ + Ω + L ≤ N) (below : ∀ p q, p + q < N - Ω → M p q = 0)
    (active : M P₀ (N - P₀ - Ω) ≠ 0)
    (intrinsic : ∀ j, 0 < j → j < L → M (P₀ + j) (N - P₀ - Ω) = 0)
    (second : ∀ j, 0 < j → j < L → M (P₀ + j) (N - P₀ - Ω - j) = 0)
    (visible : ∀ j, 0 < j → j < L → substXY φ M (P₀ + j) (N - P₀ - Ω) = 0) :
    ∀ t, 2 ≤ t → t ≤ L → coeff t φ = 0 := by
  have step : ∀ n ≤ L, ∀ t, 2 ≤ t → t ≤ n → coeff t φ = 0 := by
    intro n
    induction n with
    | zero => intro _ t a b; omega
    | succ n ih =>
      intro nL t t2 tn
      rcases tn.lt_or_eq with c | rfl
      · exact ih (by omega) t t2 (by omega)
      have n0 : 0 < n := by omega
      have e := angle_error_entry (M := M) (N := N) (Ω := Ω) (P₀ := P₀) h0 h1 n0
        (ih (by omega)) (by omega) below
      rw [visible n n0 (by omega), intrinsic n n0 (by omega), second n n0 (by omega), mul_zero,
        add_zero, zero_add] at e
      have z := (mul_eq_zero.1 e.symm).resolve_right active
      exact (mul_eq_zero.1 z).resolve_left (Nat.cast_ne_zero.2 P0.ne')
  exact step L le_rfl

/-- The hypotheses of `angle_flat` hold with a nonzero active entry: `N = 8`, `Ω = 3`, `P₀ = 2`,
`L = 3`, one entry at `(2, 3)` and the identity substitution. -/
example : ∃ (M : ℕ → ℕ → HField), M 2 (8 - 2 - 3) ≠ 0 ∧ (∀ p q, p + q < 8 - 3 → M p q = 0) ∧
    (∀ j, 0 < j → j < 3 → M (2 + j) (8 - 2 - 3) = 0) ∧
    (∀ j, 0 < j → j < 3 → M (2 + j) (8 - 2 - 3 - j) = 0) ∧
    ∀ j, 0 < j → j < 3 → substXY PowerSeries.X M (2 + j) (8 - 2 - 3) = 0 := by
  refine ⟨fun p q => if p = 2 ∧ q = 3 then 1 else 0, ?_, fun p q h => ?_, fun j j0 _ => ?_,
    fun j j0 _ => ?_, fun j j0 _ => ?_⟩
  · simp
  · exact ite_eq_right (by omega)
  · exact ite_eq_right (by omega)
  · exact ite_eq_right (by omega)
  · rw [Layers.substXY_X]
    exact ite_eq_right (by omega)

end SkewExistenceAyb.ClockMeas
