/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFreeHeads
import SkewRestorationBash.Exit.OneTailBoundaryUpper
import SkewRestorationBash.Exit.OneTailBoundaryStationary
import SkewRestorationBash.PhysicalField

/-!
# A run with zero exterior values and the Riccati equations has no upper entries

The descending offset induction of the paper's run argument.  For a run `X_1, ..., X_r` with zero
exterior values, the adjacent and same-index Riccati equations at each tangent `t_d`, and zero corner
entries, every entry on or above the diagonal of every `X_j` vanishes.  The `T_w` part of the energy has
zero trace by the offset hypothesis, so the energy identity gives the vanishing of the offset-`d`
diagonal of every increment, and the zero exterior value propagates it to `X_j`.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Offsets

variable {w : ℕ}

theorem mul_stride_top (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (a b : Fin (w + 1)) :
    (A * ordinaryStrideShift CohField (w + 1) w) a b = if b.val = 0 then A a (Fin.last w) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hb : b.val = 0
  · rw [if_pos hb, Finset.sum_eq_single (Fin.last w)]
    · simp [ordinaryStrideShift, hb]
    · intro c _ hc
      have : ¬ c.val = b.val + w := by
        intro h
        apply hc
        exact Fin.ext (by simp only [Fin.val_last]; omega)
      simp [ordinaryStrideShift, this]
    · simp
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : ¬ c.val = b.val + w := by have := c.isLt; omega
    simp [ordinaryStrideShift, this]

theorem trace_stride_top_zero {m : ℕ} (hm : m < w)
    (A Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hA : ∀ a b : Fin (w + 1), a.val + (m + 1) ≤ b.val → A a b = 0)
    (hΔ : ∀ a b : Fin (w + 1), a.val + (m + 1) ≤ b.val → Δ a b = 0) :
    Matrix.trace (ordinaryStrideShift CohField (w + 1) m *
      (A * ordinaryStrideShift CohField (w + 1) w * Δ)) = 0 := by
  have hATΔ : ∀ a i : Fin (w + 1),
      (A * ordinaryStrideShift CohField (w + 1) w * Δ) a i = A a (Fin.last w) * Δ 0 i := by
    intro a i
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · rw [mul_stride_top, if_pos (by simp)]
    · intro b _ hb
      rw [mul_stride_top, if_neg (fun h => hb (Fin.ext (by simpa using h))), zero_mul]
    · simp
  unfold Matrix.trace
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.diag_apply]
  rw [bnd_shift_apply_mul]
  split_ifs with h
  · rw [hATΔ]
    by_cases hi : (⟨i.val - m, by omega⟩ : Fin (w + 1)).val + (m + 1) ≤ w
    · rw [hA _ (Fin.last w) (by simpa using hi), zero_mul]
    · rw [hΔ 0 i (by simp only [Fin.val_zero]; simp at hi; omega), mul_zero]
  · rfl

/-- **No entry of a run survives at offset `L` and above.** -/
theorem run_offsets_zero_from (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (L r : ℕ) (hLw : L ≤ w) (ρ : ℕ → CohField) (Kd K'd : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hedge : ∀ d, L ≤ d → d < w → (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0)
    (hsame : ∀ d, L ≤ d → d < w → ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0)
    (hcorner : ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0) :
    ∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + L ≤ b.val → X j a b = 0 := by
  haveI : IsFormallyReal CohField := coh_field_isFormallyReal
  have claim : ∀ n : ℕ, n ≤ w - L → ∀ j ≤ r + 1, ∀ a b : Fin (w + 1),
      a.val + (w - n) ≤ b.val → X j a b = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ j hj a b hab
      have ha : a = 0 := Fin.ext (by have := b.isLt; simp only [Fin.val_zero]; omega)
      have hb : b = Fin.last w := Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega)
      subst ha hb
      exact hcorner j hj
    | succ n ih =>
      intro hn j hj a b hab
      obtain ⟨m, hmw⟩ : ∃ m, m = w - (n + 1) := ⟨_, rfl⟩
      have hm : m < w := by omega
      have hLm : L ≤ m := by omega
      have ihm : ∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (m + 1) ≤ b.val → X j a b = 0 := by
        intro j hj a b h
        exact ih (by omega) j hj a b (by omega)
      let Td := ordinaryStrideShift CohField (w + 1) m
      let Tw := ordinaryStrideShift CohField (w + 1) w
      have hTw : ∀ j ≤ r, Matrix.trace (Td * (X (j + 1) * Tw * (X (j + 1) - X j))) = 0 := by
        intro j hj
        refine trace_stride_top_zero hm (X (j + 1)) (X (j + 1) - X j)
          (fun a b h => ihm (j + 1) (by omega) a b h)
          (fun a b h => ?_)
        rw [Matrix.sub_apply, ihm (j + 1) (by omega) a b h, ihm j (by omega) a b h, sub_zero]
      have hen := run_trace_square Td Tw (Kd m) (K'd m) (ρ m) X r h0 hr (hedge m hLm hm ihm) (hsame m hLm hm) hTw
      let Δ : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := fun i => X (i + 1) - X i
      have hlow : ∀ i < r + 1, ∀ a b : Fin (w + 1), a < b → (Td * Δ i) a b = 0 := by
        intro i hi a b hab'
        have hab'' : a.val < b.val := hab'
        rw [bnd_shift_apply_mul]
        split_ifs with h
        · simp only [Δ, Matrix.sub_apply]
          rw [ihm (i + 1) (by omega) ⟨a.val - m, by omega⟩ b (by change a.val - m + (m + 1) ≤ b.val; omega),
            ihm i (by omega) ⟨a.val - m, by omega⟩ b (by change a.val - m + (m + 1) ≤ b.val; omega),
            sub_zero]
        · rfl
      have hsum : ∑ i ∈ Finset.range (r + 1), tracePair Td Td (Δ i) (Δ i) = 0 := hen
      have hdiag := shifted_increment_diag_zero Td Δ (r + 1) hlow hsum
      have hstep : ∀ i < r + 1, ∀ a b : Fin (w + 1), b.val = a.val + m → Δ i a b = 0 := by
        intro i hi a b hb
        have h0' := hdiag i hi b
        rw [bnd_shift_apply_mul, dif_pos (by omega)] at h0'
        have e : (⟨b.val - m, (Nat.sub_le _ _).trans_lt b.isLt⟩ : Fin (w + 1)) = a :=
          Fin.ext (by change b.val - m = a.val; omega)
        rw [e] at h0'
        exact h0'
      by_cases hgt : a.val + (m + 1) ≤ b.val
      · exact ihm j hj a b hgt
      · have hb : b.val = a.val + m := by
          have : a.val + (w - (n + 1)) ≤ b.val := hab
          omega
        have hall : ∀ k, k ≤ r + 1 → X k a b = 0 := by
          intro k
          induction k with
          | zero => intro _; rw [h0]; rfl
          | succ k ihk =>
            intro hk
            have e : X (k + 1) a b = X k a b + Δ k a b := by
              simp only [Δ, Matrix.sub_apply]; ring
            rw [e, ihk (by omega), hstep k (by omega) a b hb, add_zero]
        exact hall j hj
  intro j hj a b hab
  exact claim (w - L) le_rfl j hj a b (by omega)

/-- **No run survives above the diagonal.**  See the module comment.  The adjacent equations at the
shift `d` are required only under the ceiling `d`: no entry of any node above offset `d`. -/
theorem run_upper_zero_of_equations (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (r : ℕ) (ρ : ℕ → CohField) (Kd K'd : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (h0 : X 0 = 0) (hr : X (r + 1) = 0)
    (hedge : ∀ d < w, (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0)
    (hsame : ∀ d < w, ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0)
    (hcorner : ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0) :
    ∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a ≤ b → X j a b = 0 := fun j hj a b hab =>
  run_offsets_zero_from X 0 r (Nat.zero_le _) ρ Kd K'd h0 hr (fun d _ => hedge d) (fun d _ => hsame d)
    hcorner j hj a b (by simpa using hab)

end Offsets

end SkewRestorationBash
