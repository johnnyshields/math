/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapShortFarRow

/-! # The first active far endpoint in the original gauge -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e δ d t p L Q w : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- The true pre-gauge blank interval, including the singular exception, reaches the
first active endpoint. At that endpoint the exact physical residual is kept. -/
theorem Cycle.far_endpoint_with_interval [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    (∀ x, Q + w ≤ x → x < Q + t → x ≠ Q + w + d → Y x (n + w - x) = 0) ∧
    (X (n - d - Q) Q *
        (Y (t + Q) (n - t + w - Q) - Y t (n - t + w)) =
      tabC Y n 0 t * (tabX X n d w (d + Q) - tabX X n d w d)) ∧
    tabC Y n 0 t ≠ 0 :=
  ⟨fun _ lo hi sing => S.short_far_physical_interval T wR wd E lo hi sing,
    S.short_far_endpoint_residual T wR wd E, S.pivot⟩

/-- For the actual anchor-setting shift, the original-gauge endpoint difference is exactly
`−θ Q C⁰_t`. This is a pre-change physical identity; neither row is assumed zero. -/
theorem Cycle.far_endpoint_anchor_shift [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (θ : K) (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (anchor : tabX (substXY (shift θ w) X) n d w (d + Q) =
      tabX (substXY (shift θ w) X) n d w d) :
    Y (t + Q) (n - t + w - Q) - Y t (n - t + w) =
      -(θ * (Q : K) * tabC Y n 0 t) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have w0 : 0 < w := by omega
  have wp : w < p := by omega
  have dEq := short_anchor_defect S T θ w0 wp
  rw [anchor, sub_self] at dEq
  have physical := S.short_far_endpoint_residual T wR wd E
  apply mul_left_cancel₀ T.lead
  linear_combination physical - tabC Y n 0 t * dEq

/-- In characteristic zero a nontrivial actual anchor-setting shift separates the two
pre-gauge physical entries; it does not force either one to be zero. -/
theorem Cycle.far_endpoint_near_ne_of_shift [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (θ : K) (θ0 : θ ≠ 0) (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (anchor : tabX (substXY (shift θ w) X) n d w (d + Q) =
      tabX (substXY (shift θ w) X) n d w d) :
    Y (t + Q) (n - t + w - Q) ≠ Y t (n - t + w) := by
  intro eq
  have h := S.far_endpoint_anchor_shift T θ wR wd E anchor
  rw [eq, sub_self, eq_comm, neg_eq_zero] at h
  exact (mul_ne_zero (mul_ne_zero θ0 (Nat.cast_ne_zero.2 T.Q_pos.ne')) S.pivot) h

/-- The endpoint-zero condition under the actual anchor shift is an exact, independent
comparison between the near physical entry and the fresh gauge times the true pivot. -/
theorem Cycle.far_endpoint_zero_iff_near_shift [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (θ : K) (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (anchor : tabX (substXY (shift θ w) X) n d w (d + Q) =
      tabX (substXY (shift θ w) X) n d w d) :
    Y (t + Q) (n - t + w - Q) = 0 ↔
      Y t (n - t + w) = θ * (Q : K) * tabC Y n 0 t := by
  have h := S.far_endpoint_anchor_shift T θ wR wd E anchor
  constructor
  · intro eq
    rw [eq] at h
    linear_combination -h
  · intro eq
    rw [eq] at h
    linear_combination h

/-- If the independent near transverse test vanishes, the first far endpoint is instead
forced nonzero by any nontrivial anchor-setting shift. No simultaneous witness is asserted. -/
theorem Cycle.far_endpoint_ne_of_near_zero [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (θ : K) (θ0 : θ ≠ 0) (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (anchor : tabX (substXY (shift θ w) X) n d w (d + Q) =
      tabX (substXY (shift θ w) X) n d w d)
    (near : Y t (n - t + w) = 0) :
    Y (t + Q) (n - t + w - Q) ≠ 0 := by
  intro zero
  have h := (S.far_endpoint_zero_iff_near_shift T θ wR wd E anchor).1 zero
  rw [near, eq_comm] at h
  exact (mul_ne_zero (mul_ne_zero θ0 (Nat.cast_ne_zero.2 T.Q_pos.ne')) S.pivot) h

/-- The target's reflected physical mate lies strictly beyond the independently proved
blank interval. Reflection therefore does not silently supply the endpoint value. -/
theorem Cycle.far_endpoint_reflection_gap [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (band0 : BandAt Y n d t 0) (w0 : 0 < w) :
    Q + t < n - t + w - Q ∧
      Q + t + w ≤ n - t + w - Q := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have Qbig := T.big
  have two : 2 * t ≤ L + d := by
    have : Fact (1 < L) := ⟨by omega⟩
    obtain ⟨j, _, tj, jt, _⟩ := S.exists_moved (a := (1 : ZMod L)) one_ne_zero
    omega
  have td := S.lag_add_le band0
  omega

/-- The unproved endpoint is exactly the first physical row after the blank interval; the
possible old singular row is strictly earlier. -/
theorem Cycle.far_endpoint_after_singularity
    (S : Cycle X Y n e d δ d t p L f F) (wd : w < d) :
    Q + w + d < Q + t := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have dv := Nat.dvd_sub dt (dvd_refl d)
  have le := Nat.le_of_dvd (show 0 < t - d by omega) dv
  omega

end SkewExistenceAyb.TermWindows
