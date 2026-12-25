/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropSixPeriodTerminal

/-! The first unpaid high multiplier and its actual polarized test. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset

/-- The root multiplier is the difference of two fitted samples at separation `2Q`
on the same physical total `7Q`. -/
theorem six_period_high_multiplier_displacement {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (six : m = 6 * Q) (SL : ShorterLists h 0 Q c Q Fu)
    {I t : ℕ} (t0 : 0 < t) (tb : t ≤ Q) (Ieq : I = 3 * Q + t - c) :
    let L := Q + t - c
    let R := 6 * Q + c - t
    L + 2 * Q = 3 * Q + t - c ∧ R - 2 * Q = 4 * Q + c - t ∧
    L + R = 7 * Q ∧ 0 < L ∧ L < m + c ∧ 0 < R ∧ R < m + c ∧
    L + 2 * Q < m + c ∧ 0 < R - 2 * Q ∧ R - 2 * Q < m + c ∧
    (h.turn.board (0 + c) SL.reach).arm Q I +
        (h.turn.board (0 + c) SL.reach).arm Q (m + c - t) =
      ent h.turn.xM (L + 2 * Q) (R - 2 * Q) - ent h.turn.xM L R := by
  dsimp only
  have step := SL.step
  have mul := six_period_first_high_multiplier six SL t0 tb Ieq
  have skew := h.turn.ent_skew (6 * Q + c - t) (Q + t - c)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, ?_⟩
  rw [mul, skew]
  congr 2 <;> omega

/-- The central residual's off-grid row excludes the apparent diagonal case `t=c`. -/
theorem six_period_high_row_off_diagonal {Q c I t : ℕ} [NeZero Q]
    (Ieq : I = 3 * Q + t - c) (rowpriv : (I : ZMod Q) ≠ 0) : t ≠ c := by
  intro eq
  subst t
  have e : I = 3 * Q := by omega
  rw [e] at rowpriv
  apply rowpriv
  simp

/-- The middle-grid coefficient in the physical polarized test meets the true
central closing border at gauge grade `2Q`; lower gauge blanks do not pay it. -/
theorem six_period_high_middle_true_border {F B : Diagram} {m Q c : ℕ} [NeZero Q]
    {h : Coequal F B (m + c)} {φ : PowerSeries HField} {Fu : ℕ → ZMod Q → HField}
    (S : StopData h φ m Q Q c (Q - 1)) (six : m = 6 * Q)
    (SL : ShorterLists h 0 Q c Q Fu)
    (headF : NaturalHead F (m + c) Q c Q)
    (headRotF : NaturalHead (rotate F) (m + c) Q c Q)
    {x y : ℕ} (item : IsPositiveItem (wordX F) (wordY F) x y)
    (yN : y < m + c) (wide : Q + c < y - x) :
    ∃ (A : Diagram) (K : ItemOf F (2 * Q) (2 * Q + c) A),
      (∀ s, 0 < s → s < Q → PowerSeries.coeff s (K.nu h.left) = 0) ∧
      (∀ s, 0 < s → s < Q → PowerSeries.coeff s (K.mu h.left) = 0) ∧
      ent h.xM (4 * Q) (2 * Q) =
        ent (cM h.right h.span_right) (4 * Q) (2 * Q) +
          PowerSeries.coeff (2 * Q) (K.nu h.left) * (chi K.connected)⁻¹ := by
  obtain ⟨_, _, _, A, K, nu, mu⟩ :=
    tied_six_period_central_item S six SL headF headRotF item yN wide
  have border := K.closing_col h.left h.span_left (x := 2 * Q) (by omega)
  have E : ent (cM h.left h.span_left) (4 * Q) (2 * Q) =
      -(PowerSeries.coeff (2 * Q) (K.nu h.left) * (chi K.connected)⁻¹) := by
    simpa only [show 2 * Q + 2 * Q = 4 * Q by omega,
      show m + c - (2 * Q + (2 * Q + c)) = 2 * Q by omega] using border
  refine ⟨A, K, nu, mu, ?_⟩
  rw [h.ent_xM, E, sub_neg_eq_add]

/-- The unextracted physical terms in the polarized test at
`(4Q, 3Q+t-c, 6Q+c-t)`. No high-row periodicity is used. -/
noncomputable def sixPeriodHighRemainder (X Y : ℕ → ℕ → HField) (Q c t : ℕ) : HField :=
  (∑ p ∈ (Finset.range (3 * Q + t - c + 1)).erase (2 * Q),
      X (4 * Q) p * Y (3 * Q + t - c - p) (6 * Q + c - t)) +
  (∑ p ∈ Finset.range (4 * Q + 1), X p (3 * Q + t - c) * Y (6 * Q + c - t) (4 * Q - p)) +
  polTerm X Y (3 * Q + t - c) (6 * Q + c - t) (4 * Q) +
  (∑ p ∈ Finset.range (4 * Q + 1), X (6 * Q + c - t) p * Y (4 * Q - p) (3 * Q + t - c)) +
  (∑ p ∈ (Finset.range (6 * Q + c - t + 1)).erase (2 * Q),
      X p (4 * Q) * Y (3 * Q + t - c) (6 * Q + c - t - p))

/-- A real polarized test controls the multiplier only after its explicitly retained
finite remainder is paid. The leading coefficient is the measured middle grid value,
not the known active endpoint. -/
theorem six_period_high_polarized_balance {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (six : m = 6 * Q) (SL : ShorterLists h 0 Q c Q Fu)
    {I t : ℕ} (t0 : 0 < t) (tb : t ≤ Q) (Ieq : I = 3 * Q + t - c) :
    ent h.xM (4 * Q) (2 * Q) *
      ((h.turn.board (0 + c) SL.reach).arm Q I +
        (h.turn.board (0 + c) SL.reach).arm Q (m + c - t)) =
      sixPeriodHighRemainder (ent h.xM) (ent h.turn.xM) Q c t := by
  have step := SL.step
  have diff := (six_period_high_multiplier_displacement six SL t0 tb Ieq).2.2.2.2.2.2.2.2.2.2
  let a := 4 * Q
  let b := 3 * Q + t - c
  let d := 6 * Q + c - t
  let k := 2 * Q
  have kb : k ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by dsimp [k, b]; omega)
  have kd : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by dsimp [k, d]; omega)
  have pol := h.polarized (a := a) (b := b) (c := d)
    (by dsimp [a]; omega) (by dsimp [b]; omega) (by dsimp [d]; omega)
  unfold polTerm at pol
  have splitD := Finset.sum_erase_add (Finset.range (d + 1))
    (fun p => ent h.xM p a * ent h.turn.xM b (d - p)) kd
  rw [← Finset.sum_erase_add _ _ kb, ← splitD] at pol
  have skew := h.ent_skew k a
  dsimp [a, b, d, k] at pol skew
  rw [skew] at pol
  have lc : 3 * Q + t - c - 2 * Q = Q + t - c := by omega
  have rc : 6 * Q + c - t - 2 * Q = 4 * Q + c - t := by omega
  have ac : Q + t - c + 2 * Q = 3 * Q + t - c := by omega
  rw [rc, ac] at diff
  rw [diff]
  unfold sixPeriodHighRemainder polTerm
  rw [lc, rc] at pol
  linear_combination -pol

end SkewExistenceAyb.OneShort
