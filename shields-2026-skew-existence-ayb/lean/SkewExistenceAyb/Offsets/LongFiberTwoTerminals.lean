/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongFiberHighBorder

/-!
# Two actual high terminal borders

The child scales belong to their real parents. Their common width alone does not
identify the scales or the two unmeasured difference-matrix increments.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset

variable {F G D E : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

/-- The two true high diagonal entries left by reflection of the first arm. -/
noncomputable def twoTerminalIncrement {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (p t u : ℕ) : HField :=
  ent H.pair.turn.xM (l - t) (u + t - c) -
    ent H.pair.turn.xM (l - (t + p)) (p + u + t - c)

/-- Cross multiplication retains both genuine nonzero child scales and gives the
sign of the difference of the two weighted parent terminal reads. -/
theorem two_terminal_cross_algebra (A B χ ψ : HField) (hχ : χ ≠ 0) (hψ : ψ ≠ 0) :
    A * (-χ⁻¹) - B * (-ψ⁻¹) = (B * χ - A * ψ) * (χ * ψ)⁻¹ ∧
      (A * (-χ⁻¹) = B * (-ψ⁻¹) ↔ A * ψ = B * χ) := by
  constructor
  · field_simp
    ring
  · constructor
    · intro eq
      apply (mul_left_cancel₀ (mul_ne_zero hχ hψ))
      field_simp at eq ⊢
      linear_combination -eq
    · intro eq
      field_simp
      linear_combination -eq

omit [NeZero b] [NeZero d] in
/-- The aligned high terminal's own child matches an item on the other word of
the same selected comparison. This is a within-parent matching, not equality
between children at two different physical terminals. -/
theorem two_terminal_matched_child {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) {p w : ℕ}
    (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w) :
    let K := itemWord_spec H.pair.left pos proper
    ∃ D', ∃ M : Matched (D := itemWord H.pair.left pos proper) (D' := D')
      H.pair.turn p w, chi M.right.connected = chi K.connected := by
  let K := itemWord_spec H.pair.left pos proper
  have reach : H.pair.turn.ReachLE c := fun i j _ _ ij => H.lists.reach i j (by omega)
  obtain ⟨D', M, _⟩ := H.pair.turn.reach_match_item reach K pos (by omega)
  exact ⟨D', M, M.chi_eq⟩

/-- At two literal child terminals, the paired weighted parent reads are equal
exactly when the two independent high matrix increments satisfy the signed,
cross-multiplied relation with the two actual child Schur factors. -/
theorem two_terminal_actual_gauges {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    {a₂ l₂ p₂ w₂ : ℕ} {D₂ E₂ : Diagram}
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ E₂)
    (pos₂ : IsPositiveItem (wordX D₂) (wordY D₂) p₂ (p₂ + w₂))
    (proper₂ : p₂ + w₂ < span D₂) (wide₂ : b + c < w₂) (t u : ℕ) :
    let K := itemWord_spec H.pair.left pos proper
    let K₂ := itemWord_spec H₂.pair.left pos₂ proper₂
    let P := H.pair.turn.board (0 + c) H.lists.reach
    let Q := H₂.pair.turn.board (0 + c) H₂.lists.reach
    P.ent p (p + w : ℕ) = -(chi K.connected)⁻¹ ∧
    Q.ent p₂ (p₂ + w₂ : ℕ) = -(chi K₂.connected)⁻¹ ∧
    (twoTerminalIncrement H p t u * P.ent p (p + w : ℕ) =
      twoTerminalIncrement H₂ p₂ t u * Q.ent p₂ (p₂ + w₂ : ℕ) ↔
      twoTerminalIncrement H p t u * chi K₂.connected =
        twoTerminalIncrement H₂ p₂ t u * chi K.connected) := by
  have b1 := (zero_target_terminal_border H growth pos proper wide (x := p) le_rfl
    (by have := pos.lt; omega)).1
  have b2 := (zero_target_terminal_border H₂ growth pos₂ proper₂ wide₂ (x := p₂) le_rfl
    (by have := pos₂.lt; omega)).1
  dsimp only at b1 b2 ⊢
  rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (constantCoeff_nu (itemWord_spec H.pair.left pos proper) H.pair.left).1, one_mul] at b1
  rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    (constantCoeff_nu (itemWord_spec H₂.pair.left pos₂ proper₂) H₂.pair.left).1, one_mul] at b2
  refine ⟨b1, b2, ?_⟩
  rw [b1, b2]
  exact (two_terminal_cross_algebra _ _ _ _ (chi_ne_zero _) (chi_ne_zero _)).2

/-- Once the actual signed gauge relation is paid, the first matrix entry is
uniquely determined by the other entry and the opposite physical increment. -/
theorem two_terminal_first_entry (x y other χ ψ : HField) (hψ : ψ ≠ 0) :
    ((x - y) * ψ = other * χ) ↔ x = y + other * χ * ψ⁻¹ := by
  constructor
  · intro eq
    apply (mul_right_cancel₀ hψ)
    field_simp
    linear_combination eq
  · intro eq
    rw [eq]
    field_simp
    ring

/-- For two nonzero shortest-wide high terminal contributions, the two child
widths and the exceptional grade are forced. The exact signed paired residual
isolates the cross-multiplied physical increments; no common child scale is used. -/
theorem two_terminal_shortest_signed {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J)
    (shortest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J = p + w → w ≤ 2 * b + c)
    (nz : (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u ≠ 0)
    {a₂ l₂ I₂ J₂ : ℕ} {D₂ E₂ : Diagram} {z₂ : ℤ}
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ E₂)
    (I₂0 : 0 < I₂) (I₂l : I₂ < l₂) (J₂0 : 0 < J₂) (J₂l : J₂ < l₂)
    (ei₂ : (I₂ : ℤ) = z₂ + t - c) (ej₂ : (J₂ : ℤ) = z₂ + T)
    (private₂ : (I₂ : ZMod b) ≠ 0) (small₂ : Smallest D₂ (b + c) l₂ I₂ J₂)
    (shortest₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w → J₂ = p + w → w ≤ 2 * b + c)
    (nz₂ : (H₂.pair.turn.board (0 + c) H₂.lists.reach).arms z₂ T t I₂ J₂ u ≠ 0) :
    ∃ p, ∃ pos : IsPositiveItem (wordX D) (wordY D) p (p + (2 * b + c)),
      ∃ proper : p + (2 * b + c) < span D,
      ∃ p₂, ∃ pos₂ : IsPositiveItem (wordX D₂) (wordY D₂) p₂ (p₂ + (2 * b + c)),
      ∃ proper₂ : p₂ + (2 * b + c) < span D₂,
        J = p + (2 * b + c) ∧ J₂ = p₂ + (2 * b + c) ∧
        (p : ℤ) = z - u ∧ (p₂ : ℤ) = z₂ - u ∧ T + u = 2 * b + c ∧
        let K := itemWord_spec H.pair.left pos proper
        let K₂ := itemWord_spec H₂.pair.left pos₂ proper₂
        let P := H.pair.turn.board (0 + c) H.lists.reach
        let Q := H₂.pair.turn.board (0 + c) H₂.lists.reach
        (P.arms z T t I J u - Q.arms z₂ T t I₂ J₂ u =
          (twoTerminalIncrement H₂ p₂ t u * chi K.connected -
            twoTerminalIncrement H p t u * chi K₂.connected) *
              (chi K.connected * chi K₂.connected)⁻¹) ∧
        (P.arms z T t I J u = Q.arms z₂ T t I₂ J₂ u ↔
          twoTerminalIncrement H p t u * chi K₂.connected =
            twoTerminalIncrement H₂ p₂ t u * chi K.connected) := by
  obtain ⟨p, pos, proper, terminal, px, width, _, _, value⟩ :=
    high_border_shortest_actual H growth Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv
      small shortest nz
  obtain ⟨p₂, pos₂, proper₂, terminal₂, px₂, _, _, _, value₂⟩ :=
    high_border_shortest_actual H₂ growth Tc t0 tb ub I₂0 I₂l J₂0 J₂l ei₂ ej₂ private₂
      small₂ shortest₂ nz₂
  refine ⟨p, pos, proper, p₂, pos₂, proper₂, terminal, terminal₂, px, px₂, width, ?_⟩
  dsimp only at value value₂ ⊢
  change (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u =
    twoTerminalIncrement H p t u * (-(chi (itemWord_spec H.pair.left pos proper).connected)⁻¹)
      at value
  change (H₂.pair.turn.board (0 + c) H₂.lists.reach).arms z₂ T t I₂ J₂ u =
    twoTerminalIncrement H₂ p₂ t u *
      (-(chi (itemWord_spec H₂.pair.left pos₂ proper₂).connected)⁻¹) at value₂
  rw [value, value₂]
  exact two_terminal_cross_algebra _ _ _ _ (chi_ne_zero _) (chi_ne_zero _)

/-- The omitted cross-domain input can be stated as one literal matrix entry:
once that entry has the displayed value, the two actual weighted terminal reads
agree. This does not assert that such an entry comparison is already available. -/
theorem two_terminal_actual_entry_obligation {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    {a₂ l₂ p₂ w₂ : ℕ} {D₂ E₂ : Diagram}
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ E₂)
    (pos₂ : IsPositiveItem (wordX D₂) (wordY D₂) p₂ (p₂ + w₂))
    (proper₂ : p₂ + w₂ < span D₂) (wide₂ : b + c < w₂) (t u : ℕ) :
    let K := itemWord_spec H.pair.left pos proper
    let K₂ := itemWord_spec H₂.pair.left pos₂ proper₂
    let P := H.pair.turn.board (0 + c) H.lists.reach
    let Q := H₂.pair.turn.board (0 + c) H₂.lists.reach
    (twoTerminalIncrement H p t u * P.ent p (p + w : ℕ) =
      twoTerminalIncrement H₂ p₂ t u * Q.ent p₂ (p₂ + w₂ : ℕ)) ↔
    ent H.pair.turn.xM (l - t) (u + t - c) =
      ent H.pair.turn.xM (l - (t + p)) (p + u + t - c) +
        twoTerminalIncrement H₂ p₂ t u * chi K.connected * (chi K₂.connected)⁻¹ := by
  have h := (two_terminal_actual_gauges H growth pos proper wide H₂ pos₂ proper₂ wide₂ t u).2.2
  dsimp only at h ⊢
  rw [h]
  exact two_terminal_first_entry _ _ _ _ _ (chi_ne_zero _)

end SkewExistenceAyb.Offsets
