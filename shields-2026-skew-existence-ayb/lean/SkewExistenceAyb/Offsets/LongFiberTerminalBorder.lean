/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongFiberZeroTarget

/-!
# Fitted terminal-border weights

The reflection below is on the actual board, including at unmeasured grades.  Summing
only over a fitted interval of lifts leaves the two real boundary strips; no cyclic
identification or common value for different domains is asserted.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {F G D E : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

omit [NeZero b] [NeZero d] in
/-- The mate of a first-arm multiplier is the actual skew-reflected arm in the same
board. The endpoint `x` is the first moving arm's real landing position. -/
theorem terminal_fitted_reflection {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) {x u t : ℕ}
    (fit : c ≤ x + u + t) (endfit : x + t ≤ l) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.arm u (x + u + t - c) + B.arm u (l - t) =
      B.arm u (l - t) - B.arm u (l - (t + x)) := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have hs : (x + u + t - c) + (l - (t + x)) + B.e = B.l + u := by
    rw [board_e, board_l]
    omega
  have skew := B.arm_skew hs
  change B.arm u (x + u + t - c) + B.arm u (l - t) = _
  rw [skew]
  ring

/-- A finite shift is a difference of its two actual edge strips. This is not a
cyclic reindexing: both strips remain visible. -/
theorem terminal_shift_edge {K : Type*} [AddCommGroup K] (f : ℕ → K) (n m : ℕ) :
    (∑ k ∈ range n, (f k - f (m + k))) =
      (∑ k ∈ range m, (f k - f (n + k))) := by
  have h₁ := Finset.sum_range_add f m n
  have h₂ := Finset.sum_range_add f n m
  rw [add_comm m n] at h₁
  simp only [Finset.sum_sub_distrib]
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact h₂.symm.trans h₁

omit [NeZero b] [NeZero d] in
/-- For a single actual selected domain, summing the first-arm multipliers over
consecutive fitted lifts exposes the unpaired endpoint strips. -/
theorem terminal_fitted_weights {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (x u t₀ step n m : ℕ)
    (align : x = m * step) (fit : c ≤ x + u + t₀)
    (endfit : t₀ + (n + m) * step ≤ l) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    (∑ k ∈ range n, (B.arm u (x + u + (t₀ + k * step) - c) +
      B.arm u (l - (t₀ + k * step)))) =
      ∑ k ∈ range m, (B.arm u (l - (t₀ + k * step)) -
        B.arm u (l - (t₀ + (n + k) * step))) := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  let f : ℕ → HField := fun k => B.arm u (l - (t₀ + k * step))
  change (∑ k ∈ range n, _) = _
  calc
    _ = ∑ k ∈ range n, (f k - f (m + k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have kn := Finset.mem_range.mp hk
      have ef : x + (t₀ + k * step) ≤ l := by rw [align]; nlinarith
      have cf : c ≤ x + u + (t₀ + k * step) := by omega
      have h := terminal_fitted_reflection H cf ef
      dsimp only at h
      convert h using 1
      simp only [f]
      congr 3
      nlinarith [align]
    _ = ∑ k ∈ range m, (f k - f (n + k)) := terminal_shift_edge f n m
    _ = _ := rfl

/-- The actual parent terminal border multiplies both fitted edge strips. Its
coefficient is the inherited child's gauge, not its canonical zero. -/
theorem terminal_fitted_border_sum {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) (wide : b + c < w)
    (x u t₀ step n m : ℕ) (px : p ≤ x) (xJ : x < p + w)
    (align : x = m * step) (fit : c ≤ x + u + t₀)
    (endfit : t₀ + (n + m) * step ≤ l) :
    let K := itemWord_spec H.pair.left pos proper
    let B := H.pair.turn.board (0 + c) H.lists.reach
    (∑ k ∈ range n, ((B.arm u (x + u + (t₀ + k * step) - c) +
      B.arm u (l - (t₀ + k * step))) * B.ent x (p + w : ℕ))) =
      (∑ k ∈ range m, (B.arm u (l - (t₀ + k * step)) -
        B.arm u (l - (t₀ + (n + k) * step)))) *
          (-(coeff (x - p) (K.nu H.pair.left) * (chi K.connected)⁻¹)) := by
  have border := (zero_target_terminal_border H growth pos proper wide px xJ).1
  have weights := terminal_fitted_weights H x u t₀ step n m align fit endfit
  dsimp only at border weights ⊢
  rw [← Finset.sum_mul, weights, border]

/-- Every nonzero high ordered residual has a real child terminal, its true gauge
border, and an actual skew-reflected weight. Its support is either the child's
opening or at least `b` inside that opening. -/
theorem terminal_high_reflected_residual {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J)
    (nonzero : (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u ≠ 0) :
    ∃ p w, ∃ pos : IsPositiveItem (wordX D) (wordY D) p (p + w),
      ∃ proper : p + w < span D, b + c < w ∧ J = p + w ∧
        ∃ x : ℕ, (x : ℤ) = z - u ∧ p ≤ x ∧ x < J ∧
          (x = p ∨ b ≤ x - p) ∧ w = T + u + (x - p) ∧
          let K := itemWord_spec H.pair.left pos proper
          let B := H.pair.turn.board (0 + c) H.lists.reach
          B.arms z T t I J u =
            (B.arm u (l - t) - B.arm u (l - (t + x))) *
              (-(coeff (x - p) (K.nu H.pair.left) * (chi K.connected)⁻¹)) := by
  obtain ⟨p, w, pos, proper, wide, terminal, x, xz, px, xJ, support, value⟩ :=
    zero_target_high_ordered_residual H growth Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv
      small nonzero
  have fit : c ≤ x + u + t := by omega
  have endfit : x + t ≤ l := by omega
  have row : I = x + u + t - c := by omega
  have reflect := terminal_fitted_reflection H fit endfit
  refine ⟨p, w, pos, proper, wide, terminal, x, xz, px, xJ, support, ?_, ?_⟩
  · omega
  · dsimp only at value reflect ⊢
    rw [← row] at reflect
    rw [reflect] at value
    exact value

/-- A shortest wide child can contribute at high grade only at its actual
nonzero opening extreme; no intermediate gauge coefficient is used. -/
theorem terminal_shortest_high_support {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J)
    (shortest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J = p + w → w ≤ 2 * b + c)
    (nonzero : (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u ≠ 0) :
    ∃ p w, ∃ pos : IsPositiveItem (wordX D) (wordY D) p (p + w),
      ∃ proper : p + w < span D, b + c < w ∧ J = p + w ∧
        (p : ℤ) = z - u ∧ w = T + u ∧
        let K := itemWord_spec H.pair.left pos proper
        let B := H.pair.turn.board (0 + c) H.lists.reach
        B.arms z T t I J u =
          (B.arm u (l - t) - B.arm u (l - (t + p))) *
            (-(coeff 0 (K.nu H.pair.left) * (chi K.connected)⁻¹)) := by
  obtain ⟨p, w, pos, proper, wide, terminal, x, xz, px, xJ, support, width, value⟩ :=
    terminal_high_reflected_residual H growth Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv
      small nonzero
  have bound := shortest p w pos proper wide terminal
  have xp : x = p := by rcases support with eq | big <;> omega
  subst x
  refine ⟨p, w, pos, proper, wide, terminal, xz, ?_, ?_⟩
  · omega
  · simpa using value

end SkewExistenceAyb.Offsets
