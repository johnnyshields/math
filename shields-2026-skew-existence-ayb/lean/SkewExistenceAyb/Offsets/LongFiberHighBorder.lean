/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LongFiberEdgePair

/-!
# Actual high-grade terminal border

The two high-grade weights are entries of the actual turned difference matrix.
No measured profile is extended past its stated range.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewGluing SkewRestorationClock.Words Finset

variable {F G D E : Diagram} {N b c d a l : ℕ} [NeZero b] [NeZero d]
  {Fu : ℕ → ZMod b → HField}

omit [NeZero b] [NeZero d] in
/-- Both weights are literal entries of the selected parent's difference matrix,
on the same high diagonal and at the two physical reflected indices. -/
theorem high_border_actual_arms {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) {p t u : ℕ}
    (fit : t + p ≤ l) (start : c ≤ u + t) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.arm u (l - t) = ent H.pair.turn.xM (l - t) (u + t - c) ∧
    B.arm u (l - (t + p)) =
      ent H.pair.turn.xM (l - (t + p)) (p + u + t - c) := by
  constructor
  · change armF (ent H.pair.turn.xM) l (0 + c) u (l - t) = _
    unfold armF
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  · change armF (ent H.pair.turn.xM) l (0 + c) u (l - (t + p)) = _
    unfold armF
    rw [ite_eq_left (by omega)]
    congr 1
    omega

omit [NeZero b] [NeZero d] in
/-- The two fixed high-grade families are genuine padded zeros on the actual
board, so they cannot be used as an opposite contribution at that grade. -/
theorem high_border_fixed_zero {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) {T t u I J : ℕ}
    (Tc : c < T) (tb : t ≤ b) (ub : b ≤ u) :
    let B := H.pair.turn.board (0 + c) H.lists.reach
    B.arm u (l - J) * B.ent ((t : ℤ) - T - u) t = 0 ∧
      B.arm u I * B.ent ((l : ℤ) - t) ((l : ℤ) - t + T + u) = 0 := by
  let B := H.pair.turn.board (0 + c) H.lists.reach
  have o : B.ent ((t : ℤ) - T - u) t = 0 := by
    unfold Board.ent cint
    exact ite_eq_right (by omega)
  have q : B.ent ((l : ℤ) - t) ((l : ℤ) - t + T + u) = 0 := by
    unfold Board.ent cint
    rw [show B.l = l from board_l _ _]
    exact ite_eq_right (by omega)
  change B.arm u (l - J) * B.ent ((t : ℤ) - T - u) t = 0 ∧
    B.arm u I * B.ent ((l : ℤ) - t) ((l : ℤ) - t + T + u) = 0
  rw [o, q, mul_zero, mul_zero, and_self]

/-- A shortest-wide nonzero high residual has exact width `2b+c`; it occurs only
at `u=2b+c-T` and hence requires `T≤b+c`. Its two factors are the actual parent's
turned difference-matrix entries, and the border is the nonzero child gauge extreme. -/
theorem high_border_shortest_actual {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J)
    (shortest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J = p + w → w ≤ 2 * b + c)
    (nonzero : (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u ≠ 0) :
    ∃ p, ∃ pos : IsPositiveItem (wordX D) (wordY D) p (p + (2 * b + c)),
      ∃ proper : p + (2 * b + c) < span D,
        J = p + (2 * b + c) ∧ (p : ℤ) = z - u ∧ T + u = 2 * b + c ∧
        T ≤ b + c ∧
        let K := itemWord_spec H.pair.left pos proper
        let X := H.pair.turn.xM
        let B := H.pair.turn.board (0 + c) H.lists.reach
        ent X (l - t) (u + t - c) - ent X (l - (t + p)) (p + u + t - c) ≠ 0 ∧
        B.arms z T t I J u =
          (ent X (l - t) (u + t - c) - ent X (l - (t + p)) (p + u + t - c)) *
            (-(chi K.connected)⁻¹) := by
  obtain ⟨p, w, pos, proper, wide, terminal, px, width, weight, value⟩ :=
    edge_shortest_high_unmeasured H growth Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv
      small shortest nonzero
  let K := itemWord_spec H.pair.left pos proper
  have minwidth := (long_item_alignment H.pair H.lists growth K pos wide).2.2.1
  have maxwidth := shortest p w pos proper wide terminal
  have weq : w = 2 * b + c := by omega
  cases weq
  have fit : t + p ≤ l := by have span := H.pair.span_left ▸ proper; omega
  have cb : c < b := by have s := H.lists.step; have dvd := H.lists.dvd
                        have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) dvd
                        omega
  have entries := high_border_actual_arms H (p := p) (t := t) (u := u) fit (by omega)
  dsimp only at entries weight value ⊢
  rw [entries.1, entries.2] at weight value
  exact ⟨p, pos, proper, terminal, px, by omega, by omega, weight, value⟩

/-- On shortest-wide terminals above reach `b+c`, every actual high-grade ordered
summand is zero; no comparison with a second domain is needed. -/
theorem high_border_shortest_far_zero {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (far : b + c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J)
    (shortest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J = p + w → w ≤ 2 * b + c) :
    (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u = 0 := by
  by_contra nz
  obtain ⟨p, pos, proper, terminal, px, width, bound, rest⟩ :=
    high_border_shortest_actual H growth (by omega) t0 tb ub I0 Il J0 Jl ei ej rowpriv
      small shortest nz
  omega

/-- Against a separately selected actual nonterminal board, a nonzero shortest-wide
high residual remains exactly unpaired at the same grade. The other domain is
classified as the true root or a proper descendant; neither case identifies it
with the terminal child. -/
theorem high_border_opposite_nonterminal {h : Coequal F G N}
    (H : LongTestDomain h b c d Fu a l D E) (growth : OffsetGrowth Fu 0 d b)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ b) (ub : b ≤ u)
    (I0 : 0 < I) (Il : I < l) (J0 : 0 < J) (Jl : J < l)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod b) ≠ 0) (small : Smallest D (b + c) l I J)
    (shortest : ∀ p w, IsPositiveItem (wordX D) (wordY D) p (p + w) →
      p + w < span D → b + c < w → J = p + w → w ≤ 2 * b + c)
    (nonzero : (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u ≠ 0)
    {a₂ l₂ I₂ J₂ : ℕ} {D₂ E₂ : Diagram} {z₂ : ℤ}
    (H₂ : LongTestDomain h b c d Fu a₂ l₂ D₂ E₂)
    (I₂0 : 0 < I₂) (I₂l : I₂ < l₂) (J₂0 : 0 < J₂) (J₂l : J₂ < l₂)
    (ei₂ : (I₂ : ℤ) = z₂ + t - c) (ej₂ : (J₂ : ℤ) = z₂ + T)
    (private₂ : (I₂ : ZMod b) ≠ 0) (small₂ : Smallest D₂ (b + c) l₂ I₂ J₂)
    (nonterminal₂ : ∀ p w, IsPositiveItem (wordX D₂) (wordY D₂) p (p + w) →
      p + w < span D₂ → b + c < w → J₂ ≠ p + w) :
    ((a₂ = 0 ∧ l₂ = N ∧ D₂ = F ∧ E₂ = G) ∨ (0 < a₂ ∧ a₂ + l₂ < N)) ∧
    ∃ p, ∃ pos : IsPositiveItem (wordX D) (wordY D) p (p + (2 * b + c)),
      ∃ proper : p + (2 * b + c) < span D,
        J = p + (2 * b + c) ∧ (p : ℤ) = z - u ∧ T + u = 2 * b + c ∧
        let K := itemWord_spec H.pair.left pos proper
        let X := H.pair.turn.xM
        let P := H.pair.turn.board (0 + c) H.lists.reach
        let Q := H₂.pair.turn.board (0 + c) H₂.lists.reach
        ent X (l - t) (u + t - c) - ent X (l - (t + p)) (p + u + t - c) ≠ 0 ∧
        P.arms z T t I J u - Q.arms z₂ T t I₂ J₂ u =
          (ent X (l - t) (u + t - c) - ent X (l - (t + p)) (p + u + t - c)) *
            (-(chi K.connected)⁻¹) := by
  have opposite := H₂.tail_arms_zero growth Tc t0 tb ub I₂0 I₂l J₂0 J₂l ei₂ ej₂
    private₂ nonterminal₂ small₂
  obtain ⟨p, pos, proper, terminal, px, width, _, weight, value⟩ :=
    high_border_shortest_actual H growth Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv small
      shortest nonzero
  refine ⟨H₂.path.root_or_proper, p, pos, proper, terminal, px, width, weight, ?_⟩
  dsimp only at opposite value ⊢
  rw [opposite, sub_zero]
  exact value

/-- When both independently selected boards have nonzero shortest-child terminal
residuals at the same grade, their actual difference is the difference of the two
physical matrix increments times their own child inverse-Schur factors. No common
gauge or equality of the two increments is assumed. -/
theorem high_border_two_terminals {h : Coequal F G N}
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
        let X := H.pair.turn.xM
        let X₂ := H₂.pair.turn.xM
        let P := H.pair.turn.board (0 + c) H.lists.reach
        let Q := H₂.pair.turn.board (0 + c) H₂.lists.reach
        P.arms z T t I J u - Q.arms z₂ T t I₂ J₂ u =
          (ent X (l - t) (u + t - c) - ent X (l - (t + p)) (p + u + t - c)) *
            (-(chi K.connected)⁻¹) -
          (ent X₂ (l₂ - t) (u + t - c) -
            ent X₂ (l₂ - (t + p₂)) (p₂ + u + t - c)) *
            (-(chi K₂.connected)⁻¹) := by
  obtain ⟨p, pos, proper, terminal, px, width, _, _, value⟩ :=
    high_border_shortest_actual H growth Tc t0 tb ub I0 Il J0 Jl ei ej rowpriv
      small shortest nz
  obtain ⟨p₂, pos₂, proper₂, terminal₂, px₂, _, _, _, value₂⟩ :=
    high_border_shortest_actual H₂ growth Tc t0 tb ub I₂0 I₂l J₂0 J₂l ei₂ ej₂ private₂
      small₂ shortest₂ nz₂
  refine ⟨p, pos, proper, p₂, pos₂, proper₂, terminal, terminal₂, px, px₂, width, ?_⟩
  dsimp only at value value₂ ⊢
  rw [value, value₂]

end SkewExistenceAyb.Offsets
