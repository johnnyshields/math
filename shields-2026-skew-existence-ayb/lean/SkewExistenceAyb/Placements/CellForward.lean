/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellSteps

/-!
# `eq:delayed-row` from two words, and the diagonal entries

`subsec:empty-colors` at `n = N`: `row_forward` is `eq:delayed-row` for the cells in their own
orientation.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Top SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix Finset

variable {N g q M : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0} {φ : PowerSeries HField}

theorem board_l {F' G' : Diagram} {L e : ℕ} (h' : Coequal F' G' L)
    (hr' : ∀ i j, i + j + e < L → SkewExistenceAyb.ent h'.xM i j = 0) : (h'.board e hr').l = L :=
  rfl

theorem board_e {F' G' : Diagram} {L e : ℕ} (h' : Coequal F' G' L)
    (hr' : ∀ i j, i + j + e < L → SkewExistenceAyb.ent h'.xM i j = 0) : (h'.board e hr').e = e :=
  rfl

/-- **The clipped grades vanish**: an entry reaching through a changing phase `a`, of length at
least `g - n`. -/
def SplitAt (h : Coequal F B N)
    (hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0) (g M n : ℕ) : Prop :=
  ∀ (k : Fin M) a, 0 < a → a < g → cellDiff g h k a a ≠ 0 →
    ∀ (m : ℕ) (x y : ℤ), x < m * g + a → (m : ℤ) * g + a < y → (g : ℤ) - n ≤ y - x →
      (¬(g : ℤ) ∣ x ∨ ¬(g : ℤ) ∣ y) → (h.turn.board 0 hr).ent x y = 0

/-- **`eq:hole-force`** across a grid site: lower entries of adjusted length at most `n` agree at
two cells. -/
def CrossAt (h : Coequal F B N)
    (hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0) (g M n : ℕ) : Prop :=
  ∀ m m₀, m + 2 ≤ M → m₀ + 2 ≤ M → ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
    (h.turn.board 0 hr).ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
      = (h.turn.board 0 hr).ent ((m₀ * g + I : ℕ) : ℤ) (m₀ * g + J : ℕ)

/-- The minimality of the delay `n` over the cells. -/
def Minimal (h : Coequal F B N)
    (hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0) (g M n : ℕ) : Prop :=
  ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → cellDiff g h k r j ≠ 0 →
    n ≤ r - j + min (delayAt (wordList g h hr) r) (delayAt (wordList g h hr) j)

/-- **`eq:delayed-row`** for the cells in their own orientation. -/
theorem row_forward [NeZero g]
    (S : AtStable g 0 q M h hr) (T : Stable N g 0 h hr φ) (_M3 : 3 ≤ M) {n : ℕ} (n0 : 0 < n)
    (ng : n < g)
    (gr : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val)
    (minimal : Minimal h hr g M n) (long : SplitAt h hr g M n) (cross : CrossAt h hr g M n)
    (copyL : ∀ k : Fin M, k.val + 1 = M → ∃ k' : Fin M, k'.val + 2 ≤ M ∧
      ∀ r j, 0 < r → r < g → 0 < j → j < g → cellDiff g h k r j = cellDiff g h k' r j)
    (k : Fin M) (a : ℕ) (a0 : 0 < a) (ag : a + n < g)
    (change : oriented g (cellDiff g h) false k a a ≠ 0) (t : ℕ) (t0 : 0 < t) (tg : t + n < g)
    (toff : ¬∀ v < n, Function.Periodic (wordList g h hr v) ((t : ZMod g) + n)) :
    oriented g (cellDiff g h) false k a a * (wordList g h hr n (t + a) - wordList g h hr n t)
      + ∑ v ∈ range n, oriented g (cellDiff g h) false k (a + n - v) a
        * (wordList g h hr v (t + (n - v : ℕ)) - wordList g h hr v t) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have C := cellBoard S T
  have NM : N = M * g := S.span
  have diff := board_diff (hr := hr) S
  have ch := cell_changes S n minimal
  have go : ∀ k : Fin M, k.val + 2 ≤ M →
      oriented g (cellDiff g h) false k a a ≠ 0 →
      oriented g (cellDiff g h) false k a a * (wordList g h hr n (t + a)
          - wordList g h hr n t)
        + ∑ v ∈ range n, oriented g (cellDiff g h) false k (a + n - v) a
          * (wordList g h hr v (t + (n - v : ℕ)) - wordList g h hr v t) = 0 := by
    intro k hk change
    refine row_of_cells C (oriented g (cellDiff g h) false) ng gr (ch false) hk
      (m₀ := 0) (by omega) k ⟨k.val + 1, by omega⟩ ⟨1, by omega⟩ (fun x j _ xg _ jg => ?_)
      (fun x j _ xg _ jg => ?_) (fun I J J0 Jg gI I2 len => ?_) (δ := 0) rfl a0 ng ag t0 tg
      (Or.inl rfl)
      (fun m hm u ug => ?_) change (by rwa [Nat.cast_zero, sub_zero])
    · simp only [Nat.zero_mul, Nat.zero_add]
      exact diff k x j xg jg
    · have d1 := diff ⟨k.val + 1, by omega⟩ x j xg jg
      have d2 := diff ⟨1, by omega⟩ x j xg jg
      change _ = cellDiff g h ⟨k.val + 1, by omega⟩ x j - cellDiff g h ⟨1, by omega⟩ x j
      rw [← d1, ← d2, show (0 + 1) * g = 1 * g by ring]
      abel
    · exact cross k.val 0 hk (by omega) I J J0 Jg gI I2 len
    simp only [Nat.sub_zero]
    have Ioff : ¬g ∣ a + n + t := fun d => toff fun v hv => by
      have pa := (le_delayAt ng.le).1 ((ch false k).diag_le a0 (by omega) change) v hv
      have e : ((a + n + t : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
      rw [show (t : ZMod g) + n = -(a : ZMod g) by push_cast at e; linear_combination e]
      exact pa.neg
    · refine long k a a0 (by omega) change (m + 1) _ _ ?_ ?_ ?_ (Or.inl fun d => Ioff ?_)
      rotate_left 3
      · have d' := Int.natCast_dvd_natCast.1 d
        rw [show m * g + a + n + t = m * g + (a + n + t) by ring,
          Nat.dvd_add_right (dvd_mul_left g m)] at d'
        exact d'
      all_goals
        push_cast
        nlinarith
  by_cases hk : k.val + 2 ≤ M
  · exact go k hk change
  have := k.isLt
  obtain ⟨k', h1, h2⟩ := copyL k (by omega)
  have e : ∀ x, 0 < x → x < g →
      oriented g (cellDiff g h) false k x a = oriented g (cellDiff g h) false k' x a :=
    fun x x0 xg => h2 x a x0 xg a0 (by omega)
  have key := go k' h1 (by rwa [← e a a0 (by omega)])
  rw [e a a0 (by omega), sum_congr rfl fun v hv => by
    have := mem_range.1 hv
    rw [e (a + n - v) (by omega) (by omega)]]
  exact key

end SkewExistenceAyb.Placements
