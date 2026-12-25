/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellForward

/-!
# The turned row and the diagonal entries

`eq:delayed-row` for the turned cells, and `diag_of_crossing`: the step at delay `0`, both rows
and the delay argument.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Top SkewGluing SkewRestorationClock SkewRestorationClock.Words Matrix Finset

variable {N g q M : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0} {φ : PowerSeries HField}

/-- **`eq:delayed-row`** for the turned cells. -/
theorem row_turned [NeZero g]
    (S : AtStable g 0 q M h hr) (T : Stable N g 0 h hr φ) (M3 : 3 ≤ M) {n : ℕ} (n0 : 0 < n)
    (ng : n < g)
    (gr : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val)
    (minimal : Minimal h hr g M n) (long : SplitAt h hr g M n) (cross : CrossAt h hr g M n)
    (copy0 : ∃ k₁ : Fin M, 0 < k₁.val ∧ ∀ r j, 0 < r → r < g → 0 < j → j < g →
      cellDiff g h k₁ r j = 0)
    (k : Fin M) (a : ℕ) (a0 : 0 < a) (ag : a + n < g)
    (change : oriented g (cellDiff g h) true k a a ≠ 0) (t : ℕ) (t0 : 0 < t) (tg : t + n < g)
    (toff : ¬∀ v < n, Function.Periodic (wordList g h hr v) ((t : ZMod g) + n)) :
    oriented g (cellDiff g h) true k a a * (wordList g h hr n (t + a) - wordList g h hr n t)
      + ∑ v ∈ range n, oriented g (cellDiff g h) true k (a + n - v) a
        * (wordList g h hr v (t + (n - v : ℕ)) - wordList g h hr v t) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have C := cellBoard S T
  have NM : N = M * g := S.span
  have diff := board_diff (hr := hr) S
  have ch := cell_changes S n minimal
  have C' : CellBoard g M (fun v s => -wordList g h hr v s)
      (h.turn.rot.board 0 (Placements.reach_rot hr)) :=
    cellBoard_rot C ((board_e _ _).trans (board_e _ _).symm) ((board_l _ _).trans (board_l _ _).symm)
      (fun x j => by rw [board_l]; exact ent_board_rot x j) (board_arm_rot h.turn hr)
      (fun a b a' b' k hX => h.turn.rot.board_deriv_congr _ hX)
  have k0 : 0 < k.val := by
    refine Nat.pos_of_ne_zero fun c => change ?_
    change cellDiff g h k (g - a) (g - a) = 0
    unfold cellDiff
    rw [c, Nat.zero_mul, Nat.zero_add, sub_self]
  obtain ⟨k₁, k10, zero1⟩ := copy0
  have kM := k.isLt
  have k1M := k₁.isLt
  set m := M - 1 - k.val with hm
  set m₀ := M - 1 - k₁.val with hm₀
  -- the turned entries at the cells
  have back : ∀ (m x j : ℕ) (k' : Fin M), k'.val + m + 1 = M → 0 < x → x < g → 0 < j → j < g →
      (h.turn.rot.board 0 (Placements.reach_rot hr)).ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ)
        = (h.turn.board 0 hr).ent ((k'.val * g + (g - j) : ℕ) : ℤ)
          (k'.val * g + (g - x) : ℕ) := by
    intro m x j k' e x0 xg j0 jg
    have eN : N = k'.val * g + g + m * g := by
      rw [NM, show M * g = (k'.val + m + 1) * g by rw [e]]
      ring
    rw [ent_board_rot]
    have eN' := congrArg (Nat.cast : ℕ → ℤ) eN
    refine congrArg₂ _ ?_ ?_
    all_goals
      change (N : ℤ) - _ = _
      push_cast [Nat.cast_sub jg.le, Nat.cast_sub xg.le] at eN' ⊢
      linear_combination eN'
  have delta : ∀ (k' : Fin M) (m' x j : ℕ) (k'' : Fin M), k'.val + m + 1 = M →
      k''.val + m' + 1 = M → 0 < x → x < g → 0 < j → j < g →
      (h.turn.rot.board 0 (Placements.reach_rot hr)).ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ)
        - (h.turn.rot.board 0 (Placements.reach_rot hr)).ent ((m' * g + x : ℕ) : ℤ)
            (m' * g + j : ℕ)
        = oriented g (cellDiff g h) true k' x j
          - oriented g (cellDiff g h) true k'' x j := by
    intro k' m' x j k'' e1 e2 x0 xg j0 jg
    rw [back m x j k' e1 x0 xg j0 jg, back m' x j k'' e2 x0 xg j0 jg]
    change _ = cellDiff g h k' (g - j) (g - x) - cellDiff g h k'' (g - j) (g - x)
    rw [← diff k' (g - j) (g - x) (by omega) (by omega),
      ← diff k'' (g - j) (g - x) (by omega) (by omega)]
    abel
  have zeroT : ∀ x j : ℕ, 0 < x → x < g → 0 < j → j < g →
      oriented g (cellDiff g h) true k₁ x j = 0 := fun x j x0 xg j0 jg =>
    zero1 (g - j) (g - x) (by omega) (by omega) (by omega) (by omega)
  have C'' := C'
  have per : ∀ (v : ℕ) (x : ZMod g), Function.Periodic (fun s => -wordList g h hr v s) x
      ↔ Function.Periodic (wordList g h hr v) x := fun v x =>
    ⟨fun p s => neg_injective (p s), fun p s => by simp only [p s]⟩
  have dA : delayAt (fun v s => -wordList g h hr v s) = delayAt (wordList g h hr) := by
    funext x
    have le : ∀ F : ℕ → ZMod g → HField, delayAt F x ≤ g := fun F => by
      classical
      unfold delayAt
      split_ifs with c
      · exact (Nat.find_spec c).1.le
      · exact le_rfl
    refine le_antisymm ?_ ?_
    · exact (le_delayAt (le _)).2 fun v hv => (per v x).1 ((le_delayAt (le _)).1 le_rfl v hv)
    · exact (le_delayAt (le _)).2 fun v hv => (per v x).2 ((le_delayAt (le _)).1 le_rfl v hv)
  have key := row_of_cells C'' (oriented g (cellDiff g h) true) ng
    (fun x x0 p => gr x x0 fun v hv => (per v x).1 (p v hv))
    (fun k' => ⟨(ch true k').block, (ch true k').one, fun r j j0 jr rg ne => by
      rw [dA]
      exact (ch true k').minimal r j j0 jr rg ne⟩)
    (m := m) (m₀ := m₀) (by omega) (by omega) k ⟨k.val - 1, by omega⟩ ⟨k₁.val - 1, by omega⟩
    (fun x j x0 xg j0 jg => by
      rw [delta k m₀ x j k₁ (by omega) (by omega) x0 xg j0 jg, zeroT x j x0 xg j0 jg,
        sub_zero])
    (fun x j x0 xg j0 jg => by
      have e1 := back (m + 1) x j ⟨k.val - 1, by omega⟩ (by change k.val - 1 + (m + 1) + 1 = M
                                                            omega) x0 xg j0 jg
      have e2 := back (m₀ + 1) x j ⟨k₁.val - 1, by omega⟩ (by
        change k₁.val - 1 + (m₀ + 1) + 1 = M
        omega) x0 xg j0 jg
      rw [e1, e2]
      change _ = cellDiff g h ⟨k.val - 1, by omega⟩ (g - j) (g - x)
        - cellDiff g h ⟨k₁.val - 1, by omega⟩ (g - j) (g - x)
      rw [← diff ⟨k.val - 1, by omega⟩ (g - j) (g - x) (by omega) (by omega),
        ← diff ⟨k₁.val - 1, by omega⟩ (g - j) (g - x) (by omega) (by omega)]
      abel)
    (fun I J J0 Jg gI I2 len => by
      have turn : ∀ m' : ℕ, m' + 2 ≤ M →
          (h.turn.rot.board 0 (Placements.reach_rot hr)).ent ((m' * g + I : ℕ) : ℤ)
              (m' * g + J : ℕ)
            = (h.turn.board 0 hr).ent (((M - 2 - m') * g + (2 * g - J) : ℕ) : ℤ)
                ((M - 2 - m') * g + (2 * g - I) : ℕ) := by
        intro m' hm'
        have eN : N = (M - 2 - m') * g + 2 * g + m' * g := by
          rw [NM, ← Nat.add_mul, ← Nat.add_mul]
          congr 1
          omega
        rw [ent_board_rot]
        have eN' := congrArg (Nat.cast : ℕ → ℤ) eN
        refine congrArg₂ _ ?_ ?_
        all_goals
          change (N : ℤ) - _ = _
          push_cast [Nat.cast_sub (show J ≤ 2 * g by omega),
            Nat.cast_sub (show I ≤ 2 * g by omega)] at eN' ⊢
          linear_combination eN'
      rw [turn m (by omega), turn m₀ (by omega)]
      exact cross _ _ (by omega) (by omega) (2 * g - J) (2 * g - I) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    (δ := 0) (board_e _ _) a0 ng ag t0 tg (Or.inl rfl)
    (fun m' hm' u ug => by
      simp only [Nat.sub_zero]
      rw [ent_board_rot]
      have eN : N = (M - 2 - m') * g + 2 * g + m' * g := by
        rw [NM, ← Nat.add_mul, ← Nat.add_mul]
        congr 1
        omega
      have eb : ((g - a : ℕ) : ℤ) = g - a := by omega
      have c1 : ((M - 2 - m' : ℕ) : ℤ) * g = N - 2 * g - m' * g := by
        have := congrArg (Nat.cast : ℕ → ℤ) eN
        push_cast at this ⊢
        linear_combination -this
      have Ioff : ¬g ∣ a + n + t := fun d => toff fun v hv => by
        have pa := (le_delayAt ng.le).1 ((ch true k).diag_le a0 (by omega) change) v hv
        have e : ((a + n + t : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
        rw [show (t : ZMod g) + n = -(a : ZMod g) by push_cast at e; linear_combination e]
        exact pa.neg
      have ylt : m' * g + a + n + t ≤ N := by
        have : (m' + 2) * g ≤ M * g := Nat.mul_le_mul_right _ hm'
        rw [Nat.add_mul] at this
        omega
      refine long k (g - a) (by omega) (by omega) change (M - 2 - m') _ _ ?_ ?_ ?_
        (Or.inr fun d => Ioff ?_)
      rotate_left 3
      · have d' : g ∣ N - (m' * g + a + n + t) := by
          rw [← Nat.cast_sub ylt] at d
          exact Int.natCast_dvd_natCast.1 d
        have := Nat.dvd_sub T.dvd d'
        rw [show N - (N - (m' * g + a + n + t)) = m' * g + (a + n + t) by omega,
          Nat.dvd_add_right (dvd_mul_left g m')] at this
        exact this
      all_goals
        push_cast [Nat.cast_sub (show a ≤ g by omega)]
        push_cast at c1
        try rw [c1]
        omega)
    change (by
      rw [Nat.cast_zero, sub_zero]
      exact fun p => toff fun v hv => (per v _).1 (p v hv))
  have neg : oriented g (cellDiff g h) true k a a * (-wordList g h hr n (t + a)
        - -wordList g h hr n t)
      + ∑ v ∈ range n, oriented g (cellDiff g h) true k (a + n - v) a
        * (-wordList g h hr v (t + (n - v : ℕ)) - -wordList g h hr v t)
      = -(oriented g (cellDiff g h) true k a a * (wordList g h hr n (t + a)
            - wordList g h hr n t)
          + ∑ v ∈ range n, oriented g (cellDiff g h) true k (a + n - v) a
            * (wordList g h hr v (t + (n - v : ℕ)) - wordList g h hr v t)) := by
    rw [neg_add, ← sum_neg_distrib]
    congr 1
    · ring
    · exact sum_congr rfl fun v _ => by ring
  rw [neg] at key
  exact neg_eq_zero.1 key

/-- **The diagonal entries at `n = N`** (`subsec:empty-colors`).  Assumed: the lists' growth
(`grow`, `full`); `split`, the clipped grades; `cross`, `eq:hole-force` across a grid site; and
the copies of the two end cells. -/
theorem diag_of_crossing [NeZero g] (S : AtStable g 0 q M h hr) (T : Stable N g 0 h hr φ)
    (M3 : 3 ≤ M)
    (grow : ∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val)
    (full : ∀ x : ZMod g, (∀ v < g, Function.Periodic (wordList g h hr v) x) → x = 0)
    (split : ∀ n, 0 < n → n < g → Minimal h hr g M n → SplitAt h hr g M n)
    (cross : ∀ n, 0 < n → n < g → Minimal h hr g M n → CrossAt h hr g M n)
    (copy0 : ∃ k₁ : Fin M, 0 < k₁.val ∧ ∀ r j, 0 < r → r < g → 0 < j → j < g →
      cellDiff g h k₁ r j = 0)
    (copyL : ∀ k : Fin M, k.val + 1 = M → ∃ k' : Fin M, k'.val + 2 ≤ M ∧
      ∀ r j, 0 < r → r < g → 0 < j → j < g → cellDiff g h k r j = cellDiff g h k' r j) :
    ∀ k < M, ∀ a, 0 < a → a < g →
      SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + a))
        = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - a) := by
  refine S.diag_of_rows (wordList g h hr) (fun v vg s => wordList_skew T vg s) grow full
    (fun o k n n0 ng minimal a a0 ag change t t0 tg toff => ?_)
    (cell_zero S T M3 copyL)
  cases o
  · exact row_forward S T M3 n0 ng (grow n n0 ng) minimal (split n n0 ng minimal)
      (cross n n0 ng minimal) copyL k a a0 ag change t t0 tg toff
  · exact row_turned S T M3 n0 ng (grow n n0 ng) minimal (split n n0 ng minimal)
      (cross n n0 ng minimal) copy0 k a a0 ag change t t0 tg toff

/-- `grow` and `full` from the growth chain `d = δ 0 ∣ … ∣ δ m = g`. -/
theorem grow_of_chain [NeZero g] (T : Stable N g 0 h hr φ) {d m : ℕ} {hdg : d ∣ g}
    {Bl : ZMod d → HField} (L : Leading hdg Bl (stableList g 0 h hr) 0) (δ : ℕ → ℕ)
    (δ0 : δ 0 = d) (δm : δ m = g) (hδ : ∀ i ≤ m, δ i ∣ g)
    (step : ∀ i (hi : i < m), ∀ w : ZMod g, ZMod.castHom (hδ i hi.le) (ZMod (δ i)) w = 0 →
      (∀ s, 0 < s → s < δ i → ∀ z : ZMod g,
        (ZMod.castHom (hδ i hi.le) (ZMod (δ i)) z ≠ 0 ∨ s ≠ 0) →
        stableList g 0 h hr s (z + w) = stableList g 0 h hr s z) →
      ZMod.castHom (hδ (i + 1) hi) (ZMod (δ (i + 1))) w = 0) :
    (∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val) ∧
    ∀ x : ZMod g, (∀ v < g, Function.Periodic (wordList g h hr v) x) → x = 0 := by
  have _ := T.dvd
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have d0 : 0 < d := Nat.pos_of_dvd_of_pos hdg g0
  have : NeZero d := ⟨d0.ne'⟩
  have shift : ∀ v (x : ZMod g), Function.Periodic (wordList g h hr v) x →
      Function.Periodic (stableList g 0 h hr v) x := fun v x p z => by
    have := p (z - v)
    unfold wordList at this
    rwa [show z - v + x + v = z + x by ring, sub_add_cancel] at this
  have cast : ∀ (e : ℕ) (he : e ∣ g) (x : ZMod g), ZMod.castHom he (ZMod e) x = 0 ↔ e ∣ x.val :=
    fun e he x => by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]
  -- climb the chain while the step is at most the start
  have climb : ∀ (n : ℕ) (x : ZMod g), 0 < n → x ≠ 0 → x.val ≤ n →
      (∀ v < n, Function.Periodic (wordList g h hr v) x) → False := by
    intro n x n0 x0 xn per
    have v0 : 0 < x.val := Nat.pos_of_ne_zero fun c => x0 ((ZMod.val_eq_zero x).1 c)
    have all : ∀ i ≤ m, δ i ∣ x.val := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [δ0, ← cast d hdg]
        refine L.least _ fun s => ?_
        obtain ⟨z, rfl⟩ := ZMod.castHom_surjective hdg s
        have p := shift 0 x (per 0 n0) z
        rw [L.lead, L.lead, map_add, add_comm] at p
        exact p
      | succ i ih =>
        intro hi
        have dv := ih (by omega)
        have le : δ i ≤ x.val := Nat.le_of_dvd v0 dv
        rw [← cast _ (hδ (i + 1) hi)]
        exact step i (by omega) x ((cast _ _ x).2 dv) fun s _ sd z _ =>
          shift s x (per s (by omega)) z
    have := Nat.le_of_dvd v0 (δm ▸ all m le_rfl)
    have := ZMod.val_lt x
    omega
  refine ⟨fun n n0 _ x x0 per => ?_, fun x per => ?_⟩
  · by_contra c
    exact climb n x n0 x0 (by omega) per
  · by_contra c
    exact climb g x g0 c (ZMod.val_lt x).le per

/-- **Stationary labels at `n = N`** from `diag_of_crossing`. -/
theorem stationary_of_crossing [NeZero g] (S : AtStable g 0 q M h hr)
    (T : Stable N g 0 h hr φ) (M3 : 3 ≤ M)
    (grow : ∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val)
    (full : ∀ x : ZMod g, (∀ v < g, Function.Periodic (wordList g h hr v) x) → x = 0)
    (split : ∀ n, 0 < n → n < g → Minimal h hr g M n → SplitAt h hr g M n)
    (cross : ∀ n, 0 < n → n < g → Minimal h hr g M n → CrossAt h hr g M n)
    (copy0 : ∃ k₁ : Fin M, 0 < k₁.val ∧ ∀ r j, 0 < r → r < g → 0 < j → j < g →
      cellDiff g h k₁ r j = 0)
    (copyL : ∀ k : Fin M, k.val + 1 = M → ∃ k' : Fin M, k'.val + 2 ≤ M ∧
      ∀ r j, 0 < r → r < g → 0 < j → j < g → cellDiff g h k r j = cellDiff g h k' r j) :
    StationaryPrivate F g :=
  S.stationary_of_diag (diag_of_crossing S T M3 grow full split cross copy0 copyL)

end SkewExistenceAyb.Placements
