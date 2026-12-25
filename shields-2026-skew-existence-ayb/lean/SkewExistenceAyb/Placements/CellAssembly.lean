/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellSimultaneous
import SkewExistenceAyb.Placements.DelayShifted

/-!
# The diagonal entries at positive displacement

`subsec:reverse-masks`, items no wider than the step: the delay argument on two words.  The lists
and their growth enter; the rows, the class summation, `eq:simultaneous-change`, the clipped
grades and `eq:hole-force` are supplied.  The turned orientation is the same row on the turned
board.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Top SkewExistenceAyb.Slab SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Matrix Finset

/-- **The class step on a board**: from the rows of two interior cells, the period and the sum of
`eq:delayed-row`.  `split` is the clipped grades, `E` the values at changed diagonal entries. -/
theorem classStep_of_board {g M H n d : ℕ} [NeZero g] {Fp : ℕ → ZMod g → HField}
    {B : Board HField} (C : CellBoard g M Fp B) (Be : B.e = H) (n0 : 0 < n) (ng : n < g)
    (grow : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (Fp v) x) → n < x.val)
    (dg : d ∣ g) (Hd : H < d)
    (low : ∀ x : ZMod g, Function.Periodic (Fp 0) x → d ∣ x.val)
    (lead : Function.Periodic (Fp 0) (d : ZMod g)) (blank : ∀ j ≤ H, Fp 0 j = 0)
    (FH0 : Fp H 0 = 0) {ι : Type*} (D : ι → ℕ → ℕ → HField) (ch : ∀ k, Changes Fp n (D k))
    {m m₀ : ℕ} (hm : m + 2 ≤ M) (hm₀ : m₀ + 2 ≤ M) (inner : 0 < m ∧ 0 < m₀) (k k₂ k₃ : ι)
    (here : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ) - B.ent ((m₀ * g + x : ℕ) : ℤ) (m₀ * g + j : ℕ)
        = D k x j)
    (next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      B.ent (((m + 1) * g + x : ℕ) : ℤ) ((m + 1) * g + j : ℕ)
        - B.ent (((m₀ + 1) * g + x : ℕ) : ℤ) ((m₀ + 1) * g + j : ℕ) = D k₂ x j - D k₃ x j)
    (cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      B.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
        = B.ent ((m₀ * g + I : ℕ) : ℤ) (m₀ * g + J : ℕ))
    {a : ℕ} (a0 : 0 < a) (ag : a < g) (change : D k a a ≠ 0) (FHa : Fp H a = 0)
    (split : a + n < g → H < a → ∀ t, t + n < g → ¬g ∣ a + n + t - H → ∀ m', m' + 2 ≤ M →
      ∀ u, g ≤ u →
        B.ent ((m' * g + a + n + t - H : ℕ) : ℤ) ((m' * g + a + t + u - H : ℕ) : ℤ) = 0)
    (changed : n = H → ∀ t, t < g →
      B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t : ℕ)
          - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t : ℕ) ≠ 0 →
        Fp H ((t : ZMod g) + a) = 0)
    (per : ∀ v < n, Function.Periodic (Fp v) (a : ZMod g)) :
    Function.Periodic (Fp n) (a : ZMod g) ∧
      ∀ t, ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  set P : AddSubgroup (ZMod g) :=
    { carrier := {x | ∀ v < n, Function.Periodic (Fp v) x}
      zero_mem' := fun v _ t => by rw [add_zero]
      add_mem' := fun h h' v hv => (h v hv).add_period (h' v hv)
      neg_mem' := fun h v hv => (h v hv).neg } with hPdef
  have gr : ∀ x ∈ P, x ≠ 0 → n < x.val := fun x hx x0 => grow x x0 hx
  have lowP : ∀ x ∈ P, d ∣ x.val := fun x hx => low x (hx 0 n0)
  have aP : (a : ZMod g) ∈ P := per
  have aval : (a : ZMod g).val = a := ZMod.val_natCast_of_lt ag
  have da : d ∣ a := by
    have := lowP _ aP
    rwa [aval] at this
  have Ha : H < a := lt_of_lt_of_le Hd (Nat.le_of_dvd a0 da)
  have a_ne : (a : ZMod g) ≠ 0 := fun e => by
    rw [e, ZMod.val_zero] at aval
    omega
  have na : n < a := aval ▸ gr _ aP a_ne
  have an : a + n < g := by
    have h2 := gr _ (P.neg_mem aP) (neg_ne_zero.2 a_ne)
    have : NeZero (a : ZMod g) := ⟨a_ne⟩
    rw [ZMod.val_neg_of_ne_zero, aval] at h2
    omega
  have nHg : n + H < g := by omega
  have e : ∀ v < n, a + n - v = a + (n - v) := fun v hv => by omega
  have cd : ∀ v, 0 < v → v < n → D k (a + (n - v)) a ≠ 0 → d ∣ n - v := by
    intro v v0 vn ne
    have min := (ch k).minimal (a + (n - v)) a a0 (by omega) (by omega) ne
    have w : 1 ≤ delayAt Fp ((a + (n - v) : ℕ) : ZMod g) := by omega
    have p := (le_delayAt (by omega : 1 ≤ g)).1 w 0 Nat.one_pos
    have p' := p.sub_period (per 0 n0)
    rw [show ((a + (n - v) : ℕ) : ZMod g) - a = ((n - v : ℕ) : ZMod g) by
      rw [Nat.cast_add, add_sub_cancel_left]] at p'
    have := low _ p'
    rwa [ZMod.val_natCast_of_lt (by omega : n - v < g)] at this
  set E : ℕ → HField := fun t => if t < g then
      B.ent ((m * g + a + t : ℕ) : ℤ) (m * g + a + t : ℕ)
        - B.ent ((m₀ * g + a + t : ℕ) : ℤ) (m₀ * g + a + t : ℕ) else 0 with hE
  have out := periodic_of_shifted_row Fp (δ := H)
    (fun v vg t => by rw [← Be]; exact C.skew v vg t) n0 ng P (fun _ => Iff.rfl) gr dg Hd lowP
    lead blank a0 ag aP (fun u => D k (a + u) a) change cd
    (fun t t0 tg toff => by
      have off : ¬g ∣ a + n + t - H := fun c => toff (by
        have z := (ZMod.natCast_eq_zero_iff _ _).2 c
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add] at z
        have m1 : (t : ZMod g) + n - H = -(a : ZMod g) := by linear_combination z
        rw [m1]
        exact P.neg_mem aP)
      have row := row_of_cells C D ng grow ch hm hm₀ k k₂ k₃ here next cross Be Ha nHg an t0 tg
        (Or.inr inner) (split an Ha t tg off) change toff
      rw [show (∑ v ∈ range n, D k (a + (n - v)) a * (Fp v (t + (n - v : ℕ)) - Fp v t))
          = ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) from
        sum_congr rfl fun v hv => by rw [e v (mem_range.1 hv)]]
      exact row)
    E
    (fun nH t t0 tg tP ta => by
      have tne : (t : ZMod g) ≠ 0 := fun c => by
        have := ZMod.val_natCast_of_lt tg
        rw [c, ZMod.val_zero] at this
        omega
      have tn : t + n < g := by
        have h2 := gr _ (P.neg_mem tP) (neg_ne_zero.2 tne)
        have : NeZero (t : ZMod g) := ⟨tne⟩
        rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt tg] at h2
        omega
      have off : ¬g ∣ a + n + t - H := fun c => ta (by
        rw [show a + n + t - H = t + a by omega] at c
        rw [← Nat.cast_add]
        exact (ZMod.natCast_eq_zero_iff _ _).2 c)
      have row := row_of_cells_diag (d := d) C D (by rw [Be, nH]) n0 (by omega) low
        (by simpa using blank 0 (Nat.zero_le _)) ch hm hm₀ inner k k₂ k₃ here next cross a0 an
        t0 tn
        (fun m' hm' u ug => by
          have := split an Ha t tn off m' hm' u ug
          rwa [show m' * g + a + n + t - H = m' * g + a + t by omega,
            show m' * g + a + t + u - H = m' * g + a + t + u - n by omega] at this)
        change tP ta (by rw [nH]; exact FHa)
      rw [show (∑ v ∈ range n, D k (a + (n - v)) a * (Fp v (t + (n - v : ℕ)) - Fp v t))
          = ∑ v ∈ range n, D k (a + n - v) a * (Fp v (t + (n - v : ℕ)) - Fp v t) from
        sum_congr rfl fun v hv => by rw [e v (mem_range.1 hv)]]
      simp only [hE, ite_eq_left tg]
      exact row)
    (fun nH t ne => by
      simp only [hE] at ne
      split_ifs at ne with tg
      · rw [nH]
        exact changed nH t tg ne
      · exact absurd rfl ne)
    (fun nH => by
      rw [nH]
      exact ⟨FH0, FHa⟩)
  refine ⟨out.1, fun t => ?_⟩
  rw [← out.2 t]
  exact sum_congr rfl fun v hv => by rw [e v (mem_range.1 hv)]

/-- **No change in any cell at positive displacement** (`subsec:reverse-masks`). -/
theorem cellDiff_shifted_diag {N n' g H q M d L₀ L₁ : ℕ} {F B : Diagram} {h : Coequal F B N}
    {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
    {φ : PowerSeries HField} [NeZero g] (S : AtStable g H q M h hr)
    (T : Stable n' g H h hr φ)
    (hblank : 0 < H → stableList g H h hr 0 (-(H : ZMod g)) = 0)
    {hdg : d ∣ g} {Bl : ZMod d → HField} (L : Leading hdg Bl (stableList g H h hr) H)
    (blank : ∀ j ≤ H, Bl (-(j : ZMod d)) = 0)
    (R : Repeats F N q g L₀) (R' : Repeats (rotate F) N q g L₁)
    (grow : ∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (shiftedList g H h hr v) x) → n < x.val)
    (full : ∀ x : ZMod g,
      (∀ v < g, Function.Periodic (shiftedList g H h hr v) x) → x = 0) :
    ∀ (k : Fin M) a, 0 < a → a < g → cellDiff g h k a a = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg := T.H_lt
  have NM : N = M * g := S.span
  have C := cellBoard_shifted S T hblank
  obtain ⟨j₀, j00, j0M, zero, inner⟩ := cells_interior S R R'
  set Fp := shiftedList g H h hr with hFp
  have diff := board_cellDiff (hr := hr) S
  have simul := fun k x x0 xg c => simultaneous_of_atStable S T hblank L blank R R' k x x0 xg c
  refine delay_of_classStep Fp (cellDiff g h) grow full
    (fun k => (S.cellDiff_block k).1)
    (fun k L' r j _ j0 jr rg len ne on => (S.cellDiff_block k).2 L' r j j0 jr rg len ne on)
    (fun o k n n0 ng minimal a a0 ag change per => ?_)
    (fun k a a0 ag change => cell_zero_of_atStable S T hblank L blank R R' k a a0 (by omega)
      change)
  have agg : a < g := by omega
  have M0 : 0 < M := by omega
  have gcast : (g : ZMod g) = 0 := ZMod.natCast_self g
  have low : ∀ x : ZMod g, Function.Periodic (Fp 0) x → d ∣ x.val :=
    fun x p => dvd_of_periodic L p
  have lead : Function.Periodic (Fp 0) (d : ZMod g) := shiftedList_lead L
  have blank0 : ∀ j ≤ H, Fp 0 j = 0 := fun j jH => shiftedList_blank L blank jH
  have FH0 : Fp H 0 = 0 := by
    rw [hFp]
    unfold shiftedList stableList
    rw [ite_eq_left ⟨by ring, Or.inl rfl⟩]
  have FHodd : ∀ s : ZMod g, Fp H (-s) = -Fp H s := fun s => by
    have := shiftedList_skew T hblank Hg s
    rwa [sub_self, zero_sub] at this
  -- a changed diagonal entry is a zero of the diagonal list
  have zeroH : ∀ (k₁ k₂ : Fin M) x, 0 < x → x < g →
      cellDiff g h k₁ x x - cellDiff g h k₂ x x ≠ 0 → Fp H x = 0 := by
    intro k₁ k₂ x x0 xg ne
    by_cases c : cellDiff g h k₁ x x = 0
    · refine (simul k₂ x x0 xg fun c' => ne ?_).1
      rw [c, c', sub_self]
    · exact (simul k₁ x x0 xg c).1
  have gridH : ∀ x : ℕ, x = 0 ∨ x = g → Fp H x = 0 := fun x hx => by
    rcases hx with rfl | rfl
    · rwa [Nat.cast_zero]
    · rwa [gcast]
  -- the changed cell has an interior copy
  have interior : ∀ r j, 0 < r → r < g → 0 < j → j < g → cellDiff g h k r j ≠ 0 →
      ∃ k' : Fin M, 0 < k'.val ∧ k'.val + 2 ≤ M ∧
        ∀ r j, 0 < r → r < g → 0 < j → j < g → cellDiff g h k r j = cellDiff g h k' r j := by
    intro r j r0 rg j0 jg ne
    refine inner k (Nat.pos_of_ne_zero fun c => ne ?_)
    simp [cellDiff, c]
  have ch := cell_changes (Fp := Fp) S n minimal o
  cases o
  · change cellDiff g h k a a ≠ 0 at change
    obtain ⟨k', k'0, k'M, copy⟩ := interior a a a0 agg a0 agg change
    have change' : cellDiff g h k' a a ≠ 0 := by rwa [← copy a a a0 agg a0 agg]
    have cross := crossAt_of_board S C n0 ng (grow n n0 ng) minimal
    have out := classStep_of_board (d := d) C (board_e _ _) n0 ng (grow n n0 ng) hdg L.H_lt low
      lead blank0 FH0 (cellDiff g h) ch (m := k'.val) (m₀ := j₀.val) k'M j0M ⟨k'0, j00⟩ k'
      ⟨k'.val + 1, by omega⟩ ⟨j₀.val + 1, by omega⟩
      (fun x j x0 xg j0 jg => by
        rw [diff k' j₀ x j xg jg, zero x j x0 xg j0 jg, sub_zero])
      (fun x j _ xg _ jg => diff ⟨k'.val + 1, by omega⟩ ⟨j₀.val + 1, by omega⟩ x j xg jg)
      (fun I J J0 Jg gI I2 len => cross k'.val j₀.val k'M j0M I J J0 Jg gI I2 len)
      a0 agg change' (simul k' a a0 agg change').1
      (fun an Ha t tg off => by
        refine split_shifted (M := M) (h.turn.board H hr) an tg Ha off C.meet C.large
          fun m mM e f e0 ea af fg => ?_
        have ne : cellEnt g h k'.val a a ≠ cellEnt g h 0 a a := fun c => change' (by
          rw [cellDiff_eq _ _ _ M0, c, sub_self])
        obtain ⟨W⟩ := cellWord_nonempty S mM
        have sep := (sep_of_change S a0 agg k'.isLt M0 mM ne W).2
        rw [board_cellEnt S mM (by omega) fg]
        have lt := (W.words f (by omega) fg).1
        unfold cellEnt
        rw [← W.ker e f e0 (by omega) (by omega) fg]
        exact cM_eq_zero_of_sep W.hE W.hL sep (by omega) (by omega) (by omega) lt.le)
      (fun _ t tg ne => by
        rw [← Nat.cast_add, add_comm]
        rcases lt_trichotomy (a + t) g with lo | on | hi
        · rw [show k'.val * g + a + t = k'.val * g + (a + t) by ring,
            show j₀.val * g + a + t = j₀.val * g + (a + t) by ring,
            diff k' j₀ (a + t) (a + t) lo lo] at ne
          exact zeroH _ _ _ (by omega) lo ne
        · exact gridH _ (Or.inr on)
        have up : ∀ m : ℕ, m * g + a + t = (m + 1) * g + (a + t - g) := fun m => by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [up, up, diff ⟨k'.val + 1, by omega⟩ ⟨j₀.val + 1, by omega⟩ (a + t - g) (a + t - g)
          (by omega) (by omega)] at ne
        have z := zeroH _ _ (a + t - g) (by omega) (by omega) ne
        rwa [Nat.cast_sub hi.le, gcast, sub_zero] at z)
      per
    refine ⟨out.1, fun t => ?_⟩
    rw [← out.2 t]
    refine sum_congr rfl fun v hv => ?_
    have vn := mem_range.1 hv
    have an : a + n < g := ag
    change cellDiff g h k (a + n - v) a * _ = _
    rw [copy (a + n - v) a (by omega) (by omega) a0 agg]
  · change cellDiff g h k (g - a) (g - a) ≠ 0 at change
    obtain ⟨k', k'0, k'M, copy⟩ :=
      interior (g - a) (g - a) (by omega) (by omega) (by omega) (by omega) change
    have change' : cellDiff g h k' (g - a) (g - a) ≠ 0 := by
      rwa [← copy (g - a) (g - a) (by omega) (by omega) (by omega) (by omega)]
    set Fp' : ℕ → ZMod g → HField := fun v s => -Fp v s with hFp'
    have C' : CellBoard g M Fp' (h.turn.rot.board H (Placements.reach_rot hr)) :=
      cellBoard_rot C ((board_e _ _).trans (board_e _ _).symm)
        ((board_l _ _).trans (board_l _ _).symm)
        (fun x j => by rw [board_l]; exact ent_board_rot x j) (board_arm_rot h.turn hr)
        (fun a b a' b' k hX => h.turn.rot.board_deriv_congr _ hX)
    have pneg : ∀ (v : ℕ) (x : ZMod g), Function.Periodic (Fp' v) x
        ↔ Function.Periodic (Fp v) x := fun v x =>
      ⟨fun p s => neg_injective (p s), fun p s => by simp only [hFp', p s]⟩
    have dA : delayAt Fp' = delayAt Fp := by
      funext x
      have le : ∀ F : ℕ → ZMod g → HField, delayAt F x ≤ g := fun F => by
        classical
        unfold delayAt
        split_ifs with c
        · exact (Nat.find_spec c).1.le
        · exact le_rfl
      refine le_antisymm ?_ ?_
      · exact (le_delayAt (le _)).2 fun v hv => (pneg v x).1 ((le_delayAt (le _)).1 le_rfl v hv)
      · exact (le_delayAt (le _)).2 fun v hv => (pneg v x).2 ((le_delayAt (le _)).1 le_rfl v hv)
    set m := M - 1 - k'.val with hm
    set m₀ := M - 1 - j₀.val with hm₀
    have kM := k'.isLt
    have jM := j₀.isLt
    -- the turned entries at the cells
    have back : ∀ (m x j : ℕ) (k₁ : Fin M), k₁.val + m + 1 = M → 0 < x → x < g → 0 < j → j < g →
        (h.turn.rot.board H (Placements.reach_rot hr)).ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ)
          = (h.turn.board H hr).ent ((k₁.val * g + (g - j) : ℕ) : ℤ)
              (k₁.val * g + (g - x) : ℕ) := by
      intro m x j k₁ e x0 xg j0 jg
      rw [ent_board_rot]
      have eN : N = k₁.val * g + g + m * g := by
        have h1 : (k₁.val + 1 + m) * g = M * g := by
          rw [show k₁.val + 1 + m = M by omega]
        rw [NM, ← h1]
        ring
      have eN' := congrArg (Nat.cast : ℕ → ℤ) eN
      refine congrArg₂ _ ?_ ?_
      all_goals
        change (N : ℤ) - _ = _
        push_cast [Nat.cast_sub (show j ≤ g by omega),
          Nat.cast_sub (show x ≤ g by omega)] at eN' ⊢
        linear_combination eN'
    have delta : ∀ (m m' x j : ℕ) (k₁ k₂ : Fin M), k₁.val + m + 1 = M → k₂.val + m' + 1 = M →
        0 < x → x < g → 0 < j → j < g →
        (h.turn.rot.board H (Placements.reach_rot hr)).ent ((m * g + x : ℕ) : ℤ) (m * g + j : ℕ)
          - (h.turn.rot.board H (Placements.reach_rot hr)).ent ((m' * g + x : ℕ) : ℤ)
              (m' * g + j : ℕ)
          = cellDiff g h k₁ (g - j) (g - x) - cellDiff g h k₂ (g - j) (g - x) := by
      intro m m' x j k₁ k₂ e1 e2 x0 xg j0 jg
      rw [back m x j k₁ e1 x0 xg j0 jg, back m' x j k₂ e2 x0 xg j0 jg]
      exact diff k₁ k₂ (g - j) (g - x) (by omega) (by omega)
    have cross := crossAt_of_board S C n0 ng (grow n n0 ng) minimal
    have out := classStep_of_board (d := d) C' (board_e _ _) n0 ng
      (fun x x0 p => grow n n0 ng x x0 fun v hv => (pneg v x).1 (p v hv)) hdg L.H_lt
      (fun x p => low x ((pneg 0 x).1 p)) ((pneg 0 _).2 lead)
      (fun j jH => by simp only [hFp', blank0 j jH, neg_zero])
      (by simp only [hFp', FH0, neg_zero]) (oriented g (cellDiff g h) true)
      (fun k₁ => ⟨(ch k₁).block, (ch k₁).one, fun r j j0 jr rg ne => by
        rw [dA]
        exact (ch k₁).minimal r j j0 jr rg ne⟩)
      (m := m) (m₀ := m₀) (by omega) (by omega) ⟨by omega, by omega⟩ k'
      ⟨k'.val - 1, by omega⟩ ⟨j₀.val - 1, by omega⟩
      (fun x j x0 xg j0 jg => by
        rw [delta m m₀ x j k' j₀ (by omega) (by omega) x0 xg j0 jg,
          zero (g - j) (g - x) (by omega) (by omega) (by omega) (by omega), sub_zero]
        rfl)
      (fun x j x0 xg j0 jg => by
        rw [delta (m + 1) (m₀ + 1) x j ⟨k'.val - 1, by omega⟩ ⟨j₀.val - 1, by omega⟩
          (by change k'.val - 1 + (m + 1) + 1 = M
              omega)
          (by change j₀.val - 1 + (m₀ + 1) + 1 = M
              omega) x0 xg j0 jg]
        rfl)
      (fun I J J0 Jg gI I2 len => by
        have turn : ∀ m' : ℕ, m' + 2 ≤ M →
            (h.turn.rot.board H (Placements.reach_rot hr)).ent ((m' * g + I : ℕ) : ℤ)
                (m' * g + J : ℕ)
              = (h.turn.board H hr).ent (((M - 2 - m') * g + (2 * g - J) : ℕ) : ℤ)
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
      a0 agg (a := a)
      (show oriented g (cellDiff g h) true k' a a ≠ 0 from change')
      (by
        have z : Fp H ((g - a : ℕ) : ZMod g) = 0 :=
          (simul k' (g - a) (by omega) (by omega) change').1
        rw [Nat.cast_sub agg.le, gcast, zero_sub, FHodd, neg_eq_zero] at z
        simp only [hFp', z, neg_zero])
      (fun an Ha t tg off => by
        refine split_shifted (M := M) (h.turn.rot.board H (Placements.reach_rot hr)) an tg Ha
          off C'.meet C'.large fun m' mM e f e0 ea af fg => ?_
        set k₁ : Fin M := ⟨M - 1 - m', by omega⟩ with hk₁
        have e1 : k₁.val + m' + 1 = M := by
          change M - 1 - m' + m' + 1 = M
          omega
        rw [back m' e f k₁ e1 e0 (by omega) (by omega) fg]
        have ne : cellEnt g h k'.val (g - a) (g - a) ≠ cellEnt g h 0 (g - a) (g - a) :=
          fun c => change' (by rw [cellDiff_eq _ _ _ M0, c, sub_self])
        obtain ⟨W⟩ := cellWord_nonempty S k₁.isLt
        have sep := (sep_of_change S (a := g - a) (by omega) (by omega) k'.isLt M0 k₁.isLt ne W).1
        rw [board_cellEnt S k₁.isLt (by omega) (by omega)]
        have lt := (W.words (g - e) (by omega) (by omega)).1
        unfold cellEnt
        rw [← W.ker (g - f) (g - e) (by omega) (by omega) (by omega) (by omega)]
        exact cM_eq_zero_of_sep W.hE W.hL sep (by omega) (by omega) (by omega) lt.le)
      (fun _ t tg ne => by
        rw [← Nat.cast_add, add_comm]
        have odd : ∀ x : ℕ, x ≤ g → Fp H ((g - x : ℕ) : ZMod g) = 0 → Fp' H (x : ZMod g) = 0 :=
          fun x xg z => by
            rw [Nat.cast_sub xg, gcast, zero_sub, FHodd, neg_eq_zero] at z
            simp only [hFp', z, neg_zero]
        rcases lt_trichotomy (a + t) g with lo | on | hi
        · rw [show m * g + a + t = m * g + (a + t) by ring,
            show m₀ * g + a + t = m₀ * g + (a + t) by ring,
            delta m m₀ (a + t) (a + t) k' j₀ (by omega) (by omega) (by omega) lo (by omega)
              lo] at ne
          exact odd _ lo.le (zeroH _ _ _ (by omega) (by omega) ne)
        · rw [on]
          simp only [hFp', gcast, FH0, neg_zero]
        have up : ∀ m : ℕ, m * g + a + t = (m + 1) * g + (a + t - g) := fun m => by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [up, up, delta (m + 1) (m₀ + 1) (a + t - g) (a + t - g) ⟨k'.val - 1, by omega⟩
          ⟨j₀.val - 1, by omega⟩
          (by change k'.val - 1 + (m + 1) + 1 = M
              omega)
          (by change j₀.val - 1 + (m₀ + 1) + 1 = M
              omega) (by omega) (by omega) (by omega) (by omega)] at ne
        have z := odd (a + t - g) (by omega) (zeroH _ _ _ (by omega) (by omega) ne)
        rwa [Nat.cast_sub hi.le, gcast, sub_zero] at z)
      (fun v hv => (pneg v _).2 (per v hv))
    refine ⟨(pneg n _).1 out.1, fun t => ?_⟩
    have z := out.2 t
    have neg : ∑ v ∈ range n, oriented g (cellDiff g h) true k' (a + n - v) a
          * (Fp' v (t + (n - v : ℕ)) - Fp' v t)
        = -∑ v ∈ range n, oriented g (cellDiff g h) true k (a + n - v) a
          * (Fp v (t + (n - v : ℕ)) - Fp v t) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v hv => ?_
      have vn := mem_range.1 hv
      have an : a + n < g := ag
      have c : oriented g (cellDiff g h) true k' (a + n - v) a
          = oriented g (cellDiff g h) true k (a + n - v) a :=
        (copy (g - a) (g - (a + n - v)) (by omega) (by omega) (by omega) (by omega)).symm
      rw [c]
      simp only [hFp']
      ring
    rwa [neg, neg_eq_zero] at z

end SkewExistenceAyb.Placements
