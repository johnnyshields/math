/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideHigh.Companion
import SkewExistenceAyb.Placements.CellZero
import SkewExistenceAyb.Placements.DelayShifted
import SkewRestorationClock.Operators.WordLink

/-!
# Delay stationarity for items of any width at any displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`.  Every row is read in the smallest
domain containing the compared pair, against the first cell of that domain, or, for the turned
heading, against its last cell.

* `simultaneous_cells`: `eq:simultaneous-change`.
* `zero_cell`: the step at delay zero.
* `rows_forward`, `rows_turned`: `eq:delayed-row` in the two orientations, with the rows on the
  class of `0` at delay `H`.
* `sq_stationary`: all cell squares are equal.
* `stationary_labels`, `stationaryPrivate`: the private labels are stationary.
-/

namespace SkewExistenceAyb.WideHigh

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d n H : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- The words of a connected diagram take the values `0` and `1`. -/
private theorem wordX_wordY_binary {C : Diagram} (hC : IsConnectedSkew C) (k : ℕ) :
    (wordX C k = 0 ∨ wordX C k = 1) ∧ (wordY C k = 0 ∨ wordY C k = 1) := by
  obtain ⟨v, hv⟩ := hC.exists_translate_cells
  have eX : wordX C k = wordX ((cellProfile C).2.cells) k := by
    conv_lhs => rw [hv]
    exact SkewRestorationClock.Operators.wordX_translate v
      ((cellProfile C).2.isConnectedSkew_cells) k
  have eY : wordY C k = wordY ((cellProfile C).2.cells) k := by
    conv_lhs => rw [hv]
    exact SkewRestorationClock.Operators.wordY_translate v
      ((cellProfile C).2.isConnectedSkew_cells) k
  rw [eX, eY, SkewRestorationClock.Operators.Prof.wordX_cells,
    SkewRestorationClock.Operators.Prof.wordY_cells]
  constructor <;> split_ifs <;> simp

/-- The change of the square of the cell `k` from the first cell. -/
noncomputable def sqChange (E : Setting h H g q M d Φ B₀) (k : Fin M) (r j : ℕ) : HField :=
  sq E k r j - sq E 0 r j

/-- Two cells with their successors in one domain, and the reference pair at its opening. -/
private theorem forward_board (E : Setting h H g q M d Φ B₀)
    (odd : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) {k : ℕ} (hk : k + 1 < M) :
    ∃ a l D D', ∃ S : Domain h H g Φ a l D D', ∃ κ α : ℕ,
      (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
      α * g = a ∧ κ * g + a = k * g ∧ α + 1 < M ∧
      HighFacts g (highList H Φ) (domBoard S) κ (sq E k) (sq E (k + 1)) ∧
      HighFacts g (highList H Φ) (domBoard S) 0 (sq E α) (sq E (α + 1)) := by
  have g0 := E.g0
  have mk : (k + 2) * g = k * g + 2 * g := by ring
  have kN : k * g + 2 * g ≤ N := by
    rw [E.span, ← mk]
    exact Nat.mul_le_mul_right _ hk
  obtain ⟨a, l, D, D', S, ak, kl, words, small⟩ :=
    exists_cell_domain E.lists E.chain E.dvdN E.two_le (I := k * g) (J := k * g + 2 * g) kN
      (by omega)
  obtain ⟨α, hα⟩ := S.dvd_offset
  have ea : α * g = a := by rw [hα, mul_comm]
  have αk : α ≤ k := by
    have : α * g ≤ k * g := by omega
    exact le_of_mul_le_mul_right this g0
  have e : (k - α) * g + a = k * g := by
    rw [← ea, ← add_mul, Nat.sub_add_cancel αk]
  have two := S.two
  refine ⟨a, l, D, D', S, k - α, α, words, ea, e, by omega, ?_, ?_⟩
  · exact highFacts E hk S words e (by omega)
      (fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩) odd
  · exact highFacts E (by omega) S words (κ := 0) (by rw [zero_mul, zero_add, ea]) (by omega)
      (fun a' l' It _ _ c => by
        have := It.one_le
        omega) odd

/-! ## `eq:simultaneous-change` and the step at delay `0` -/

omit [NeZero d] [NeZero g] in
/-- `F_0` is blank on `0, ..., H`. -/
theorem highList_blank (E : Setting h H g q M d Φ B₀) {j : ℕ} (jH : j ≤ H) :
    highList H Φ 0 j = 0 := by
  unfold highList
  have e : (ZMod.castHom E.chain.dvd (ZMod d)) ((j : ZMod g) + (0 : ℕ) - H)
      = -((H - j : ℕ) : ZMod d) := by
    rw [Nat.cast_zero, add_zero, map_sub, map_natCast, map_natCast, Nat.cast_sub jH]
    ring
  rw [E.chain.lead, e, E.chain.blank _ (Nat.sub_le _ _)]

omit [NeZero d] in
/-- Every period of `F_0` is a multiple of `d`. -/
theorem highList_low (E : Setting h H g q M d Φ B₀) {x : ZMod g}
    (per : Function.Periodic (highList H Φ 0) x) : d ∣ x.val := by
  have z := E.chain.least (ZMod.castHom E.chain.dvd (ZMod d) x) fun i => by
    obtain ⟨y, hy⟩ := ZMod.castHom_surjective E.chain.dvd i
    have := per (y + H)
    unfold highList at this
    rw [E.chain.lead, E.chain.lead] at this
    rwa [Nat.cast_zero, add_zero, add_zero, show y + H + x - H = y + x by ring,
      show y + (H : ZMod g) - H = y by ring, map_add, hy] at this
  rwa [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ← ZMod.castHom_apply (h := E.chain.dvd)]

omit [NeZero d] [NeZero g] in
theorem highList_lead (E : Setting h H g q M d Φ B₀) :
    Function.Periodic (highList H Φ 0) (d : ZMod g) := fun s => by
  unfold highList
  rw [E.chain.lead, E.chain.lead, show s + (d : ZMod g) + (0 : ℕ) - H
      = (s + (0 : ℕ) - H) + d by ring, map_add (ZMod.castHom _ _), map_natCast,
    ZMod.natCast_self, add_zero]

/-- **`eq:simultaneous-change`**: at a changed phase `a` the diagonal list `F_H` vanishes, and the
leading list vanishes at `a` and at `a + H`. -/
theorem simultaneous_cells (E : Setting h H g q M d Φ B₀)
    (E' : Setting (swapped h) H g q M d (fun u z => -Φ u z) (fun i => -B₀ i)) {k a : ℕ}
    (hk : k < M) (a0 : 0 < a) (ag : a < g) (change : sq E k a a ≠ sq E 0 a a) :
    highList H Φ H a = 0 ∧ highList H Φ 0 a = 0 ∧ highList H Φ 0 ((a : ZMod g) + H) = 0 := by
  have g0 := E.g0
  have Hg : H < g := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd g0 E.chain.dvd)
  have M0 : 0 < M := by omega
  have diagY : ∀ m < M, sq E' m a a - sq E m a a = highList H Φ H a := fun m hm => by
    have := sq_sub_sq E E' hm a0 ag a0 ag (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have change' : sq E' k a a ≠ sq E' 0 a a := fun c => by
    refine change ?_
    linear_combination c - diagY k hk + diagY 0 M0
  -- both words are cut on both sides of the phase
  have two : ∀ {A₁ B₁ : Diagram} {h₁ : Coequal A₁ B₁ N} {Φ₁ : ℕ → ZMod g → HField}
      {B₁' : ZMod d → HField} (E₁ : Setting h₁ H g q M d Φ₁ B₁') {m m' : ℕ} (hm : m < M), m' < M →
      sq E₁ m a a ≠ sq E₁ m' a a →
      (sq E₁ m a a = 0 ∨ sq E₁ m a a = -1) ∧
        Sep (win E₁ hm).hE (win E₁ hm).hL ((win E₁ hm).s + a) ∧
        Sep (win E₁ hm).hE (win E₁ hm).hL ((win E₁ hm).s + (a - 1)) := by
    intro A₁ B₁ h₁ Φ₁ B₁' E₁ m m' hm hm' ne
    have sep := sep_of_change E₁ a0 ag hm hm' hm ne (win E₁ hm)
    have lt := ((win E₁ hm).words a a0 ag).1
    have v := diag_of_sep (win E₁ hm).hE (win E₁ hm).hL (c := (win E₁ hm).s + a) (by omega) lt
      (by rw [show (win E₁ hm).s + a - 1 = (win E₁ hm).s + (a - 1) by omega]; exact sep.2) sep.1
    rw [← sq_of_win E₁ hm (win E₁ hm) a0 ag a0 ag]
    exact ⟨v, sep⟩
  have v1 := two E hk M0 change
  have v2 := two E M0 hk change.symm
  have w1 := two E' hk M0 change'
  have w2 := two E' M0 hk change'.symm
  have d1 := diagY k hk
  have d2 := diagY 0 M0
  have FH : highList H Φ H a = 0 := by
    rcases v1.1 with p | p <;> rcases v2.1 with q | q <;> rcases w1.1 with r | r <;>
      rcases w2.1 with s | s
    all_goals first
      | exact absurd (p.trans q.symm) change
      | exact absurd (r.trans s.symm) change'
      | (rw [p, r] at d1; rw [← d1, sub_self])
      | (rw [q, s] at d2; rw [← d2, sub_self])
      | (rw [p, r] at d1; rw [q, s] at d2
         exfalso
         have : (2 : HField) = 0 := by
           first
             | linear_combination d2 - d1
             | linear_combination d1 - d2
         exact two_ne_zero this)
  have zeroH : H = 0 → highList H Φ 0 a = 0 := fun H0 => by
    have := FH
    rwa [show highList H Φ H = highList H Φ 0 from congrArg _ H0] at this
  have F0a : highList H Φ 0 a = 0 := by
    rcases Nat.eq_zero_or_pos H with H0 | H0
    · exact zeroH H0
    by_cases aH : a ≤ H
    · exact highList_blank E aH
    have Y := sq_sub_sq E E' (x := a - H) (y := a) hk (by omega) (by omega) a0 ag (by omega)
      (by omega) (by omega)
    rw [show H + (a - H) - a = 0 by omega] at Y
    have z : ∀ {A₁ B₁ : Diagram} {h₁ : Coequal A₁ B₁ N} {Φ₁ : ℕ → ZMod g → HField}
        {B₁' : ZMod d → HField} (E₁ : Setting h₁ H g q M d Φ₁ B₁') (W : CellWin h₁ g k),
        Sep W.hE W.hL (W.s + (a - 1)) → sq E₁ k (a - H) a = 0 := by
      intro A₁ B₁ h₁ Φ₁ B₁' E₁ W sep
      have lt := (W.words a a0 ag).1
      rw [← sq_of_win E₁ hk W (by omega) (by omega) a0 ag]
      exact cM_eq_zero_of_sep W.hE W.hL sep (by omega) (by omega) (by omega) lt.le
    rw [← Y, z E' _ w1.2.2, z E _ v1.2.2, sub_self]
  refine ⟨FH, F0a, ?_⟩
  rw [← Nat.cast_add]
  by_cases big : g ≤ a + H
  · have e : ((a + H : ℕ) : ZMod g) = ((a + H - g : ℕ) : ZMod g) := by
      rw [Nat.cast_sub big, ZMod.natCast_self, sub_zero]
    rw [e]
    exact highList_blank E (by omega)
  rcases Nat.eq_zero_or_pos H with H0 | H0
  · rw [show a + H = a by omega]
    exact F0a
  have Y := sq_sub_sq E E' (x := a) (y := a + H) hk a0 ag (by omega) (by omega) (by omega)
    (by omega) (by omega)
  rw [show H + a - (a + H) = 0 by omega] at Y
  have z : ∀ {A₁ B₁ : Diagram} {h₁ : Coequal A₁ B₁ N} {Φ₁ : ℕ → ZMod g → HField}
      {B₁' : ZMod d → HField} (E₁ : Setting h₁ H g q M d Φ₁ B₁') (W : CellWin h₁ g k),
      Sep W.hE W.hL (W.s + a) → sq E₁ k a (a + H) = 0 := by
    intro A₁ B₁ h₁ Φ₁ B₁' E₁ W sep
    have lt := (W.words (a + H) (by omega) (by omega)).1
    rw [← sq_of_win E₁ hk W a0 ag (by omega) (by omega)]
    exact cM_eq_zero_of_sep W.hE W.hL sep (by omega) (by omega) (by omega) lt.le
  rw [← Y, z E' _ w1.2.1, z E _ v1.2.1, sub_self]

/-- Block triangularity and `eq:one-change` for the changes of the squares from any cell. -/
theorem changes_of_minimal (E : Setting h H g q M d Φ B₀) (ρ : Fin M)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (highList H Φ) r) (delayAt (highList H Φ) j))
    (o : Bool) (k : Fin M) : Changes (highList H Φ) n
      (oriented g (fun (i : Fin M) r j => sq E i r j - sq E ρ r j) o k) := by
  have g0 := E.g0
  set Δ : Fin M → ℕ → ℕ → HField := fun i r j => sq E i r j - sq E ρ r j with hΔ
  -- a change from `ρ` is a change from the first cell, of this cell or of `ρ`
  have min' : ∀ r j, 0 < j → j ≤ r → r < g → Δ k r j ≠ 0 →
      n ≤ r - j + min (delayAt (highList H Φ) r) (delayAt (highList H Φ) j) := by
    intro r j j0 jr rg ne
    by_cases c : sqChange E k r j = 0
    · refine minimal ρ r j j0 jr rg fun c' => ne ?_
      change sq E k r j - sq E ρ r j = 0
      unfold sqChange at c c'
      linear_combination c - c'
    · exact minimal k r j j0 jr rg c
  -- the two statements in the forward orientation
  have fwd : (∀ r j, 0 < j → j ≤ r → r < g → Δ k r j ≠ 0 →
        ∃ z, j ≤ z ∧ z ≤ r ∧ Δ k z z ≠ 0) ∧
      ∀ L r j, 0 < j → j ≤ r → r < g → r - j < L → Δ k r j ≠ 0 →
        (∀ z, 0 < z → z < g → Δ k z z ≠ 0 → L ∣ z) →
        ∀ z, j ≤ z → z ≤ r → Δ k z z ≠ 0 →
          Δ k r j * Δ k z z = Δ k r z * Δ k z j := by
    set W := win E k.isLt
    set W₀ := win E ρ.isLt
    have common : CommonUnits W.hE W₀.hE (g - 1) :=
      ⟨fun m hm => (W.units.left m hm).trans (W₀.units.left m hm).symm,
        fun m hm => (W.units.right m hm).trans (W₀.units.right m hm).symm⟩
    refine block_of_windows W.w W₀.w common (Δ k) (fun i j => ?_)
      (fun r j r0 rj jg => sub_eq_zero.2 (sq_strict E k.isLt ρ.isLt r0 rj jg))
    have hi := i.isLt
    have hj := j.isLt
    change _ = sq E k (i.val + 1) (j.val + 1) - sq E ρ (i.val + 1) (j.val + 1)
    rw [← sq_of_win E k.isLt W (by omega) (by omega) (by omega) (by omega),
      ← sq_of_win E ρ.isLt W₀ (by omega) (by omega) (by omega) (by omega)]
    unfold CellWin.sq
    rw [show W.s + (i.val + 1) = W.s + 1 + i.val by omega,
      show W.s + (j.val + 1) = W.s + 1 + j.val by omega,
      show W₀.s + (i.val + 1) = W₀.s + 1 + i.val by omega,
      show W₀.s + (j.val + 1) = W₀.s + 1 + j.val by omega]
    rfl
  have refl : ∀ x, x ≤ g → delayAt (highList H Φ) ((g - x : ℕ) : ZMod g)
      = delayAt (highList H Φ) (x : ZMod g) := fun x hx => by
    rw [Nat.cast_sub hx, ZMod.natCast_self, zero_sub, delayAt_neg]
  cases o
  · exact ⟨fwd.1, fun L r j _ j0 jr rg len ne on => fwd.2 L r j j0 jr rg len ne on,
      min'⟩
  constructor
  · intro r j j0 jr rg ne
    obtain ⟨z, h1, h2, h3⟩ := fwd.1 (g - j) (g - r) (by omega) (by omega) (by omega) ne
    refine ⟨g - z, by omega, by omega, ?_⟩
    change Δ k (g - (g - z)) (g - (g - z)) ≠ 0
    rwa [show g - (g - z) = z by omega]
  · intro L r j Lg j0 jr rg len ne on z jz zr zne
    have id := fwd.2 L (g - j) (g - r) (by omega) (by omega) (by omega) (by omega) ne
      (fun y y0 yg hy => by
        have h1 : L ∣ g - y := on (g - y) (by omega) (by omega) (by
          change Δ k (g - (g - y)) (g - (g - y)) ≠ 0
          rwa [show g - (g - y) = y by omega])
        have := Nat.dvd_sub Lg h1
        rwa [show g - (g - y) = y by omega] at this)
      (g - z) (by omega) (by omega) zne
    change Δ k (g - j) (g - r) * Δ k (g - z) (g - z)
      = Δ k (g - z) (g - r) * Δ k (g - j) (g - z)
    rw [id, mul_comm]
  · intro r j j0 jr rg ne
    have := min' (g - j) (g - r) (by omega) (by omega) (by omega) ne
    rw [refl j (by omega), refl r rg.le, min_comm] at this
    omega

/-- A minimal delay, read on the diagonal. -/
private theorem diag_minimal (E : Setting h H g q M d Φ B₀) (ng : n < g)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (highList H Φ) r) (delayAt (highList H Φ) j)) :
    ∀ m < M, ∀ z, 0 < z → z < g → sq E m z z ≠ sq E 0 z z →
      ∀ v < n, Function.Periodic (highList H Φ v) (z : ZMod g) := by
  intro m hm z z0 zg ne
  have := minimal ⟨m, hm⟩ z z z0 le_rfl zg (sub_ne_zero.2 ne)
  rw [Nat.sub_self, zero_add, min_self] at this
  exact (le_delayAt ng.le).1 this

/-! ## The rows -/

/-- The first cell is repeated at a cell with a predecessor, and the last at a cell with a
successor. -/
private theorem copies (E : Setting h H g q M d Φ B₀) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < M ∧ k₂ + 2 ≤ M ∧
      (∀ x y, 0 < x → x < g → 0 < y → y < g → sq E k₁ x y = sq E 0 x y) ∧
      ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E (M - 1) x y = sq E k₂ x y := by
  have g0 := E.g0
  have M2 := E.cells
  have room := E.room
  obtain ⟨L₀, R⟩ := E.rep
  obtain ⟨L₁, R'⟩ := E.turned
  obtain ⟨k₁, k₂, k0, kM, kM2, first, last⟩ := end_labels_of_repeats h.left h.span_left g0 E.span
    E.pos E.dvd (by omega) R R'
  refine ⟨k₁, k₂, k0, kM, kM2, fun x y x0 xg y0 yg => ?_, fun x y x0 xg y0 yg => ?_⟩
  · refine sq_of_labels E kM (by omega) (fun σ σ0 σg => ?_) x0 xg y0 yg
    obtain ⟨eX, eY⟩ := first σ σ0 σg
    rw [zero_mul, zero_add, eX, eY]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · refine sq_of_labels E (by omega) (by omega) (fun σ σ0 σg => ?_) x0 xg y0 yg
    obtain ⟨eX, eY⟩ := last σ σ0 σg
    rw [eX, eY]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- A changed cell has a copy with a successor. -/
private theorem inner_copy (E : Setting h H g q M d Φ B₀) {m a : ℕ} (hm : m < M) (_a0 : 0 < a)
    (_ag : a < g) :
    ∃ m', m' + 1 < M ∧ ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E m' x y = sq E m x y := by
  have M2 := E.cells
  obtain ⟨k₁, k₂, k10, k1M, k2M, first, lastc⟩ := copies E
  by_cases c : m + 1 < M
  · exact ⟨m, c, fun _ _ _ _ _ _ => rfl⟩
  obtain rfl : m = M - 1 := by omega
  exact ⟨k₂, by omega, fun x y x0 xg y0 yg => (lastc x y x0 xg y0 yg).symm⟩

/-- **The step at delay zero** at positive displacement: a changed diagonal entry is a period of
the leading list. -/
theorem zero_cell (E : Setting h H g q M d Φ B₀)
    (E' : Setting (swapped h) H g q M d (fun u z => -Φ u z) (fun i => -B₀ i))
    (odd : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) {m a : ℕ} (hm : m < M)
    (a0 : 0 < a) (ag : a < g) (change₀ : sq E m a a ≠ sq E 0 a a) :
    Function.Periodic (highList H Φ 0) (a : ZMod g) := by
  have g0 := E.g0
  have Hg : H < g := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd g0 E.chain.dvd)
  have M0 : 0 < M := by omega
  obtain ⟨k, hk, same⟩ := inner_copy E hm a0 ag
  have change : sq E k a a ≠ sq E 0 a a := by rwa [same a a a0 ag a0 ag]
  have kM : k < M := by omega
  obtain ⟨a₀, l, D, D', S, κ, α, words, ea, hκ, hα, P, P₀⟩ := forward_board E odd hk
  have αM : α < M := by omega
  have sq0 : ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E α x y = sq E 0 x y :=
    fun x y x0 xg y0 yg => sq_first E S words ea αM x0 xg y0 yg
  have simul : ∀ m < M, ∀ y, 0 < y → y < g → sq E m y y ≠ sq E 0 y y →
      highList H Φ 0 ((y : ZMod g) + H) = 0 := fun m hm y y0 yg ne =>
    (simultaneous_cells E E' hm y0 yg ne).2.2
  set F₀ := highList H Φ 0 with hF
  have Fa : F₀ a = 0 := (simultaneous_cells E E' kM a0 ag change).2.1
  have FH : F₀ H = 0 := highList_blank E le_rfl
  refine periodic_of_backward F₀ _ fun s ne => ?_
  have cast : ((s.val : ℕ) : ZMod g) = s := ZMod.natCast_zmod_val s
  have sg := ZMod.val_lt s
  set t := s.val with ht
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun c => ne ?_
    rw [← cast, c, Nat.cast_zero, zero_add, Fa]
  have far : H < a + t := by
    by_contra c
    refine ne ?_
    rw [← cast, ← Nat.cast_add, add_comm]
    exact highList_blank E (by omega)
  set x := a + t - H with hx
  have cx : (x : ZMod g) + H = s + a := by
    rw [hx, Nat.cast_sub far.le, Nat.cast_add, cast]
    ring
  have off : ¬g ∣ x := fun c => by
    refine ne ?_
    rw [← cx, (ZMod.natCast_eq_zero_iff _ _).2 c, zero_add]
    exact FH
  have rowh := row P P₀ (n := 0) (a := a) (t := t) (δ := H) (board_e _ _) a0 far (by omega)
    (by omega) t0 (by omega) (by rwa [Nat.add_zero, ← hx])
    (fun x y x0 xy yg => ⟨sq_strict E kM αM x0 xy yg, sq_strict E hk hα x0 xy yg⟩)
    (fun x y x0 xa ay yg => ⟨sq_split E kM M0 hk change x0 xa ay yg,
      sq_split E kM M0 hα change x0 xa ay yg⟩)
  simp only [zero_add, sum_range_one, Nat.sub_zero, Nat.cast_zero,
    add_zero, sub_zero] at rowh
  have e3 : ∀ j : ℕ, j * g + a + t - H = j * g + x := fun j => by omega
  have e4 : ∀ j : ℕ, j * g + a + t + 0 - H = j * g + x := fun j => by omega
  simp only [e3] at rowh
  have xg2 : x < g ∨ g < x := by
    rcases lt_trichotomy x g with c | c | c
    · exact Or.inl c
    · exact absurd (c ▸ dvd_refl g) off
    · exact Or.inr c
  have D0 : (domBoard S).ent ((κ * g + a : ℕ) : ℤ) (κ * g + a : ℕ)
      - (domBoard S).ent ((0 * g + a : ℕ) : ℤ) (0 * g + a : ℕ) = sq E k a a - sq E 0 a a := by
    rw [P.sq a a a0 ag a0 ag, P₀.sq a a a0 ag a0 ag, sq0 a a a0 ag a0 ag]
  rw [D0] at rowh
  set V := (domBoard S).ent ((κ * g + x : ℕ) : ℤ) (κ * g + x : ℕ)
      - (domBoard S).ent ((0 * g + x : ℕ) : ℤ) (0 * g + x : ℕ) with hV
  have V0 : V = 0 := by
    by_contra c
    have key : ∀ m₁ m₂ : ℕ, m₁ < M → m₂ < M → ∀ y : ℕ, 0 < y → y < g → (y : ZMod g) = x →
        sq E m₁ y y - sq E m₂ y y ≠ 0 → False := by
      intro m₁ m₂ h1 h2 y y0 yg cy c'
      refine ne ?_
      rw [← cx, ← cy]
      by_cases z : sq E m₁ y y = sq E 0 y y
      · exact simul m₂ h2 y y0 yg fun z' => c' (by rw [z, z', sub_self])
      · exact simul m₁ h1 y y0 yg z
    rcases xg2 with lo | hi
    · rw [hV, P.sq x x (by omega) lo (by omega) lo, P₀.sq x x (by omega) lo (by omega) lo] at c
      exact key k α kM αM x (by omega) lo rfl c
    have x2 : x < 2 * g := by omega
    have up : ∀ j : ℕ, j * g + x = (j + 1) * g + (x - g) := fun j => by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hV, up, up, P.sq' (x - g) (x - g) (by omega) (by omega) (by omega) (by omega),
      P₀.sq' (x - g) (x - g) (by omega) (by omega) (by omega) (by omega)] at c
    refine key _ _ hk hα (x - g) (by omega) (by omega) ?_ c
    rw [Nat.cast_sub hi.le, ZMod.natCast_self, sub_zero]
  rw [V0, mul_zero, add_zero] at rowh
  have z := (mul_eq_zero.1 rowh).resolve_right (sub_ne_zero.2 change)
  rw [sub_eq_zero] at z
  rw [add_comm s, ← cast]
  exact z.symm

/-- **`eq:delayed-row`** in the forward orientation, with the row on the class of `0` at
`n = H`. -/
theorem rows_forward (E : Setting h H g q M d Φ B₀)
    (E' : Setting (swapped h) H g q M d (fun u z => -Φ u z) (fun i => -B₀ i))
    (odd : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) {n : ℕ} (n0 : 0 < n)
    (ng : n < g)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (highList H Φ) r) (delayAt (highList H Φ) j))
    {k a t : ℕ} (hk : k + 1 < M) (a0 : 0 < a) (Ha : H < a) (nH : n + H < g) (ag : a + n < g)
    (t0 : 0 < t) (tg : t + n < g) (change : sq E k a a ≠ sq E 0 a a)
    (aP : ∀ v < n, Function.Periodic (highList H Φ v) (a : ZMod g)) :
    ((¬∀ v < n, Function.Periodic (highList H Φ v) ((t : ZMod g) + n - H)) →
      (sq E k a a - sq E 0 a a) * (highList H Φ n (t + a) - highList H Φ n t)
        + ∑ v ∈ range n, (sq E k (a + n - v) a - sq E 0 (a + n - v) a)
          * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t) = 0) ∧
    (n = H → (∀ v < n, Function.Periodic (highList H Φ v) (t : ZMod g)) →
      (t : ZMod g) + a ≠ 0 → highList H Φ n a = 0 → ∃ V : HField,
        (sq E k a a - sq E 0 a a) * (highList H Φ n (t + a) - highList H Φ n t)
          + ∑ v ∈ range n, (sq E k (a + n - v) a - sq E 0 (a + n - v) a)
            * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t)
          + highList H Φ n t * V = 0 ∧ (V ≠ 0 → highList H Φ H (t + a) = 0)) := by
  have g0 := E.g0
  have M0 : 0 < M := by omega
  have kM : k < M := by omega
  obtain ⟨a₀, l, D, D', S, κ, α, words, ea, hκ, hα, P, P₀⟩ := forward_board E odd hk
  have αM : α < M := by omega
  have sq0 : ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E α x y = sq E 0 x y :=
    fun x y x0 xg y0 yg => sq_first E S words ea αM x0 xg y0 yg
  have dmin := diag_minimal E ng minimal
  have ch0 : ∀ i, Changes (highList H Φ) n (sqChange E i) := fun i =>
    changes_of_minimal E ⟨0, M0⟩ minimal false i
  have cross := cross_cells E S words hk hα hκ (κ₀ := 0) (by rw [zero_mul, zero_add, ea]) P P₀ n0
    ng dmin
  have grow := (shifted_grow E.chain (Fp := highList H Φ) fun _ _ _ => rfl).1 n n0 ng
  have he : (domBoard S).e = H := board_e _ _
  have here : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      (domBoard S).ent ((κ * g + x : ℕ) : ℤ) (κ * g + j : ℕ)
        - (domBoard S).ent ((0 * g + x : ℕ) : ℤ) (0 * g + j : ℕ) = sqChange E ⟨k, kM⟩ x j := by
    intro x j x0 xg j0 jg
    rw [P.sq x j x0 xg j0 jg, P₀.sq x j x0 xg j0 jg, sq0 x j x0 xg j0 jg]
    rfl
  have next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      (domBoard S).ent (((κ + 1) * g + x : ℕ) : ℤ) ((κ + 1) * g + j : ℕ)
        - (domBoard S).ent (((0 + 1) * g + x : ℕ) : ℤ) ((0 + 1) * g + j : ℕ)
        = sqChange E ⟨k + 1, hk⟩ x j - sqChange E ⟨α + 1, hα⟩ x j := by
    intro x j x0 xg j0 jg
    rw [P.sq' x j x0 xg j0 jg, P₀.sq' x j x0 xg j0 jg]
    simp only [sqChange]
    ring
  have strict : ∀ x y, 0 < x → x < y → y < g →
      sq E k x y = sq E α x y ∧ sq E (k + 1) x y = sq E (α + 1) x y :=
    fun x y x0 xy yg => ⟨sq_strict E kM αM x0 xy yg, sq_strict E hk hα x0 xy yg⟩
  have hs : ∀ x y, 0 < x → x < a → a < y → y < g →
      sq E (k + 1) x y = 0 ∧ sq E (α + 1) x y = 0 :=
    fun x y x0 xa ay yg => ⟨sq_split E kM M0 hk change x0 xa ay yg,
      sq_split E kM M0 hα change x0 xa ay yg⟩
  refine ⟨fun toff => ?_, fun nh tP ta za => ?_⟩
  · have key := delayed P P₀ (fun (i : Fin M) r j => sqChange E i r j) ng grow ch0 ⟨k, kM⟩
      ⟨k + 1, hk⟩ ⟨α + 1, hα⟩ here next cross he Ha nH ag t0 tg strict hs aP toff
    exact key
  have key := delayed_diag (d := d) P P₀ (fun (i : Fin M) r j => sqChange E i r j)
    (he.trans nh.symm) n0 (nh ▸ E.chain.lt) (fun x p => highList_low E p)
    (by simpa only [Nat.cast_zero] using highList_blank E (Nat.zero_le H)) ch0 ⟨k, kM⟩ ⟨k + 1, hk⟩
    ⟨α + 1, hα⟩ here next cross a0 ag t0 tg strict hs aP tP ta za
  refine ⟨_, key, fun ne => ?_⟩
  have FH : ∀ m₁ m₂ : ℕ, m₁ < M → m₂ < M → ∀ y : ℕ, 0 < y → y < g →
      (y : ZMod g) = (t : ZMod g) + a → sq E m₁ y y - sq E m₂ y y ≠ 0 →
      highList H Φ H (t + a) = 0 := by
    intro m₁ m₂ h1 h2 y y0 yg cy c'
    rw [← cy]
    by_cases z : sq E m₁ y y = sq E 0 y y
    · exact (simultaneous_cells E E' h2 y0 yg fun z' => c' (by rw [z, z', sub_self])).1
    · exact (simultaneous_cells E E' h1 y0 yg z).1
  have ne_g : a + t ≠ g := fun c => ta (by
    rw [add_comm, ← Nat.cast_add, c, ZMod.natCast_self])
  rcases lt_or_gt_of_ne ne_g with lo | hi
  · rw [show κ * g + a + t = κ * g + (a + t) by ring,
      show 0 * g + a + t = 0 * g + (a + t) by ring,
      P.sq (a + t) (a + t) (by omega) lo (by omega) lo,
      P₀.sq (a + t) (a + t) (by omega) lo (by omega) lo] at ne
    exact FH k α kM αM (a + t) (by omega) lo (by rw [Nat.cast_add, add_comm]) ne
  have up : ∀ j : ℕ, j * g + a + t = (j + 1) * g + (a + t - g) := fun j => by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [up, up, P.sq' (a + t - g) (a + t - g) (by omega) (by omega) (by omega) (by omega),
    P₀.sq' (a + t - g) (a + t - g) (by omega) (by omega) (by omega) (by omega)] at ne
  exact FH (k + 1) (α + 1) hk hα (a + t - g) (by omega) (by omega)
    (by rw [Nat.cast_sub hi.le, ZMod.natCast_self, sub_zero, Nat.cast_add, add_comm]) ne
/-- **`eq:delayed-row`** in the turned orientation, for the change of a cell from the last cell,
at a phase where some two cells differ, with the row on the class of `0` at `n = H`. -/
theorem rows_turned (E : Setting h H g q M d Φ B₀)
    (odd : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) {n : ℕ} (n0 : 0 < n)
    (ng : n < g)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (highList H Φ) r) (delayAt (highList H Φ) j))
    (k last : Fin M) (hlast : last.val = M - 1) (k0 : 0 < k.val) {a t : ℕ} (a0 : 0 < a)
    (Ha : H < a) (nH : n + H < g) (ag : a + n < g) {m₁ : ℕ} (hm₁ : m₁ < M)
    (witness : sq E m₁ (g - a) (g - a) ≠ sq E 0 (g - a) (g - a)) (t0 : 0 < t)
    (tg : t + n < g) (aP : ∀ v < n, Function.Periodic (highList H Φ v) (a : ZMod g)) :
    let T : Fin M → ℕ → ℕ → HField :=
      oriented g (fun (i : Fin M) r j => sq E i r j - sq E last r j) true
    ((¬∀ v < n, Function.Periodic (highList H Φ v) ((t : ZMod g) + n - H)) →
      T k a a * (highList H Φ n (t + a) - highList H Φ n t)
        + ∑ v ∈ range n, T k (a + n - v) a
          * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t) = 0) ∧
    (n = H → (∀ v < n, Function.Periodic (highList H Φ v) (t : ZMod g)) →
      (t : ZMod g) + a ≠ 0 → highList H Φ n a = 0 → ∃ c < M, ∃ c₀ < M, ∃ y : ℕ,
        0 < y ∧ y < g ∧ (y : ZMod g) = -((t : ZMod g) + a) ∧
        T k a a * (highList H Φ n (t + a) - highList H Φ n t)
          + ∑ v ∈ range n, T k (a + n - v) a
            * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t)
          + highList H Φ n t * (sq E c y y - sq E c₀ y y) = 0) := by
  intro T
  set Δ : Fin M → ℕ → ℕ → HField := fun i r j => sq E i r j - sq E last r j with hΔ
  have g0 := E.g0
  have kM := k.isLt
  have M0 : 0 < M := by omega
  obtain ⟨p, hp⟩ : ∃ p, k.val = p + 1 := ⟨k.val - 1, by omega⟩
  have hp1 : p + 1 < M := by omega
  obtain ⟨a₀, l, D, D', S, κ, α, words, ea, hκ, -, P, -⟩ := forward_board E odd hp1
  obtain ⟨lam, hlam⟩ := S.dvd_span
  have two := S.two
  have fit := S.fit
  have lam2 : 2 ≤ lam := by
    by_contra c
    have : g * lam ≤ g * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, lam = κ₁ + 2 := ⟨lam - 2, by omega⟩
  have el : l = κ₁ * g + 2 * g := by rw [hlam, hκ₁]; ring
  set β := α + κ₁ + 1 with hβ
  have eβ : β * g + g = a₀ + l := by
    rw [hβ, el, ← ea]
    ring
  have βM : β < M := by
    have h1 : (β + 1) * g ≤ M * g := by
      rw [← E.span, Nat.succ_mul, eβ]
      exact fit
    have := le_of_mul_le_mul_right h1 g0
    omega
  set γ := α + κ₁ with hγ
  have γβ : β = γ + 1 := rfl
  have γM : γ + 1 < M := γβ ▸ βM
  have hγ' : κ₁ * g + a₀ = γ * g := by rw [hγ, ← ea]; ring
  have Q : HighFacts g (highList H Φ) (domBoard S) κ₁ (sq E γ) (sq E (γ + 1)) :=
    highFacts E γM S words hγ' (by omega) (fun a' l' It lt gl c => by omega) odd
  have sqβ : ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E (γ + 1) x y = sq E (M - 1) x y :=
    fun x y x0 xg y0 yg => sq_last E S words eβ βM x0 xg y0 yg
  have hγl : ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E (γ + 1) x y = sq E last x y :=
    fun x y x0 xg y0 yg => by rw [hlast]; exact sqβ x y x0 xg y0 yg
  set B := domBoard S with hB
  set Bt := S.pair.rot.board H (Placements.reach_rot S.lists.reach) with hBt
  have hderiv : ∀ a b a' b' k, Bt.X a b = Bt.X a' b' → Bt.deriv a b k = Bt.deriv a' b' k :=
    fun a b a' b' k hX => S.pair.rot.board_deriv_congr (Placements.reach_rot S.lists.reach)
      (show SkewExistenceAyb.ent S.pair.rot.xM a b = SkewExistenceAyb.ent S.pair.rot.xM a' b'
        from hX)
  have fitκ : κ * g + 2 * g ≤ l := P.fit
  have mm : (κ + 1) * g = κ * g + g := by ring
  have lm : κ + 2 ≤ lam := by
    have h1 : (κ + 2) * g ≤ lam * g := by
      rw [mul_comm lam, ← hlam, add_mul]
      exact fitκ
    exact le_of_mul_le_mul_right h1 g0
  set m' := lam - 2 - κ with hm'
  have Bl : B.l = l := Placements.board_l _ _
  have ee : Bt.e = B.e := (Placements.board_e _ _).trans (Placements.board_e _ _).symm
  have el' : Bt.l = B.l := (Placements.board_l _ _).trans (Placements.board_l _ _).symm
  have place : m' * g + κ * g + 2 * g = B.l := by
    rw [Bl]
    rw [hlam, ← add_mul, ← add_mul, mul_comm g]
    congr 1
    omega
  have Tf := P.turned (Bt := Bt) (m' := m') place ee el' (fun x j => ent_board_rot (h := S.pair)
    (hreach := S.lists.reach) x j)
    (board_arm_rot S.pair S.lists.reach) hderiv
  have place₀ : 0 * g + κ₁ * g + 2 * g = B.l := by
    rw [Bl, zero_mul, zero_add, el]
  have T₀ := Q.turned (Bt := Bt) (m' := 0) place₀ ee el' (fun x j => ent_board_rot (h := S.pair)
    (hreach := S.lists.reach) x j)
    (board_arm_rot S.pair S.lists.reach) hderiv
  have dmin := diag_minimal E ng minimal
  have per : ∀ (v : ℕ) (x : ZMod g), Function.Periodic (fun s => -highList H Φ v s) x
      ↔ Function.Periodic (highList H Φ v) x := fun v x =>
    ⟨fun p s => neg_injective (p s), fun p s => by simp only [p s]⟩
  have dA : delayAt (fun v s => -highList H Φ v s) = delayAt (highList H Φ) := by
    funext x
    have le : ∀ F : ℕ → ZMod g → HField, delayAt F x ≤ g := fun F => by
      classical
      unfold delayAt
      split_ifs with c
      · exact (Nat.find_spec c).1.le
      · exact le_rfl
    refine le_antisymm ?_ ?_
    · exact (le_delayAt (le _)).2 fun v hv =>
        (per v x).1 ((le_delayAt (le _)).1 le_rfl v hv)
    · exact (le_delayAt (le _)).2 fun v hv =>
        (per v x).2 ((le_delayAt (le _)).1 le_rfl v hv)
  have ch : ∀ i, Changes (fun v s => -highList H Φ v s) n (oriented g Δ true i) := by
    intro i
    have c : Changes (highList H Φ) n (oriented g Δ true i) :=
      changes_of_minimal E last minimal true i
    exact ⟨c.block, c.one, fun r j j0 jr rg ne => by rw [dA]; exact c.minimal r j j0 jr rg ne⟩
  have cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      Bt.ent ((m' * g + I : ℕ) : ℤ) (m' * g + J : ℕ)
        = Bt.ent ((0 * g + I : ℕ) : ℤ) (0 * g + J : ℕ) := by
    intro I J J0 Jg gI I2 len
    have key := cross_cells E S words hp1 γM hκ hγ' P Q n0 ng dmin (2 * g - J) (2 * g - I)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have back : ∀ (m m₂ : ℕ), m * g + m₂ * g + 2 * g = l →
        Bt.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
          = B.ent ((m₂ * g + (2 * g - J) : ℕ) : ℤ) (m₂ * g + (2 * g - I) : ℕ) := by
      intro m m₂ e
      have rot := ent_board_rot (h := S.pair) (hreach := S.lists.reach)
        ((m * g + I : ℕ) : ℤ) ((m * g + J : ℕ) : ℤ)
      have e1 : (l : ℤ) - ((m * g + J : ℕ) : ℤ) = ((m₂ * g + (2 * g - J) : ℕ) : ℤ) := by omega
      have e2 : (l : ℤ) - ((m * g + I : ℕ) : ℤ) = ((m₂ * g + (2 * g - I) : ℕ) : ℤ) := by omega
      rw [e1, e2] at rot
      exact rot
    rw [back m' κ place, back 0 κ₁ place₀]
    exact key
  have grow : ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (fun s => -highList H Φ v s) x) → n < x.val :=
    fun x x0 p => (shifted_grow E.chain (Fp := highList H Φ) fun _ _ _ => rfl).1 n n0 ng x x0
      fun v vn => (per v x).1 (p v vn)
  have here : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      Bt.ent ((m' * g + x : ℕ) : ℤ) (m' * g + j : ℕ)
        - Bt.ent ((0 * g + x : ℕ) : ℤ) (0 * g + j : ℕ) = oriented g Δ true k x j := by
    intro x j x0 xg j0 jg
    rw [Tf.sq x j x0 xg j0 jg, T₀.sq x j x0 xg j0 jg]
    change sq E (p + 1) (g - j) (g - x) - sq E (γ + 1) (g - j) (g - x)
      = sq E k (g - j) (g - x) - sq E last (g - j) (g - x)
    rw [← hp, hγl (g - j) (g - x) (by omega) (by omega) (by omega) (by omega)]
  have next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      Bt.ent (((m' + 1) * g + x : ℕ) : ℤ) ((m' + 1) * g + j : ℕ)
        - Bt.ent (((0 + 1) * g + x : ℕ) : ℤ) ((0 + 1) * g + j : ℕ)
        = oriented g Δ true ⟨p, by omega⟩ x j - oriented g Δ true ⟨γ, by omega⟩ x j := by
    intro x j x0 xg j0 jg
    rw [Tf.sq' x j x0 xg j0 jg, T₀.sq' x j x0 xg j0 jg]
    change sq E p (g - j) (g - x) - sq E γ (g - j) (g - x)
      = (sq E p (g - j) (g - x) - sq E last (g - j) (g - x))
        - (sq E γ (g - j) (g - x) - sq E last (g - j) (g - x))
    ring
  have strict : ∀ x y, 0 < x → x < y → y < g →
      sq E (p + 1) (g - y) (g - x) = sq E (γ + 1) (g - y) (g - x)
        ∧ sq E p (g - y) (g - x) = sq E γ (g - y) (g - x) := fun x y x0 xy yg =>
    ⟨sq_strict E (by omega) γM (by omega) (by omega) (by omega),
      sq_strict E (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have hs : ∀ x y, 0 < x → x < a → a < y → y < g →
      sq E p (g - y) (g - x) = 0 ∧ sq E γ (g - y) (g - x) = 0 := fun x y x0 xa ay yg =>
    ⟨sq_split E hm₁ M0 (by omega) witness (by omega) (by omega) (by omega) (by omega),
      sq_split E hm₁ M0 (by omega) witness (by omega) (by omega) (by omega) (by omega)⟩
  have aPt : ∀ v < n, Function.Periodic (fun s => -highList H Φ v s) (a : ZMod g) :=
    fun v vn => (per v _).2 (aP v vn)
  have neg : ∀ X : HField, oriented g Δ true k a a
        * (-highList H Φ n (t + a) - -highList H Φ n t)
      + ∑ v ∈ range n, oriented g Δ true k (a + n - v) a
        * (-highList H Φ v (t + (n - v : ℕ)) - -highList H Φ v t)
      + -highList H Φ n t * X
      = -(oriented g Δ true k a a * (highList H Φ n (t + a) - highList H Φ n t)
        + ∑ v ∈ range n, oriented g Δ true k (a + n - v) a
          * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t)
        + highList H Φ n t * X) := by
    intro X
    rw [neg_add, neg_add, ← sum_neg_distrib]
    congr 1
    · congr 1
      · ring
      · exact sum_congr rfl fun v _ => by ring
    · ring
  have Be : Bt.e = H := Placements.board_e _ _
  refine ⟨fun toff => ?_, fun nh tP ta za => ?_⟩
  · have res := delayed (Fp := fun v s => -highList H Φ v s) Tf T₀
      (fun i r j => oriented g Δ true i r j) ng grow ch k ⟨p, by omega⟩ ⟨γ, by omega⟩ here next
      cross Be Ha nH ag t0 tg strict hs aPt
      (fun c => toff fun v vn => (per v _).1 (c v vn))
    have z := neg 0
    simp only [mul_zero, add_zero] at z
    rw [z] at res
    exact neg_eq_zero.1 res
  have low : ∀ x : ZMod g, Function.Periodic (fun s => -highList H Φ 0 s) x → d ∣ x.val :=
    fun x p => highList_low E ((per 0 x).1 p)
  have blank : -highList H Φ 0 0 = 0 := by
    rw [neg_eq_zero]
    simpa only [Nat.cast_zero] using highList_blank E (Nat.zero_le H)
  have res := delayed_diag (d := d) (Fp := fun v s => -highList H Φ v s) Tf T₀
    (fun i r j => oriented g Δ true i r j) (Be.trans nh.symm) n0 (nh ▸ E.chain.lt) low blank ch k
    ⟨p, by omega⟩ ⟨γ, by omega⟩ here next cross a0 ag t0 tg strict hs aPt
    (fun v vn => (per v _).2 (tP v vn)) ta (by simp only [za, neg_zero])
  rw [neg, neg_eq_zero] at res
  have ne_g : a + t ≠ g := fun c => ta (by
    rw [add_comm, ← Nat.cast_add, c, ZMod.natCast_self])
  rcases lt_or_gt_of_ne ne_g with lo | hi
  · rw [show m' * g + a + t = m' * g + (a + t) by ring,
      show 0 * g + a + t = 0 * g + (a + t) by ring,
      Tf.sq (a + t) (a + t) (by omega) lo (by omega) lo,
      T₀.sq (a + t) (a + t) (by omega) lo (by omega) lo] at res
    refine ⟨p + 1, hp1, γ + 1, γM, g - (a + t), by omega, by omega, ?_, res⟩
    rw [Nat.cast_sub lo.le, ZMod.natCast_self, zero_sub, Nat.cast_add, add_comm]
  have up : ∀ j : ℕ, j * g + a + t = (j + 1) * g + (a + t - g) := fun j => by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [up, up, Tf.sq' (a + t - g) (a + t - g) (by omega) (by omega) (by omega) (by omega),
    T₀.sq' (a + t - g) (a + t - g) (by omega) (by omega) (by omega) (by omega)] at res
  refine ⟨p, by omega, γ, by omega, g - (a + t - g), by omega, by omega, ?_, res⟩
  rw [Nat.cast_sub (by omega), Nat.cast_sub hi.le, ZMod.natCast_self, zero_sub, sub_zero,
    Nat.cast_add, add_comm]

/-! ## The delay argument -/

/-- **All cell squares are equal** (`subsec:empty-colors`), items of any width, at any
displacement. -/
theorem sq_stationary (E : Setting h H g q M d Φ B₀)
    (E' : Setting (swapped h) H g q M d (fun u z => -Φ u z) (fun i => -B₀ i))
    (odd : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) {k x y : ℕ} (hk : k < M)
    (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : sq E k x y = sq E 0 x y := by
  have g0 := E.g0
  have Hg : H < g := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd g0 E.chain.dvd)
  have M2 := E.cells
  have M0 : 0 < M := by omega
  obtain ⟨k₁, k₂, k10, k1M, k2M, first, lastc⟩ := copies E
  have G := shifted_grow E.chain (Fp := highList H Φ) fun _ _ _ => rfl
  have skewF : ∀ v < g, ∀ s : ZMod g, highList H Φ v (H - v - s) = -highList H Φ v s := by
    intro v vg s
    change Φ v ((H : ZMod g) - v - s + v - H) = -Φ v (s + v - H)
    have := odd v vg (s + v - H)
    rwa [show (v : ZMod g) - H - (s + v - H) = -s by ring,
      show -s = (H : ZMod g) - v - s + v - H by ring] at this
  have FHodd : ∀ s : ZMod g, highList H Φ H (-s) = -highList H Φ H s := fun s => by
    have := skewF H Hg s
    rwa [sub_self, zero_sub] at this
  have FH0 : highList H Φ H 0 = 0 := by
    have o := FHodd 0
    rw [neg_zero] at o
    exact CharZero.eq_neg_self_iff.1 o
  -- a changed diagonal entry is a zero of the diagonal list, on either side of the grid
  have zeroH : ∀ c < M, ∀ c₀ < M, ∀ y : ℕ, 0 < y → y < g → sq E c y y - sq E c₀ y y ≠ 0 →
      highList H Φ H y = 0 := by
    intro c hc c₀ hc₀ y y0 yg ne
    by_cases z : sq E c y y = sq E 0 y y
    · exact (simultaneous_cells E E' hc₀ y0 yg fun z' => ne (by rw [z, z', sub_self])).1
    · exact (simultaneous_cells E E' hc y0 yg z).1
  have diag : ∀ (m : Fin M) a, 0 < a → a < g → sqChange E m a a = 0 := by
    have min0 : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
        0 ≤ r - j + min (delayAt (highList H Φ) r) (delayAt (highList H Φ) j) :=
      fun _ _ _ _ _ _ _ => Nat.zero_le _
    refine delay_of_classStep (highList H Φ) (sqChange E) G.1 G.2
      (fun m => (changes_of_minimal E ⟨0, M0⟩ min0 false m).block)
      (fun m L r j Lg j0 jr rg len ne on =>
        (changes_of_minimal E ⟨0, M0⟩ min0 false m).one L r j Lg j0 jr rg len ne on)
      (fun o m n n0 ng minimal a a0 ag change aP => ?_) (fun m a a0 ag ne => ?_)
    swap
    · exact zero_cell E E' odd m.isLt a0 ag (sub_ne_zero.1 ne)
    -- the class step
    set P : AddSubgroup (ZMod g) :=
      { carrier := {x | ∀ v < n, Function.Periodic (highList H Φ v) x}
        zero_mem' := fun v _ t => by rw [add_zero]
        add_mem' := fun h h' v hv => (h v hv).add_period (h' v hv)
        neg_mem' := fun h v hv => (h v hv).neg } with hPdef
    have gr : ∀ x ∈ P, x ≠ 0 → n < x.val := fun x hx x0 => G.1 n n0 ng x x0 hx
    have aPm : (a : ZMod g) ∈ P := aP
    have aval : (a : ZMod g).val = a := ZMod.val_natCast_of_lt (by omega)
    have da : d ∣ a := by
      have := highList_low E (aP 0 n0)
      rwa [aval] at this
    have Ha : H < a := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd a0 da)
    have a_ne : (a : ZMod g) ≠ 0 := fun e => by
      rw [e, ZMod.val_zero] at aval
      omega
    have na : n < a := aval ▸ gr _ aPm a_ne
    have nH : n + H < g := by omega
    set c : ℕ → HField := fun u => oriented g (sqChange E) o m (a + u) a with hc
    have chm := changes_of_minimal E ⟨0, M0⟩ minimal o m
    have e : ∀ v < n, a + n - v = a + (n - v) := fun v hv => by omega
    have cd : ∀ v, 0 < v → v < n → c (n - v) ≠ 0 → d ∣ n - v := by
      intro v v0 vn ne
      have mn := Changes.minimal (by exact chm) (a + (n - v)) a a0 (by omega) (by omega) ne
      have w : 1 ≤ delayAt (highList H Φ) ((a + (n - v) : ℕ) : ZMod g) := by omega
      have p := (le_delayAt (by omega : 1 ≤ g)).1 w 0 Nat.one_pos
      have p' := p.sub_period (aP 0 n0)
      rw [show ((a + (n - v) : ℕ) : ZMod g) - a = ((n - v : ℕ) : ZMod g) by
        rw [Nat.cast_add, add_sub_cancel_left]] at p'
      have := highList_low E p'
      rwa [ZMod.val_natCast_of_lt (by omega : n - v < g)] at this
    have conv : ∀ t : ZMod g, (∑ v ∈ range n, c (n - v)
          * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t))
        = ∑ v ∈ range n, oriented g (sqChange E) o m (a + n - v) a
          * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t) := fun t =>
      sum_congr rfl fun v hv => by rw [e v (mem_range.1 hv)]
    -- the two rows, and the value of the diagonal list at `a`
    have rows : ∀ t : ℕ, 0 < t → t + n < g →
        ((¬∀ v < n, Function.Periodic (highList H Φ v) ((t : ZMod g) + n - H)) →
          c 0 * (highList H Φ n (t + a) - highList H Φ n t)
            + ∑ v ∈ range n, c (n - v)
              * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t) = 0) ∧
        (n = H → (∀ v < n, Function.Periodic (highList H Φ v) (t : ZMod g)) →
          (t : ZMod g) + a ≠ 0 → highList H Φ n a = 0 → ∃ V : HField,
            c 0 * (highList H Φ n (t + a) - highList H Φ n t)
              + ∑ v ∈ range n, c (n - v)
                * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t)
              + highList H Φ n t * V = 0 ∧ (V ≠ 0 → highList H Φ H (t + a) = 0)) := by
      intro t t0 tg
      simp only [conv, show c 0 = oriented g (sqChange E) o m a a from rfl]
      cases o
      · obtain ⟨m', hm', same⟩ := inner_copy E m.isLt a0 (by omega : a < g)
        have ch' : sq E m' a a ≠ sq E 0 a a := by
          rw [same a a a0 (by omega) a0 (by omega)]
          exact sub_ne_zero.1 change
        have R := rows_forward E E' odd n0 ng minimal hm' a0 Ha nH ag t0 tg ch' aP
        have eq : ∀ r, 0 < r → r < g → sq E m' r a - sq E 0 r a
            = oriented g (sqChange E) false m r a := fun r r0 rg => by
          rw [same r a r0 rg a0 (by omega)]
          rfl
        rw [eq a a0 (by omega), sum_congr rfl fun v hv => by
          have := mem_range.1 hv
          rw [eq (a + n - v) (by omega) (by omega)]] at R
        exact R
      · have witness : sq E m (g - a) (g - a) ≠ sq E 0 (g - a) (g - a) := sub_ne_zero.1 change
        have m0 : 0 < m.val := by
          refine Nat.pos_of_ne_zero fun z => witness ?_
          rw [z]
        set last : Fin M := ⟨M - 1, by omega⟩ with hlast
        have one := rows_turned E odd n0 ng minimal m last rfl m0 a0 Ha nH ag m.isLt witness t0
          tg aP
        have two := rows_turned E odd n0 ng minimal ⟨k₁, k1M⟩ last rfl k10 a0 Ha nH ag m.isLt
          witness t0 tg aP
        have split : ∀ r, 0 < r → r < g → oriented g (sqChange E) true m r a
            = oriented g (fun (i : Fin M) r j => sq E i r j - sq E last r j) true m r a
              - oriented g (fun (i : Fin M) r j => sq E i r j - sq E last r j) true
                  ⟨k₁, k1M⟩ r a := by
          intro r r0 rg
          change sq E m (g - a) (g - r) - sq E 0 (g - a) (g - r)
            = (sq E m (g - a) (g - r) - sq E last (g - a) (g - r))
              - (sq E k₁ (g - a) (g - r) - sq E last (g - a) (g - r))
          rw [first (g - a) (g - r) (by omega) (by omega) (by omega) (by omega)]
          ring
        rw [split a a0 (by omega), sum_congr rfl fun v hv => by
          have := mem_range.1 hv
          rw [split (a + n - v) (by omega) (by omega), sub_mul], sum_sub_distrib, sub_mul]
        refine ⟨fun toff => ?_, fun nh tP ta za => ?_⟩
        · linear_combination one.1 toff - two.1 toff
        obtain ⟨c₁, h1, c₂, h2, y, y0, yg, cy, r1⟩ := one.2 nh tP ta za
        obtain ⟨c₃, h3, c₄, h4, z, z0, zg, cz, r2⟩ := two.2 nh tP ta za
        have zy : z = y := by
          have := congrArg ZMod.val (cz.trans cy.symm)
          rwa [ZMod.val_natCast_of_lt zg, ZMod.val_natCast_of_lt yg] at this
        rw [zy] at r2
        refine ⟨(sq E c₁ y y - sq E c₂ y y) - (sq E c₃ y y - sq E c₄ y y), ?_, fun ne => ?_⟩
        · linear_combination r1 - r2
        have Fy : highList H Φ H y = 0 := by
          by_cases z1 : sq E c₁ y y - sq E c₂ y y = 0
          · exact zeroH c₃ h3 c₄ h4 y y0 yg fun z2 => ne (by rw [z1, z2, sub_self])
          · exact zeroH c₁ h1 c₂ h2 y y0 yg z1
        rw [cy, FHodd, neg_eq_zero] at Fy
        exact Fy
    have Fa : n = H → highList H Φ n a = 0 := fun nh => by
      rw [nh]
      cases o
      · exact (simultaneous_cells E E' m.isLt a0 (by omega) (sub_ne_zero.1 change)).1
      · have z := (simultaneous_cells E E' m.isLt (a := g - a) (by omega) (by omega)
          (sub_ne_zero.1 change)).1
        rwa [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, FHodd, neg_eq_zero] at z
    have tlt : ∀ t : ℕ, 0 < t → t < g → (t : ZMod g) ∈ P → t + n < g := fun t t0 tg tP => by
      have tne : (t : ZMod g) ≠ 0 := fun z => by
        have := ZMod.val_natCast_of_lt tg
        rw [z, ZMod.val_zero] at this
        omega
      have h2 := gr _ (P.neg_mem tP) (neg_ne_zero.2 tne)
      have : NeZero (t : ZMod g) := ⟨tne⟩
      rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt tg] at h2
      omega
    set Ex : ℕ → HField → Prop := fun t V =>
      c 0 * (highList H Φ n (t + a) - highList H Φ n t)
        + ∑ v ∈ range n, c (n - v) * (highList H Φ v (t + (n - v : ℕ)) - highList H Φ v t)
        + highList H Φ n t * V = 0 ∧ (V ≠ 0 → highList H Φ H (t + a) = 0) with hEx
    classical
    set Dt : ℕ → HField := fun t => if w : ∃ V, Ex t V then Classical.choose w else 0 with hDt
    have out := periodic_of_shifted_row (highList H Φ) (δ := H) skewF n0 ng P (fun _ => Iff.rfl)
      gr E.chain.dvd E.chain.lt (fun x hx => highList_low E (hx 0 n0)) (highList_lead E)
      (fun j jH => highList_blank E jH) a0 (by omega) aPm c change cd
      (fun t t0 tg toff => (rows t t0 tg).1 toff) Dt
      (fun nh t t0 tg tP ta => by
        have tn := tlt t t0 tg tP
        have w : ∃ V, Ex t V := (rows t t0 tn).2 nh tP ta (Fa nh)
        simp only [hDt, dite_eq_left w]
        exact (Classical.choose_spec w).1)
      (fun nh t ne => by
        simp only [hDt] at ne
        split_ifs at ne with w
        · rw [nh]
          exact (Classical.choose_spec w).2 ne
        · exact absurd rfl ne)
      (fun nh => ⟨nh ▸ FH0, Fa nh⟩)
    refine ⟨out.1, fun t => ?_⟩
    rw [← conv]
    exact out.2 t
  by_contra ne
  rcases lt_or_ge x y with lt | ge
  · exact ne (sq_strict E hk M0 x0 lt yg)
  obtain ⟨z, z1, z2, zne⟩ := sq_block E hk y0 ge xg ne
  exact zne (sub_eq_zero.1 (diag ⟨k, hk⟩ z (by omega) (by omega)))

/-- **The private labels of every cell are those of the first.** -/
theorem stationary_labels (E : Setting h H g q M d Φ B₀)
    (E' : Setting (swapped h) H g q M d (fun u z => -Φ u z) (fun i => -B₀ i))
    (odd : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) {k σ : ℕ} (hk : k < M)
    (σ0 : 0 < σ) (σg : σ < g) :
    wordX A (k * g + σ) = wordX A σ ∧ wordY A (k * g + σ) = wordY A σ := by
  have g0 := E.g0
  have M2 := E.cells
  have M0 : 0 < M := by omega
  set W := win E hk
  set W₀ := win E M0
  have lab := labels_of_sq E hk M0 (c := g - 1) (by omega) W W₀ W.w.right W₀.w.right
    (fun x y x0 xy yc => sq_stationary E E' odd hk x0 (by omega) (by omega) (by omega))
    σ σ0 (by omega)
  rw [zero_mul, zero_add] at lab
  have bit : ∀ {a b : ℤ}, (a = 1 ↔ b = 1) → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a = b := by
    omega
  have two := E.two_le
  have kg := E.cell_le hk
  refine ⟨bit lab.1 ?_ ?_, bit lab.2 ?_ ?_⟩
  exacts [(wordX_wordY_binary h.left _).1, (wordX_wordY_binary h.left _).1,
    (wordX_wordY_binary h.left _).2, (wordX_wordY_binary h.left _).2]

/-- **Stationary private labels** (`subsec:empty-colors`), items of any width. -/
theorem stationaryPrivate (E : Setting h H g q M d Φ B₀)
    (E' : Setting (swapped h) H g q M d (fun u z => -Φ u z) (fun i => -B₀ i))
    (odd : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) : StationaryPrivate A g := by
  intro ℓ a k a0 ag le
  have g0 := E.g0
  rw [h.span_left, E.span] at le
  have kM : k < M := lt_of_mul_lt_mul_right (show k * g < M * g by omega) (Nat.zero_le g)
  obtain ⟨eX, eY⟩ := stationary_labels E E' odd kM a0 ag
  cases ℓ
  exacts [eX, eY]

end SkewExistenceAyb.WideHigh
