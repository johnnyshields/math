/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Column
import SkewExistenceAyb.Wide.Diagonal

/-!
# `eq:hole-force` and `eq:delayed-row` for cells in a domain

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, at `H = 0`, for two pairs of
adjacent cells of one domain.

* `sq_block`: block triangularity of the change of a cell square.
* `labels_of_sq`: cells with the same square up to a cut carry the same labels up to it.
* `exists_cut`: up to the first changing phase the squares agree and every cell is cut.
* `cross_cells`: `eq:hole-force` across a grid site, at a minimal delay.
* `sq_split`: the strict entries through a changing phase vanish.
* `pair_delayed_cells`: `eq:delayed-row`.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d n : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- A nonzero lower change of a cell square needs a diagonal change between its indices. -/
theorem sq_block (E : Setting h 0 g q M d Φ B₀) {k x j : ℕ} (hk : k < M) (j0 : 0 < j)
    (jx : j ≤ x) (xg : x < g) (ne : sq E k x j ≠ sq E 0 x j) :
    ∃ y, j ≤ y ∧ y ≤ x ∧ sq E k y y ≠ sq E 0 y y := by
  have M0 : 0 < M := by omega
  set W := win E hk
  set W₀ := win E M0
  have common : CommonUnits W.hE W₀.hE (g - 1) :=
    ⟨fun m hm => (W.units.left m hm).trans (W₀.units.left m hm).symm,
      fun m hm => (W.units.right m hm).trans (W₀.units.right m hm).symm⟩
  have val : ∀ i j : Fin (g - 1), (wK W.w - wK W₀.w) i j
      = sq E k (i.val + 1) (j.val + 1) - sq E 0 (i.val + 1) (j.val + 1) := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    rw [← sq_of_win E hk W (by omega) (by omega) (by omega) (by omega),
      ← sq_of_win E M0 W₀ (by omega) (by omega) (by omega) (by omega)]
    unfold CellWin.sq
    rw [show W.s + (i.val + 1) = W.s + 1 + i.val by omega,
      show W.s + (j.val + 1) = W.s + 1 + j.val by omega,
      show W₀.s + (i.val + 1) = W₀.s + 1 + i.val by omega,
      show W₀.s + (j.val + 1) = W₀.s + 1 + j.val by omega]
    rfl
  have strict : ∀ r j, 0 < r → r < j → j < g → sq E k r j - sq E 0 r j = 0 :=
    fun r j r0 rj jg => sub_eq_zero.2 (sq_strict E hk M0 r0 rj jg)
  obtain ⟨y, y1, y2, yne⟩ := (block_of_windows W.w W₀.w common
    (fun a b => sq E k a b - sq E 0 a b) val strict).1 x j j0 jx xg (sub_ne_zero.2 ne)
  exact ⟨y, y1, y2, sub_ne_zero.1 yne⟩

/-- Cells whose squares agree up to a cut of both carry the same labels up to it. -/
theorem labels_of_sq (E : Setting h 0 g q M d Φ B₀) {k k' c : ℕ} (hk : k < M) (hk' : k' < M)
    (cg : c < g) (W : CellWin h g k) (W' : CellWin h g k')
    (cut : Sep W.hE W.hL (W.s + c)) (cut' : Sep W'.hE W'.hL (W'.s + c))
    (same : ∀ x y, 0 < x → x ≤ y → y ≤ c → sq E k x y = sq E k' x y) :
    ∀ σ, 0 < σ → σ ≤ c → (wordX A (k * g + σ) = 1 ↔ wordX A (k' * g + σ) = 1) ∧
      (wordY A (k * g + σ) = 1 ↔ wordY A (k' * g + σ) = 1) := by
  intro σ σ0 σc
  have w : Window W.hE W.hL W.s c := ⟨by have := W.w.le; omega, W.w.left, cut⟩
  have w' : Window W'.hE W'.hL W'.s c := ⟨by have := W'.w.le; omega, W'.w.left, cut'⟩
  have v : ∀ {k : ℕ} (hk : k < M) (W : CellWin h g k) (w : Window W.hE W.hL W.s c)
      (i j : Fin c), wK w i j = sq E k (i.val + 1) (j.val + 1) := by
    intro k hk W w i j
    have hi := i.isLt
    have hj := j.isLt
    rw [← sq_of_win E hk W (by omega) (by omega) (by omega) (by omega)]
    unfold CellWin.sq
    rw [show W.s + (i.val + 1) = W.s + 1 + i.val by omega,
      show W.s + (j.val + 1) = W.s + 1 + j.val by omega]
    rfl
  obtain ⟨mS, mP⟩ := masks_of_visible w w' fun i j ij => by
    have hj := j.isLt
    have := Fin.le_def.1 ij
    rw [v hk W w, v hk' W' w']
    exact same _ _ (by omega) (by omega) (by omega)
  set i : Fin c := ⟨σ - 1, by omega⟩ with hi
  have mem : ∀ {k : ℕ} (W : CellWin h g k) (w : Window W.hE W.hL W.s c),
      (i ∈ Slab.wS w ↔ wordY A (k * g + σ) = 1) ∧
      (i ∈ Slab.wP w ↔ wordX A (k * g + σ) = 1) := by
    intro k W w
    obtain ⟨lt, wx, wy⟩ := W.words σ σ0 (by omega)
    have p : (pos w i).val = W.s + σ := by
      rw [pos_val]
      change W.s + 1 + (σ - 1) = _
      omega
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, p, wy, W.hL]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, p, wx, W.hL]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  have m := mem W w
  have m' := mem W' w'
  exact ⟨by rw [← m.2, ← m'.2, mP], by rw [← m.1, ← m'.1, mS]⟩

/-- **Up to the first changing phase** above `r`: the diagonal entries do not change, and every
cell is cut there. -/
theorem exists_cut (E : Setting h 0 g q M d Φ B₀) {r : ℕ} (rn : r ≤ n) (ng : n < g)
    (away : ∀ k < M, ∀ z, 0 < z → z < g → sq E k z z ≠ sq E 0 z z → n < z ∧ z + n < g) :
    ∃ c, r ≤ c ∧ c < g ∧ (∀ k < M, ∀ z, 0 < z → z ≤ c → sq E k z z = sq E 0 z z) ∧
      ∀ k < M, ∀ W : CellWin h g k, Sep W.hE W.hL (W.s + c) := by
  classical
  have M0 : 0 < M := by have := E.cells; omega
  set P : ℕ → Prop := fun x => r < x ∧ x < g ∧ ∃ k < M, sq E k x x ≠ sq E 0 x x with hP
  by_cases ex : ∃ x, P x
  · obtain ⟨h1, h2, k', hk', ne⟩ := Nat.find_spec ex
    set a := Nat.find ex with ha
    refine ⟨a - 1, by omega, by omega, fun k hk z z0 zc => ?_, fun k hk W => ?_⟩
    · by_contra c
      have := away k hk z z0 (by omega) c
      exact Nat.find_min ex (show z < a by omega) ⟨by omega, by omega, k, hk, c⟩
    · exact (Wide.sep_of_change E (by omega) h2 hk' M0 hk ne W).2
  · refine ⟨g - 1, by omega, by omega, fun k hk z z0 zc => ?_, fun k _ W => W.w.right⟩
    by_contra c
    have := away k hk z z0 (by omega) c
    exact ex ⟨z, by omega, by omega, k, hk, c⟩

/-- A change of a diagonal entry at delay at least `n` is away from the grid. -/
theorem away_of_minimal (E : Setting h 0 g q M d Φ B₀) (n0 : 0 < n) (ng : n < g)
    (minimal : ∀ k < M, ∀ z, 0 < z → z < g → sq E k z z ≠ sq E 0 z z →
      ∀ v < n, Function.Periodic (cellList Φ v) (z : ZMod g)) :
    ∀ k < M, ∀ z, 0 < z → z < g → sq E k z z ≠ sq E 0 z z → n < z ∧ z + n < g := by
  intro k hk z z0 zg ne
  have per := minimal k hk z z0 zg ne
  have gr := (lists_grow E.chain).1 n n0 ng
  have zval : (z : ZMod g).val = z := ZMod.val_natCast_of_lt zg
  have z_ne : (z : ZMod g) ≠ 0 := fun e => by
    rw [e, ZMod.val_zero] at zval
    omega
  have h1 := gr _ z_ne per
  have h2 := gr _ (neg_ne_zero.2 z_ne) fun v hv => (per v hv).neg
  have : NeZero (z : ZMod g) := ⟨z_ne⟩
  rw [ZMod.val_neg_of_ne_zero, zval] at h2
  omega

/-- **`eq:hole-force` for cells in a domain**: at a minimal delay `n`, the lower entries of
adjusted length at most `n` across the next grid site agree at two cells of the domain. -/
theorem cross_cells (E : Setting h 0 g q M d Φ B₀) {a l k k₀ κ κ₀ : ℕ} {D D' : Diagram}
    (S : Domain h 0 g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hk : k + 1 < M) (hk₀ : k₀ + 1 < M) (hκ : κ * g + a = k * g) (hκ₀ : κ₀ * g + a = k₀ * g)
    (P : PairFacts g (cellList Φ) (domBoard S) κ (sq E k) (sq E (k + 1)))
    (P₀ : PairFacts g (cellList Φ) (domBoard S) κ₀ (sq E k₀) (sq E (k₀ + 1)))
    (n0 : 0 < n) (ng : n < g)
    (minimal : ∀ m < M, ∀ z, 0 < z → z < g → sq E m z z ≠ sq E 0 z z →
      ∀ v < n, Function.Periodic (cellList Φ v) (z : ZMod g)) :
    ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      (domBoard S).ent ((κ * g + I : ℕ) : ℤ) (κ * g + J : ℕ)
        = (domBoard S).ent ((κ₀ * g + I : ℕ) : ℤ) (κ₀ * g + J : ℕ) := by
  intro I J J0 Jg gI I2 len
  have g0 := E.g0
  have M0 : 0 < M := by omega
  set r := I - g with hr
  have r0 : 0 < r := by omega
  have rn : r ≤ n := by omega
  have away := away_of_minimal E n0 ng minimal
  obtain ⟨c, rc, cg, still, cut⟩ := exists_cut E rn ng away
  -- the cell of the word at which the domain starts
  obtain ⟨α, hα⟩ := S.dvd_offset
  have eα : a = α * g := by rw [hα, mul_comm]
  have αk : α ≤ k := by
    have : α * g ≤ k * g := by omega
    exact le_of_mul_le_mul_right this g0
  have αM : α < M := by omega
  have labels : ∀ m < M, ∀ m' < M, ∀ σ, 0 < σ → σ ≤ c →
      (wordX A (m * g + σ) = 1 ↔ wordX A (m' * g + σ) = 1) ∧
        (wordY A (m * g + σ) = 1 ↔ wordY A (m' * g + σ) = 1) := by
    intro m hm m' hm'
    refine labels_of_sq E hm hm' cg (win E hm) (win E hm') (cut _ hm _) (cut _ hm' _)
      fun x y x0 xy yc => ?_
    rcases xy.lt_or_eq with lt | rfl
    · exact sq_strict E hm hm' x0 lt (by omega)
    · rw [still m hm x x0 yc, still m' hm' x x0 yc]
  set W := win E hk with hW
  have mk : (k + 1) * g = k * g + g := by ring
  have mk₀ : (k₀ + 1) * g = k₀ * g + g := by ring
  have fit : κ * g + 2 * g ≤ l := P.fit
  have fit₀ : κ₀ * g + 2 * g ≤ l := P₀.fit
  have sL : W.s + c < W.L := (W.words c (by omega) cg).1
  have w : Window W.hE W.hL W.s c := ⟨sL.le, W.w.left, cut _ hk W⟩
  -- the labels of the domain after either grid
  have lab : ∀ (m μ : ℕ), m + 1 < M → μ * g + a = m * g → μ * g + 2 * g ≤ l →
      ∀ σ, 0 < σ → σ ≤ c → (wordX W.E (W.s + σ) = 1 ↔ wordX D (μ * g + g + σ) = 1) ∧
        (wordY W.E (W.s + σ) = 1 ↔ wordY D (μ * g + g + σ) = 1) := by
    intro m μ hm hμ fm σ σ0 σc
    obtain ⟨-, wx, wy⟩ := W.words σ σ0 (by omega)
    obtain ⟨dx, dy⟩ := words (μ * g + g + σ) (by omega)
    have mm : (m + 1) * g = m * g + g := by ring
    have e : a + (μ * g + g + σ) = (m + 1) * g + σ := by omega
    obtain ⟨lx, ly⟩ := labels (k + 1) hk (m + 1) hm σ σ0 σc
    exact ⟨by rw [wx, dx, e, lx], by rw [wy, dy, e, ly]⟩
  -- the initial inputs of the domain
  have start : ∀ σ, 0 < σ → σ ≤ c →
      (wordX D σ = 1 ↔ wordX D (κ * g + g + σ) = 1) ∧
        (wordY D σ = 1 ↔ wordY D (κ * g + g + σ) = 1) := by
    intro σ σ0 σc
    obtain ⟨dx, dy⟩ := words σ (by omega)
    obtain ⟨ex, ey⟩ := words (κ * g + g + σ) (by omega)
    have e : a + (κ * g + g + σ) = (k + 1) * g + σ := by omega
    obtain ⟨lx, ly⟩ := labels α αM (k + 1) hk σ σ0 σc
    exact ⟨by rw [dx, ex, e, eα, lx], by rw [dy, ey, e, eα, ly]⟩
  -- the column as entries of the board
  have col : ∀ (μ : ℕ), μ * g + 2 * g ≤ l → ∀ x : ℤ,
      gridCol S.pair.left S.pair.span_left (μ * g) J x
        = (domBoard S).ent ((μ * g : ℕ) + x) (μ * g + J : ℕ) := by
    intro μ fm x
    unfold gridCol
    split_ifs with c0
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le c0
      rw [hp, Int.toNat_natCast, domBoard_nat S (by omega)]
    · rw [domBoard_out S (by omega)]
  have inside : ∀ (m μ : ℕ) (c₀ c₁ : ℕ → ℕ → HField),
      PairFacts g (cellList Φ) (domBoard S) μ c₀ c₁ → ∀ x : ℕ, 0 < x → x < g →
      gridCol S.pair.left S.pair.span_left (μ * g) J x = c₀ x J := by
    intro m μ c₀ c₁ Q x x0 xg
    rw [col μ Q.fit, ← Nat.cast_add, Q.sq x J x0 xg J0 Jg]
  have wall : ∀ (μ : ℕ) (c₀ c₁ : ℕ → ℕ → HField),
      PairFacts g (cellList Φ) (domBoard S) μ c₀ c₁ → ∀ x : ℤ, x ≤ 0 →
      gridCol S.pair.left S.pair.span_left (μ * g) J x = 0 := by
    intro μ c₀ c₁ Q x x0
    rw [col μ Q.fit]
    exact Q.left _ _ (by omega) (by omega) (by omega)
  have kM : k < M := by omega
  have k₀M : k₀ < M := by omega
  have res := column_cross S.pair.left S.pair.left (p₁ := κ * g) (p₂ := κ₀ * g) (g := g)
    (J := J) S.pair.span_left S.pair.span_left w sL (by omega) (by omega) J0 Jg
    (lab k κ hk hκ fit) (lab k₀ κ₀ hk₀ hκ₀ fit₀) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun σ σ0 σc => (start σ σ0 σc).2.1) (fun σ σ0 σc => (start σ σ0 σc).1.2)
    (fun x x0 xg => by
      obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le x0.le
      have x0' : 0 < x' := by exact_mod_cast x0
      have xg' : x' < g := by exact_mod_cast xg
      rw [inside k κ _ _ P x' x0' xg', inside k₀ κ₀ _ _ P₀ x' x0' xg']
      rcases lt_or_ge x' J with lt | ge
      · exact sq_strict E kM k₀M x0' lt Jg
      have same : ∀ m < M, sq E m x' J = sq E 0 x' J := by
        intro m hm
        by_contra ne
        obtain ⟨y, y1, y2, yne⟩ := sq_block E hm J0 ge xg' ne
        have := away m hm y (by omega) (by omega) yne
        omega
      rw [same k kM, same k₀ k₀M])
    (wall κ _ _ P) (wall κ₀ _ _ P₀) r0 rc
  have gr : g + r = I := by omega
  rw [gr, col κ fit, col κ₀ fit₀] at res
  exact_mod_cast res

/-- **The strict entries through a changing phase vanish** in every cell. -/
theorem sq_split (E : Setting h 0 g q M d Φ B₀) {a m m' k x y : ℕ} (hm : m < M) (hm' : m' < M)
    (hk : k < M) (change : sq E m a a ≠ sq E m' a a) (x0 : 0 < x) (xa : x < a) (ay : a < y)
    (yg : y < g) : sq E k x y = 0 := by
  have sep := (Wide.sep_of_change E (by omega) (by omega) hm hm' hk change (win E hk)).1
  rw [← sq_of_win E hk (win E hk) x0 (by omega) (by omega) yg]
  set W := win E hk
  have sy := (W.words y (by omega) yg).1
  unfold CellWin.sq
  exact cM_eq_zero_of_sep W.hE W.hL sep (by omega) (by omega) (by omega) (by omega)

/-- **`eq:delayed-row` for two cells of a domain** (`subsec:empty-colors`): `D i` are the changes
of the cell squares, `k` and `k₀` the compared cells, `a` the position of a changed phase and a
period of the lists below the delay `n`. -/
theorem pair_delayed_cells (E : Setting h 0 g q M d Φ B₀) {a₀ l k k₀ κ κ₀ : ℕ}
    {D₁ D₂ : Diagram} (S : Domain h 0 g Φ a₀ l D₁ D₂)
    (words : ∀ j ≤ l, wordX D₁ j = wordX A (a₀ + j) ∧ wordY D₁ j = wordY A (a₀ + j))
    (hk : k + 1 < M) (hk₀ : k₀ + 1 < M) (hκ : κ * g + a₀ = k * g) (hκ₀ : κ₀ * g + a₀ = k₀ * g)
    (P : PairFacts g (cellList Φ) (domBoard S) κ (sq E k) (sq E (k + 1)))
    (P₀ : PairFacts g (cellList Φ) (domBoard S) κ₀ (sq E k₀) (sq E (k₀ + 1)))
    (n0 : 0 < n) (ng : n < g)
    (minimal : ∀ m < M, ∀ z, 0 < z → z < g → sq E m z z ≠ sq E 0 z z →
      ∀ v < n, Function.Periodic (cellList Φ v) (z : ZMod g))
    {ι : Type*} (Δ : ι → ℕ → ℕ → HField) (ch : ∀ i, Changes (cellList Φ) n (Δ i))
    (i i₂ i₃ : ι)
    (here : ∀ x j, 0 < x → x < g → 0 < j → j < g → sq E k x j - sq E k₀ x j = Δ i x j)
    (next : ∀ x j, 0 < x → x < g → 0 < j → j < g →
      sq E (k + 1) x j - sq E (k₀ + 1) x j = Δ i₂ x j - Δ i₃ x j)
    {a t : ℕ} (a0 : 0 < a) (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g)
    (aP : ∀ v < n, Function.Periodic (cellList Φ v) (a : ZMod g))
    (changed : Δ i a a ≠ 0)
    (toff : ¬∀ v < n, Function.Periodic (cellList Φ v) ((t : ZMod g) + n)) :
    Δ i a a * (cellList Φ n (t + a) - cellList Φ n t)
      + ∑ v ∈ range n, Δ i (a + n - v) a
        * (cellList Φ v (t + (n - v : ℕ)) - cellList Φ v t) = 0 := by
  have kM : k < M := by omega
  have k₀M : k₀ < M := by omega
  have change : sq E k a a ≠ sq E k₀ a a := by
    rw [← sub_ne_zero, here a a a0 (by omega) a0 (by omega)]
    exact changed
  refine pair_delayed P P₀ Δ ng ((lists_grow E.chain).1 n n0 ng) ch i i₂ i₃ here next
    (cross_cells E S words hk hk₀ hκ hκ₀ P P₀ n0 ng minimal) a0 ag t0 tg aP
    (fun x y x0 xy yg => ⟨sq_strict E kM k₀M x0 xy yg, sq_strict E hk hk₀ x0 xy yg⟩)
    (fun x y x0 xa ay yg => ⟨sq_split E kM k₀M hk change x0 xa ay yg,
      sq_split E kM k₀M hk₀ change x0 xa ay yg⟩) toff

end SkewExistenceAyb.WideCross
