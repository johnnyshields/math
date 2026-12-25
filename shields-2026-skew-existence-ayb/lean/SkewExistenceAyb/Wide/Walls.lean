/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Cells
import SkewExistenceAyb.Placements.CellCross

/-!
# The squares and walls of two adjacent cells

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`: the smallest domain containing two
adjacent cells is read only near them.  Each of the two cells is a cell of no wide item, or the
last or first cell of a wide item of the domain; the near gauge and `eq:local-block` then give its
square and the vanishing of the strict entries leaving it.

* `LeftWall`, `RightWall`, `StrictLeft`, `StrictRight`: what is read of the board at a cell.
* `CellWin`, `cellWin`: each cell of the word as a window, and its square `sq`.
* `free_cell`: a cell of a domain contained in no wide item.
* `last_cell`, `first_cell`: the last and first cell of a wide item, read in the parent domain.
* `PairDom`, `pairDom`: the two adjacent cells in the smallest domain containing both.
-/

namespace SkewExistenceAyb.Wide

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g H q M k d L₀ L₁ κ : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField}
  {B₀ : ZMod d → HField}

/-- No entry from a row at or before the opening of the cell `κ` to a column inside it. -/
def LeftWall (Bd : Board HField) (g κ : ℕ) : Prop :=
  ∀ p r : ℤ, p ≤ (κ * g : ℕ) → (κ * g : ℕ) < r → r < (κ * g + g : ℕ) → Bd.ent p r = 0

/-- No entry from a row before the opening of the cell `κ` to a column inside it. -/
def StrictLeft (Bd : Board HField) (g κ : ℕ) : Prop :=
  ∀ p r : ℤ, p < (κ * g : ℕ) → (κ * g : ℕ) < r → r < (κ * g + g : ℕ) → Bd.ent p r = 0

/-- No entry from a row inside the cell `κ` to a column at or after its closing. -/
def RightWall (Bd : Board HField) (g κ : ℕ) : Prop :=
  ∀ p r : ℤ, (κ * g : ℕ) < p → p < (κ * g + g : ℕ) → (κ * g + g : ℕ) ≤ r → Bd.ent p r = 0

/-- No entry from a row inside the cell `κ` to a column after its closing. -/
def StrictRight (Bd : Board HField) (g κ : ℕ) : Prop :=
  ∀ p r : ℤ, (κ * g : ℕ) < p → p < (κ * g + g : ℕ) → (κ * g + g : ℕ) < r → Bd.ent p r = 0

theorem LeftWall.strict {Bd : Board HField} (w : LeftWall Bd g κ) : StrictLeft Bd g κ :=
  fun p r h1 h2 h3 => w p r h1.le h2 h3

theorem RightWall.strict {Bd : Board HField} (w : RightWall Bd g κ) : StrictRight Bd g κ :=
  fun p r h1 h2 h3 => w p r h1 h2 h3.le

/-- The board of a domain at reach `H`. -/
noncomputable abbrev domBoard {h : Coequal A B N} {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') : Board HField :=
  S.pair.board H S.lists.reach

theorem domBoard_out {h : Coequal A B N} {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') {p r : ℤ} (c : ¬(0 ≤ p ∧ r ≤ l)) : (domBoard S).ent p r = 0 := by
  change cint _ p ((l : ℤ) - r) = 0
  exact ite_eq_right (by omega)

theorem domBoard_nat {h : Coequal A B N} {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') {p r : ℕ} (rl : r ≤ l) :
    (domBoard S).ent p r = SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) p (l - r) := by
  change cint _ (p : ℤ) ((l : ℤ) - r) = _
  unfold cint
  rw [ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - r).toNat = l - r by omega]
  rfl

/-- A cut of the word of a domain is a wall of its board. -/
theorem domBoard_cut {h : Coequal A B N} {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') {c : ℕ} (hc : IsCut D c) {p r : ℤ} (pc : p ≤ c)
    (cr : (c : ℤ) < r) :
    (domBoard S).ent p r = 0 := by
  by_cases out : 0 ≤ p ∧ r ≤ l
  swap
  · exact domBoard_out S out
  obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le out.1
  obtain ⟨r', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
  rw [domBoard_nat S (by omega)]
  exact cM_eq_zero_of_cut S.pair.left S.pair.span_left hc (by omega) (by omega) (by omega)

/-! ### The cells of the word -/

/-- A cell of `A` as a window of a word with its labels and lower units; `sq` is its square. -/
structure CellWin {N : ℕ} {A B : Diagram} (h : Coequal A B N) (g k : ℕ) where
  E : Diagram
  hE : IsConnectedSkew E
  L : ℕ
  hL : SkewGluing.span E = L
  s : ℕ
  w : Slab.Window hE hL s (g - 1)
  words : ∀ a, 0 < a → a < g → s + a < L ∧ wordX E (s + a) = wordX A (k * g + a) ∧
    wordY E (s + a) = wordY A (k * g + a)
  units : CommonUnits hE h.left (g - 1)
  inside : ∀ a b y, IsPositiveItem (wordX E) (wordY E) a b → b < SkewGluing.span E → 0 < y →
    y < g → a ≤ s + y → s + y ≤ b → s < a ∧ b < s + g

/-- The square of a window. -/
noncomputable def CellWin.sq {h : Coequal A B N} (W : CellWin h g k) (x y : ℕ) : HField :=
  SkewExistenceAyb.ent (cM W.hE W.hL) (W.s + x) (W.L - (W.s + y))

/-- Two windows of one cell have the same square. -/
theorem CellWin.sq_eq {h : Coequal A B N} {k k' : ℕ} (W : CellWin h g k) (W' : CellWin h g k')
    (lab : ∀ a, 0 < a → a < g → wordX A (k * g + a) = wordX A (k' * g + a) ∧
      wordY A (k * g + a) = wordY A (k' * g + a))
    {x y : ℕ} (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : W.sq x y = W'.sq x y := by
  have common : CommonUnits W.hE W'.hE (g - 1) :=
    ⟨fun m hm => (W.units.left m hm).trans (W'.units.left m hm).symm,
      fun m hm => (W.units.right m hm).trans (W'.units.right m hm).symm⟩
  have mem : ∀ {j : ℕ} (V : CellWin h g j) (i : Fin (g - 1)),
      (i ∈ Slab.wS V.w ↔ wordY A (j * g + (i.val + 1)) = 1) ∧
      (i ∈ Slab.wP V.w ↔ wordX A (j * g + (i.val + 1)) = 1) := by
    intro j V i
    have hi := i.isLt
    obtain ⟨lt, wx, wy⟩ := V.words (i.val + 1) (by omega) (by omega)
    have p : (pos V.w i).val = V.s + (i.val + 1) := by rw [pos_val]; omega
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, p, wy, V.hL]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, p, wx, V.hL]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  have eS : Slab.wS W.w = Slab.wS W'.w := by
    ext i
    have hi := i.isLt
    rw [(mem W i).1, (mem W' i).1, (lab (i.val + 1) (by omega) (by omega)).2]
  have eP : Slab.wP W.w = Slab.wP W'.w := by
    ext i
    have hi := i.isLt
    rw [(mem W i).2, (mem W' i).2, (lab (i.val + 1) (by omega) (by omega)).1]
  have e := congrFun (congrFun (wK_congr W.w W'.w eS eP common) ⟨x - 1, by omega⟩)
    ⟨y - 1, by omega⟩
  change SkewExistenceAyb.ent (cM W.hE W.hL) (W.s + 1 + (x - 1)) (W.L - (W.s + 1 + (y - 1)))
    = SkewExistenceAyb.ent (cM W'.hE W'.hL) (W'.s + 1 + (x - 1))
      (W'.L - (W'.s + 1 + (y - 1))) at e
  rwa [show W.s + 1 + (x - 1) = W.s + x by omega, show W.s + 1 + (y - 1) = W.s + y by omega,
    show W'.s + 1 + (x - 1) = W'.s + x by omega,
    show W'.s + 1 + (y - 1) = W'.s + y by omega] at e

/-- The data of the reading with items of any width at which the cells are analyzed. -/
structure Setting {N : ℕ} {A B : Diagram} (h : Coequal A B N) (H g q M d : ℕ)
    (Φ : ℕ → ZMod g → HField) (B₀ : ZMod d → HField) : Prop where
  lists : Lists h H g Φ
  chain : Chain H d g B₀ Φ
  two : 2 ≤ g
  cells : 2 ≤ M
  span : N = M * g
  pos : 0 < q
  dvd : g ∣ q
  room : q + 4 * g ≤ N
  rep : ∃ L₀, Repeats A N q g L₀
  turned : ∃ L₁, Repeats (rotate A) N q g L₁

namespace Setting

variable {h : Coequal A B N} (E : Setting h H g q M d Φ B₀)
include E

theorem g0 : 0 < g := by have := E.two; omega

theorem dvdN : g ∣ N := ⟨M, by rw [E.span, mul_comm]⟩

theorem two_le : 2 * g ≤ N := by
  rw [E.span]
  exact Nat.mul_le_mul_right _ E.cells

theorem cell_le {k : ℕ} (hk : k < M) : k * g + g ≤ N := by
  rw [E.span, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hk

end Setting

variable {h : Coequal A B N} [NeZero d] [NeZero g]

/-- **A cell of a domain contained in no wide item of it**: it is walled on both sides, and its
square is the square of a window of the cell. -/
theorem free_cell (E : Setting h H g q M d Φ B₀) {k : ℕ} (hk : k < M) {a l : ℕ}
    {D D' : Diagram} (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hκ : κ * g + a = k * g) (kl : κ * g + g ≤ l)
    (small : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' ≤ κ * g ∧ κ * g + g ≤ a' + l')) :
    LeftWall (domBoard S) g κ ∧ RightWall (domBoard S) g κ ∧
      ∃ W : CellWin h g k, ∀ x y, 0 < x → x < g → 0 < y → y < g →
        (domBoard S).ent (κ * g + x : ℕ) (κ * g + y : ℕ) = W.sq x y := by
  have kN := E.cell_le hk
  have g2 := E.two
  obtain ⟨L₀, R⟩ := E.rep
  obtain ⟨L₁, R'⟩ := E.turned
  have fit := S.fit
  obtain ⟨k', M', ek, loc, -⟩ := local_cell E.lists E.chain E.two E.pos E.dvd E.room R R'
    E.two_le E.dvdN kN S (by omega) (by omega)
    fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩
  obtain rfl : k' = κ := Nat.eq_of_mul_eq_mul_right E.g0 (by omega)
  obtain ⟨E₁, hE₁, L₁', hL₁, s, w, wd, ker, units, inside⟩ := loc.cell_data
  have walls : LeftWall (domBoard S) g k' ∧ RightWall (domBoard S) g k' := by
    rcases loc.cell_cases with ⟨c1, c2⟩ | ⟨D₂, hD⟩
    · constructor
      · intro p r pk kr rk
        by_cases out : 0 ≤ p ∧ r ≤ l
        swap
        · exact domBoard_out S out
        obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le out.1
        obtain ⟨r', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
        rw [domBoard_nat S (by omega)]
        exact cM_eq_zero_of_sep S.pair.left S.pair.span_left c1 (by omega) (by omega) (by omega)
          (by omega)
      · intro p r kp pk kr
        by_cases out : 0 ≤ p ∧ r ≤ l
        swap
        · exact domBoard_out S out
        obtain ⟨p', rfl⟩ := Int.eq_ofNat_of_zero_le out.1
        obtain ⟨r', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
        rw [domBoard_nat S (by omega)]
        exact cM_eq_zero_of_sep S.pair.left S.pair.span_left c2 (by omega) (by omega) (by omega)
          (by omega)
    · have lt := hD.lt_span
      rw [S.pair.span_left] at lt
      obtain ⟨mu, nu⟩ := loc.leaf_gauges hD
      constructor
      · intro p r pk kr rk
        rcases lt_or_eq_of_le pk with c | c
        · have cl := hD.cut_left
          have := hD.one_le
          exact domBoard_cut S cl (by omega) (by omega)
        obtain ⟨y, rfl⟩ : ∃ y : ℕ, r = (k' * g + y : ℕ) := ⟨(r - (k' * g : ℕ)).toNat, by omega⟩
        rw [c, domBoard_nat S (by omega)]
        have row := hD.opening_row S.pair.left S.pair.span_left (y := g - y) (by omega)
        rw [show l - (k' * g + y) = l - (k' * g + g - (g - y)) by omega, row,
          mu (g - y) (by omega) (by omega), zero_mul, neg_zero]
      · intro p r kp pk kr
        rcases lt_or_eq_of_le kr with c | c
        · exact domBoard_cut S hD.cut_right (by omega) c
        obtain ⟨x, rfl⟩ : ∃ x : ℕ, p = (k' * g + x : ℕ) := ⟨(p - (k' * g : ℕ)).toNat, by omega⟩
        rw [← c, domBoard_nat S (by omega)]
        have col := hD.closing_col S.pair.left S.pair.span_left (x := x) (by omega)
        rw [col, nu x (by omega) (by omega), zero_mul, neg_zero]
  refine ⟨walls.1, walls.2, ⟨⟨E₁, hE₁, L₁', hL₁, s, w, fun x x0 xg => ?_, ?_, inside⟩,
    fun x y x0 xg y0 yg => ?_⟩⟩
  · obtain ⟨c1, c2, c3⟩ := wd x x0 xg
    have v := words (k' * g + x) (by omega)
    rw [show a + (k' * g + x) = k * g + x by omega] at v
    exact ⟨c1, c2.trans v.1, c3.trans v.2⟩
  · have low : ∀ {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G),
        (∀ m < g, coeff m (uS hF) = coeff m (uS hG)) → ∀ m < g - 1, uA hF m = uA hG m :=
      fun hF hG e m hm => by simpa only [uS, PowerSeries.coeff_mk] using e m (by omega)
    exact ⟨fun m hm => (units.left m hm).trans (low _ _ S.units m hm),
      fun m hm => (units.right m hm).trans (low _ _ S.turned m hm)⟩
  · change _ = SkewExistenceAyb.ent (cM hE₁ hL₁) (s + x) (L₁' - (s + y))
    rw [ker x y x0 xg y0 yg, domBoard_nat S (by omega)]

/-- **A wide item of a domain**, as a domain on its intrinsic word, with its gauges and the
formula `eq:local-block` in board coordinates. -/
theorem child_block (E : Setting h H g q M d Φ B₀) {a l b l' : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (I : IsPositiveItem (wordX D) (wordY D) b (b + l')) (lt : b + l' < l) (gl : g < l') :
    g ∣ b ∧ g ∣ l' ∧ 2 * g ≤ l' ∧ IsCut D (b - 1) ∧ IsCut D (b + l') ∧ 1 ≤ b ∧
      ∃ (C C' : Diagram) (T : Domain h H g Φ (a + b) l' C C') (ν μ : PowerSeries HField),
        (∀ j ≤ l', wordX C j = wordX A (a + b + j) ∧ wordY C j = wordY A (a + b + j)) ∧
        coeff 0 ν = 1 ∧ coeff 0 μ = 1 ∧ (∀ s, 0 < s → s < g → coeff s ν = 0) ∧
        (∀ s, 0 < s → s < g → coeff s μ = 0) ∧
        ∀ x y, x ≤ l' → y ≤ l' → (domBoard S).ent (b + x : ℕ) (b + l' - y : ℕ)
          = ∑ p ∈ range (x + 1), ∑ r ∈ range (y + 1), coeff (x - p) ν * coeff (y - r) μ
              * ((domBoard T).ent p (l' - r : ℕ)
                - if p = 0 ∧ r = 0 then (chi T.pair.left)⁻¹ else 0) := by
  have hb : b + l' < span D := by rw [S.pair.span_left]; exact lt
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have hD := itemWord_spec S.pair.left I hb
  obtain ⟨da, dl, two, ν1, μ1, -⟩ := S.lists.wide E.chain lz hD I gl
  obtain ⟨C', ⟨T⟩⟩ := child_words S E.chain I hb gl
  have one := constantCoeff_nu hD S.pair.left
  refine ⟨da, dl, two, hD.cut_left, hD.cut_right, hD.one_le, _, C', T, hD.nu S.pair.left,
    hD.mu S.pair.left, fun j hj => ?_, ?_, ?_, ν1, μ1, fun x y hx hy => ?_⟩
  · have v := words (b + j) (by omega)
    rw [Nat.add_assoc]
    exact ⟨(hD.wordX_eq j hj).trans v.1, (hD.wordY_eq j hj).trans v.2⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact one.1
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact one.2
  · have block := hD.local_block S.pair.left S.pair.span_left (x := x) (y := y) hx hy
    rw [domBoard_nat S (by omega), block]
    refine sum_congr rfl fun p _ => sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    rw [domBoard_nat T (by omega), show l' - (l' - r) = r by omega]

/-- A wide item does not contain its own first or last cell strictly in a further item. -/
theorem end_cell_free [NeZero g] {C : Diagram} {l' j : ℕ} (E : Setting h H g q M d Φ B₀) {a : ℕ}
    {C' : Diagram} (T : Domain h H g Φ a l' C C') (ends : j * g = 0 ∨ j * g + g = l') :
    ∀ a' m, IsPositiveItem (wordX C) (wordY C) a' (a' + m) → a' + m < l' → g < m →
      ¬(a' ≤ j * g ∧ j * g + g ≤ a' + m) := by
  intro a' m It lt gl ⟨c1, c2⟩
  have hb : a' + m < span C := by rw [T.pair.span_left]; exact lt
  have lz : (l' : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 T.dvd_span
  obtain ⟨da, dm, -⟩ := T.lists.wide E.chain lz (itemWord_spec T.pair.left It hb) It gl
  have a1 := It.one_le
  have ga := Nat.le_of_dvd (by omega) da
  have gap := Nat.le_of_dvd (by omega) (Nat.dvd_sub T.dvd_span (Nat.dvd_add da dm))
  have g0 := E.g0
  omega

/-- **The last cell of a wide item**, read in the parent domain. -/
theorem last_cell (E : Setting h H g q M d Φ B₀) {k : ℕ} (hk : k < M) {a l b l' : ℕ}
    {D D' : Diagram} (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hκ : κ * g + a = k * g) (I : IsPositiveItem (wordX D) (wordY D) b (b + l'))
    (lt : b + l' < l) (gl : g < l') (last : κ * g + g = b + l') :
    LeftWall (domBoard S) g κ ∧ StrictRight (domBoard S) g κ ∧
      ∃ W : CellWin h g k, ∀ x y, 0 < x → x < g → 0 < y → y < g →
        (domBoard S).ent (κ * g + x : ℕ) (κ * g + y : ℕ) = W.sq x y := by
  have g2 := E.two
  obtain ⟨da, dl, two, cl, cr, b1, C, C', T, ν, μ, wordsT, ν0, μ0, ν1, μ1, block⟩ :=
    child_block E S words I lt gl
  obtain ⟨j, hj⟩ : ∃ j, j * g + g = l' := by
    obtain ⟨m, hm⟩ := dl
    have m0 : 0 < m := Nat.pos_of_ne_zero fun c => by
      rw [c, Nat.mul_zero] at hm
      omega
    refine ⟨m - 1, ?_⟩
    rw [← Nat.succ_mul, mul_comm, hm]
    congr 1
    omega
  have jk : j * g + (a + b) = k * g := by omega
  obtain ⟨LW, -, W, sq⟩ := free_cell (κ := j) E hk T wordsT jk (by omega)
    (end_cell_free E T (Or.inr hj))
  -- the block formula on the last cell
  have row : ∀ x y, x ≤ l' → 0 < y → y < g → (domBoard S).ent (b + x : ℕ) (b + l' - y : ℕ)
      = ∑ p ∈ range (x + 1), coeff (x - p) ν * (domBoard T).ent p (l' - y : ℕ) := by
    intro x y hx y0 yg
    rw [block x y hx (by omega)]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single y]
    · rw [Nat.sub_self, μ0, mul_one, ite_eq_right (by omega), sub_zero]
    · intro r hr ne
      rw [mem_range] at hr
      rw [μ1 (y - r) (by omega) (by omega), mul_zero, zero_mul]
    · exact fun c => absurd (mem_range.2 (by omega)) c
  have zero : ∀ p y : ℕ, p ≤ j * g → 0 < y → y < g → (domBoard T).ent p (l' - y : ℕ) = 0 :=
    fun p y pj y0 yg => LW p _ (by exact_mod_cast pj) (by exact_mod_cast (by omega : j * g < l' - y))
      (by exact_mod_cast (by omega : l' - y < j * g + g))
  refine ⟨fun p r pk kr rk => ?_, fun p r kp pk kr => ?_, W, fun x y x0 xg y0 yg => ?_⟩
  · rcases lt_or_ge p b with c | c
    · exact domBoard_cut S cl (by omega) (by omega)
    obtain ⟨x, rfl⟩ : ∃ x : ℕ, p = (b + x : ℕ) := ⟨(p - b).toNat, by push_cast; omega⟩
    obtain ⟨y, rfl⟩ : ∃ y : ℕ, r = (b + l' - y : ℕ) :=
      ⟨((b + l' : ℕ) - r).toNat, by omega⟩
    rw [row x y (by omega) (by omega) (by omega)]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_range] at hp
    rw [zero p y (by omega) (by omega) (by omega), mul_zero]
  · exact domBoard_cut S cr (by omega) (by omega)
  · rw [← sq x y x0 xg y0 yg]
    have e1 : (κ * g + x : ℕ) = b + (j * g + x) := by omega
    have e2 : (κ * g + y : ℕ) = b + l' - (g - y) := by omega
    rw [e1, e2, row (j * g + x) (g - y) (by omega) (by omega) (by omega),
      sum_eq_single (j * g + x)]
    · rw [Nat.sub_self, ν0, one_mul, show l' - (g - y) = j * g + y by omega]
    · intro p hp ne
      rw [mem_range] at hp
      rcases le_or_gt p (j * g) with c | c
      · rw [zero p (g - y) c (by omega) (by omega), mul_zero]
      · rw [ν1 _ (by omega) (by omega), zero_mul]
    · exact fun c => absurd (mem_range.2 (by omega)) c

/-- **The first cell of a wide item**, read in the parent domain. -/
theorem first_cell (E : Setting h H g q M d Φ B₀) {k : ℕ} (hk : k < M) {a l b l' : ℕ}
    {D D' : Diagram} (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hκ : κ * g + a = k * g) (I : IsPositiveItem (wordX D) (wordY D) b (b + l'))
    (lt : b + l' < l) (gl : g < l') (first : b = κ * g) :
    StrictLeft (domBoard S) g κ ∧ RightWall (domBoard S) g κ ∧
      ∃ W : CellWin h g k, ∀ x y, 0 < x → x < g → 0 < y → y < g →
        (domBoard S).ent (κ * g + x : ℕ) (κ * g + y : ℕ) = W.sq x y := by
  have g2 := E.two
  obtain ⟨da, dl, two, cl, cr, b1, C, C', T, ν, μ, wordsT, ν0, μ0, ν1, μ1, block⟩ :=
    child_block E S words I lt gl
  have jk : 0 * g + (a + b) = k * g := by omega
  obtain ⟨-, RW, W, sq⟩ := free_cell (κ := 0) E hk T wordsT jk (by omega)
    (end_cell_free E T (Or.inl (zero_mul g)))
  -- the block formula on the first cell
  have row : ∀ x y, 0 < x → x < g → y ≤ l' → (domBoard S).ent (b + x : ℕ) (b + l' - y : ℕ)
      = ∑ r ∈ range (y + 1), coeff (y - r) μ * (domBoard T).ent x (l' - r : ℕ) := by
    intro x y x0 xg hy
    rw [block x y (by omega) hy, sum_eq_single x]
    · refine sum_congr rfl fun r _ => ?_
      rw [Nat.sub_self, ν0, one_mul, ite_eq_right (by omega), sub_zero]
    · intro p hp ne
      rw [mem_range] at hp
      refine sum_eq_zero fun r _ => ?_
      rw [ν1 (x - p) (by omega) (by omega), zero_mul, zero_mul]
    · exact fun c => absurd (mem_range.2 (by omega)) c
  have zero : ∀ x r : ℕ, 0 < x → x < g → g ≤ r → (domBoard T).ent x r = 0 :=
    fun x r x0 xg gr => RW x r (by rw [zero_mul]; exact_mod_cast x0)
      (by rw [zero_mul, zero_add]; exact_mod_cast xg)
      (by rw [zero_mul, zero_add]; exact_mod_cast gr)
  refine ⟨fun p r pk kr rk => ?_, fun p r kp pk kr => ?_, W, fun x y x0 xg y0 yg => ?_⟩
  · exact domBoard_cut S cl (by omega) (by omega)
  · rcases lt_or_ge ((b + l' : ℕ) : ℤ) r with c | c
    · exact domBoard_cut S cr (by omega) c
    obtain ⟨x, rfl⟩ : ∃ x : ℕ, p = (b + x : ℕ) := ⟨(p - b).toNat, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y : ℕ, r = (b + l' - y : ℕ) :=
      ⟨((b + l' : ℕ) - r).toNat, by omega⟩
    rw [row x y (by omega) (by omega) (by omega)]
    refine sum_eq_zero fun r' hr => ?_
    rw [mem_range] at hr
    rw [zero x (l' - r') (by omega) (by omega) (by omega), mul_zero]
  · have s := sq x y x0 xg y0 yg
    rw [zero_mul, zero_add, zero_add] at s
    rw [← s, show (κ * g + x : ℕ) = b + x by omega,
      show (κ * g + y : ℕ) = b + l' - (l' - y) by omega, row x (l' - y) x0 xg (by omega),
      sum_eq_single (l' - y)]
    · rw [Nat.sub_self, μ0, one_mul, show l' - (l' - y) = y by omega]
    · intro r hr ne
      rw [mem_range] at hr
      rcases le_or_gt g (l' - r) with c | c
      · rw [zero x (l' - r) x0 xg c, mul_zero]
      · rw [μ1 _ (by omega) (by omega), zero_mul]
    · exact fun c => absurd (mem_range.2 (by omega)) c

end SkewExistenceAyb.Wide
