/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Idem
import SkewExistenceAyb.Wide.Short
import SkewRestorationClock.Operators.WordLink

/-!
# Delay stationarity for items of any width

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, at `H = 0`.  Every row is read in
the smallest domain containing the compared pair, against the first cell of that domain, or, for
the turned heading, against its last cell.  The two references need not agree: a turned change
from the first cell is a difference of two changes from the last cell.

* `zero_cell`: the step at delay zero.
* `row_forward`, `row_turned`: `eq:delayed-row` in the two orientations.
* `sq_stationary`: all cell squares are equal.
* `stationary_labels`, `stationaryPrivate`: the private labels are stationary.
* `cellDiagonal_of_words`: the diagonal entries of a cell, in a smallest domain carrying the
  letters of the word, are those of the first cell.
* `wide_stationary_zero`: stationary private labels from the data of the growth step.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d n : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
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
noncomputable def sqChange (E : Setting h 0 g q M d Φ B₀) (k : Fin M) (r j : ℕ) : HField :=
  sq E k r j - sq E 0 r j

/-- Two cells with their successors in one domain, and the reference pair at its opening. -/
private theorem forward_board (E : Setting h 0 g q M d Φ B₀) {k : ℕ} (hk : k + 1 < M) :
    ∃ a l D D', ∃ S : Domain h 0 g Φ a l D D', ∃ κ α : ℕ,
      (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
      α * g = a ∧ κ * g + a = k * g ∧ α + 1 < M ∧
      PairFacts g (cellList Φ) (domBoard S) κ (sq E k) (sq E (k + 1)) ∧
      PairFacts g (cellList Φ) (domBoard S) 0 (sq E α) (sq E (α + 1)) := by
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
  · exact pairFacts E hk S words e (by omega)
      fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩
  · exact pairFacts E (by omega) S words (κ := 0) (by rw [zero_mul, zero_add, ea]) (by omega)
      fun a' l' It _ _ c => by
        have := It.one_le
        omega

/-- **The step at delay zero**: a changed diagonal entry is a period of the leading list. -/
theorem zero_cell (E : Setting h 0 g q M d Φ B₀) {k a : ℕ} (hk : k + 1 < M) (a0 : 0 < a)
    (ag : a < g) (change : sq E k a a ≠ sq E 0 a a) :
    Function.Periodic (cellList Φ 0) (a : ZMod g) := by
  have g0 := E.g0
  have M0 : 0 < M := by omega
  obtain ⟨a₀, l, D, D', S, κ, α, words, ea, hκ, hα, P, P₀⟩ := forward_board E hk
  have αM : α < M := by omega
  have sq0 : ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E α x y = sq E 0 x y :=
    fun x y x0 xg y0 yg => sq_first E S words ea αM x0 xg y0 yg
  have change' : sq E k a a ≠ sq E α a a := by rwa [sq0 a a a0 ag a0 ag]
  have zero : cellList Φ 0 (0 : ZMod g) = 0 := by
    have := cellList_skew E (v := 0) g0 0
    rw [Nat.cast_zero, neg_zero, sub_zero] at this
    exact CharZero.eq_neg_self_iff.1 this
  have val : ∀ y : ℕ, cellList Φ 0 (y : ZMod g) = Φ 0 y := fun y => by
    rw [cellList, Nat.cast_zero, add_zero]
  have idem : ∀ m m' : ℕ, m < M → m' < M → ∀ y, 0 < y → y < g →
      cellList Φ 0 (y : ZMod g) * (sq E m y y - sq E m' y y) = 0 := by
    intro m m' hm hm' y y0 yg
    rw [val]
    exact idem_cells E hm hm' y0 yg
  have Fa : cellList Φ 0 (a : ZMod g) = 0 :=
    (mul_eq_zero.1 (idem k α (by omega) αM a a0 ag)).resolve_right (sub_ne_zero.2 change')
  have gc : (g : ZMod g) = 0 := ZMod.natCast_self g
  -- the row at delay zero
  have row : ∀ t, 0 < t → t < g → a + t ≠ g → ∃ e : HField,
      cellList Φ 0 ((a : ZMod g) + t) * e = 0 ∧
      (cellList Φ 0 ((a : ZMod g) + t) - cellList Φ 0 t) * (sq E k a a - sq E α a a)
        + cellList Φ 0 (t : ZMod g) * e = 0 := by
    intro t t0 tg ne
    have off : ¬g ∣ a + 0 + t := fun c => by
      obtain ⟨m, hm⟩ := c
      have m1 : m = 1 := by
        have h1 : 0 < m := Nat.pos_of_ne_zero fun z => by
          rw [z, Nat.mul_zero] at hm
          omega
        have h2 : m < 2 := by
          by_contra c
          have : g * 2 ≤ g * m := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
      rw [m1, Nat.mul_one] at hm
      omega
    have der : (domBoard S).deriv (κ * g + a + 0 + t) ((domBoard S).l - (κ * g + a))
          ((domBoard S).l - t)
        = (domBoard S).deriv (0 * g + a + 0 + t) ((domBoard S).l - (0 * g + a))
          ((domBoard S).l - t) := by
      refine P.deriv _ _ _ _ _ ?_
      have X : ∀ {j : ℕ} {e e' : ℕ → ℕ → HField},
          PairFacts g (cellList Φ) (domBoard S) j e e' →
          (domBoard S).X (j * g + a + 0 + t) ((domBoard S).l - (j * g + a))
            = cellList Φ t (a : ZMod g) := by
        intro j e e' Q
        have := Q.fit
        have off' : ¬g ∣ j * g + a + 0 + t := fun c => by
          rw [show j * g + a + 0 + t = j * g + (a + 0 + t) by ring,
            Nat.dvd_add_right (dvd_mul_left g j)] at c
          exact off c
        have arm := Q.arms t tg (j * g + a + 0 + t) (by omega) (by omega) (fun _ => off')
        have e1 : ((j * g + a + 0 + t : ℕ) : ZMod g) - (t : ZMod g) = a := by
          simp only [Nat.cast_add, Nat.cast_mul, gc, mul_zero, zero_add, add_zero]
          ring
        rw [e1] at arm
        rw [← arm]
        unfold Board.arm armF
        rw [Q.zero, ite_eq_left (by omega),
          show (domBoard S).l + t - 0 - (j * g + a + 0 + t) = (domBoard S).l - (j * g + a) by
            omega]
      rw [X P, X P₀]
    have eq := pair_row P P₀ (n := 0) (a := a) (t := t) a0 (by omega) t0 (by omega) off der
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun x y x0 xy yg => ⟨sq_strict E (by omega) αM x0 xy yg, sq_strict E hk hα x0 xy yg⟩)
      (fun x y x0 xa ay yg => ⟨sq_split E (by omega) αM hk change' x0 xa ay yg,
        sq_split E (by omega) αM hα change' x0 xa ay yg⟩)
    simp only [zero_add, sum_range_one, Nat.cast_zero, add_zero, sub_zero, Nat.sub_zero,
      zero_mul, Fa] at eq
    refine ⟨_, ?_, eq⟩
    have mm : (κ + 1) * g = κ * g + g := by ring
    have m1 : (0 + 1) * g = g := by ring
    rcases lt_or_gt_of_ne ne with lt | gt
    · have e0 : κ * g + a + t = κ * g + (a + t) := by ring
      have e1 := P.sq (a + t) (a + t) (by omega) lt (by omega) lt
      have e2 := P₀.sq (a + t) (a + t) (by omega) lt (by omega) lt
      rw [zero_mul, zero_add] at e2
      rw [e0, e1, e2, ← Nat.cast_add]
      exact idem k α (by omega) αM _ (by omega) lt
    · set y := a + t - g with hy
      have y0 : 0 < y := by omega
      have yg : y < g := by omega
      have c1 : ((a : ZMod g) + t) = (y : ZMod g) := by
        rw [hy, Nat.cast_sub gt.le, Nat.cast_add, gc, sub_zero]
      have e1 : (domBoard S).ent ((κ * g + a + t : ℕ) : ℤ) (κ * g + a + t : ℕ)
          = sq E (k + 1) y y := by
        rw [show κ * g + a + t = (κ + 1) * g + y by omega]
        exact P.sq' _ _ y0 yg y0 yg
      have e2 : (domBoard S).ent ((a + t : ℕ) : ℤ) (a + t : ℕ) = sq E (α + 1) y y := by
        rw [show a + t = (0 + 1) * g + y by omega]
        exact P₀.sq' _ _ y0 yg y0 yg
      rw [e1, e2, c1]
      exact idem (k + 1) (α + 1) hk hα y y0 yg
  -- the zero set is preserved
  have keep : ∀ s : ZMod g, cellList Φ 0 s = 0 → cellList Φ 0 (s + a) = 0 := by
    intro s z
    have cs : ((s.val : ℕ) : ZMod g) = s := ZMod.natCast_zmod_val s
    have sg := ZMod.val_lt s
    rcases Nat.eq_zero_or_pos s.val with t0 | t0
    · rw [(ZMod.val_eq_zero s).1 t0, zero_add]
      exact Fa
    by_cases e : a + s.val = g
    · have : s + (a : ZMod g) = 0 := by
        rw [← cs, add_comm, ← Nat.cast_add, e, gc]
      rw [this]
      exact zero
    obtain ⟨b, b1, b2⟩ := row s.val t0 sg e
    rw [cs, z, zero_mul, add_zero, sub_zero, add_comm (a : ZMod g)] at b2
    exact (mul_eq_zero.1 b2).resolve_right (sub_ne_zero.2 change')
  -- hence also the zero set of the translate
  have back : ∀ s : ZMod g, cellList Φ 0 (s + a) = 0 → cellList Φ 0 s = 0 := by
    intro s z
    have maps : Set.MapsTo (fun s : ZMod g => s + a) {s | cellList Φ 0 s = 0}
        {s | cellList Φ 0 s = 0} := keep
    have inj : Set.InjOn (fun s : ZMod g => s + a) {s | cellList Φ 0 s = 0} :=
      fun x _ y _ e => add_right_cancel e
    have onto := (((Set.toFinite _).injOn_iff_bijOn_of_mapsTo maps).1 inj).surjOn
    obtain ⟨s', hs', e⟩ := onto (show s + (a : ZMod g) ∈ {s | cellList Φ 0 s = 0} from z)
    rwa [add_right_cancel e] at hs'
  intro s
  by_cases z : cellList Φ 0 s = 0
  · rw [z, keep s z]
  have z' : cellList Φ 0 (s + a) ≠ 0 := fun c => z (back s c)
  have cs : ((s.val : ℕ) : ZMod g) = s := ZMod.natCast_zmod_val s
  have t0 : 0 < s.val := Nat.pos_of_ne_zero fun c => z (by
    rw [(ZMod.val_eq_zero s).1 c]
    exact zero)
  have ne : a + s.val ≠ g := fun e => z' (by
    rw [← cs, add_comm, ← Nat.cast_add, e, gc]
    exact zero)
  obtain ⟨b, b1, b2⟩ := row s.val t0 (ZMod.val_lt s) ne
  rw [cs, add_comm (a : ZMod g)] at b1 b2
  rw [(mul_eq_zero.1 b1).resolve_left z', mul_zero, add_zero] at b2
  exact sub_eq_zero.1 ((mul_eq_zero.1 b2).resolve_right (sub_ne_zero.2 change'))

/-- Block triangularity and `eq:one-change` for the changes of the squares from any cell. -/
theorem changes_of_minimal (E : Setting h 0 g q M d Φ B₀) (ρ : Fin M)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (cellList Φ) r) (delayAt (cellList Φ) j))
    (o : Bool) (k : Fin M) : Changes (cellList Φ) n
      (oriented g (fun (i : Fin M) r j => sq E i r j - sq E ρ r j) o k) := by
  have g0 := E.g0
  set Δ : Fin M → ℕ → ℕ → HField := fun i r j => sq E i r j - sq E ρ r j with hΔ
  -- a change from `ρ` is a change from the first cell, of this cell or of `ρ`
  have min' : ∀ r j, 0 < j → j ≤ r → r < g → Δ k r j ≠ 0 →
      n ≤ r - j + min (delayAt (cellList Φ) r) (delayAt (cellList Φ) j) := by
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
  have refl : ∀ x, x ≤ g → delayAt (cellList Φ) ((g - x : ℕ) : ZMod g)
      = delayAt (cellList Φ) (x : ZMod g) := fun x hx => by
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
private theorem diag_minimal (E : Setting h 0 g q M d Φ B₀) (ng : n < g)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (cellList Φ) r) (delayAt (cellList Φ) j)) :
    ∀ m < M, ∀ z, 0 < z → z < g → sq E m z z ≠ sq E 0 z z →
      ∀ v < n, Function.Periodic (cellList Φ v) (z : ZMod g) := by
  intro m hm z z0 zg ne
  have := minimal ⟨m, hm⟩ z z z0 le_rfl zg (sub_ne_zero.2 ne)
  rw [Nat.sub_self, zero_add, min_self] at this
  exact (le_delayAt ng.le).1 this

/-- **`eq:delayed-row`** in the forward orientation. -/
theorem row_forward (E : Setting h 0 g q M d Φ B₀) (n0 : 0 < n) (ng : n < g)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (cellList Φ) r) (delayAt (cellList Φ) j))
    {k a t : ℕ} (hk : k + 1 < M) (a0 : 0 < a) (ag : a + n < g) (t0 : 0 < t) (tg : t + n < g)
    (change : sq E k a a ≠ sq E 0 a a)
    (toff : ¬∀ v < n, Function.Periodic (cellList Φ v) ((t : ZMod g) + n)) :
    (sq E k a a - sq E 0 a a) * (cellList Φ n (t + a) - cellList Φ n t)
      + ∑ v ∈ range n, (sq E k (a + n - v) a - sq E 0 (a + n - v) a)
        * (cellList Φ v (t + (n - v : ℕ)) - cellList Φ v t) = 0 := by
  have g0 := E.g0
  have M0 : 0 < M := by omega
  obtain ⟨a₀, l, D, D', S, κ, α, words, ea, hκ, hα, P, P₀⟩ := forward_board E hk
  have αM : α < M := by omega
  have sq0 : ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E α x y = sq E 0 x y :=
    fun x y x0 xg y0 yg => sq_first E S words ea αM x0 xg y0 yg
  have dmin := diag_minimal E ng minimal
  have aP := dmin k (by omega) a a0 (by omega) change
  have ch0 : ∀ i, Changes (cellList Φ) n (sqChange E i) := fun i =>
    changes_of_minimal E ⟨0, M0⟩ minimal false i
  have key := pair_delayed_cells E S words hk hα hκ (κ₀ := 0) (by rw [zero_mul, zero_add, ea])
    P P₀ n0 ng dmin (fun (i : Fin M) r j => sqChange E i r j)
    ch0 ⟨k, by omega⟩ ⟨k + 1, hk⟩ ⟨α + 1, hα⟩
    (fun x j x0 xg j0 jg => by rw [sq0 x j x0 xg j0 jg]; rfl)
    (fun x j _ _ _ _ => by simp only [sqChange]; ring) a0 ag t0 tg aP
    (sub_ne_zero.2 change) toff
  simp only [sqChange] at key
  exact key

/-- **`eq:delayed-row`** in the turned orientation, for the change of a cell from the last cell,
at a phase where some two cells differ. -/
theorem row_turned (E : Setting h 0 g q M d Φ B₀) (n0 : 0 < n) (ng : n < g)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
      n ≤ r - j + min (delayAt (cellList Φ) r) (delayAt (cellList Φ) j))
    (k last : Fin M) (hlast : last.val = M - 1) (k0 : 0 < k.val) (a : ℕ) (a0 : 0 < a)
    (ag : a + n < g) {m₁ : ℕ} (hm₁ : m₁ < M) (witness : sq E m₁ (g - a) (g - a) ≠ sq E 0 (g - a)
      (g - a))
    (t : ℕ) (t0 : 0 < t) (tg : t + n < g)
    (toff : ¬∀ v < n, Function.Periodic (cellList Φ v) ((t : ZMod g) + n)) :
    let Δ : Fin M → ℕ → ℕ → HField := fun i r j => sq E i r j - sq E last r j
    oriented g Δ true k a a * (cellList Φ n (t + a) - cellList Φ n t)
      + ∑ v ∈ range n, oriented g Δ true k (a + n - v) a
        * (cellList Φ v (t + (n - v : ℕ)) - cellList Φ v t) = 0 := by
  intro Δ
  have g0 := E.g0
  have kM := k.isLt
  have M0 : 0 < M := by omega
  obtain ⟨p, hp⟩ : ∃ p, k.val = p + 1 := ⟨k.val - 1, by omega⟩
  have hp1 : p + 1 < M := by omega
  obtain ⟨a₀, l, D, D', S, κ, α, words, ea, hκ, -, P, -⟩ := forward_board E hp1
  -- the last pair of the domain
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
  have Q : PairFacts g (cellList Φ) (domBoard S) κ₁ (sq E γ) (sq E (γ + 1)) :=
    pairFacts E γM S words hγ' (by omega) fun a' l' It lt gl c => by omega
  have sqβ : ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E (γ + 1) x y = sq E (M - 1) x y :=
    fun x y x0 xg y0 yg => sq_last E S words eβ βM x0 xg y0 yg
  have hγl : ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E (γ + 1) x y = sq E last x y :=
    fun x y x0 xg y0 yg => by rw [hlast]; exact sqβ x y x0 xg y0 yg
  -- the turned board
  set B := domBoard S with hB
  set Bt := S.pair.rot.board 0 (Placements.reach_rot S.lists.reach) with hBt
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
  have T := P.turned (Bt := Bt) (m' := m') place ee el' (fun x j => ent_board_rot (h := S.pair)
    (hreach := S.lists.reach) x j)
    (board_arm_rot S.pair S.lists.reach) hderiv
  have place₀ : 0 * g + κ₁ * g + 2 * g = B.l := by
    rw [Bl, zero_mul, zero_add, el]
  have T₀ := Q.turned (Bt := Bt) (m' := 0) place₀ ee el' (fun x j => ent_board_rot (h := S.pair)
    (hreach := S.lists.reach) x j)
    (board_arm_rot S.pair S.lists.reach) hderiv
  have dmin := diag_minimal E ng minimal
  have aP : ∀ v < n, Function.Periodic (cellList Φ v) (a : ZMod g) := fun v vn => by
    have := dmin m₁ hm₁ (g - a) (by omega) (by omega) witness v vn
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub] at this
    simpa only [neg_neg] using this.neg
  have per : ∀ (v : ℕ) (x : ZMod g), Function.Periodic (fun s => -cellList Φ v s) x
      ↔ Function.Periodic (cellList Φ v) x := fun v x =>
    ⟨fun p s => neg_injective (p s), fun p s => by simp only [p s]⟩
  have dA : delayAt (fun v s => -cellList Φ v s) = delayAt (cellList Φ) := by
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
  have ch : ∀ i, Changes (fun v s => -cellList Φ v s) n (oriented g Δ true i) := by
    intro i
    have c : Changes (cellList Φ) n (oriented g Δ true i) :=
      changes_of_minimal E last minimal true i
    exact ⟨c.block, c.one, fun r j j0 jr rg ne => by rw [dA]; exact c.minimal r j j0 jr rg ne⟩
  have cross : ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      Bt.ent ((m' * g + I : ℕ) : ℤ) (m' * g + J : ℕ)
        = Bt.ent ((0 * g + I : ℕ) : ℤ) (0 * g + J : ℕ) := by
    intro I J J0 Jg gI I2 len
    have key := cross_cells E S words hp1 γM hκ hγ' P Q n0 ng dmin (2 * g - J) (2 * g - I)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have back : ∀ (m m₁ : ℕ), m * g + m₁ * g + 2 * g = l →
        Bt.ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
          = B.ent ((m₁ * g + (2 * g - J) : ℕ) : ℤ) (m₁ * g + (2 * g - I) : ℕ) := by
      intro m m₁ e
      have rot := ent_board_rot (h := S.pair) (hreach := S.lists.reach)
        ((m * g + I : ℕ) : ℤ) ((m * g + J : ℕ) : ℤ)
      have e1 : (l : ℤ) - ((m * g + J : ℕ) : ℤ) = ((m₁ * g + (2 * g - J) : ℕ) : ℤ) := by omega
      have e2 : (l : ℤ) - ((m * g + I : ℕ) : ℤ) = ((m₁ * g + (2 * g - I) : ℕ) : ℤ) := by omega
      rw [e1, e2] at rot
      exact rot
    rw [back m' κ place, back 0 κ₁ place₀]
    exact key
  have ng' : ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (fun s => -cellList Φ v s) x) → n < x.val :=
    fun x x0 p => (lists_grow E.chain).1 n n0 ng x x0 fun v vn => (per v x).1 (p v vn)
  have res := pair_delayed (B := Bt) (Fp := fun v s => -cellList Φ v s) (n := n) T T₀
    (fun i r j => oriented g Δ true i r j) ng ng' ch k ⟨p, by omega⟩ ⟨γ, by omega⟩
    (fun x j x0 xg j0 jg => by
      change sq E (p + 1) (g - j) (g - x) - sq E (γ + 1) (g - j) (g - x)
        = sq E k (g - j) (g - x) - sq E last (g - j) (g - x)
      rw [← hp, hγl (g - j) (g - x) (by omega) (by omega) (by omega) (by omega)])
    (fun x j x0 xg j0 jg => by
      change sq E p (g - j) (g - x) - sq E γ (g - j) (g - x)
        = (sq E p (g - j) (g - x) - sq E last (g - j) (g - x))
          - (sq E γ (g - j) (g - x) - sq E last (g - j) (g - x))
      ring)
    cross a0 ag t0 tg (fun v vn => (per v _).2 (aP v vn))
    (fun x y x0 xy yg => by
      constructor
      · exact sq_strict E (by omega) γM (by omega) (by omega) (by omega)
      · exact sq_strict E (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun x y x0 xa ay yg => by
      constructor
      · exact sq_split E hm₁ M0 (by omega) witness (by omega) (by omega) (by omega) (by omega)
      · exact sq_split E hm₁ M0 (by omega) witness (by omega) (by omega) (by omega) (by omega))
    (fun c => toff fun v vn => (per v _).1 (c v vn))
  have neg : oriented g Δ true k a a
        * (-cellList Φ n (t + a) - -cellList Φ n t)
      + ∑ v ∈ range n, oriented g Δ true k (a + n - v) a
        * (-cellList Φ v (t + (n - v : ℕ)) - -cellList Φ v t)
      = -(oriented g Δ true k a a * (cellList Φ n (t + a) - cellList Φ n t)
        + ∑ v ∈ range n, oriented g Δ true k (a + n - v) a
          * (cellList Φ v (t + (n - v : ℕ)) - cellList Φ v t)) := by
    rw [neg_add, ← sum_neg_distrib]
    congr 1
    · ring
    · exact sum_congr rfl fun v _ => by ring
  rw [neg] at res
  exact neg_eq_zero.1 res

/-- The first cell is repeated at a cell with a predecessor, and the last at a cell with a
successor. -/
private theorem copies (E : Setting h 0 g q M d Φ B₀) :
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

/-- **All cell squares are equal** (`subsec:empty-colors`): delay stationarity, items of any
width. -/
theorem sq_stationary (E : Setting h 0 g q M d Φ B₀) {k x y : ℕ} (hk : k < M)
    (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : sq E k x y = sq E 0 x y := by
  have g0 := E.g0
  have M2 := E.cells
  have M0 : 0 < M := by omega
  obtain ⟨k₁, k₂, k10, k1M, k2M, first, lastc⟩ := copies E
  -- a changed cell has a copy with a successor
  have inner : ∀ m < M, ∀ a, 0 < a → a < g → sq E m a a ≠ sq E 0 a a →
      ∃ m', m' + 1 < M ∧ ∀ x y, 0 < x → x < g → 0 < y → y < g → sq E m' x y = sq E m x y := by
    intro m hm a a0 ag ne
    by_cases c : m + 1 < M
    · exact ⟨m, c, fun _ _ _ _ _ _ => rfl⟩
    obtain rfl : m = M - 1 := by omega
    exact ⟨k₂, by omega, fun x y x0 xg y0 yg => (lastc x y x0 xg y0 yg).symm⟩
  have diag : ∀ (m : Fin M) a, 0 < a → a < g → sqChange E m a a = 0 := by
    have min0 : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → sqChange E k r j ≠ 0 →
        0 ≤ r - j + min (delayAt (cellList Φ) r) (delayAt (cellList Φ) j) :=
      fun _ _ _ _ _ _ _ => Nat.zero_le _
    refine delay_stationary (cellList Φ) (sqChange E) (fun v vg t => cellList_skew E vg t)
      (lists_grow E.chain).1 (lists_grow E.chain).2
      (fun m => (changes_of_minimal E ⟨0, M0⟩ min0 false m).block)
      (fun m L r j Lg j0 jr rg len ne on =>
        (changes_of_minimal E ⟨0, M0⟩ min0 false m).one L r j Lg j0 jr rg len ne on)
      (fun o m n n0 ng minimal a a0 ag change t t0 tg toff => ?_) (fun m a a0 ag ne => ?_)
    · cases o
      · have ne : sq E m a a ≠ sq E 0 a a := sub_ne_zero.1 change
        obtain ⟨m', hm', same⟩ := inner m m.isLt a a0 (by omega) ne
        have row := row_forward E n0 ng minimal hm' a0 ag t0 tg
          (by rwa [same a a a0 (by omega) a0 (by omega)]) toff
        change (sq E m a a - sq E 0 a a) * _ + ∑ v ∈ range n,
          (sq E m (a + n - v) a - sq E 0 (a + n - v) a) * _ = 0
        rw [same a a a0 (by omega) a0 (by omega)] at row
        refine Eq.trans ?_ row
        congr 1
        refine sum_congr rfl fun v hv => ?_
        have := mem_range.1 hv
        rw [same (a + n - v) a (by omega) (by omega) a0 (by omega)]
      · have witness : sq E m (g - a) (g - a) ≠ sq E 0 (g - a) (g - a) := sub_ne_zero.1 change
        have m0 : 0 < m.val := by
          refine Nat.pos_of_ne_zero fun c => witness ?_
          rw [c]
        set last : Fin M := ⟨M - 1, by omega⟩ with hlast
        have one := row_turned E n0 ng minimal m last rfl m0 a a0 ag m.isLt witness t t0 tg toff
        have two := row_turned E n0 ng minimal ⟨k₁, k1M⟩ last rfl k10 a a0 ag m.isLt witness
          t t0 tg toff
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
        linear_combination one - two
    · have c : sq E m a a ≠ sq E 0 a a := sub_ne_zero.1 ne
      obtain ⟨m', hm', same⟩ := inner m m.isLt a a0 ag c
      exact zero_cell E hm' a0 ag (by rwa [same a a a0 ag a0 ag])
  by_contra ne
  rcases lt_or_ge x y with lt | ge
  · exact ne (sq_strict E hk M0 x0 lt yg)
  obtain ⟨z, z1, z2, zne⟩ := sq_block E hk y0 ge xg ne
  exact zne (sub_eq_zero.1 (diag ⟨k, hk⟩ z (by omega) (by omega)))

/-- **The private labels of every cell are those of the first.** -/
theorem stationary_labels (E : Setting h 0 g q M d Φ B₀) {k σ : ℕ} (hk : k < M)
    (σ0 : 0 < σ) (σg : σ < g) :
    wordX A (k * g + σ) = wordX A σ ∧ wordY A (k * g + σ) = wordY A σ := by
  have g0 := E.g0
  have M2 := E.cells
  have M0 : 0 < M := by omega
  set W := win E hk
  set W₀ := win E M0
  have lab := labels_of_sq E hk M0 (c := g - 1) (by omega) W W₀ W.w.right W₀.w.right
    (fun x y x0 xy yc => sq_stationary E hk x0 (by omega) (by omega) (by omega))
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
theorem stationaryPrivate (E : Setting h 0 g q M d Φ B₀) : StationaryPrivate A g := by
  intro ℓ a k a0 ag le
  have g0 := E.g0
  rw [h.span_left, E.span] at le
  have kM : k < M := lt_of_mul_lt_mul_right (show k * g < M * g by omega) (Nat.zero_le g)
  obtain ⟨eX, eY⟩ := stationary_labels E kM a0 ag
  cases ℓ
  exacts [eX, eY]

/-- **The diagonal entries of the cells repeat** (`subsec:empty-colors`), in every smallest domain
of a cell which carries the letters of the word. -/
theorem cellDiagonal_of_words (E : Setting h 0 g q M d Φ B₀) {k a l x : ℕ} {D D' : Diagram}
    (kN : k * g + g ≤ N) (S : Domain h 0 g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (low : a ≤ k * g) (high : k * g + g ≤ a + l)
    (small : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' ≤ k * g - a ∧ k * g + g - a ≤ a' + l'))
    (x0 : 0 < x) (xg : x < g) :
    SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) (k * g - a + x)
        (l - (k * g - a + x))
      = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - x) := by
  have g0 := E.g0
  have M2 := E.cells
  have kM : k < M := by
    have h1 : (k + 1) * g ≤ M * g := by rw [← E.span, Nat.succ_mul]; exact kN
    have := le_of_mul_le_mul_right h1 g0
    omega
  obtain ⟨α, hα⟩ := S.dvd_offset
  have αk : α ≤ k := by
    have : α * g ≤ k * g := by rw [mul_comm α, ← hα]; exact low
    exact le_of_mul_le_mul_right this g0
  have e : (k - α) * g + a = k * g := by
    rw [hα, mul_comm g α, ← add_mul, Nat.sub_add_cancel αk]
  have eκ : k * g - a = (k - α) * g := by omega
  obtain ⟨-, -, own⟩ := dom_sq_free E kM S words e (by omega)
    fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩
  -- the first cell, in the root
  have two := E.two_le
  obtain ⟨-, -, own₀⟩ := dom_sq_free E (k := 0) (κ := 0) (by omega)
    (Domain.root E.lists E.dvdN E.two_le) (fun j _ => by rw [Nat.zero_add]; exact ⟨rfl, rfl⟩)
    (by omega) (by omega) fun a' l' It _ _ c => by
      have := It.one_le
      omega
  have lhs := own x x x0 xg x0 xg
  have rhs := own₀ x x x0 xg x0 xg
  have fit := S.fit
  rw [domBoard_nat S (by omega), ← eκ, sq_stationary E kM x0 xg x0 xg] at lhs
  rw [domBoard_nat (Domain.root E.lists E.dvdN E.two_le) (by omega)] at rhs
  rw [lhs]
  simp only [zero_mul, zero_add] at rhs
  exact rhs.symm

/-- **Stationary private labels at `n = N`**, items of any width, from the data of the growth
step: the grid of the first diagonal and the vanishing of the signal below the step. -/
theorem wide_stationary_zero {B' : Diagram} {h₀ : Coequal A B' N}
    (L : Lists h 0 g Φ) (C : Chain 0 d g B₀ Φ) (g2 : 2 ≤ g) (M2 : 2 ≤ M) (NM : N = M * g)
    (gq : g ∣ q) (room : q + 4 * g ≤ N) (site : ActiveFirst h₀ q) {P : ℕ} (hPq : P ∣ q)
    (grid : ∀ i ≤ N, h₀.diagK i ≠ 0 → P ∣ i) (gP : g ≤ P)
    (sig : ∀ s, 0 < s → s < g → PowerSeries.coeff (q + s) h₀.ratio = 0 ∧
      PowerSeries.coeff (q + s) h₀.rot.ratio = 0) : StationaryPrivate A g := by
  have g0 : 0 < g := by omega
  obtain ⟨L₀, gL, LN, cutL, words, cq, cq1⟩ :=
    Cut.exists_shift site hPq grid g0 gP fun s s0 sg => (sig s s0 sg).1
  obtain ⟨L₁, gL', LN', cutL', words', cq', cq1'⟩ :=
    Cut.exists_shift site.rot hPq
      (fun i hi c => grid i hi (by rwa [h₀.diagK_rot, neg_ne_zero] at c)) g0 gP
      fun s s0 sg => (sig s s0 sg).2
  exact stationaryPrivate (M := M) (q := q) (h := h)
    { lists := L
      chain := C
      two := g2
      cells := M2
      span := NM
      pos := site.pos
      dvd := gq
      room := room
      rep := ⟨L₀, gL, LN, cutL, words, cq, cq1⟩
      turned := ⟨L₁, gL', LN', cutL', words', cq', cq1'⟩ }

end SkewExistenceAyb.WideCross
