/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Ends

/-!
# The cell squares and the facts at two adjacent cells at any displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:full-domains`, `subsec:empty-colors`, with items of
any width, at displacement `H = N - n`.

* `hsq`: the square of each cell; `hsq_strict`: its strict entries do not depend on the cell.
* `hsq_first`, `hsq_last`: the end cells of every domain are those of the word.
* `ShiftedPairFacts`, `shiftedPairFacts`: the walls, squares and shifted lists at two adjacent
  cells of a domain.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d H k κ : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- The smallest domain of a cell walls it, and gives its window. -/
theorem hwin_nonempty (E : Setting h H g q M d Φ B₀) (hk : k < M) : Nonempty (CellWin h g k) := by
  have kN := E.cell_le hk
  have g0 := E.g0
  obtain ⟨a, l, D, D', S, ak, kl, words, small⟩ :=
    exists_cell_domain E.lists E.chain E.dvdN E.two_le (I := k * g) (J := k * g + g) kN (by omega)
  obtain ⟨α, hα⟩ := S.dvd_offset
  have αk : α ≤ k := by
    have : α * g ≤ k * g := by rw [mul_comm α, ← hα]; exact ak
    exact le_of_mul_le_mul_right this g0
  have e : (k - α) * g + a = k * g := by
    rw [hα, mul_comm g α, ← add_mul, Nat.sub_add_cancel αk]
  obtain ⟨-, -, W, -⟩ := free_cell (κ := k - α) E hk S words e (by omega)
    fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩
  exact ⟨W⟩

/-- The window chosen for a cell. -/
noncomputable def hwin (E : Setting h H g q M d Φ B₀) (hk : k < M) : CellWin h g k :=
  Classical.choice (hwin_nonempty E hk)

/-- The square of the cell `k`. -/
noncomputable def hsq (E : Setting h H g q M d Φ B₀) (k x y : ℕ) : HField :=
  if hk : k < M then (hwin E hk).sq x y else 0

theorem hsq_of_win (E : Setting h H g q M d Φ B₀) (hk : k < M) (W : CellWin h g k) {x y : ℕ}
    (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : W.sq x y = hsq E k x y := by
  rw [hsq, dite_eq_left hk]
  exact W.sq_eq (hwin E hk) (fun _ _ _ => ⟨rfl, rfl⟩) x0 xg y0 yg

theorem hsq_labels (E : Setting h H g q M d Φ B₀) {k' : ℕ} (hk : k < M) (hk' : k' < M)
    (lab : ∀ a, 0 < a → a < g → wordX A (k * g + a) = wordX A (k' * g + a) ∧
      wordY A (k * g + a) = wordY A (k' * g + a))
    {x y : ℕ} (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : hsq E k x y = hsq E k' x y := by
  rw [← hsq_of_win E hk (hwin E hk) x0 xg y0 yg, ← hsq_of_win E hk' (hwin E hk') x0 xg y0 yg]
  exact (hwin E hk).sq_eq (hwin E hk') lab x0 xg y0 yg

/-- **The strict entries of the squares agree** (`P(g)`). -/
theorem hsq_strict (E : Setting h H g q M d Φ B₀) {k' x y : ℕ} (hk : k < M) (hk' : k' < M)
    (x0 : 0 < x) (xy : x < y) (yg : y < g) : hsq E k x y = hsq E k' x y := by
  have g0 := E.g0
  obtain ⟨L₀, R⟩ := E.rep
  obtain ⟨L₁, R'⟩ := E.turned
  have value : ∀ j < M, hsq E j x y = domC g N A h.left (y - x) (j * g + x : ℕ) := by
    intro j hj
    have jN := E.cell_le hj
    obtain ⟨a, l, D, D', S, ak, kl, words, small⟩ :=
      exists_cell_domain E.lists E.chain E.dvdN E.two_le (I := j * g) (J := j * g + g) jN
        (by omega)
    obtain ⟨α, hα⟩ := S.dvd_offset
    have αk : α ≤ j := by
      have : α * g ≤ j * g := by rw [mul_comm α, ← hα]; exact ak
      exact le_of_mul_le_mul_right this g0
    have e : (j - α) * g + a = j * g := by
      rw [hα, mul_comm g α, ← add_mul, Nat.sub_add_cancel αk]
    have small' : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l →
        g < l' → ¬(a' ≤ (j - α) * g ∧ (j - α) * g + g ≤ a' + l') :=
      fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩
    obtain ⟨-, -, W, hW⟩ := free_cell (κ := j - α) E hj S words e (by omega) small'
    obtain ⟨k', M', ek, -, own⟩ := local_cell E.lists E.chain E.two E.pos E.dvd E.room R R'
      E.two_le E.dvdN jN S ak kl small
    obtain rfl : k' = j - α := Nat.eq_of_mul_eq_mul_right g0 (by omega)
    rw [← hsq_of_win E hj W x0 (by omega) (by omega) yg, ← hW x y x0 (by omega) (by omega) yg,
      domBoard_nat S (by omega), own _ _ (by omega) (by omega) (by omega) (by omega),
      show (j - α) * g + y - ((j - α) * g + x) = y - x by omega,
      show a + ((j - α) * g + x) = j * g + x by omega]
  rw [value k hk, value k' hk']
  have P := wide_reading E.lists E.chain E.dvdN E.two E.pos E.dvd E.room R R'
  have r := E.cell_le hk
  have r' := E.cell_le hk'
  have cast : (((k * g + x : ℕ) : ℤ) : ZMod g) = (((k' * g + x : ℕ) : ℤ) : ZMod g) := by
    push_cast
    rw [ZMod.natCast_self, mul_zero, mul_zero]
  refine P (y - x) (by omega) (by omega) _ _ (by unfold Cut.Valid; omega)
    (by unfold Cut.Valid; omega) cast (Or.inl ?_)
  rw [ZMod.castHom_self, RingHom.id_apply, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, mul_zero, zero_add, Ne, ZMod.natCast_eq_zero_iff]
  intro c
  have := Nat.le_of_dvd x0 c
  omega

/-- A cell of a domain contained in no wide item of it: walls, and the square of the cell. -/
theorem hdom_sq_free (E : Setting h H g q M d Φ B₀) (hk : k < M) {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hκ : κ * g + a = k * g) (kl : κ * g + g ≤ l)
    (small : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' ≤ κ * g ∧ κ * g + g ≤ a' + l')) :
    LeftWall (domBoard S) g κ ∧ RightWall (domBoard S) g κ ∧
      ∀ x y, 0 < x → x < g → 0 < y → y < g →
        (domBoard S).ent (κ * g + x : ℕ) (κ * g + y : ℕ) = hsq E k x y := by
  obtain ⟨LW, RW, W, hW⟩ := free_cell E hk S words hκ kl small
  exact ⟨LW, RW, fun x y x0 xg y0 yg => by
    rw [hW x y x0 xg y0 yg, hsq_of_win E hk W x0 xg y0 yg]⟩

/-- Cells with the same labels have the same square. -/
theorem hsq_of_labels (E : Setting h H g q M d Φ B₀) {k k' : ℕ} (hk : k < M) (hk' : k' < M)
    (lab : ∀ σ, 0 < σ → σ < g → (wordX A (k * g + σ) = 1 ↔ wordX A (k' * g + σ) = 1) ∧
      (wordY A (k * g + σ) = 1 ↔ wordY A (k' * g + σ) = 1))
    {x y : ℕ} (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : hsq E k x y = hsq E k' x y := by
  set W := hwin E hk
  set W' := hwin E hk'
  have mem : ∀ {k : ℕ} (W : CellWin h g k) (i : Fin (g - 1)),
      (i ∈ Slab.wS W.w ↔ wordY A (k * g + (i.val + 1)) = 1) ∧
      (i ∈ Slab.wP W.w ↔ wordX A (k * g + (i.val + 1)) = 1) := by
    intro k W i
    have hi := i.isLt
    obtain ⟨lt, wx, wy⟩ := W.words (i.val + 1) (by omega) (by omega)
    have p : (pos W.w i).val = W.s + (i.val + 1) := by
      rw [pos_val]
      omega
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, p, wy, W.hL]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, p, wx, W.hL]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  have mS : Slab.wS W.w = Slab.wS W'.w := by
    ext i
    have hi := i.isLt
    rw [(mem W i).1, (mem W' i).1]
    exact (lab _ (by omega) (by omega)).2
  have mP : Slab.wP W.w = Slab.wP W'.w := by
    ext i
    have hi := i.isLt
    rw [(mem W i).2, (mem W' i).2]
    exact (lab _ (by omega) (by omega)).1
  have common : CommonUnits W.hE W'.hE (g - 1) :=
    ⟨fun m hm => (W.units.left m hm).trans (W'.units.left m hm).symm,
      fun m hm => (W.units.right m hm).trans (W'.units.right m hm).symm⟩
  have ker := wK_congr W.w W'.w mS mP common
  have v : ∀ {k : ℕ} (hk : k < M) (W : CellWin h g k),
      wK W.w ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ = hsq E k x y := by
    intro k hk W
    rw [← hsq_of_win E hk W x0 xg y0 yg]
    unfold CellWin.sq
    have e1 : W.s + x = W.s + 1 + (x - 1) := by omega
    have e2 : W.s + y = W.s + 1 + (y - 1) := by omega
    rw [e1, e2]
    rfl
  rw [← v hk W, ← v hk' W', ker]

/-- **The first cell of a domain** has the square of the first cell of the word. -/
theorem hsq_first (E : Setting h H g q M d Φ B₀) {a l α x y : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (ea : α * g = a) (hα : α < M)
    (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : hsq E α x y = hsq E 0 x y := by
  refine hsq_of_labels E hα (by omega) (fun σ σ0 σg => ?_) x0 xg y0 yg
  have two := S.two
  have fit := S.fit
  obtain ⟨dx, dy⟩ := words σ (by omega)
  have lab := labels_of_units S.pair.left h.left S.units σg
    (by rw [S.pair.span_left]; omega) (by rw [h.span_left]; omega)
  rw [ea, ← dx, ← dy, zero_mul, zero_add]
  exact lab

/-- **The last cell of a domain** has the square of the last cell of the word. -/
theorem hsq_last (E : Setting h H g q M d Φ B₀) {a l β x y : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (eb : β * g + g = a + l) (hβ : β < M)
    (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) :
    hsq E β x y = hsq E (M - 1) x y := by
  refine hsq_of_labels E hβ (by omega) (fun σ σ0 σg => ?_) x0 xg y0 yg
  have two := S.two
  have fit := S.fit
  have eN : (M - 1) * g + g = N := by
    rw [E.span, ← Nat.succ_mul]
    congr 1
    omega
  -- the turned words at the position `g - σ` before their closing
  have lab := labels_of_units (σ := g - σ) (isConnectedSkew_rotate S.pair.left)
    (isConnectedSkew_rotate h.left) S.turned (by omega)
    (by rw [span_rotate, S.pair.span_left]; omega)
    (by rw [span_rotate, h.span_left]; omega)
  have l1 : g - σ ≤ SkewGluing.span D := by rw [S.pair.span_left]; omega
  have l2 : g - σ ≤ SkewGluing.span A := by rw [h.span_left]; omega
  rw [wordX_rotate S.pair.left l1, wordX_rotate h.left l2, wordY_rotate S.pair.left l1,
    wordY_rotate h.left l2, S.pair.span_left, h.span_left] at lab
  obtain ⟨dx, dy⟩ := words (l - (g - σ)) (by omega)
  have e1 : a + (l - (g - σ)) = β * g + σ := by omega
  have e2 : N - (g - σ) = (M - 1) * g + σ := by omega
  rw [dx, dy, e1, e2] at lab
  exact ⟨lab.2, lab.1⟩

/-- The lists `F_v(s) = Φ_v(s + v - H)`, completed by zero at the exceptional entry. -/
noncomputable def hlist (H : ℕ) (Φ : ℕ → ZMod g → HField) (v : ℕ) (s : ZMod g) : HField :=
  if v = H ∧ s = 0 then 0 else Φ v (s + v - H)

omit [NeZero d] in
/-- `F_v(H - v - s) = -F_v(s)`. -/
theorem hlist_skew (E : Setting h H g q M d Φ B₀) {v : ℕ} (vg : v < g) (s : ZMod g) :
    hlist H Φ v (H - v - s) = -hlist H Φ v s := by
  have Hg : H < g := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd E.g0 E.chain.dvd)
  obtain ⟨Ψ, off, -, -, r⟩ := exists_reflected E.lists E.chain E.two_le E.dvdN
  have Ψ0 : Ψ H 0 = 0 := by
    have o := r H Hg 0
    rw [sub_self, sub_zero] at o
    exact CharZero.eq_neg_self_iff.1 o
  -- the completed lists are those of the reflected profiles
  have val : ∀ z : ZMod g, hlist H Φ v z = Ψ v (z + v - H) := by
    intro z
    unfold hlist
    split_ifs with c
    · rw [c.1, c.2, zero_add, sub_self, Ψ0]
    refine (off v _ ?_).symm
    by_cases e : v = H
    · refine Or.inr fun c' => c ⟨e, ?_⟩
      rwa [e, add_sub_cancel_right] at c'
    · exact Or.inl e
  rw [val, val, show (H : ZMod g) - v - s + v - H = -s by ring, ← r v vg (s + v - H)]
  congr 1
  ring

/-- What is read of a board of reach `H` at the cells `m` and `m + 1`. -/
structure ShiftedPairFacts (g H : ℕ) (Fp : ℕ → ZMod g → HField) (Bd : Board HField) (m : ℕ)
    (c c' : ℕ → ℕ → HField) : Prop where
  reach : Bd.e = H
  lt : H < g
  deriv : ∀ a b a' b' k, Bd.X a b = Bd.X a' b' → Bd.deriv a b k = Bd.deriv a' b' k
  fit : m * g + 2 * g ≤ Bd.l
  span : g ∣ Bd.l
  arms : ∀ u < g, ∀ i ≤ Bd.l, u ≤ i + H → ((i : ZMod g) ≠ 0 ∨ u ≠ H) →
    Bd.arm u i = Fp u ((i : ZMod g) - u + H)
  skew : ∀ v < g, ∀ s : ZMod g, Fp v (H - v - s) = -Fp v s
  sq : ∀ x y, 0 < x → x < g → 0 < y → y < g →
    Bd.ent (m * g + x : ℕ) (m * g + y : ℕ) = c x y
  sq' : ∀ x y, 0 < x → x < g → 0 < y → y < g →
    Bd.ent ((m + 1) * g + x : ℕ) ((m + 1) * g + y : ℕ) = c' x y
  left : ∀ p r : ℤ, p ≤ (m * g : ℕ) → (m * g : ℕ) < r → r < (m * g + g : ℕ) → Bd.ent p r = 0
  right : ∀ p r : ℤ, (m * g : ℕ) < p → p < (m * g + g : ℕ) → (m * g + g : ℕ) < r →
    Bd.ent p r = 0
  left' : ∀ p r : ℤ, p < ((m + 1) * g : ℕ) → ((m + 1) * g : ℕ) < r →
    r < ((m + 1) * g + g : ℕ) → Bd.ent p r = 0
  right' : ∀ p r : ℤ, ((m + 1) * g : ℕ) < p → p < ((m + 1) * g + g : ℕ) →
    ((m + 1) * g + g : ℕ) ≤ r → Bd.ent p r = 0

/-- **The facts at two adjacent cells** of a domain whose wide items do not contain both. -/
theorem shiftedPairFacts (E : Setting h H g q M d Φ B₀) (hk : k + 1 < M) {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hκ : κ * g + a = k * g) (kl : κ * g + 2 * g ≤ l)
    (small : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' ≤ κ * g ∧ κ * g + 2 * g ≤ a' + l')) :
    ShiftedPairFacts g H (hlist H Φ) (domBoard S) κ (hsq E k) (hsq E (k + 1)) := by
  have g0 := E.g0
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have mm : (κ + 1) * g = κ * g + g := by ring
  have mk : (k + 1) * g = k * g + g := by ring
  have gap : ∀ p r : ℕ, g ∣ p → g ∣ r → p < r → p + g ≤ r := fun p r dp dr pr => by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dr dp)
    omega
  have dκ : g ∣ κ * g := dvd_mul_left g κ
  -- an item of the domain is aligned
  have aligned : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l →
      g < l' → g ∣ a' ∧ g ∣ a' + l' := by
    intro a' l' It lt gl
    have hb : a' + l' < span D := by rw [S.pair.span_left]; exact lt
    obtain ⟨da, dl, -⟩ := S.lists.wide E.chain lz (itemWord_spec S.pair.left It hb) It gl
    exact ⟨da, Nat.dvd_add da dl⟩
  have first : LeftWall (domBoard S) g κ ∧ StrictRight (domBoard S) g κ ∧
      ∀ x y, 0 < x → x < g → 0 < y → y < g →
        (domBoard S).ent (κ * g + x : ℕ) (κ * g + y : ℕ) = hsq E k x y := by
    by_cases ex : ∃ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') ∧ a' + l' < l ∧
        g < l' ∧ a' ≤ κ * g ∧ κ * g + g ≤ a' + l'
    swap
    · obtain ⟨LW, RW, s⟩ := hdom_sq_free E (by omega : k < M) S words hκ (by omega)
        fun a' l' It lt gl c => ex ⟨a', l', It, lt, gl, c⟩
      exact ⟨LW, RW.strict, s⟩
    obtain ⟨a', l', It, lt, gl, c1, c2⟩ := ex
    have last : κ * g + g = a' + l' := by
      rcases lt_or_eq_of_le c2 with c | c
      swap
      · exact c
      have := gap (κ * g + g) (a' + l') (Nat.dvd_add dκ dvd_rfl) (aligned a' l' It lt gl).2 c
      exact absurd ⟨c1, by omega⟩ (small a' l' It lt gl)
    obtain ⟨LW, SR, W, hW⟩ := last_cell E (by omega : k < M) S words hκ It lt gl last
    exact ⟨LW, SR, fun x y x0 xg y0 yg => by
      rw [hW x y x0 xg y0 yg, hsq_of_win E (by omega) W x0 xg y0 yg]⟩
  have hκ' : (κ + 1) * g + a = (k + 1) * g := by omega
  have second : StrictLeft (domBoard S) g (κ + 1) ∧ RightWall (domBoard S) g (κ + 1) ∧
      ∀ x y, 0 < x → x < g → 0 < y → y < g →
        (domBoard S).ent ((κ + 1) * g + x : ℕ) ((κ + 1) * g + y : ℕ) = hsq E (k + 1) x y := by
    by_cases ex : ∃ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') ∧ a' + l' < l ∧
        g < l' ∧ a' ≤ (κ + 1) * g ∧ (κ + 1) * g + g ≤ a' + l'
    swap
    · obtain ⟨LW, RW, s⟩ := hdom_sq_free E hk S words hκ' (by omega)
        fun a' l' It lt gl c => ex ⟨a', l', It, lt, gl, c⟩
      exact ⟨LW.strict, RW, s⟩
    obtain ⟨a', l', It, lt, gl, c1, c2⟩ := ex
    have opening : a' = (κ + 1) * g := by
      rcases lt_or_eq_of_le c1 with c | c
      swap
      · exact c
      have := gap a' ((κ + 1) * g) (aligned a' l' It lt gl).1 (dvd_mul_left g _) c
      exact absurd ⟨by omega, by omega⟩ (small a' l' It lt gl)
    obtain ⟨SL, RW, W, hW⟩ := first_cell E hk S words hκ' It lt gl opening
    exact ⟨SL, RW, fun x y x0 xg y0 yg => by
      rw [hW x y x0 xg y0 yg, hsq_of_win E hk W x0 xg y0 yg]⟩
  exact
    { reach := rfl
      lt := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd E.g0 E.chain.dvd)
      deriv := fun _ _ _ _ _ hX => S.pair.board_deriv_congr S.lists.reach hX
      fit := kl
      span := S.dvd_span
      arms := fun u hu i il ui off => by
        have exc : ¬(u = H ∧ (i : ZMod g) - u + H = 0) := fun c => by
          rcases off with o | o
          · refine o ?_
            have := c.2
            rwa [c.1, sub_add_cancel] at this
          · exact o c.1
        rw [S.lists.board_arms lz u hu i ui il off, hlist, ite_eq_right exc]
        congr 1
        ring
      skew := fun v vg s => hlist_skew E vg s
      sq := first.2.2
      sq' := second.2.2
      left := first.1
      right := first.2.1
      left' := second.1
      right' := second.2.1 }

end SkewExistenceAyb.WideCross
