/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Walls
import SkewExistenceAyb.Wide.Row
import SkewExistenceAyb.Wide.Idem
import SkewExistenceAyb.Placements.CellSteps

/-!
# The squares of the cells and the facts at two adjacent cells

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`, at `H = 0`.

* `sq`: the square of each cell of the word; `dom_sq_free` identifies it in every domain.
* `sq_strict`: the strict entries of the squares agree (`P(g)`).
* `pairFacts`: `PairFacts` for two adjacent cells in a domain whose wide items do not contain
  both.
* `PairFacts.turned`: the same for the turned board.
-/

namespace SkewExistenceAyb.Wide

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M k d κ : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- The lists `F_v(s) = Φ_v(s + v)`. -/
def cellList (Φ : ℕ → ZMod g → HField) (v : ℕ) (s : ZMod g) : HField := Φ v (s + v)

theorem cellList_skew (E : Setting h 0 g q M d Φ B₀) {v : ℕ} (vg : v < g) (s : ZMod g) :
    cellList Φ v (-v - s) = -cellList Φ v s := by
  have refl : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - z) = -Φ u z := by
    obtain ⟨Ψ, off, -, CΨ, r⟩ := exists_reflected E.lists E.chain E.two_le E.dvdN
    have same : Ψ = Φ := by
      funext u z
      by_cases c : u = 0 ∧ z = 0
      · rw [c.1, c.2, CΨ.lead, E.chain.lead]
      · exact off u z (not_and_or.1 c)
    intro u hu z
    have := r u hu z
    rwa [same, Nat.cast_zero, sub_zero] at this
  unfold cellList
  rw [show (-(v : ZMod g) - s + v) = (v : ZMod g) - (s + v) by ring]
  exact refl v vg _

/-- The smallest domain of a cell walls it, and gives its window. -/
theorem win_nonempty (E : Setting h 0 g q M d Φ B₀) (hk : k < M) : Nonempty (CellWin h g k) := by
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
noncomputable def win (E : Setting h 0 g q M d Φ B₀) (hk : k < M) : CellWin h g k :=
  Classical.choice (win_nonempty E hk)

/-- The square of the cell `k`. -/
noncomputable def sq (E : Setting h 0 g q M d Φ B₀) (k x y : ℕ) : HField :=
  if hk : k < M then (win E hk).sq x y else 0

theorem sq_of_win (E : Setting h 0 g q M d Φ B₀) (hk : k < M) (W : CellWin h g k) {x y : ℕ}
    (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : W.sq x y = sq E k x y := by
  rw [sq, dif_pos hk]
  exact W.sq_eq (win E hk) (fun _ _ _ => ⟨rfl, rfl⟩) x0 xg y0 yg

theorem sq_labels (E : Setting h 0 g q M d Φ B₀) {k' : ℕ} (hk : k < M) (hk' : k' < M)
    (lab : ∀ a, 0 < a → a < g → wordX A (k * g + a) = wordX A (k' * g + a) ∧
      wordY A (k * g + a) = wordY A (k' * g + a))
    {x y : ℕ} (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) : sq E k x y = sq E k' x y := by
  rw [← sq_of_win E hk (win E hk) x0 xg y0 yg, ← sq_of_win E hk' (win E hk') x0 xg y0 yg]
  exact (win E hk).sq_eq (win E hk') lab x0 xg y0 yg

/-- **The strict entries of the squares agree** (`P(g)`). -/
theorem sq_strict (E : Setting h 0 g q M d Φ B₀) {k' x y : ℕ} (hk : k < M) (hk' : k' < M)
    (x0 : 0 < x) (xy : x < y) (yg : y < g) : sq E k x y = sq E k' x y := by
  have g0 := E.g0
  obtain ⟨L₀, R⟩ := E.rep
  obtain ⟨L₁, R'⟩ := E.turned
  have value : ∀ j < M, sq E j x y = domC g N A h.left (y - x) (j * g + x : ℕ) := by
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
    rw [← sq_of_win E hj W x0 (by omega) (by omega) yg, ← hW x y x0 (by omega) (by omega) yg,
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
theorem dom_sq_free (E : Setting h 0 g q M d Φ B₀) (hk : k < M) {a l : ℕ} {D D' : Diagram}
    (S : Domain h 0 g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hκ : κ * g + a = k * g) (kl : κ * g + g ≤ l)
    (small : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' ≤ κ * g ∧ κ * g + g ≤ a' + l')) :
    LeftWall (domBoard S) g κ ∧ RightWall (domBoard S) g κ ∧
      ∀ x y, 0 < x → x < g → 0 < y → y < g →
        (domBoard S).ent (κ * g + x : ℕ) (κ * g + y : ℕ) = sq E k x y := by
  obtain ⟨LW, RW, W, hW⟩ := free_cell E hk S words hκ kl small
  exact ⟨LW, RW, fun x y x0 xg y0 yg => by
    rw [hW x y x0 xg y0 yg, sq_of_win E hk W x0 xg y0 yg]⟩

/-- **The facts at two adjacent cells** of a domain whose wide items do not contain both. -/
theorem pairFacts (E : Setting h 0 g q M d Φ B₀) (hk : k + 1 < M) {a l : ℕ} {D D' : Diagram}
    (S : Domain h 0 g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hκ : κ * g + a = k * g) (kl : κ * g + 2 * g ≤ l)
    (small : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' ≤ κ * g ∧ κ * g + 2 * g ≤ a' + l')) :
    PairFacts g (cellList Φ) (domBoard S) κ (sq E k) (sq E (k + 1)) := by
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
        (domBoard S).ent (κ * g + x : ℕ) (κ * g + y : ℕ) = sq E k x y := by
    by_cases ex : ∃ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') ∧ a' + l' < l ∧
        g < l' ∧ a' ≤ κ * g ∧ κ * g + g ≤ a' + l'
    swap
    · obtain ⟨LW, RW, s⟩ := dom_sq_free E (by omega : k < M) S words hκ (by omega)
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
      rw [hW x y x0 xg y0 yg, sq_of_win E (by omega) W x0 xg y0 yg]⟩
  have hκ' : (κ + 1) * g + a = (k + 1) * g := by omega
  have second : StrictLeft (domBoard S) g (κ + 1) ∧ RightWall (domBoard S) g (κ + 1) ∧
      ∀ x y, 0 < x → x < g → 0 < y → y < g →
        (domBoard S).ent ((κ + 1) * g + x : ℕ) ((κ + 1) * g + y : ℕ) = sq E (k + 1) x y := by
    by_cases ex : ∃ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') ∧ a' + l' < l ∧
        g < l' ∧ a' ≤ (κ + 1) * g ∧ (κ + 1) * g + g ≤ a' + l'
    swap
    · obtain ⟨LW, RW, s⟩ := dom_sq_free E hk S words hκ' (by omega)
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
      rw [hW x y x0 xg y0 yg, sq_of_win E hk W x0 xg y0 yg]⟩
  exact
    { zero := rfl
      deriv := fun _ _ _ _ _ hX => S.pair.board_deriv_congr S.lists.reach hX
      fit := kl
      span := S.dvd_span
      arms := fun u hu i il ui off => by
        have c : ((i : ZMod g) ≠ 0 ∨ u ≠ 0) := by
          by_cases u0 : u = 0
          · exact Or.inl fun c => off u0 ((ZMod.natCast_eq_zero_iff _ _).1 c)
          · exact Or.inr u0
        rw [S.lists.board_arms lz u hu i (by omega) il c, cellList, sub_add_cancel]
      skew := fun v vg s => cellList_skew E vg s
      sq := first.2.2
      sq' := second.2.2
      left := first.1
      right := first.2.1
      left' := second.1
      right' := second.2.1 }

/-- **The turned facts**: the turned board has the same facts, the two cells exchanged and their
squares transposed. -/
theorem PairFacts.turned {K : Type*} [Field K] {Fp : ℕ → ZMod g → K} {Bd Bt : Board K}
    {m m' : ℕ} {c c' : ℕ → ℕ → K} (P : PairFacts g Fp Bd m c c') (place : m' * g + m * g + 2 * g = Bd.l)
    (e' : Bt.e = Bd.e) (l' : Bt.l = Bd.l)
    (ent' : ∀ x j : ℤ, Bt.ent x j = Bd.ent (Bd.l - j) (Bd.l - x))
    (arm' : ∀ u i, Bt.arm u i = -Bd.arm u i)
    (deriv' : ∀ a b a' b' k, Bt.X a b = Bt.X a' b' → Bt.deriv a b k = Bt.deriv a' b' k) :
    PairFacts g (fun v s => -Fp v s) Bt m' (fun x y => c' (g - y) (g - x))
      (fun x y => c (g - y) (g - x)) := by
  have eZ : ((Bd.l : ℕ) : ℤ) = (m' * g : ℕ) + (m * g : ℕ) + 2 * g := by
    rw [← place]
    push_cast
    ring
  have mm : (m + 1) * g = m * g + g := by ring
  have mm' : (m' + 1) * g = m' * g + g := by ring
  have off : ∀ x y : ℕ, x < g → y < g → 0 < x → 0 < y →
      Bt.ent (m' * g + x : ℕ) (m' * g + y : ℕ)
        = Bd.ent ((m + 1) * g + (g - y) : ℕ) ((m + 1) * g + (g - x) : ℕ) := by
    intro x y xg yg _ _
    rw [ent']
    congr 1 <;> omega
  have off' : ∀ x y : ℕ, x < g → y < g → 0 < x → 0 < y →
      Bt.ent ((m' + 1) * g + x : ℕ) ((m' + 1) * g + y : ℕ)
        = Bd.ent (m * g + (g - y) : ℕ) (m * g + (g - x) : ℕ) := by
    intro x y xg yg _ _
    rw [ent']
    congr 1 <;> omega
  exact
    { zero := e'.trans P.zero
      deriv := deriv'
      fit := by rw [l']; omega
      span := l' ▸ P.span
      arms := fun u hu i il ui o => by
        rw [arm', P.arms u hu i (l' ▸ il) ui o]
      skew := fun v vg s => by rw [P.skew v vg]
      sq := fun x y x0 xg y0 yg => by
        rw [off x y xg yg x0 y0, P.sq' _ _ (by omega) (by omega) (by omega) (by omega)]
      sq' := fun x y x0 xg y0 yg => by
        rw [off' x y xg yg x0 y0, P.sq _ _ (by omega) (by omega) (by omega) (by omega)]
      left := fun p r pk kr rk => by
        rw [ent']
        exact P.right' _ _ (by omega) (by omega) (by omega)
      right := fun p r kp pk kr => by
        rw [ent']
        exact P.left' _ _ (by omega) (by omega) (by omega)
      left' := fun p r pk kr rk => by
        rw [ent']
        exact P.right _ _ (by omega) (by omega) (by omega)
      right' := fun p r kp pk kr => by
        rw [ent']
        exact P.left _ _ (by omega) (by omega) (by omega) }

end SkewExistenceAyb.Wide
