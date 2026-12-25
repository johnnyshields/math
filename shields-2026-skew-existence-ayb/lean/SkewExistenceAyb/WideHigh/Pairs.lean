/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideHigh.Hole
import SkewExistenceAyb.Placements.CellForward

/-!
# The facts at two adjacent cells of a domain at positive displacement

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors` at displacement `H`.

* `highFacts`: `HighFacts` for two adjacent cells in a domain whose wide items do not contain both.
* `HighFacts.turned`: the same facts for the turned board.
-/

namespace SkewExistenceAyb.WideHigh

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d n H k κ : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- **The facts at two adjacent cells** of a domain whose wide items do not contain both. -/
theorem highFacts (E : Setting h H g q M d Φ B₀) (hk : k + 1 < M) {a l : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D')
    (words : ∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hκ : κ * g + a = k * g) (kl : κ * g + 2 * g ≤ l)
    (small : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
      ¬(a' ≤ κ * g ∧ κ * g + 2 * g ≤ a' + l'))
    (odd : ∀ u < g, ∀ z : ZMod g, Φ u ((u : ZMod g) - H - z) = -Φ u z) :
    HighFacts g (highList H Φ) (domBoard S) κ (sq E k) (sq E (k + 1)) := by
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
    { reach := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd g0 E.chain.dvd)
      deriv := fun _ _ _ _ _ hX => S.pair.board_deriv_congr S.lists.reach hX
      fit := kl
      span := S.dvd_span
      arms := fun u hu i il ui off => by
        change u ≤ i + H at ui
        change u = 0 ∨ u = H → ¬g ∣ i at off
        have c : ((i : ZMod g) ≠ 0 ∨ u ≠ H) := by
          by_cases uH : u = H
          · exact Or.inl fun c => off (Or.inr uH) ((ZMod.natCast_eq_zero_iff _ _).1 c)
          · exact Or.inr uH
        have e : (i : ZMod g) - u + (H : ℕ) + u - H = i := by ring
        change (domBoard S).arm u i = Φ u ((i : ZMod g) - u + (H : ℕ) + u - H)
        rw [S.lists.board_arms lz u hu i ui il c, e]
      skew := fun v vg s => by
        change Φ v ((H : ZMod g) - v - s + v - H) = -Φ v (s + v - H)
        have := odd v vg (s + v - H)
        rwa [show (v : ZMod g) - H - (s + v - H) = -s by ring,
          show -s = (H : ZMod g) - v - s + v - H by ring] at this
      sq := first.2.2
      sq' := second.2.2
      left := first.1
      right := first.2.1
      left' := second.1
      right' := second.2.1 }

omit [NeZero g] in
/-- **The turned facts**: the turned board has the same facts, the two cells exchanged and their
squares transposed. -/
theorem HighFacts.turned {K : Type*} [Field K] {Fp : ℕ → ZMod g → K} {Bd Bt : Board K}
    {m m' : ℕ} {c c' : ℕ → ℕ → K} (P : HighFacts g Fp Bd m c c')
    (place : m' * g + m * g + 2 * g = Bd.l)
    (e' : Bt.e = Bd.e) (l' : Bt.l = Bd.l)
    (ent' : ∀ x j : ℤ, Bt.ent x j = Bd.ent (Bd.l - j) (Bd.l - x))
    (arm' : ∀ u i, Bt.arm u i = -Bd.arm u i)
    (deriv' : ∀ a b a' b' k, Bt.X a b = Bt.X a' b' → Bt.deriv a b k = Bt.deriv a' b' k) :
    HighFacts g (fun v s => -Fp v s) Bt m' (fun x y => c' (g - y) (g - x))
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
    { reach := e' ▸ P.reach
      deriv := deriv'
      fit := by rw [l']; omega
      span := l' ▸ P.span
      arms := fun u hu i il ui o => by
        rw [e'] at ui o
        rw [arm', P.arms u hu i (l' ▸ il) ui o, e']
      skew := fun v vg s => by rw [e', P.skew v vg]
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

end SkewExistenceAyb.WideHigh
