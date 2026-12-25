/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Mirror
import SkewExistenceAyb.WideCross.ShiftedStationary

/-!
# `eq:simultaneous-change` for cells with items of any width

`shields-2026-skew-existence-ayb.tex`, `subsec:reverse-masks`.  The cell squares of the swapped
pair differ from those of the pair by the shifted lists, and both words are cut on both sides of
a changing phase.

* `lists_swap`: the lists of the swapped pair.
* `hsq_swap`: the difference of the two cell squares.
* `cellSimultaneous`: `eq:simultaneous-change`, given repeats of the second word.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d H : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- The pair with its two words exchanged. -/
theorem swapped (h : Coequal A B N) : Coequal B A N :=
  ⟨h.right, h.left, h.schur.symm, h.span_right⟩

/-- The difference of the swapped pair is the negated difference. -/
theorem ent_swapped (h : Coequal A B N) (i j : ℕ) :
    SkewExistenceAyb.ent (swapped h).xM i j = -SkewExistenceAyb.ent h.xM i j := by
  have e : (swapped h).xM = -h.xM := by
    change cM h.left h.span_left - cM h.right h.span_right
      = -(cM h.right h.span_right - cM h.left h.span_left)
    rw [neg_sub]
  unfold SkewExistenceAyb.ent
  split_ifs
  · rw [e, Matrix.neg_apply]
  · rw [neg_zero]

omit [NeZero d] [NeZero g] in
/-- The lists of the swapped pair are the negated lists. -/
theorem lists_swap (L : Lists h H g Φ) : Lists (swapped h) H g (fun u z => -Φ u z) where
  reach i j c := by rw [ent_swapped h, L.reach i j c, neg_zero]
  arms u hu i h1 h2 h3 h4 := by rw [ent_swapped h, L.arms u hu i h1 h2 h3 h4]
  blank u hu z z1 z2 := by rw [L.blank u hu z z1 z2, neg_zero]

omit [NeZero d] in
/-- The setting of the swapped pair, from repeats of the second word. -/
theorem setting_swap (E : Setting h H g q M d Φ B₀) (rep : ∃ L, Repeats B N q g L)
    (turned : ∃ L, Repeats (rotate B) N q g L) :
    Setting (swapped h) H g q M d (fun u z => -Φ u z) (fun i => -B₀ i) :=
  { lists := lists_swap E.lists
    chain := chain_neg E.chain
    two := E.two
    cells := E.cells
    span := E.span
    pos := E.pos
    dvd := E.dvd
    room := E.room
    rep := rep
    turned := turned }

/-- **The difference of the cell squares of the two words** is the difference of the pair, read
in the smallest domain of the cell. -/
theorem hsq_swap (E : Setting h H g q M d Φ B₀) {Ψ : ℕ → ZMod g → HField}
    {B₁ : ZMod d → HField} (E' : Setting (swapped h) H g q M d Ψ B₁) {m x y : ℕ} (hm : m < M)
    (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) (close : x ≤ H + y ∧ y ≤ H + x)
    (ug : H + x - y < g) :
    hsq E' m x y - hsq E m x y = hlist H Φ (H + x - y) (y : ZMod g) := by
  have g0 := E.g0
  have Hg : H < g := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd g0 E.chain.dvd)
  have kN := E.cell_le hm
  obtain ⟨a, l, D, D', F, F', S, S', ak, kl, words, DF, wF, small, small'⟩ :=
    exists_mirrored_domains E.chain E'.chain E.lists E'.lists E.dvdN E.two_le
      (I := m * g) (J := m * g + g) kN (by omega)
  obtain ⟨α, hα⟩ := S.dvd_offset
  have αm : α ≤ m := by
    have : α * g ≤ m * g := by rw [mul_comm α, ← hα]; exact ak
    exact le_of_mul_le_mul_right this g0
  have e : (m - α) * g + a = m * g := by
    rw [hα, mul_comm g α, ← add_mul, Nat.sub_add_cancel αm]
  set κ := m - α with hκ
  have fit : κ * g + g ≤ l := by omega
  obtain ⟨-, -, own⟩ := hdom_sq_free E hm S words e fit
    fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩
  obtain ⟨-, -, own'⟩ := hdom_sq_free E' hm S' wF e fit
    fun a' l' It lt gl c => small' a' l' It lt gl ⟨by omega, by omega⟩
  have same : cM S'.pair.left S'.pair.span_left = cM S.pair.right S.pair.span_right :=
    cM_congr S'.pair.left S.pair.right S'.pair.span_left S.pair.span_right fun j jl =>
      ⟨((DF j jl).1).symm, ((DF j jl).2).symm⟩
  rw [← own' x y x0 xg y0 yg, ← own x y x0 xg y0 yg, domBoard_nat S' (by omega),
    domBoard_nat S (by omega), same]
  have diff : SkewExistenceAyb.ent (cM S.pair.right S.pair.span_right) (κ * g + x)
        (l - (κ * g + y))
      - SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) (κ * g + x) (l - (κ * g + y))
      = SkewExistenceAyb.ent S.pair.xM (κ * g + x) (l - (κ * g + y)) := by
    have ex : S.pair.xM = cM S.pair.right S.pair.span_right
        - cM S.pair.left S.pair.span_left := rfl
    unfold SkewExistenceAyb.ent
    split_ifs
    · rw [ex, Matrix.sub_apply]
    · rw [sub_zero]
  rw [diff]
  -- the difference is an arm of the domain
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have off : ((κ * g + x : ℕ) : ZMod g) ≠ 0 := fun c => by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_add_right (dvd_mul_left g κ)] at c
    have := Nat.le_of_dvd x0 c
    omega
  have arm := S.lists.board_arms lz (H + x - y) (by omega) (κ * g + x) (by omega) (by omega)
    (Or.inl off)
  change armF (SkewExistenceAyb.ent S.pair.xM) l H (H + x - y) (κ * g + x) = _ at arm
  unfold armF at arm
  rw [ite_eq_left (by omega),
    show l + (H + x - y) - H - (κ * g + x) = l - (κ * g + y) by omega] at arm
  have cast : (y : ZMod g) + (H + x - y : ℕ) - H = x := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    ring
  have exc : ¬(H + x - y = H ∧ (y : ZMod g) = 0) := fun c => by
    rw [ZMod.natCast_eq_zero_iff] at c
    have := Nat.le_of_dvd y0 c.2
    omega
  rw [arm, hlist, ite_eq_right exc, cast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, zero_add]

/-- **`eq:simultaneous-change`**, items of any width, given repeats of the second word. -/
theorem cellSimultaneous (E : Setting h H g q M d Φ B₀) (rep : ∃ L, Repeats B N q g L)
    (turned : ∃ L, Repeats (rotate B) N q g L) : CellSimultaneous E := by
  intro k hk a a0 ag change
  have g0 := E.g0
  have M2 := E.cells
  have M0 : 0 < M := by omega
  have Hg : H < g := lt_of_lt_of_le E.chain.lt (Nat.le_of_dvd g0 E.chain.dvd)
  have E' := setting_swap E rep turned
  obtain ⟨-, -, -, blank⟩ := hlist_leading E
  have diag : ∀ m < M, hsq E' m a a - hsq E m a a = hlist H Φ H (a : ZMod g) := fun m hm => by
    rw [hsq_swap E E' hm a0 ag a0 ag (by omega) (by omega), show H + a - a = H by omega]
  have change' : hsq E' k a a ≠ hsq E' 0 a a := fun c => by
    refine change ?_
    have d1 := diag k hk
    have d2 := diag 0 M0
    linear_combination c - d1 + d2
  -- both words are cut on both sides of the phase
  have two : ∀ {F₁ G₁ : Diagram} {h₁ : Coequal F₁ G₁ N} {Ψ : ℕ → ZMod g → HField}
      {B₁ : ZMod d → HField} (E₁ : Setting h₁ H g q M d Ψ B₁) {m m' : ℕ}, m < M → m' < M →
      hsq E₁ m a a ≠ hsq E₁ m' a a → ∀ (C : CellWin h₁ g m),
      (hsq E₁ m a a = 0 ∨ hsq E₁ m a a = -1) ∧
        Sep C.hE C.hL (C.s + a) ∧ Sep C.hE C.hL (C.s + (a - 1)) := by
    intro F₁ G₁ h₁ Ψ B₁ E₁ m m' mM m'M ne C
    have sep := hsep_of_change E₁ a0 ag mM m'M mM ne C
    have lt := (C.words a a0 ag).1
    have v := diag_of_sep C.hE C.hL (c := C.s + a) (by omega) lt
      (by rw [show C.s + a - 1 = C.s + (a - 1) by omega]; exact sep.2) sep.1
    have ker : SkewExistenceAyb.ent (cM C.hE C.hL) (C.s + a) (C.L - (C.s + a))
        = hsq E₁ m a a := hsq_of_win E₁ mM C a0 ag a0 ag
    rw [ker] at v
    exact ⟨v, sep⟩
  have C := hwin E hk
  have C' := hwin E' hk
  have v1 := two E hk M0 change C
  have v2 := two E M0 hk change.symm (hwin E M0)
  have w1 := two E' hk M0 change' C'
  have w2 := two E' M0 hk change'.symm (hwin E' M0)
  have d1 := diag k hk
  have d2 := diag 0 M0
  have FH : hlist H Φ H (a : ZMod g) = 0 := by
    rcases v1.1 with p | p <;> rcases v2.1 with q' | q' <;> rcases w1.1 with r | r <;>
      rcases w2.1 with s | s
    all_goals first
      | exact absurd (p.trans q'.symm) change
      | exact absurd (r.trans s.symm) change'
      | (rw [p, r] at d1; rw [← d1, sub_self])
      | (rw [q', s] at d2; rw [← d2, sub_self])
      | (rw [p, r] at d1; rw [q', s] at d2
         exfalso
         have : (2 : HField) = 0 := by
           first
             | linear_combination d2 - d1
             | linear_combination d1 - d2
         exact two_ne_zero this)
  -- the entries through the phase vanish in the windows of the cell
  have zero : ∀ {F₁ G₁ : Diagram} {h₁ : Coequal F₁ G₁ N} {Ψ : ℕ → ZMod g → HField}
      {B₁ : ZMod d → HField} (E₁ : Setting h₁ H g q M d Ψ B₁) (C : CellWin h₁ g k) {x y c : ℕ},
      0 < x → x < g → 0 < y → y < g → x ≤ c → c < y → Sep C.hE C.hL (C.s + c) →
      hsq E₁ k x y = 0 := by
    intro F₁ G₁ h₁ Ψ B₁ E₁ C x y c x0 xg y0 yg xc cy sep
    have lt := (C.words y y0 yg).1
    have ker : SkewExistenceAyb.ent (cM C.hE C.hL) (C.s + x) (C.L - (C.s + y))
        = hsq E₁ k x y := hsq_of_win E₁ hk C x0 xg y0 yg
    rw [← ker]
    exact cM_eq_zero_of_sep C.hE C.hL sep (by omega) (by omega) (by omega) lt.le
  refine ⟨FH, ?_, ?_⟩
  · by_cases aH : a ≤ H
    · exact blank a aH
    rcases Nat.eq_zero_or_pos H with H0 | H0
    · rw [H0] at FH ⊢
      exact FH
    have s := hsq_swap E E' hk (x := a - H) (y := a) (by omega) (by omega) a0 ag (by omega)
      (by omega)
    rw [show H + (a - H) - a = 0 by omega] at s
    rw [← s, zero E' C' (c := a - 1) (by omega) (by omega) a0 ag (by omega) (by omega) w1.2.2,
      zero E C (c := a - 1) (by omega) (by omega) a0 ag (by omega) (by omega) v1.2.2, sub_self]
  · rw [← Nat.cast_add]
    by_cases big : g ≤ a + H
    · have e : ((a + H : ℕ) : ZMod g) = ((a + H - g : ℕ) : ZMod g) := by
        rw [Nat.cast_sub big, ZMod.natCast_self, sub_zero]
      rw [e]
      exact blank _ (by omega)
    rcases Nat.eq_zero_or_pos H with H0 | H0
    · rw [H0] at FH ⊢
      exact FH
    have s := hsq_swap E E' hk (x := a) (y := a + H) a0 ag (by omega) (by omega) (by omega)
      (by omega)
    rw [show H + a - (a + H) = 0 by omega] at s
    rw [← s, zero E' C' (c := a) a0 ag (by omega) (by omega) le_rfl (by omega) w1.2.1,
      zero E C (c := a) a0 ag (by omega) (by omega) le_rfl (by omega) v1.2.1, sub_self]

end SkewExistenceAyb.WideCross
