/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Strips
import SkewExistenceAyb.Offsets.TwoDomains

/-!
# The smallest domain containing the derivative positions

`shields-2026-skew-existence-ayb.tex`, `subsec:full-domains` and `subsec:full-ordered`.

* `Domain`: the root pair or the intrinsic pair of a wide item at any depth, with its offset.
* `exists_domain`: every two strict positions have a smallest domain containing both strictly.
* `Domain.read_column`, `read_row`: in that domain the board entries read by `eq:ordered` are the
  entries `domEntry` of the whole word, except on the opening row or closing column of a child,
  where the multiplier vanishes.
-/

namespace SkewExistenceAyb.FullDiagonal

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {d g H N : ℕ} {F G : Diagram}

/-- A cut has no entry across it. -/
theorem domEntry_cut {A : Diagram} (hA : IsConnectedSkew A) {c x j : ℕ} (hc : IsCut A c)
    (h1 : x ≤ c) (h2 : c < j) (hj : j ≤ span A) : domEntry g A hA x j = 0 := by
  rw [domEntry_root hA rfl]
  · exact cM_eq_zero_of_cut hA rfl hc h1 h2 hj
  · rintro a l ⟨I, -, -, ax, jl⟩
    have := I.above c (by omega) (by omega)
    have e : wordHeight (wordX A) (wordY A) c = 1 := hc.2
    omega

/-- A domain of the pair `h`: a coequal pair `h'` of span `l` placed at offset `a`, carrying the
same lists, whose own entries are those of the whole word. -/
structure Domain (h : Coequal F G N) (H g : ℕ) (Φ : ℕ → ZMod g → HField) (a l : ℕ)
    (D D' : Diagram) where
  pair : Coequal D D' l
  lists : Lists pair H g Φ
  dvd_span : g ∣ l
  two : 2 * g ≤ l
  dvd_offset : g ∣ a
  fit : a + l ≤ N
  weights : ∀ m < g, coeff m (wS pair.left)⁻¹ = coeff m (wS h.left)⁻¹
  units : ∀ m < g, coeff m (uS pair.left) = coeff m (uS h.left)
  turned : ∀ m < g, coeff m (uS (isConnectedSkew_rotate pair.left))
    = coeff m (uS (isConnectedSkew_rotate h.left))
  inside : ∀ x j, x < j → j ≤ l →
    domEntry g F h.left (a + x) (a + j) = domEntry g D pair.left x j
  cross : ∀ x j, x < j → j ≤ N → (x < a ∧ a < j) ∨ (x < a + l ∧ a + l < j) →
    domEntry g F h.left x j = 0

variable {h : Coequal F G N} {Φ : ℕ → ZMod g → HField} {B : ZMod d → HField}

/-- The root domain. -/
def Domain.root (L : Lists h H g Φ) (hN : g ∣ N) (two : 2 * g ≤ N) :
    Domain h H g Φ 0 N F G where
  pair := h
  lists := L
  dvd_span := hN
  two := two
  dvd_offset := dvd_zero _
  fit := by omega
  weights _ _ := rfl
  units _ _ := rfl
  turned _ _ := rfl
  inside x j _ _ := by rw [Nat.zero_add, Nat.zero_add]
  cross x j _ _ c := by omega

/-- A wide item of a domain is a domain. -/
theorem Domain.child [NeZero g] {a l a' l' : ℕ} {D D' : Diagram} (S : Domain h H g Φ a l D D')
    (C : Chain H d g B Φ) (I : IsPositiveItem (wordX D) (wordY D) a' (a' + l'))
    (hb : a' + l' < span D) (gl : g < l') :
    ∃ E E', Nonempty (Domain h H g Φ (a + a') l' E E') := by
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have hD := itemWord_spec S.pair.left I hb
  obtain ⟨da, dl, two, ν1, μ1, E', M, LE⟩ := S.lists.wide C lz hD I gl
  have al : a' + l' < l := S.pair.span_left ▸ hb
  have a1 := I.one_le
  have inside : ∀ x j, x < j → j ≤ l' → domEntry g F h.left (a + a' + x) (a + a' + j)
      = domEntry g (itemWord S.pair.left I hb) M.coequal.left x j := by
    intro x j xj jl
    have W : Wide D g (a' + x) (a' + j) a' l' := ⟨I, hb, gl, by omega, by omega⟩
    rw [Nat.add_assoc, Nat.add_assoc, S.inside _ _ (by omega) (by omega),
      domEntry_item S.pair.left (by omega) W, show a' + x - a' = x by omega,
      show a' + j - a' = j by omega]
  have one : ∀ {B : Diagram} (hB : IsConnectedSkew B),
      PowerSeries.constantCoeff (uS hB) = 1 := fun hB => by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  refine ⟨_, _, ⟨{ pair := M.coequal
                   lists := LE
                   dvd_span := dl
                   two := two
                   dvd_offset := Nat.dvd_add S.dvd_offset da
                   fit := by have := S.fit; omega
                   weights := fun m hm =>
                     (Offsets.coeff_wS_inv_item hD S.pair.left ν1 μ1 m hm).trans
                       (S.weights m hm)
                   units := fun m hm => (coeff_of_gauge (one _) (one _) ν1 m hm).trans
                     (S.units m hm)
                   turned := fun m hm => (coeff_of_gauge (one _) (one _) μ1 m hm).trans
                     (S.turned m hm)
                   inside := inside
                   cross := fun x j xj jN c => ?_ }⟩⟩
  by_cases c1 : x < a ∧ a < j
  · exact S.cross x j xj jN (Or.inl c1)
  by_cases c2 : x < a + l ∧ a + l < j
  · exact S.cross x j xj jN (Or.inr c2)
  obtain ⟨p, rfl⟩ : ∃ p, x = a + p := ⟨x - a, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = a + q := ⟨j - a, by omega⟩
  have ql : q ≤ l := by omega
  rw [S.inside p q (by omega) ql]
  rcases c with ⟨u, v⟩ | ⟨u, v⟩
  · exact domEntry_cut S.pair.left hD.cut_left (by omega) (by omega)
      (by rw [S.pair.span_left]; exact ql)
  · exact domEntry_cut S.pair.left hD.cut_right (by omega) (by omega)
      (by rw [S.pair.span_left]; exact ql)

/-- No wide item of the word contains both positions strictly. -/
def Smallest (D : Diagram) (g l I J : ℕ) : Prop :=
  ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
    ¬((a' < I ∧ I < a' + l') ∧ (a' < J ∧ J < a' + l'))

/-- **The smallest domain containing two positions strictly** (`subsec:full-ordered`). -/
theorem exists_domain [NeZero g] (L : Lists h H g Φ) (C : Chain H d g B Φ) (hN : g ∣ N)
    (two : 2 * g ≤ N) {I J : ℕ} (I0 : 0 < I) (IN : I < N) (J0 : 0 < J) (JN : J < N) :
    ∃ a l D D', ∃ S : Domain h H g Φ a l D D',
      (a < I ∧ I < a + l) ∧ (a < J ∧ J < a + l) ∧ Smallest D g l (I - a) (J - a) := by
  have key : ∀ l a D D', Domain h H g Φ a l D D' → a < I → I < a + l → a < J → J < a + l →
      ∃ a l D D', ∃ S : Domain h H g Φ a l D D',
        (a < I ∧ I < a + l) ∧ (a < J ∧ J < a + l) ∧ Smallest D g l (I - a) (J - a) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro a D D' S i1 i2 j1 j2
      by_cases s : Smallest D g l (I - a) (J - a)
      · exact ⟨a, l, D, D', S, ⟨i1, i2⟩, ⟨j1, j2⟩, s⟩
      unfold Smallest at s
      push Not at s
      obtain ⟨a', l', It, lt, gl, hI, hJ⟩ := s
      obtain ⟨E, E', ⟨T⟩⟩ := S.child C It (by rw [S.pair.span_left]; exact lt) gl
      have := It.one_le
      exact ih l' (by omega) (a + a') E E' T (by omega) (by omega) (by omega) (by omega)
  exact key N 0 F G (Domain.root L hN two) I0 (by omega) J0 (by omega)

/-- The entry of the whole word, in the coordinates of a domain at offset `a`, zero off the
word. -/
noncomputable def shifted (g : ℕ) (h : Coequal F G N) (a : ℕ) (x j : ℤ) : HField :=
  if 0 ≤ (a : ℤ) + x ∧ (a : ℤ) + j ≤ N then
    domEntry g F h.left ((a : ℤ) + x).toNat ((a : ℤ) + j).toNat
  else 0

theorem shifted_large (a : ℕ) {x j : ℤ} (c : x + g < j) : shifted g h a x j = 0 := by
  unfold shifted
  split_ifs with hx
  · have := h.span_left
    exact domEntry_large h.left (by omega) (by omega)
  · rfl

namespace Domain

variable {a l : ℕ} {D D' : Diagram}

/-- The board entry of a domain. -/
theorem board_ent (S : Domain h H g Φ a l D D') (x j : ℤ) :
    (S.pair.board H S.lists.reach).ent x j
      = cint (SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left)) x ((l : ℤ) - j) := rfl

theorem shifted_left (S : Domain h H g Φ a l D D') {x j : ℤ} (x0 : x < 0) (j0 : 0 < j)
    (xj : x < j) : shifted g h a x j = 0 := by
  unfold shifted
  split_ifs with c
  · refine S.cross _ _ (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
  · rfl

theorem shifted_right (S : Domain h H g Φ a l D D') {x j : ℤ} (xl : x < l) (jl : (l : ℤ) < j)
    (xj : x < j) : shifted g h a x j = 0 := by
  unfold shifted
  split_ifs with c
  · have := S.fit
    refine S.cross _ _ (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
  · rfl

theorem shifted_inside (S : Domain h H g Φ a l D D') {p q : ℕ} (pq : p < q) (ql : q ≤ l) :
    shifted g h a p q = domEntry g D S.pair.left p q := by
  have := S.fit
  unfold shifted
  rw [ite_eq_left (by omega), show ((a : ℤ) + p).toNat = a + p by omega,
    show ((a : ℤ) + q).toNat = a + q by omega]
  exact S.inside p q pq ql

private theorem ent_nat (S : Domain h H g Φ a l D D') {p q : ℕ} (ql : q ≤ l) :
    (S.pair.board H S.lists.reach).ent p q
      = SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) p (l - q) := by
  rw [S.board_ent, cint, ite_eq_left (by omega)]
  congr 1
  omega

/-- The entry of an item of the domain, away from its opening row and closing column and near
one of its ends. -/
private theorem near [NeZero g] (S : Domain h H g Φ a l D D') (C : Chain H d g B Φ)
    {a' l' p q : ℕ} (W : Wide D g p q a' l') (ap : a' < p) (pq : p < q) (qb : q < a' + l')
    (c : p - a' < g ∨ a' + l' - q < g) :
    domEntry g D S.pair.left p q
      = SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) p (l - q) := by
  obtain ⟨I, hb, gl, -, -⟩ := W
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have e := S.lists.near_end C lz (itemWord_spec S.pair.left I hb) I gl (x := p - a')
    (j := q - a') (by omega) (by omega) (by omega) (by omega)
  rwa [show a' + (p - a') = p by omega, show a' + (q - a') = q by omega] at e

/-- **The entries of the first moving family.**  In the smallest domain the board entry on a
column off the grid is the entry of the whole word, except on the opening row of a child. -/
theorem read_column [NeZero g] (S : Domain h H g Φ a l D D') (C : Chain H d g B Φ) {I J : ℕ}
    (I0 : 0 < I) (J0 : 0 < J) (Jl : J < l) (Il : I < l) (small : Smallest D g l I J)
    (Jg : ¬g ∣ J) {s : ℤ} {T : ℕ} (T1 : 1 ≤ T) (sT : s - T < g) (sg : -s < g)
    (hI : (I : ℤ) = J - T + s) (u : ℕ) :
    (S.pair.board H S.lists.reach).ent ((J : ℤ) - T - u) J = shifted g h a ((J : ℤ) - T - u) J
      ∨ u < g ∧ (((J : ℤ) - T - u : ℤ) : ZMod g) = 0 := by
  rcases lt_or_ge ((J : ℤ) - T - u) 0 with x0 | x0
  · refine Or.inl ?_
    rw [S.shifted_left x0 (by omega) (by omega), S.board_ent]
    exact ite_eq_right (by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = J - T - u := ⟨((J : ℤ) - T - u).toNat, by omega⟩
  rw [← hx]
  have xJ : x < J := by omega
  rw [S.shifted_inside xJ Jl.le, S.ent_nat Jl.le]
  by_cases w : ∃ al : ℕ × ℕ, Wide D g x J al.1 al.2
  swap
  · exact Or.inl (domEntry_root S.pair.left S.pair.span_left
      fun a' l' c => w ⟨(a', l'), c⟩).symm
  obtain ⟨⟨a', l'⟩, W⟩ := w
  have W' := W
  obtain ⟨It, hb, gl, ax, Jb⟩ := W'
  dsimp only at ax Jb gl It hb
  have a1 := It.one_le
  have lt : a' + l' < l := S.pair.span_left ▸ hb
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have E := itemWord_spec S.pair.left It hb
  obtain ⟨da, dl, two, ν1, μ1, -⟩ := S.lists.wide C lz E It gl
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Je : J ≠ a' + l' := fun e => Jg (e ▸ Nat.dvd_add da dl)
  have JE : J < a' + l' := by omega
  have out := small a' l' It lt gl
  rcases eq_or_lt_of_le ax with rfl | ax'
  swap
  · exact Or.inl (S.near C W ax' xJ JE (by omega)).symm
  -- the opening row of the child
  by_cases hu : u < g
  · refine Or.inr ⟨hu, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact da
  refine Or.inl ?_
  have far : a' + l' - J < g := by omega
  have own : domEntry g D S.pair.left a' J = 0 := by
    rw [domEntry_item S.pair.left xJ W, Nat.sub_self]
    exact domEntry_opening _ _
  have e := E.opening_row S.pair.left S.pair.span_left (y := a' + l' - J) (by omega)
  rw [show a' + l' - (a' + l' - J) = J by omega, μ1 _ (by omega) far, zero_mul, neg_zero] at e
  rw [own, e]

/-- **The entries of the second moving family.**  In the smallest domain the board entry on a
row off the grid is the entry of the whole word, except on the closing column of a child. -/
theorem read_row [NeZero g] (S : Domain h H g Φ a l D D') (C : Chain H d g B Φ) {I J : ℕ}
    (I0 : 0 < I) (J0 : 0 < J) (Jl : J < l) (Il : I < l) (small : Smallest D g l I J)
    (Ig : ¬g ∣ I) (Jg : ¬g ∣ J) {s : ℤ} {T : ℕ} (T1 : 1 ≤ T) (sT : s - T < g) (sg : -s < g)
    (hI : (I : ℤ) = J - T + s) (u : ℕ) :
    (S.pair.board H S.lists.reach).ent I (J + s + u) = shifted g h a I (J + s + u)
      ∨ u < g ∧ (((J : ℤ) + s + u : ℤ) : ZMod g) = 0 := by
  have Ij : (I : ℤ) < J + s + u := by omega
  rcases lt_or_ge (l : ℤ) (J + s + u) with jl | jl
  · refine Or.inl ?_
    rw [S.shifted_right (by omega) jl Ij, S.board_ent]
    exact ite_eq_right (by omega)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = J + s + u := ⟨((J : ℤ) + s + u).toNat, by omega⟩
  rw [← hj]
  have Ij' : I < j := by omega
  have jl' : j ≤ l := by omega
  rw [S.shifted_inside Ij' jl', S.ent_nat jl']
  by_cases w : ∃ al : ℕ × ℕ, Wide D g I j al.1 al.2
  swap
  · exact Or.inl (domEntry_root S.pair.left S.pair.span_left
      fun a' l' c => w ⟨(a', l'), c⟩).symm
  obtain ⟨⟨a', l'⟩, W⟩ := w
  have W' := W
  obtain ⟨It, hb, gl, aI, jb⟩ := W'
  dsimp only at aI jb gl It hb
  have a1 := It.one_le
  have lt : a' + l' < l := S.pair.span_left ▸ hb
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have E := itemWord_spec S.pair.left It hb
  obtain ⟨da, dl, two, ν1, μ1, -⟩ := S.lists.wide C lz E It gl
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Ie : I ≠ a' := fun e => Ig (e ▸ da)
  have Je : J ≠ a' := fun e => Jg (e ▸ da)
  have Je' : J ≠ a' + l' := fun e => Jg (e ▸ Nat.dvd_add da dl)
  have out := small a' l' It lt gl
  rcases eq_or_lt_of_le jb with e | jb'
  swap
  · exact Or.inl (S.near C W (by omega) Ij' jb' (by omega)).symm
  -- the closing column of the child
  by_cases hu : u < g
  · refine Or.inr ⟨hu, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff, e]
    exact Nat.dvd_add da dl
  refine Or.inl ?_
  have far : I - a' < g := by omega
  have own : domEntry g D S.pair.left I j = 0 := by
    rw [domEntry_item S.pair.left Ij' W, show j - a' = l' by omega]
    have := domEntry_closing (g := g) (itemWord_spec S.pair.left It hb).connected (I - a')
    rwa [E.span_eq] at this
  have col : SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) I (l - j) = 0 := by
    have key := E.local_block S.pair.left S.pair.span_left (x := I - a') (y := 0) (by omega)
      (Nat.zero_le _)
    rw [show a' + (I - a') = I by omega, show l - (a' + l' - 0) = l - j by omega] at key
    rw [key]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_range] at hp
    rw [sum_range_one]
    rcases Nat.eq_zero_or_pos p with rfl | p0
    · rw [Nat.sub_zero, ν1 _ (by omega) far, zero_mul, zero_mul]
    have z : SkewExistenceAyb.ent (cM E.connected E.span_eq) p 0 = 0 := by
      have cut : IsCut (itemWord S.pair.left It hb) (l' - 1) := by
        refine ⟨by rw [E.span_eq]; omega, ?_⟩
        have := (closedWord_wordX_wordY E.connected).height_pred
        rwa [E.span_eq] at this
      have := cM_eq_zero_of_cut E.connected E.span_eq cut (i := p) (j := l') (by omega)
        (by omega) le_rfl
      rwa [Nat.sub_self] at this
    rw [z, ite_eq_right (by omega), sub_zero, mul_zero]
  rw [own, col]

end Domain

end SkewExistenceAyb.FullDiagonal
