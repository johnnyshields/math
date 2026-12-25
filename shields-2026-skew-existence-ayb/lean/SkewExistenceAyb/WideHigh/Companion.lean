/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideHigh.Pairs
import SkewExistenceAyb.WideHigh.Ends
import SkewExistenceAyb.Wide.Main
import SkewExistenceAyb.Placements.CellSimultaneous

/-!
# The companion word in domains, and `eq:simultaneous-change`

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors` at displacement `H`.  The companion of
the pair `(A, B)` is the pair `(B, A)`: it carries the negated lists, its wide items lie at the
same places, and the smallest domain of a cell serves both words.

* `Coequal.swapped`, `lists_swapped`: the companion pair and its lists.
* `exists_twin_domain`: the smallest domain of an interval, for both words.
* `sq_sub_sq`: the difference of the squares of the two words is a value of the lists.
* `simultaneous_cells`: `eq:simultaneous-change`.
-/

namespace SkewExistenceAyb.WideHigh

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Wide SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g q M d n H : ℕ} {A B : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal A B N} [NeZero d] [NeZero g]

/-- The pair with its two words exchanged. -/
theorem swapped (h : Coequal A B N) : Coequal B A N :=
  ⟨h.right, h.left, h.schur.symm, h.span_right⟩

theorem xM_swapped (h : Coequal A B N) : (swapped h).xM = -h.xM := by
  change cM h.left h.span_left - cM h.right h.span_right
    = -(cM h.right h.span_right - cM h.left h.span_left)
  rw [neg_sub]

theorem ent_xM_swapped (h : Coequal A B N) (i j : ℕ) :
    SkewExistenceAyb.ent (swapped h).xM i j = -SkewExistenceAyb.ent h.xM i j := by
  rw [xM_swapped h]
  unfold SkewExistenceAyb.ent
  split_ifs <;> simp

omit [NeZero g] in
/-- The lists of the companion pair are the negated lists. -/
theorem lists_swapped (L : Lists h H g Φ) : Lists (swapped h) H g (fun u z => -Φ u z) where
  reach i j c := by rw [ent_xM_swapped h, L.reach i j c, neg_zero]
  arms u hu i h1 h2 h3 h4 := by rw [ent_xM_swapped h, L.arms u hu i h1 h2 h3 h4]
  blank u hu z z1 z2 := by rw [L.blank u hu z z1 z2, neg_zero]

omit [NeZero d] in
/-- **A wide item of a domain of both words is a domain of both words**, and its words are those
of the word at the same places. -/
theorem twin_child {a l a' l' : ℕ} {D D' : Diagram} (S : Domain h H g Φ a l D D')
    (T : Domain (swapped h) H g (fun u z => -Φ u z) a l D' D) (C : Chain H d g B₀ Φ)
    (I : IsPositiveItem (wordX D) (wordY D) a' (a' + l')) (hb : a' + l' < span D) (gl : g < l') :
    ∃ E E', ∃ _ : Domain h H g Φ (a + a') l' E E',
      ∃ _ : Domain (swapped h) H g (fun u z => -Φ u z) (a + a') l' E' E,
        (∀ j ≤ l', wordX E j = wordX D (a' + j) ∧ wordY E j = wordY D (a' + j)) ∧
        ∀ j ≤ l', wordX E' j = wordX D' (a' + j) ∧ wordY E' j = wordY D' (a' + j) := by
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have hD := itemWord_spec S.pair.left I hb
  obtain ⟨-, -, -, -, -, E', M, LE⟩ := S.lists.wide C lz hD I gl
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg : H < g := lt_of_lt_of_le C.lt (Nat.le_of_dvd g0 C.dvd)
  have reach : S.pair.ReachLE H := fun i j _ _ hij => S.lists.reach i j (by omega)
  obtain ⟨-, -, I'⟩ := S.pair.reach_match_item reach hD I (by omega)
  have hb' : a' + l' < span D' := by
    rw [S.pair.span_right]
    rw [S.pair.span_left] at hb
    exact hb
  obtain ⟨E₁, ⟨S₁⟩⟩ := child_words S C I hb gl
  obtain ⟨E₂, ⟨T₁⟩⟩ := child_words T (chain_neg C) I' hb' gl
  have hD' := itemWord_spec T.pair.left I' hb'
  have words : ∀ k ≤ l', wordX E' k = wordX (itemWord T.pair.left I' hb') k
      ∧ wordY E' k = wordY (itemWord T.pair.left I' hb') k := fun k hk =>
    ⟨(M.right.wordX_eq k hk).trans (hD'.wordX_eq k hk).symm,
      (M.right.wordY_eq k hk).trans (hD'.wordY_eq k hk).symm⟩
  have sp : span E' = span (itemWord T.pair.left I' hb') := M.right.span_eq.trans hD'.span_eq.symm
  have eu : uS M.right.connected = uS hD'.connected := by
    unfold uS
    rw [uA_congr M.right.connected hD'.connected sp fun k hk => by
      rw [M.right.span_eq] at hk
      exact ⟨(words k hk).1.symm, (words k hk).2.symm⟩]
  have eur : uS (isConnectedSkew_rotate M.right.connected)
      = uS (isConnectedSkew_rotate hD'.connected) := by
    unfold uS
    rw [uA_congr (isConnectedSkew_rotate M.right.connected)
      (isConnectedSkew_rotate hD'.connected)
      (span_rotate.trans (sp.trans span_rotate.symm)) fun k hk => by
        rw [span_rotate, M.right.span_eq] at hk
        have h1 : k ≤ span E' := by rw [M.right.span_eq]; exact hk
        have h2 : k ≤ span (itemWord T.pair.left I' hb') := by rw [hD'.span_eq]; exact hk
        rw [wordX_rotate M.right.connected h1, wordX_rotate hD'.connected h2,
          wordY_rotate M.right.connected h1, wordY_rotate hD'.connected h2,
          M.right.span_eq, hD'.span_eq]
        exact ⟨by rw [(words _ (Nat.sub_le _ _)).2], by rw [(words _ (Nat.sub_le _ _)).1]⟩]
  refine ⟨_, E', { pair := M.coequal
                   lists := LE
                   dvd_span := S₁.dvd_span
                   two := S₁.two
                   dvd_offset := S₁.dvd_offset
                   fit := S₁.fit
                   weights := S₁.weights
                   units := S₁.units
                   turned := S₁.turned
                   inside := S₁.inside
                   cross := S₁.cross },
    { pair := swapped M.coequal
      lists := lists_swapped LE
      dvd_span := T₁.dvd_span
      two := T₁.two
      dvd_offset := T₁.dvd_offset
      fit := T₁.fit
      weights := fun m hm => by
        have e : wS M.right.connected = wS hD'.connected := by
          unfold wS
          rw [eu, eur]
        rw [e]
        exact T₁.weights m hm
      units := fun m hm => by
        rw [eu]
        exact T₁.units m hm
      turned := fun m hm => by
        rw [eur]
        exact T₁.turned m hm
      inside := fun x j xj jl => (T₁.inside x j xj jl).trans
        (domEntry_congr hD'.connected M.right.connected hD'.span_eq M.right.span_eq
          (fun k hk => ⟨(words k hk).1.symm, (words k hk).2.symm⟩) xj)
      cross := T₁.cross },
    fun j hj => ⟨hD.wordX_eq j hj, hD.wordY_eq j hj⟩,
    fun j hj => ⟨M.right.wordX_eq j hj, M.right.wordY_eq j hj⟩⟩

omit [NeZero d] in
/-- **The smallest domain of an interval, for both words.** -/
theorem exists_twin_domain (L : Lists h H g Φ) (C : Chain H d g B₀ Φ) (hN : g ∣ N)
    (two : 2 * g ≤ N) {I J : ℕ} (JN : J ≤ N) (IJ : I ≤ J) :
    ∃ a l D D', ∃ _ : Domain h H g Φ a l D D',
      ∃ _ : Domain (swapped h) H g (fun u z => -Φ u z) a l D' D,
        a ≤ I ∧ J ≤ a + l ∧
        (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
        (∀ j ≤ l, wordX D' j = wordX B (a + j) ∧ wordY D' j = wordY B (a + j)) ∧
        (∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
          ¬(a' ≤ I - a ∧ J - a ≤ a' + l')) ∧
        ∀ a' l', IsPositiveItem (wordX D') (wordY D') a' (a' + l') → a' + l' < l → g < l' →
          ¬(a' ≤ I - a ∧ J - a ≤ a' + l') := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg : H < g := lt_of_lt_of_le C.lt (Nat.le_of_dvd g0 C.dvd)
  have key : ∀ l a D D', (S : Domain h H g Φ a l D D') →
      Domain (swapped h) H g (fun u z => -Φ u z) a l D' D →
      (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) →
      (∀ j ≤ l, wordX D' j = wordX B (a + j) ∧ wordY D' j = wordY B (a + j)) →
      a ≤ I → J ≤ a + l →
      ∃ a l D D', ∃ _ : Domain h H g Φ a l D D',
        ∃ _ : Domain (swapped h) H g (fun u z => -Φ u z) a l D' D,
          a ≤ I ∧ J ≤ a + l ∧
          (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
          (∀ j ≤ l, wordX D' j = wordX B (a + j) ∧ wordY D' j = wordY B (a + j)) ∧
          ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
            ¬(a' ≤ I - a ∧ J - a ≤ a' + l') := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro a D D' S T words words' i1 j2
      by_cases s : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l →
          g < l' → ¬(a' ≤ I - a ∧ J - a ≤ a' + l')
      · exact ⟨a, l, D, D', S, T, i1, j2, words, words', s⟩
      push Not at s
      obtain ⟨a', l', It, lt, gl, hI, hJ⟩ := s
      have hb : a' + l' < span D := by rw [S.pair.span_left]; exact lt
      obtain ⟨E, E', S', T', w, w'⟩ := twin_child S T C It hb gl
      have := It.one_le
      refine ih l' (by omega) (a + a') E E' S' T' (fun j hj => ?_) (fun j hj => ?_) (by omega)
        (by omega)
      · have v := words (a' + j) (by omega)
        rw [Nat.add_assoc]
        exact ⟨(w j hj).1.trans v.1, (w j hj).2.trans v.2⟩
      · have v := words' (a' + j) (by omega)
        rw [Nat.add_assoc]
        exact ⟨(w' j hj).1.trans v.1, (w' j hj).2.trans v.2⟩
  obtain ⟨a, l, D, D', S, T, i1, j2, w, w', small⟩ :=
    key N 0 A B (Domain.root L hN two) (Domain.root (lists_swapped L) hN two)
      (fun j _ => by rw [Nat.zero_add]; exact ⟨rfl, rfl⟩)
      (fun j _ => by rw [Nat.zero_add]; exact ⟨rfl, rfl⟩) (Nat.zero_le _) (by omega)
  refine ⟨a, l, D, D', S, T, i1, j2, w, w', small, fun a' l' It lt gl c => ?_⟩
  have reach : T.pair.ReachLE H := fun i j _ _ hij => T.lists.reach i j (by omega)
  have hb : a' + l' < span D' := by rw [T.pair.span_left]; exact lt
  obtain ⟨-, -, It'⟩ :=
    T.pair.reach_match_item reach (itemWord_spec T.pair.left It hb) It (by omega)
  exact small a' l' It' lt gl c

/-! ## `eq:simultaneous-change` -/

/-- **The difference of the squares of the two words is a value of the lists.** -/
theorem sq_sub_sq (E : Setting h H g q M d Φ B₀)
    (E' : Setting (swapped h) H g q M d (fun u z => -Φ u z) (fun i => -B₀ i)) {k x y : ℕ}
    (hk : k < M) (x0 : 0 < x) (xg : x < g) (y0 : 0 < y) (yg : y < g) (_c1 : x ≤ H + y)
    (c2 : y ≤ H + x) (ug : H + x - y < g) :
    sq E' k x y - sq E k x y = highList H Φ (H + x - y) y := by
  have g0 := E.g0
  have kN := E.cell_le hk
  obtain ⟨a, l, D, D', S, T, ak, kl, words, words', small, small'⟩ :=
    exists_twin_domain E.lists E.chain E.dvdN E.two_le (I := k * g) (J := k * g + g) kN (by omega)
  obtain ⟨α, hα⟩ := S.dvd_offset
  have αk : α ≤ k := by
    have : α * g ≤ k * g := by rw [mul_comm α, ← hα]; exact ak
    exact le_of_mul_le_mul_right this g0
  have e : (k - α) * g + a = k * g := by
    rw [hα, mul_comm g α, ← add_mul, Nat.sub_add_cancel αk]
  set κ := k - α with hκ
  have kl' : κ * g + g ≤ l := by omega
  obtain ⟨-, -, W, hW⟩ := free_cell (κ := κ) E hk S words e kl'
    fun a' l' It lt gl c => small a' l' It lt gl ⟨by omega, by omega⟩
  have val := hW x y x0 xg y0 yg
  rw [sq_of_win E hk W x0 xg y0 yg] at val
  have val' : (domBoard T).ent (κ * g + x : ℕ) (κ * g + y : ℕ) = sq E' k x y := by
    obtain ⟨-, -, W', hW'⟩ := free_cell (κ := κ) E' hk T words' e kl'
      fun a' l' It lt gl c => small' a' l' It lt gl ⟨by omega, by omega⟩
    rw [hW' x y x0 xg y0 yg, sq_of_win E' hk W' x0 xg y0 yg]
  rw [domBoard_nat S (by omega)] at val
  rw [domBoard_nat T (by omega)] at val'
  have arm := S.lists.arms (H + x - y) ug (κ * g + x) (by omega) (by omega) (by omega) (by
    by_cases c : x = y
    · refine Or.inl fun q => ?_
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left g κ), zero_add,
        ZMod.natCast_eq_zero_iff] at q
      have := Nat.le_of_dvd x0 q
      omega
    · exact Or.inr (by omega))
  rw [show l + (H + x - y) - H - (κ * g + x) = l - (κ * g + y) by omega] at arm
  have diff : SkewExistenceAyb.ent S.pair.xM (κ * g + x) (l - (κ * g + y))
      = sq E' k x y - sq E k x y := by
    rw [← val, ← val']
    have eX : S.pair.xM = cM T.pair.left T.pair.span_left - cM S.pair.left S.pair.span_left := rfl
    unfold SkewExistenceAyb.ent
    split_ifs
    · rw [eX, Matrix.sub_apply]
    · rw [sub_zero]
  rw [← diff, arm]
  unfold highList
  rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left g κ), zero_add,
    Nat.cast_sub (by omega), Nat.cast_add]
  congr 1
  ring

end SkewExistenceAyb.WideHigh
