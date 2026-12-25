/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Shifted

/-!
# The smallest domains of a cell for a pair and for the swapped pair

`shields-2026-skew-existence-ayb.tex`, `subsec:full-domains`.  A wide positive item of one word of
a domain is a positive item of the other: its extreme entry is longer than the reach, hence shared,
and it forbids an interior cut.  So the smallest domains of a cell for `(A, B)` and for `(B, A)`
have the same range.

* `wide_positive`: a wide positive item of the first word of a domain is one of the second.
* `exists_mirrored_domains`: smallest domains of one range for the pair and the swapped pair.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewExistenceAyb.Wide SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

variable {N g d H : ℕ} {A B F G : Diagram} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}
  {h : Coequal F G N} [NeZero g]

/-- **A wide item of a domain**: it is a positive item of the second word, and it is a domain
whose words are those of the two words of the parent. -/
theorem wide_positive (C : Chain H d g B₀ Φ) {a l a' l' : ℕ} {D D' : Diagram}
    (S : Domain h H g Φ a l D D') (I : IsPositiveItem (wordX D) (wordY D) a' (a' + l'))
    (lt : a' + l' < l) (gl : g < l') :
    IsPositiveItem (wordX D') (wordY D') a' (a' + l') ∧
      ∃ E E', ∃ _ : Domain h H g Φ (a + a') l' E E',
        (∀ j ≤ l', wordX E j = wordX D (a' + j) ∧ wordY E j = wordY D (a' + j)) ∧
        ∀ j ≤ l', wordX E' j = wordX D' (a' + j) ∧ wordY E' j = wordY D' (a' + j) := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg : H < g := lt_of_lt_of_le C.lt (Nat.le_of_dvd g0 C.dvd)
  have hb : a' + l' < span D := by rw [S.pair.span_left]; exact lt
  have lz : (l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_span
  have hD := itemWord_spec S.pair.left I hb
  obtain ⟨da, dl, two, ν1, μ1, E', M, LE⟩ := S.lists.wide C lz hD I gl
  have a1 := I.one_le
  -- the extreme entry is longer than the reach
  have row := hD.opening_row S.pair.left S.pair.span_left (y := 0) (Nat.zero_le _)
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu hD S.pair.left).2,
    one_mul, Nat.sub_zero] at row
  have ne : SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) a' (l - (a' + l')) ≠ 0 := by
    rw [row, neg_ne_zero]
    exact inv_ne_zero (chi_ne_zero hD.connected)
  have ne' : SkewExistenceAyb.ent (cM S.pair.right S.pair.span_right) a' (l - (a' + l')) ≠ 0 := by
    have z : SkewExistenceAyb.ent S.pair.xM a' (l - (a' + l')) = 0 :=
      S.lists.reach _ _ (by omega)
    have e : S.pair.xM = cM S.pair.right S.pair.span_right - cM S.pair.left S.pair.span_left := rfl
    have split : SkewExistenceAyb.ent S.pair.xM a' (l - (a' + l'))
        = SkewExistenceAyb.ent (cM S.pair.right S.pair.span_right) a' (l - (a' + l'))
          - SkewExistenceAyb.ent (cM S.pair.left S.pair.span_left) a' (l - (a' + l')) := by
      unfold SkewExistenceAyb.ent
      split_ifs
      · rw [e, Matrix.sub_apply]
      · rw [sub_zero]
    rw [split, sub_eq_zero] at z
    rwa [z]
  have pos : IsPositiveItem (wordX D') (wordY D') a' (a' + l') := by
    refine ⟨I.one_le, I.lt, M.right.cut_left.2, M.right.cut_right.2, fun k k1 k2 => ?_⟩
    have kl : k < SkewGluing.span D' := by rw [S.pair.span_right]; omega
    have p := (closedWord_wordX_wordY S.pair.right).height_pos k kl
    by_contra c
    refine ne' (cM_eq_zero_of_cut S.pair.right S.pair.span_right (c := k) ⟨kl, ?_⟩ k1 k2
      (by omega))
    change wordHeight (wordX D') (wordY D') k = 1
    omega
  refine ⟨pos, itemWord S.pair.left I hb, E', ?_⟩
  have al : a' + l' < l := lt
  have inside : ∀ x j, x < j → j ≤ l' → domEntry g F h.left (a + a' + x) (a + a' + j)
      = domEntry g (itemWord S.pair.left I hb) M.coequal.left x j := by
    intro x j xj jl
    have W : FullDiagonal.Wide D g (a' + x) (a' + j) a' l' := ⟨I, hb, gl, by omega, by omega⟩
    rw [Nat.add_assoc, Nat.add_assoc, S.inside _ _ (by omega) (by omega),
      domEntry_item S.pair.left (by omega) W, show a' + x - a' = x by omega,
      show a' + j - a' = j by omega]
  have one : ∀ {X : Diagram} (hX : IsConnectedSkew X),
      PowerSeries.constantCoeff (uS hX) = 1 := fun hX => by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  refine ⟨{ pair := M.coequal
            lists := LE
            dvd_span := dl
            two := two
            dvd_offset := Nat.dvd_add S.dvd_offset da
            fit := by have := S.fit; omega
            weights := fun m hm =>
              (Offsets.coeff_wS_inv_item hD S.pair.left ν1 μ1 m hm).trans (S.weights m hm)
            units := fun m hm => (coeff_of_gauge (one _) (one _) ν1 m hm).trans (S.units m hm)
            turned := fun m hm => (coeff_of_gauge (one _) (one _) μ1 m hm).trans (S.turned m hm)
            inside := inside
            cross := fun x j xj jN c => ?_ },
    fun j jl => ⟨hD.wordX_eq j jl, hD.wordY_eq j jl⟩,
    fun j jl => ⟨M.right.wordX_eq j jl, M.right.wordY_eq j jl⟩⟩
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

/-- **Smallest domains of one range** for the pair and for the swapped pair. -/
theorem exists_mirrored_domains {h₁ : Coequal A B N} {h₂ : Coequal B A N}
    {Ψ : ℕ → ZMod g → HField} {B₁ : ZMod d → HField} (C : Chain H d g B₀ Φ)
    (C' : Chain H d g B₁ Ψ) (L : Lists h₁ H g Φ) (L' : Lists h₂ H g Ψ) (hN : g ∣ N)
    (two : 2 * g ≤ N) {I J : ℕ} (JN : J ≤ N) (IJ : I ≤ J) :
    ∃ a l D D' E E', ∃ _ : Domain h₁ H g Φ a l D D', ∃ _ : Domain h₂ H g Ψ a l E E',
      a ≤ I ∧ J ≤ a + l ∧
      (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
      (∀ j ≤ l, wordX D' j = wordX E j ∧ wordY D' j = wordY E j) ∧
      (∀ j ≤ l, wordX E j = wordX B (a + j) ∧ wordY E j = wordY B (a + j)) ∧
      (∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
        ¬(a' ≤ I - a ∧ J - a ≤ a' + l')) ∧
      ∀ a' l', IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l → g < l' →
        ¬(a' ≤ I - a ∧ J - a ≤ a' + l') := by
  -- the items of a word depend only on its closed words
  have move : ∀ {X Y : Diagram} {l a' l' : ℕ}, (∀ j ≤ l, wordX X j = wordX Y j ∧
        wordY X j = wordY Y j) → a' + l' < l →
      IsPositiveItem (wordX X) (wordY X) a' (a' + l') →
        IsPositiveItem (wordX Y) (wordY Y) a' (a' + l') := by
    intro X Y l a' l' w lt I
    have e : ∀ k ≤ a' + l', wordHeight (wordX Y) (wordY Y) k
        = wordHeight (wordX X) (wordY X) k := fun k hk => by
      unfold wordHeight
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [(w i (by omega)).1, (w i (by omega)).2]
    have a1 := I.one_le
    have al := I.lt
    exact ⟨I.one_le, I.lt, (e _ (by omega)).trans I.cut, (e _ le_rfl).trans I.ret,
      fun k k1 k2 => (e k (by omega)).symm ▸ I.above k k1 k2⟩
  have key : ∀ l a D D' E E', Domain h₁ H g Φ a l D D' → Domain h₂ H g Ψ a l E E' →
      (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) →
      (∀ j ≤ l, wordX D' j = wordX B (a + j) ∧ wordY D' j = wordY B (a + j)) →
      (∀ j ≤ l, wordX E j = wordX B (a + j) ∧ wordY E j = wordY B (a + j)) →
      (∀ j ≤ l, wordX E' j = wordX A (a + j) ∧ wordY E' j = wordY A (a + j)) →
      a ≤ I → J ≤ a + l →
      ∃ a l D D' E E', ∃ _ : Domain h₁ H g Φ a l D D', ∃ _ : Domain h₂ H g Ψ a l E E',
        a ≤ I ∧ J ≤ a + l ∧
        (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
        (∀ j ≤ l, wordX D' j = wordX E j ∧ wordY D' j = wordY E j) ∧
        (∀ j ≤ l, wordX E j = wordX B (a + j) ∧ wordY E j = wordY B (a + j)) ∧
        (∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
          ¬(a' ≤ I - a ∧ J - a ≤ a' + l')) ∧
        ∀ a' l', IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l → g < l' →
          ¬(a' ≤ I - a ∧ J - a ≤ a' + l') := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro a D D' E E' S S' wD wD' wE wE' i1 j2
      have DE : ∀ j ≤ l, wordX D' j = wordX E j ∧ wordY D' j = wordY E j := fun j jl =>
        ⟨(wD' j jl).1.trans (wE j jl).1.symm, (wD' j jl).2.trans (wE j jl).2.symm⟩
      have E'D : ∀ j ≤ l, wordX E' j = wordX D j ∧ wordY E' j = wordY D j := fun j jl =>
        ⟨(wE' j jl).1.trans (wD j jl).1.symm, (wE' j jl).2.trans (wD j jl).2.symm⟩
      -- descend along a wide item of both first words
      have down : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') →
          IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l → g < l' →
          a' ≤ I - a → J - a ≤ a' + l' →
          ∃ a l D D' E E', ∃ _ : Domain h₁ H g Φ a l D D', ∃ _ : Domain h₂ H g Ψ a l E E',
            a ≤ I ∧ J ≤ a + l ∧
            (∀ j ≤ l, wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j)) ∧
            (∀ j ≤ l, wordX D' j = wordX E j ∧ wordY D' j = wordY E j) ∧
            (∀ j ≤ l, wordX E j = wordX B (a + j) ∧ wordY E j = wordY B (a + j)) ∧
            (∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l → g < l' →
              ¬(a' ≤ I - a ∧ J - a ≤ a' + l')) ∧
            ∀ a' l', IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l → g < l' →
              ¬(a' ≤ I - a ∧ J - a ≤ a' + l') := by
        intro a' l' It It' lt gl c1 c2
        have a1 := It.one_le
        obtain ⟨-, X, X', T, x, x'⟩ := wide_positive C S It lt gl
        obtain ⟨-, Y, Y', T', y, y'⟩ := wide_positive C' S' It' lt gl
        have shift : ∀ {P Q R : Diagram} , (∀ j ≤ l', wordX P j = wordX Q (a' + j) ∧
              wordY P j = wordY Q (a' + j)) →
            (∀ j ≤ l, wordX Q j = wordX R (a + j) ∧ wordY Q j = wordY R (a + j)) →
            ∀ j ≤ l', wordX P j = wordX R (a + a' + j) ∧ wordY P j = wordY R (a + a' + j) := by
          intro P Q R p q j jl
          have r := q (a' + j) (by omega)
          rw [Nat.add_assoc]
          exact ⟨(p j jl).1.trans r.1, (p j jl).2.trans r.2⟩
        exact ih l' (by omega) (a + a') X X' Y Y' T T' (shift x wD) (shift x' wD')
          (shift y wE) (shift y' wE') (by omega) (by omega)
      by_cases s : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l →
          g < l' → ¬(a' ≤ I - a ∧ J - a ≤ a' + l')
      · by_cases s' : ∀ a' l', IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l →
            g < l' → ¬(a' ≤ I - a ∧ J - a ≤ a' + l')
        · exact ⟨a, l, D, D', E, E', S, S', i1, j2, wD, DE, wE, s, s'⟩
        push Not at s'
        obtain ⟨a', l', It', lt, gl, c1, c2⟩ := s'
        have It := move E'D lt (wide_positive C' S' It' lt gl).1
        exact down a' l' It It' lt gl c1 c2
      push Not at s
      obtain ⟨a', l', It, lt, gl, c1, c2⟩ := s
      have It' := move DE lt (wide_positive C S It lt gl).1
      exact down a' l' It It' lt gl c1 c2
  have at0 : ∀ {X : Diagram}, ∀ j ≤ N, wordX X j = wordX X (0 + j) ∧ wordY X j = wordY X (0 + j) :=
    fun j _ => by rw [Nat.zero_add]; exact ⟨rfl, rfl⟩
  exact key N 0 A B B A (Domain.root L hN two) (Domain.root L' hN two) at0 at0 at0 at0
    (Nat.zero_le _) (by omega)

end SkewExistenceAyb.WideCross
