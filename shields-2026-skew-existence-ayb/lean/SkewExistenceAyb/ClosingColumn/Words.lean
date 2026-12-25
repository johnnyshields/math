/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingColumn.Sums
import SkewExistenceAyb.Placements.CellRow
import SkewExistenceAyb.Placements.Words
import SkewExistenceAyb.Slab.Copy

/-!
# The ordered subtraction on a free closing column, from two words

`subsec:column-law`: `eq:ordered` at the positions `(N+h, c)` and at their translates by the origin
`o` of the free head, in the domain of a coequal pair, subtracted.  With `t = e + h` the direction
and `Δ i j = [C]_{o+i,o+j} - [C]_{i,j}`, what remains is `ColumnSubtraction`.

The derivative terms agree because the differentiated entry is a list of grade `N + h - r`, which is
periodic (`ColumnReading.start`), or below the reach.  The fixed terms cancel by the same lists,
apart from the bracket `eq:column-bracket`.  The quadratic terms and the grades from `b` on are
hypotheses.
-/

namespace SkewExistenceAyb.ClosingColumn

open Finset SkewExistenceAyb.Slab SkewExistenceAyb.LastColumn SkewExistenceAyb.Placements
  SkewGluing

variable {F G : Diagram} {l e b c o N : ℕ} {h : Coequal F G l}
  {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
  {Q : ℕ → ZMod b → HField} {d : ℤ}

/-- The difference of the individual entries at the head with origin `o` and at the initial
head. -/
noncomputable def headDiff (B : Board HField) (o : ℕ) (i j : ℤ) : HField :=
  B.ent ((o : ℤ) + i) ((o : ℤ) + j) - B.ent i j

/-- What the direction `d` reads on the two placements: the lists at the two starts and at the
direction, the closing of the initial head, the bracket `eq:column-bracket`, the quadratic terms
and the grades from `b` on. -/
structure ColumnReading (B : Board HField) (b c o N : ℕ) (Q : ℕ → ZMod b → HField) (d : ℤ)
    (t I₁ I₂ : ℕ) : Prop where
  dir : (t : ℤ) = B.e + d
  row₁ : (I₁ : ℤ) = o + N + d
  row₂ : (I₂ : ℤ) = N + d
  pos : 0 < t
  dir_le : t ≤ B.l
  row₁_le : I₁ ≤ B.l
  close_le : o + c ≤ B.l
  start : ∀ u < b, B.arm u I₁ = Q u ((d : ZMod b) + N - u) ∧
    B.arm u I₂ = Q u ((d : ZMod b) + N - u)
  direction : ∀ u < b, B.arm u (B.l - t) = -Q u d
  close : ∀ u < b, B.arm u (B.l - c) = -Q u (((c : ℤ) - B.e : ℤ) : ZMod b)
  bracket : ∀ u < b, (B.arm u (B.l - (o + c)) - B.arm u (B.l - c))
    * (B.ent I₁ (((o + c : ℕ) : ℤ) + t - B.e + u) - B.ent ((t : ℤ) - ((c : ℤ) - N) - u) t) = 0
  quad : quadPart B.X I₁ (B.l - (o + c)) (B.l - t) = quadPart B.X I₂ (B.l - c) (B.l - t)
  period : N + d - ((c : ℤ) - B.e) < b
  tail : ∑ u ∈ Ico b (B.e + B.l + 1),
    (B.armsZ ((o : ℤ) + N) ((c : ℤ) - N) t I₁ (o + c) u
      - B.armsZ N ((c : ℤ) - N) t I₂ c u) = 0

/-- **The ordered subtraction on a free closing column**, from the words. -/
theorem columnSubtraction_of_words {t I₁ I₂ : ℕ}
    (R : ColumnReading (h.board e hreach) b c o N Q d t I₁ I₂) :
    ColumnSubtraction b c e N Q (headDiff (h.board e hreach) o) d := by
  set B := h.board e hreach with hB
  have hBe : B.e = e := rfl
  have hBl : B.l = l := rfl
  have dir := R.dir
  have r1 := R.row₁
  have r2 := R.row₂
  have hc := R.close_le
  have hI₂l : I₂ ≤ B.l := by
    have := R.row₁_le
    omega
  have hcl : c ≤ B.l := by omega
  set U := max (B.e + B.l + 1) b with hU
  have hUl : B.e + B.l < U := by omega
  have E1 := B.ordered_armsZ (x := (o : ℤ) + N) (T := (c : ℤ) - N) (t := t) (I := I₁)
    (J := o + c) (U := U) (by omega) (by push_cast; ring) R.row₁_le hc R.pos R.dir_le hUl
  have E2 := B.ordered_armsZ (x := (N : ℤ)) (T := (c : ℤ) - N) (t := t) (I := I₂) (J := c)
    (U := U) (by omega) (by ring) hI₂l hcl R.pos R.dir_le hUl
  -- the differentiated entry is the same at the two placements
  have der : B.deriv I₁ (B.l - (o + c)) (B.l - t) = B.deriv I₂ (B.l - c) (B.l - t) := by
    refine h.board_deriv_congr hreach ?_
    by_cases htc : (t : ℤ) < (c : ℤ) - N
    · rw [hreach _ _ (by omega), hreach _ _ (by omega)]
    set w : ℕ := ((t : ℤ) - ((c : ℤ) - N)).toNat with hw
    have hwZ : (w : ℤ) = (t : ℤ) - ((c : ℤ) - N) := by omega
    have hwb : w < b := by
      have := R.period
      omega
    have key : ∀ I J : ℕ, J ≤ B.l → (I : ℤ) + B.e + (c - N) = J + t →
        B.arm w I = SkewExistenceAyb.ent h.xM I (B.l - J) := by
      intro I J hJ hIJ
      change armF (SkewExistenceAyb.ent h.xM) l e w I = _
      rw [armF, ite_eq_left (by omega), show l + w - e - I = l - J by omega]
      rfl
    rw [← key I₁ (o + c) hc (by push_cast; omega), ← key I₂ c hcl (by omega),
      (R.start w hwb).1, (R.start w hwb).2]
  rw [der, R.quad] at E1
  have sums : ∑ u ∈ range U, (B.armsZ ((o : ℤ) + N) ((c : ℤ) - N) t I₁ (o + c) u
      - B.armsZ N ((c : ℤ) - N) t I₂ c u) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact add_right_cancel (E1.symm.trans E2)
  have high : ∑ u ∈ Ico b U, (B.armsZ ((o : ℤ) + N) ((c : ℤ) - N) t I₁ (o + c) u
      - B.armsZ N ((c : ℤ) - N) t I₂ c u) = 0 := by
    have hbU : b ≤ U := le_max_right _ _
    rcases le_total b (B.e + B.l + 1) with hle | hle
    · rw [show U = B.e + B.l + 1 from max_eq_left hle]
      exact R.tail
    · rw [show U = b from max_eq_right hle, Ico_self, sum_empty]
  rw [← sum_range_add_sum_Ico _ (show b ≤ U from le_max_right _ _), high, add_zero] at sums
  unfold ColumnSubtraction
  rw [← sum_add_distrib]
  refine sums.symm.trans (sum_congr rfl fun u hu => ?_)
  have hub := mem_range.1 hu
  have a1 := (R.start u hub).1
  have a2 := (R.start u hub).2
  have a3 := R.direction u hub
  have a4 := R.close u hub
  have a5 := R.bracket u hub
  have m1 : B.ent ((o : ℤ) + N - u) ((o + c : ℕ) : ℤ) - B.ent ((N : ℤ) - u) (c : ℕ)
      = headDiff B o ((N : ℤ) - u) c := by
    unfold headDiff
    rw [Nat.cast_add, add_sub_assoc]
  have m2 : B.ent I₁ (((o + c : ℕ) : ℤ) + t - B.e + u) - B.ent I₂ ((c : ℤ) + t - B.e + u)
      = headDiff B o ((N : ℤ) + d) ((c : ℤ) + d + u) := by
    unfold headDiff
    rw [r1, r2]
    congr 2
    · ring
    · push_cast
      omega
    · omega
  unfold Board.armsZ
  rw [a1, a2, a3, ← m1, ← m2, show e = B.e from rfl]
  rw [show B.e = e from rfl] at a4 a5 ⊢
  rw [a4] at a5 ⊢
  linear_combination -a5

/-- **The nonzero rows of a free closing column of two words.**  With `c_y = Δ y c` and `J` the
least nonzero row, the rows are `A_{t_i}`, `m ≤ i ≤ k`, strictly decreasing in `i`.  On each
direction `eq:column-direction` the words are asked for `ColumnReading` and for the vanishing of
the second arm past the closing column. -/
theorem column_rows_of_words (C : ColumnData) {Q : ℕ → ZMod C.b → HField}
    (he : e = C.e)
    (hQ : SlabLists C.b C.d C.c C.e Q)
    (hsucc : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1)))
    (hw : NestedRows C fun y : ℕ => headDiff (h.board e hreach) o y C.c)
    {J : ℕ} (hJ : J ∈ activeRows C.c fun y : ℕ => headDiff (h.board e hreach) o y C.c)
    (least : ∀ y ∈ activeRows C.c fun y : ℕ => headDiff (h.board e hreach) o y C.c, J ≤ y)
    (read : ∀ N, J ≤ N → N < 2 * J → N < C.b → ∀ d : ℤ, 1 ≤ (C.e : ℤ) + d →
      (C.e : ℤ) + d ≤ C.b → 0 < (N : ℤ) + d → (N : ℤ) + d < C.b + ((C.c : ℤ) - C.e) →
      ¬(C.b : ℤ) ∣ (N : ℤ) + d → (C.e : ℤ) + d ≠ C.c →
      (∃ t I₁ I₂, ColumnReading (h.board e hreach) C.b C.c o N Q d t I₁ I₂) ∧
        ∀ u < C.b, 0 < d + u →
          headDiff (h.board e hreach) o ((N : ℤ) + d) ((C.c : ℤ) + d + u)
            * (Q u ((((C.c : ℤ) - C.e : ℤ)) : ZMod C.b) + Q u d) = 0)
    (cut : ∀ i : ℤ, i < 0 → headDiff (h.board e hreach) o i C.c = 0)
    (depth : ∀ i j : ℤ, 0 < i → j < C.c → headDiff (h.board e hreach) o i j ≠ 0 →
      (J : ℤ) ≤ i ∧ (J : ℤ) ≤ C.c - j) :
    ∃ m ≤ C.k, (activeRows C.c fun y : ℕ => headDiff (h.board e hreach) o y C.c)
        = (Icc m C.k).image (fun i => C.site (C.t i)) ∧
      (∀ i ∈ Icc m C.k, RowAt C i (C.site (C.t i))) ∧
      StrictAntiOn (fun i => C.site (C.t i)) (Set.Icc m C.k) := by
  refine column_rows_of_subtraction C hQ hsucc hw hJ least
    (fun N h1 h2 h3 d e1 e2 e3 e4 e5 e6 => ?_) cut depth
  obtain ⟨⟨t, I₁, I₂, R⟩, beyond⟩ := read N h1 h2 h3 d e1 e2 e3 e4 e5 e6
  exact ⟨he ▸ columnSubtraction_of_words R, beyond⟩

/-! ### The hypotheses hold -/

/-- A word compared with itself, with zero lists, satisfies the reading (a degenerate witness). -/
theorem columnReading_nonvacuous :
    ∃ (l : ℕ) (F : Diagram) (h : Coequal F F l)
      (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0),
      ColumnReading (h.board 0 hreach) 8 3 2 2 (fun _ _ => 0) 1 1 5 3 := by
  obtain ⟨F, D, hF, hs, -⟩ := SkewExistenceAyb.Slab.ent_eq_of_items_nonvacuous
  obtain ⟨h, hreach, harm⟩ := Coequal.self_instance hF hs 0
  have z : ∀ i j, SkewExistenceAyb.ent h.xM i j = 0 := by
    intro i j
    have hX : h.xM = 0 := sub_self (cM h.left h.span_left)
    unfold SkewExistenceAyb.ent
    rw [hX]
    split_ifs <;> rfl
  have q : ∀ a b k, quadPart (h.board 0 hreach).X a b k = 0 := by
    intro a b k
    change quadPart (SkewExistenceAyb.ent h.xM) a b k = 0
    simp [quadPart, z]
  refine ⟨7, F, h, hreach, ?_⟩
  have hl : (h.board 0 hreach).l = 7 := rfl
  have he : (h.board 0 hreach).e = 0 := rfl
  refine ⟨by rw [he]; rfl, rfl, rfl, by norm_num, by omega, by omega, by omega,
    fun u _ => by simp [harm], fun u _ => by simp [harm], fun u _ => by simp [harm],
    fun u _ => by simp [harm], by rw [q, q], by rw [he]; norm_num, ?_⟩
  refine sum_eq_zero fun u _ => ?_
  simp [Board.armsZ, harm]

end SkewExistenceAyb.ClosingColumn
