/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoOffsetsStatement
import SkewExistenceAyb.Boundary.Width
import SkewExistenceAyb.Boundary.Words
import SkewExistenceAyb.History.Ends

/-!
# `lem:wrapped-copy`: its statement and last step

The wrapped comparison at the least step: `b = d`, `0 ≤ c < e < b`, `N ≡ c (mod b)`, the lists
`eq:shorter-lists` at `h = e` and `H = e - c`, and a matched maximal proper item with one of two
placements.  The lemma is **not proved**: the descent which leaves at most two varying labeled
residues is the missing part.  `wrappedCopy_of_descent` is its last step, by `lem:two-positions`.
-/

namespace SkewExistenceAyb.Cutoffs

open SkewExistenceAyb SkewGluing SkewRestorationClock SkewRestorationClock.Words
  SkewExistenceAyb.History

/-- `eq:shorter-lists` at the least step, the width `c` possibly zero: the fields of
`Placements.ShorterLists` at `d = b` without positivity of the width. -/
structure WrappedLists {F G : Diagram} {N : ℕ} (h : Coequal F G N) (H b c : ℕ)
    (Fu : ℕ → ZMod b → HField) : Prop where
  step : H + 2 * c + 3 ≤ b
  span : c ≤ N ∧ b ∣ N - c
  reach : ∀ i j, i + j + (H + c) < N → SkewExistenceAyb.ent h.turn.xM i j = 0
  lists : ∀ u < b, ∀ i : ℕ, 0 < i → u ≤ H + c + i → i + (H + c) < N + u →
    (u = H → ¬b ∣ i) → i ≤ N →
    SkewExistenceAyb.ent h.turn.xM i (N + u - (H + c) - i) = Fu u i
  reflect : ∀ u < b, ∀ z : ZMod b, Fu u (u - H - z) = -Fu u z
  lead_least : ∀ p : ZMod b, Function.Periodic (Fu 0) p → b ∣ p.val
  lead_blank : ∀ z : ℤ, -((H + c : ℕ) : ℤ) ≤ z → z ≤ c → Fu 0 z = 0
  lower_blank : ∀ u < H + c, ∀ z : ℤ,
    ((u : ℤ) - (H + c : ℕ) ≤ z ∧ z ≤ -1) ∨ ((u : ℤ) - H < z ∧ z ≤ c)
      ∨ (u < H ∧ (u : ℤ) - H ≤ z ∧ z ≤ 0) → (u = H → ¬(b : ℤ) ∣ z) → Fu u z = 0

/-- At a positive width the lists of `lem:two-offsets` at `d = b` are wrapped lists. -/
theorem WrappedLists.of_shorter {F G : Diagram} {N H b c : ℕ} {h : Coequal F G N}
    {Fu : ℕ → ZMod b → HField} (S : Placements.ShorterLists h H b c b Fu) :
    WrappedLists h H b c Fu :=
  ⟨S.step, S.span, S.reach, S.lists, S.reflect, S.lead_least, S.lead_blank, S.lower_blank⟩

/-- **`eq:owner-square`** on a word of span `N`, at the item `[a, a + l]`, through relative `b`. -/
def OwnerSquare (A : Diagram) (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N) (a l b : ℕ) :
    Prop :=
  ∀ i j, 0 < i → i < b → 0 < j → j ≤ N - a →
    SkewExistenceAyb.ent (cM hA hN) (a + i) (N - (a + j))
        = SkewExistenceAyb.ent (cM hA hN) i (N - j) ∧
      (l < j → SkewExistenceAyb.ent (cM hA hN) i (N - j) = 0)

/-- The data of `lem:wrapped-copy`. -/
structure WrappedData {F G D D' : Diagram} {N : ℕ} (h : Coequal F G N) (b c e a l : ℕ)
    (Fu : ℕ → ZMod b → HField) : Prop where
  c_lt : c < e
  e_lt : e < b
  lists : WrappedLists h (e - c) b c Fu
  item : Matched (D := D) (D' := D') h a l
  maximal : ∀ a' l', IsPositiveItem (wordX F) (wordY F) a' (a' + l') → a' + l' < N → a' ≤ a →
    a + l ≤ a' + l' → a' = a ∧ l' = l
  left_dvd : b ∣ a
  right_dvd : b ∣ N - (a + l)
  left_margin : b ≤ a
  right_margin : a + l + b ≤ N
  /-- A long item with both gauges one, or an item of width `b + c` with a double margin and the
  owner square on both words and on their turns. -/
  placement :
    (2 * b + c ≤ l ∧ CalibratedItem F h.left b a l D ∧ CalibratedItem G h.right b a l D') ∨
    (l = b + c ∧ (2 * b ≤ a ∨ a + l + 2 * b ≤ N) ∧
      OwnerSquare F h.left h.span_left a l b ∧ OwnerSquare G h.right h.span_right a l b ∧
      OwnerSquare (rotate F) (isConnectedSkew_rotate h.left)
        (span_rotate.trans h.span_left) (N - (a + l)) l b ∧
      OwnerSquare (rotate G) (isConnectedSkew_rotate h.right)
        (span_rotate.trans h.span_right) (N - (a + l)) l b)

/-- The conclusion: a proper legal chart of `F` at `b`, of width `c`. -/
def ChartAt (F : Diagram) (b c : ℕ) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b ∧ χ.ω.width = c

/-- **`lem:wrapped-copy`.**  Not proved. -/
def WrappedCopyStatement : Prop :=
  ∀ (F G D D' : Diagram) (N b c e a l : ℕ) (h : Coequal F G N) (Fu : ℕ → ZMod b → HField),
    WrappedData (D := D) (D' := D') h b c e a l Fu → ChartAt F b c

/-- The descent of `lem:wrapped-copy`: at most two labeled residues vary.  Not proved. -/
def WrappedDescentStatement : Prop :=
  ∀ (F G D D' : Diagram) (N b c e a l : ℕ) (h : Coequal F G N) (Fu : ℕ → ZMod b → HField),
    WrappedData (D := D) (D' := D') h b c e a l Fu → (diagramVariesSet F b).card ≤ 2

/-- **The last step of `lem:wrapped-copy`**, by `lem:two-positions`. -/
theorem wrappedCopy_of_descent (descent : WrappedDescentStatement) : WrappedCopyStatement := by
  intro F G D D' N b c e a l h Fu W
  have ce := W.c_lt
  have eb := W.e_lt
  have cN := W.lists.span.1
  have dv := W.lists.span.2
  have b2 : 2 ≤ b := by omega
  have lM := W.left_margin
  have rM := W.right_margin
  have hl : c ≤ l := by
    rcases W.placement with h | h
    · omega
    · omega
  have M2 : 2 ≤ (N - c) / b :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hN : span F = (N - c) / b * b + c := by
    rw [Nat.div_mul_cancel dv, h.span_left]
    omega
  obtain ⟨-, χ, proper, chart, period, width, -⟩ :=
    two_positions h.left b2 M2 (by omega) hN (descent F G D D' N b c e a l h Fu W)
  exact ⟨χ, proper, chart, period, width⟩

end SkewExistenceAyb.Cutoffs
