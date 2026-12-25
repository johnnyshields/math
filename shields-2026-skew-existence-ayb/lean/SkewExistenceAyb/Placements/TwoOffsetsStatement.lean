/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Domains
import SkewExistenceAyb.Boundary.Active
import SkewExistenceAyb.Boundary.Oriented
import SkewExistenceAyb.FullDiagonal.DomainMoves
import SkewExistenceAyb.Caps.Ends

/-!
# `lem:two-offsets` and `lem:two-caps`

Statements only; none is proved here.

* `TwoOffsetsLongStatement`: `lem:two-offsets`, `H = 0`, on one board through a large maximal
  proper interval.
* `TwoOffsetsHeadsStatement`: `lem:two-offsets` through natural weak heads on both headings.
* `TwoCapsStatement`: `lem:two-caps`, concluding `OrderedTemplate`.

`NaturalHead` is the reading of "a natural weak head with both cuts, contained in the initial
fragment with its after-cut, with the same pieces at every following opening through relative
`b - 1`, through each true closing".
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- The measurements `eq:shorter-lists` with `h = H + c`: `F u` is the list of grade `u < b` of
the other reading `Y = h.turn.xM`, `[Y]_{i,i+H+c-u} = F u i`, on the positive exponent pairs `i ≤ N`
(off
the `b`-grid at grade `H > 0`, and at grade `0` when `H = 0`), with its reflection, the period and
blanks of the leading list, and the blanks of the lower grades. -/
structure ShorterLists {F G : Diagram} {N : ℕ} (h : Coequal F G N) (H b c d : ℕ)
    (Fu : ℕ → ZMod b → HField) : Prop where
  width : 0 < c
  step : H + 2 * c + 3 ≤ d
  dvd : d ∣ b
  span : c ≤ N ∧ b ∣ N - c
  reach : ∀ i j, i + j + (H + c) < N → SkewExistenceAyb.ent h.turn.xM i j = 0
  lists : ∀ u < b, ∀ i : ℕ, 0 < i → u ≤ H + c + i → i + (H + c) < N + u →
    (u = H → ¬b ∣ i) → i ≤ N →
    SkewExistenceAyb.ent h.turn.xM i (N + u - (H + c) - i) = Fu u i
  reflect : ∀ u < b, ∀ z : ZMod b, Fu u (u - H - z) = -Fu u z
  lead_period : Function.Periodic (Fu 0) (d : ZMod b)
  lead_least : ∀ p : ZMod b, Function.Periodic (Fu 0) p → d ∣ p.val
  lead_blank : ∀ z : ℤ, -((H + c : ℕ) : ℤ) ≤ z → z ≤ c → Fu 0 z = 0
  lower_blank : ∀ u < H + c, ∀ z : ℤ,
    ((u : ℤ) - (H + c : ℕ) ≤ z ∧ z ≤ -1) ∨ ((u : ℤ) - H < z ∧ z ≤ c)
      ∨ (u < H ∧ (u : ℤ) - H ≤ z ∧ z ≤ 0) → (u = H → ¬(b : ℤ) ∣ z) → Fu u z = 0

/-- The growth of `lem:two-offsets`: from `d`, the least multiple of each step `D` dividing `b`
which preserves the lists of grades `0 < u < D`, at grade `H` only on the classes off the
`D`-grid. -/
inductive OffsetGrowth {b : ℕ} (Fu : ℕ → ZMod b → HField) (H d : ℕ) : ℕ → Prop
  | base : OffsetGrowth Fu H d d
  | step {D E : ℕ} (prev : OffsetGrowth Fu H d D) (DE : D ∣ E) (Eb : E ∣ b)
      (keeps : ∀ u, 0 < u → u < D → ∀ r : ZMod b,
        (u = H → ZMod.castHom (DE.trans Eb) (ZMod D) r ≠ 0) → Fu u (r + E) = Fu u r)
      (least : ∀ E', D ∣ E' → E' ∣ b →
        (∀ u, 0 < u → u < D → ∀ r : ZMod b,
          (u = H → ZMod.castHom (DE.trans Eb) (ZMod D) r ≠ 0) → Fu u (r + E') = Fu u r) →
        E ∣ E') :
      OffsetGrowth Fu H d E

/-- A natural weak head of width `c` at `Q`, read on one word: cuts before and after it, its mask
inside that of the initial fragment, which has its after-cut, and the word repeating after the
head at distance `Q`, through the closing of every item opened before relative `b`. -/
structure NaturalHead (A : Diagram) (N Q c b : ℕ) : Prop where
  cut_before : heightB A (Q - 1) = 1
  cut_after : heightB A (Q + c) = 1
  initial_cut : heightB A c = 1
  contained : Caps.labels A Q c ⊆ Caps.labels A 0 c
  continuation : ∃ L, c < L ∧ b ≤ L ∧ Q + L ≤ N ∧ IsCut A (L - 1) ∧
    (∀ k, c < k → k < L → wordX A (Q + k) = wordX A k ∧ wordY A (Q + k) = wordY A k) ∧
    ∀ a e, IsPositiveItem (wordX A) (wordY A) a e → a < b → e < L

/-- The first placement of `lem:two-offsets`: a maximal proper interval of width at least
`3b + c` with margins at least `2b`; at `d = b` width `2b + c` with `N ≥ 5b + c` is enough. -/
def LongInterval (F : Diagram) (N b c d : ℕ) : Prop :=
  ∃ a l, IsPositiveItem (wordX F) (wordY F) a (a + l) ∧ a + l < N ∧
    (∀ a' l', IsPositiveItem (wordX F) (wordY F) a' (a' + l') → a' + l' < N → a' ≤ a →
      a + l ≤ a' + l' → a' = a ∧ l' = l) ∧
    2 * b ≤ a ∧ a + l + 2 * b ≤ N ∧
    (3 * b + c ≤ l ∨ d = b ∧ 2 * b + c ≤ l ∧ 5 * b + c ≤ N)

/-- **`lem:two-offsets`, first case.**  Not proved here. -/
def TwoOffsetsLongStatement : Prop :=
  ∀ (F G : Diagram) (N b c d : ℕ) (h : Coequal F G N) (Fu : ℕ → ZMod b → HField),
    IsConnectedSkew F → ShorterLists h 0 b c d Fu → OffsetGrowth Fu 0 d b →
      LongInterval F N b c d →
        ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b ∧ χ.ω.width = c

/-- **`lem:two-offsets`, natural heads.**  Not proved here. -/
def TwoOffsetsHeadsStatement : Prop :=
  ∀ (F G : Diagram) (N H b c d Q : ℕ) (h : Coequal F G N) (Fu : ℕ → ZMod b → HField),
    IsConnectedSkew F → ShorterLists h H b c d Fu → OffsetGrowth Fu H d b →
    b ≤ Q → b ∣ Q → 2 * Q + 3 * b + c ≤ N →
    NaturalHead F N Q c b → NaturalHead G N Q c b →
    NaturalHead (rotate F) N Q c b → NaturalHead (rotate G) N Q c b →
      ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b ∧ χ.ω.width = c

/-! ## `lem:two-caps` -/

/-- The measurements of `subsec:cap-read` on the other reading `X = h.turn.xM`, at the positive
center `η = c - a`: reach at most `η` at the openings `0 < i < t + b`, the profiles
`f v i = [X]_{i,i+η-v}` with centers `a + v`, the exceptional grade `b - a` on the `b`-grid, the
least period and the blanks. -/
structure CapLists {F G : Diagram} {N : ℕ} (h : Coequal F G N) (t b c d a : ℕ)
    (f : ℕ → ZMod b → HField) : Prop where
  pos : 0 < a
  le : a ≤ c
  lt : c < d
  dvd : d ∣ b
  room : 2 * b ≤ t
  reach : ∀ i T, 0 < i → i < t + b → c - a < T → i + T ≤ N →
    SkewExistenceAyb.ent h.turn.xM i (N - (i + T)) = 0
  lists : ∀ v < b, ∀ i, 0 < i → i < t + b → v ≤ c - a + i → i + (c - a) ≤ N + v →
    ¬(v = b - a ∧ b ∣ i) → i ≤ N →
    SkewExistenceAyb.ent h.turn.xM i (N - (i + (c - a) - v)) = f v i
  reflect : ∀ v < b, ∀ z : ZMod b, f v (a + v - z) = -f v z
  lead_period : Function.Periodic (f 0) (d : ZMod b)
  lead_least : ∀ p : ZMod b, Function.Periodic (f 0) p → d ∣ p.val
  lead_blank : ∀ z : ℤ, (-((c - a : ℕ) : ℤ) ≤ z ∧ z ≤ -1) ∨ ((a : ℤ) < z ∧ z ≤ c) → f 0 z = 0
  lower_blank : ∀ v < c - a, ∀ z : ℤ,
    ((v : ℤ) - (c - a : ℕ) ≤ z ∧ z ≤ -1) ∨ ((a : ℤ) + v < z ∧ z ≤ c) → f v z = 0

/-- The restricted growth of `lem:two-caps`: from `d`, the least multiple of each step `D`
preserving the profiles of grades below `D`, omitting the `D`-grid outputs at `v = D - a`. -/
inductive CapGrowth {b : ℕ} (f : ℕ → ZMod b → HField) (a d : ℕ) : ℕ → Prop
  | base : CapGrowth f a d d
  | step {D E : ℕ} (prev : CapGrowth f a d D) (DE : D ∣ E) (Eb : E ∣ b)
      (keeps : ∀ v < D, ∀ r : ZMod b,
        (v = D - a → ZMod.castHom (DE.trans Eb) (ZMod D) r ≠ 0) → f v (r + E) = f v r)
      (least : ∀ E', D ∣ E' → E' ∣ b →
        (∀ v < D, ∀ r : ZMod b,
          (v = D - a → ZMod.castHom (DE.trans Eb) (ZMod D) r ≠ 0) → f v (r + E') = f v r) →
        E ∣ E') :
      CapGrowth f a d E

/-- The same ordered template at `b` with end masks `U` and `L`: the two words of span `t + c` have
a common template at `b` (all slots but the same two constant, with common constants), each with
initial mask `U` on `c + 1` sites and final mask `L` on the last `c + 1`. -/
structure OrderedTemplate (b t c : ℕ) (U L : Finset (ℕ × Bool)) (P Z : Diagram) : Prop where
  common : CommonTemplate b P Z
  initialP : Caps.labels P 0 c = U
  finalP : Caps.labels P t c = L
  initialZ : Caps.labels Z 0 c = U
  finalZ : Caps.labels Z t c = L

/-- **`lem:two-caps`**: under `lem:cap-input` and the measurements of `subsec:cap-read`, the two
end pieces have the same ordered template at `b`, width `c`, with end masks the initial and final
masks of the word.  Not proved here.  `P` and `Z = rotate Zs` are any end
pieces of the comparison whose final, respectively initial, masks are those of the word. -/
def TwoCapsStatement : Prop :=
  ∀ (F G : Diagram) (N t c b d a : ℕ) (E : Caps.EndData F G N t c)
    (f : ℕ → ZMod b → HField),
    c < b → b ≤ t → b ∣ N - c → b ∣ t → 2 * t < N - c →
    NaturalHead F N t c b → NaturalHead G N t c b →
    NaturalHead (rotate F) N t c b → NaturalHead (rotate G) N t c b →
    (∀ i j, i ≤ N → j ≤ N → N - c < i + j → i + j < N - c + b →
      SkewExistenceAyb.ent E.pair.xM i j = 0) →
    (∀ i j, i + j < N - c → SkewExistenceAyb.ent E.pair.xM i j = 0) →
    CapLists E.pair t b c d a f → CapGrowth f a d b →
    ∀ (P Zs : Diagram), Layers.CapData F G P Zs N t c →
      Caps.labels P t c = Caps.labels F (N - c) c →
      Caps.labels (rotate Zs) 0 c = Caps.labels F 0 c →
      OrderedTemplate b t c (Caps.labels F 0 c) (Caps.labels F (N - c) c) P (rotate Zs)

end SkewExistenceAyb.Placements
