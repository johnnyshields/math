/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.UpperDescent
import SkewExistenceAyb.Slab.ZeroLine
import SkewExistenceAyb.Slab.Copy

/-!
# The cyclic identities from tests on two words

The two identities which `upper_chain_confined` asks of the cyclic family `Δ` are obtained test by
test: at each admissible test two placements in one domain of two words, with the lists as the arm
values and `Δ` as the individual differences.

* `WordTest`, `placement0_of_wordTest`: the data of `eq:nested-upper-law` at one test, giving a
  `Placement0`.
* `ZeroTest`: the data of the zero-shift line at one test.
* `upper_chain_confined_of_words`: `eq:nested-intervals` from such tests.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb.Columns SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock.Words Finset

variable {l d b M c U T : ℕ} {F₀ G : Diagram} {hbM : b ∣ M} {F : ℕ → ZMod b → HField}
  {Δ : ℕ → ZMod M → HField} {x : ZMod M} {r : ZMod b}

/-- The data of `eq:nested-upper-law` at one test, on two placements `x₁`, `x₂` of one domain:
the lists are the arm values at the start, the column and the end, and the two moving families are
the values of `Δ`, each up to a vanishing multiplier. -/
structure WordTest (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0) (hbM : b ∣ M)
    (F : ℕ → ZMod b → HField) (U : ℕ) (Δ : ℕ → ZMod M → HField) (T : ℕ) (x : ZMod M)
    (r : ZMod b) (x₁ x₂ : ℕ) : Prop where
  bound : l < U
  le_t : upShift r ≤ l
  le_I₁ : x₁ + upShift r ≤ l
  le_I₂ : x₂ + upShift r ≤ l
  le_J₁ : x₁ + T ≤ l
  le_J₂ : x₂ + T ≤ l
  start₁ : ∀ u < U, (h.board 0 hreach).arm u (x₁ + upShift r)
    = F u (ZMod.castHom hbM (ZMod b) x + r)
  start₂ : ∀ u < U, (h.board 0 hreach).arm u (x₂ + upShift r)
    = F u (ZMod.castHom hbM (ZMod b) x + r)
  col : ∀ u < U, (h.board 0 hreach).arm u (l - upShift r) = -F u (r + u)
  end₁ : ∀ u < U, (h.board 0 hreach).arm u (l - (x₁ + T))
    = -F u (ZMod.castHom hbM (ZMod b) x + T + u)
  end₂ : ∀ u < U, (h.board 0 hreach).arm u (l - (x₂ + T))
    = -F u (ZMod.castHom hbM (ZMod b) x + T + u)
  first : ∀ u < U, (F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u))
    * ((h.board 0 hreach).ent ((x₁ : ℤ) - u) (x₁ + T : ℕ)
      - (h.board 0 hreach).ent ((x₂ : ℤ) - u) (x₂ + T : ℕ) - Δ (T + u) (x - u)) = 0
  second : ∀ u < U, (F u (ZMod.castHom hbM (ZMod b) x + T + u) + F u (r + u))
    * ((h.board 0 hreach).ent (x₁ + upShift r : ℕ) (x₁ + T + upShift r + u)
      - (h.board 0 hreach).ent (x₂ + upShift r : ℕ) (x₂ + T + upShift r + u)
      - Δ (T + u) (x + (upShift r : ZMod M))) = 0

variable {h : Coequal F₀ G l}
  {hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0} {x₁ x₂ : ℕ}

/-- A test on two words is a placement: the derivative and quadratic parts agree. -/
noncomputable def placement0_of_wordTest (hT : 0 < T)
    (w : WordTest h hreach hbM F U Δ T x r x₁ x₂) : Placement0 hbM F U Δ T x r :=
  have ht : 0 < upShift r := Nat.succ_pos _
  have hX : SkewExistenceAyb.ent h.xM (x₁ + upShift r) (l - (x₁ + T))
      = SkewExistenceAyb.ent h.xM (x₂ + upShift r) (l - (x₂ + T)) :=
    h.xM_translate (e := 0) hreach (x₁ := x₁) (x₂ := x₂) (T := T) (t := upShift r)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      w.le_J₁ w.le_J₂ fun _ => by
        have hu : upShift r - T < U := lt_of_le_of_lt ((Nat.sub_le _ _).trans w.le_t) w.bound
        rw [w.start₁ _ hu, w.start₂ _ hu]
  have quad : ∀ y, y + upShift r ≤ l → y + T ≤ l →
      quadPart (h.board 0 hreach).X (y + upShift r) (l - (y + T)) (l - upShift r) = 0 := by
    intro y h1 h2
    refine (h.board 0 hreach).quadPart_eq_zero ?_
    have := w.le_t
    change y + upShift r + (l - (y + T)) + (l - upShift r) + 2 * 0 < 2 * l
    omega
  { B₁ := h.board 0 hreach
    B₂ := h.board 0 hreach
    x₁ := x₁
    x₂ := x₂
    reach₁ := rfl
    reach₂ := rfl
    bound₁ := w.bound
    bound₂ := w.bound
    le_t₁ := w.le_t
    le_t₂ := w.le_t
    le_I₁ := w.le_I₁
    le_I₂ := w.le_I₂
    le_J₁ := w.le_J₁
    le_J₂ := w.le_J₂
    deriv_eq := h.board_deriv_congr (e := 0) hreach hX
    quad_eq := (quad x₁ w.le_I₁ w.le_J₁).trans (quad x₂ w.le_I₂ w.le_J₂).symm
    arm_start₁ := w.start₁
    arm_start₂ := w.start₂
    arm_col₁ := w.col
    arm_col₂ := w.col
    arm_end₁ := w.end₁
    arm_end₂ := w.end₂
    fixed_open := fun _ _ => by rw [sub_self, mul_zero]
    fixed_close := fun _ _ => by rw [sub_self, mul_zero]
    first := w.first
    second := w.second }

/-- The data of the zero-shift line at one test: two placements whose diagonal values are those
of the list, whose end and start profiles and longer entries agree, and whose difference of
entries is the value of `Δ`. -/
def ZeroTest {d : ℕ} (hdb : d ∣ b) (hbM : b ∣ M) (B : ZMod d → HField) (c : ℕ)
    (Δ : ℕ → ZMod M → HField) (T : ℕ) (x : ZMod M) : Prop :=
  ∃ (F₀ G : Diagram) (N : ℕ) (h : Coequal F₀ G N) (x₁ x₂ : ℕ),
    (∀ i k, i + k + 0 < N → SkewExistenceAyb.ent h.xM i k = 0) ∧ x₁ + T ≤ N ∧ x₂ + T ≤ N ∧
    (∀ u, yI h (x₁ + T + u) (x₁ + T) = yI h (x₂ + T + u) (x₂ + T)) ∧
    (∀ a, a ≤ x₁ → a ≤ x₂ → yI h x₁ (x₁ - a) = yI h x₂ (x₂ - a)) ∧
    (∀ s, 0 < s → cI h x₁ (x₁ + T + s) = cI h x₂ (x₂ + T + s)) ∧
    (∀ s, 0 < s → cI h (x₁ - s) (x₁ + T) = cI h (x₂ - s) (x₂ + T)) ∧
    yI h x₁ x₁ = B (res hdb hbM x) ∧
    yI h (x₁ + T) (x₁ + T) = -B (c - T - res hdb hbM x) ∧
    Δ T x = cI h x₁ (x₁ + T) - cI h x₂ (x₂ + T)

/-- **`eq:nested-intervals` from tests on words.**  `upper_chain_confined` with its two cyclic
identities supplied test by test: at each admissible test of `eq:nested-upper-law` either the sum
vanishes or a `WordTest` exists, and at each pair of private endpoints a `ZeroTest` exists. -/
theorem upper_chain_confined_of_words {hdb : d ∣ b} [NeZero d] [NeZero b] [NeZero M]
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hU : b ≤ U) (hdb' : d < b) {κ : ZMod M}
    (hκ : ZMod.castHom hbM (ZMod b) κ = c)
    (tests : ∀ Δ' ∈ [Δ, turned κ Δ], ∀ (T : ℕ) (x : ZMod M) (r : ZMod b), c % d < T →
      res (dvd_refl b) hbM x ≠ 0 →
      res (dvd_refl b) hbM x + ZMod.castHom (dvd_refl b) (ZMod b) r ≠ 0 →
      (∑ u ∈ range U,
        ((F u (ZMod.castHom hbM (ZMod b) x + r) - F u (r + u)) * Δ' (T + u) (x - u)
          + (F u (ZMod.castHom hbM (ZMod b) x + T + u) + F u (r + u))
            * Δ' (T + u) (x + (upShift r : ZMod M))) = 0)
      ∨ ∃ (l : ℕ) (F₀ G : Diagram) (h : Coequal F₀ G l)
          (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0) (x₁ x₂ : ℕ),
          WordTest h hreach hbM F U Δ' T x r x₁ x₂)
    (zeros : ∀ Δ' ∈ [Δ, turned κ Δ], ∀ (T : ℕ) (x : ZMod M), c % d < T →
      (∀ T', T < T' → Compared hdb hbM c Δ' T') → res hdb hbM x ≠ 0 →
      res hdb hbM x + T ≠ c → Δ' T x = 0 ∨ ZeroTest hdb hbM B c Δ' T x)
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0)
    (diff : ∃ E : ℕ → ZMod M → HField, ∀ T x, Δ T x = E T (x + b) - E T x)
    {D : ℕ} (hD : Grid c d F D) :
    ∀ T x, c % d < T → Δ T x ≠ 0 →
      (∃ (D' : ℕ) (h : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ res h hbM x = 0) ∨
        (c % D < T ∧ ∃ h : D ∣ b, res h hbM x = 0 ∧ (T : ZMod D) = c) := by
  have ordered : ∀ Δ' ∈ [Δ, turned κ Δ], OrderedZero (c % d) (dvd_refl b) hbM F U Δ' := by
    intro Δ' hm
    refine orderedZero_of_placed fun T x r hT hx hr => ?_
    refine (tests Δ' hm T x r hT hx hr).imp id fun ⟨l, F₀, G, h, hreach, x₁, x₂, w⟩ => ?_
    exact ⟨placement0_of_wordTest (by omega) w⟩
  have line : ∀ Δ' ∈ [Δ, turned κ Δ], ZeroLine (c % d) hdb hbM B c Δ' := by
    intro Δ' hm T x hT ih hx hx'
    rcases zeros Δ' hm T x hT ih hx hx' with h0 | ⟨F₀, G, N, h, x₁, x₂, hreach, h1, h2, ends,
      starts, longC, longO, hs, he, hΔ⟩
    · rw [h0, mul_zero]
    have key := zero_line_of_words h hreach (by omega) h1 h2 ends starts longC longO
    rw [hs, he, ← hΔ] at key
    linear_combination key
  exact upper_chain_confined L hU hdb' hκ (ordered Δ (by simp)) (ordered _ (by simp))
    (line Δ (by simp)) (line _ (by simp)) refl hbig diff hD

/-- **A test on words with two different placements exists**, degenerately: a word compared with
itself, with zero profiles. -/
theorem wordTest_nonvacuous :
    ∃ (l : ℕ) (F₀ G : Diagram) (h : Coequal F₀ G l)
      (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0),
      WordTest (b := 2) (M := 2) h hreach dvd_rfl (fun _ _ => 0) 8 (fun _ _ => 0) 1 0 0 1 2 := by
  obtain ⟨F, D, hF, hs, -⟩ := ent_eq_of_items_nonvacuous
  obtain ⟨h, hreach, harm⟩ := Coequal.self_instance hF hs 0
  have r0 : upShift (0 : ZMod 2) = 2 := by decide
  refine ⟨7, F, F, h, hreach, ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> intro u _ <;> simp [harm]

end SkewExistenceAyb.Slab
