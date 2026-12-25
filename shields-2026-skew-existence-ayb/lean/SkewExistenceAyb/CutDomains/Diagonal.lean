/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Levels

/-!
# The diagonal in `lem:two-cuts`

Reach zero, with items of any width.

* `sub_diag`: the diagonal entries at two private positions of one class of nonzero level agree, in
  any two domains.
* `sub_diag_opening`, `sub_diag_closing`: the same for the two fixed diagonal entries of
  `eq:cut-difference` at an offset `h < b`, `h ≠ c`, of nonzero level.
* `sub_first_zero`: the first identity of `eq:cut-difference` at reach zero, where the fixed
  diagonal entries are asked to agree only at `h = c` or at a level zero.
* `word_diag_translate`: a diagonal entry of nonzero level translates by `b`.

The diagonal differences at level zero are not treated here.
-/

namespace SkewExistenceAyb.CutDomains

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Boxes
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal

variable {F G D D' E E' : Diagram} {N a₁ a₂ l₁ l₂ b c x₁ x₂ h₀ A C : ℕ}
  {B : ZMod b → HField} {h : Coequal F G N}
  {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k₁ : Coequal D D' l₁} {kr₁ : ∀ i j, i + j + 0 < l₁ → SkewExistenceAyb.ent k₁.xM i j = 0}
  {k₂ : Coequal E E' l₂} {kr₂ : ∀ i j, i + j + 0 < l₂ → SkewExistenceAyb.ent k₂.xM i j = 0}

/-- **Diagonal entries of nonzero level agree in any two domains** (`eq:cut-difference`, second
identity, at reach zero), at private positions not strictly inside a wide item. -/
theorem sub_diag (H : CutHeading h hreach b c A C B) (S₁ : Sub h hreach b c B k₁ kr₁ a₁)
    (S₂ : Sub h hreach b c B k₂ kr₂ a₂) (e : (x₁ : ZMod b) = x₂) (x1 : (x₁ : ZMod b) ≠ 0)
    (x2 : (x₁ : ZMod b) ≠ c) (nz : B x₁ ≠ 0) (fit₁ : x₁ < l₁) (fit₂ : x₂ < l₂)
    (outer₁ : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l₁ →
      b + c < l' → ¬(a' < x₁ ∧ x₁ < a' + l'))
    (outer₂ : ∀ a' l', IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l₂ →
      b + c < l' → ¬(a' < x₂ ∧ x₂ < a' + l')) :
    (k₁.board 0 kr₁).ent x₁ x₁ = (k₂.board 0 kr₂).ent x₂ x₂ := by
  have b0 : 0 < b := by have := H.cb; omega
  have z := sub_second (T := 0) (x₁ := x₁) (x₂ := x₂) H.facts H.cb H.least S₁ S₂
    (translates_zero H) H.bA H.AN H.bdA H.cutA H.bC H.CN H.bdC H.cutC e b0 x1
    (by rwa [Nat.cast_zero, add_zero]) (by omega) (by omega) outer₁ outer₂
  simp only [Nat.cast_zero, add_zero] at z
  have two : B (x₁ : ZMod b) + B (x₁ : ZMod b) ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero nz
  exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left two)

/-- A position within `b` of the opening of a domain is not strictly inside a wide item. -/
theorem outer_opening (H : CutHeading h hreach b c A C B) {a x : ℕ}
    (S : Sub h hreach b c B k₁ kr₁ a) (xb : x < b) :
    ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l₁ →
      b + c < l' → ¬(a' < x ∧ x < a' + l') := by
  intro a' l' p q w z
  exact not_wide_near_opening (h := k₁) (hreach := kr₁) (j := x) S.facts H.cb H.least xb
    (a := a') (l := l') ⟨p, k₁.span_left.symm ▸ q, w, z.1.le, z.2.le⟩

/-- A position within `b` of the closing of a domain is not strictly inside a wide item. -/
theorem outer_closing (H : CutHeading h hreach b c A C B) {a x : ℕ}
    (S : Sub h hreach b c B k₁ kr₁ a) (xb : l₁ - x < b) :
    ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l₁ →
      b + c < l' → ¬(a' < x ∧ x < a' + l') := by
  intro a' l' p q w z
  exact not_wide_near_closing (h := k₁) (hreach := kr₁) (x := x) (j := x) S.facts H.cb H.least xb
    (a := a') (l := l') ⟨p, k₁.span_left.symm ▸ q, w, z.1.le, z.2.le⟩

/-- An offset below the period, different from `c`, is private. -/
theorem private_offset (cb : c < b) (h0 : 0 < h₀) (hb : h₀ < b) (hc : h₀ ≠ c) :
    (h₀ : ZMod b) ≠ 0 ∧ (h₀ : ZMod b) ≠ c := by
  refine ⟨zmod_ne_zero_of_lt h0 hb, fun q => hc ?_⟩
  exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff h₀ c b).1 q) hb cb

/-- The diagonal entries at the offset `h₀` from the openings of two domains agree. -/
theorem sub_diag_opening (H : CutHeading h hreach b c A C B) (S₁ : Sub h hreach b c B k₁ kr₁ a₁)
    (S₂ : Sub h hreach b c B k₂ kr₂ a₂) (h0 : 0 < h₀) (hb : h₀ < b) (hc : h₀ ≠ c)
    (nz : B h₀ ≠ 0) :
    (k₁.board 0 kr₁).ent h₀ h₀ = (k₂.board 0 kr₂).ent h₀ h₀ := by
  obtain ⟨p1, p2⟩ := private_offset H.cb h0 hb hc
  have N₁ := S₁.two
  have N₂ := S₂.two
  exact sub_diag H S₁ S₂ rfl p1 p2 nz (by omega) (by omega) (outer_opening H S₁ hb)
    (outer_opening H S₂ hb)

/-- The diagonal entries at the offset `h₀` from the closings of two domains agree. -/
theorem sub_diag_closing (H : CutHeading h hreach b c A C B) (S₁ : Sub h hreach b c B k₁ kr₁ a₁)
    (S₂ : Sub h hreach b c B k₂ kr₂ a₂) (h0 : 0 < h₀) (hb : h₀ < b) (hc : h₀ ≠ c)
    (nz : B h₀ ≠ 0) :
    (k₁.board 0 kr₁).ent ((l₁ : ℤ) - h₀) ((l₁ : ℤ) - h₀)
      = (k₂.board 0 kr₂).ent ((l₂ : ℤ) - h₀) ((l₂ : ℤ) - h₀) := by
  have cb := H.cb
  have N₁ := S₁.two
  have N₂ := S₂.two
  obtain ⟨p1, p2⟩ := private_offset cb h0 hb hc
  have s₁ : ((l₁ - h₀ : ℕ) : ZMod b) = c - h₀ := by
    rw [Nat.cast_sub (by omega), show (l₁ : ZMod b) = c from S₁.facts.span]
  have s₂ : ((l₂ - h₀ : ℕ) : ZMod b) = c - h₀ := by
    rw [Nat.cast_sub (by omega), show (l₂ : ZMod b) = c from S₂.facts.span]
  rw [show (l₁ : ℤ) - h₀ = ((l₁ - h₀ : ℕ) : ℤ) by omega,
    show (l₂ : ℤ) - h₀ = ((l₂ - h₀ : ℕ) : ℤ) by omega]
  refine sub_diag H S₁ S₂ (s₁.trans s₂.symm) ?_ ?_ ?_ (by omega) (by omega)
    (outer_closing H S₁ (by omega)) (outer_closing H S₂ (by omega))
  · rw [s₁]
    exact fun q => p2 (sub_eq_zero.1 q).symm
  · rw [s₁]
    exact fun q => p1 (sub_eq_self.1 q)
  · rw [s₁, H.facts.odd]
    exact neg_ne_zero.2 nz

/-- **`eq:cut-difference`, first identity, at reach zero**, for placements in any two domains.  The
fixed diagonal entries are asked to agree only at `h₀ = c` or at a level `B h₀ = 0`. -/
theorem sub_first_zero (H : CutHeading h hreach b c A C B) (S₁ : Sub h hreach b c B k₁ kr₁ a₁)
    (S₂ : Sub h hreach b c B k₂ kr₂ a₂) (e : (x₁ : ZMod b) = x₂) (x0 : 0 < x₁) (y0 : 0 < x₂)
    (x1 : (x₁ : ZMod b) ≠ 0) (x2 : (x₁ : ZMod b) ≠ c) (h0 : 0 < h₀) (hb : h₀ < b)
    (fit₁ : x₁ + h₀ < l₁) (fit₂ : x₂ + h₀ < l₂) (land : (x₁ : ZMod b) + h₀ ≠ 0)
    (diagonal : h₀ = c ∨ B h₀ = 0 →
      (k₁.board 0 kr₁).ent h₀ h₀ = (k₂.board 0 kr₂).ent h₀ h₀ ∧
      (k₁.board 0 kr₁).ent ((l₁ : ℤ) - h₀) ((l₁ : ℤ) - h₀)
        = (k₂.board 0 kr₂).ent ((l₂ : ℤ) - h₀) ((l₂ : ℤ) - h₀))
    (outer₁ : ∀ a' l', IsPositiveItem (wordX D) (wordY D) a' (a' + l') → a' + l' < l₁ →
      b + c < l' → ¬(a' < x₁ ∧ x₁ + h₀ < a' + l'))
    (outer₂ : ∀ a' l', IsPositiveItem (wordX E) (wordY E) a' (a' + l') → a' + l' < l₂ →
      b + c < l' → ¬(a' < x₂ ∧ x₂ + h₀ < a' + l')) :
    (B ((x₁ : ZMod b) + h₀) - B h₀)
        * ((k₁.board 0 kr₁).ent x₁ x₁ - (k₂.board 0 kr₂).ent x₂ x₂)
      + (B x₁ + B h₀)
        * ((k₁.board 0 kr₁).ent (x₁ + h₀ : ℕ) (x₁ + h₀ : ℕ)
          - (k₂.board 0 kr₂).ent (x₂ + h₀ : ℕ) (x₂ + h₀ : ℕ)) = 0 := by
  have b0 : 0 < b := by omega
  have d : (k₁.board 0 kr₁).ent h₀ h₀ = (k₂.board 0 kr₂).ent h₀ h₀ ∧
      (k₁.board 0 kr₁).ent ((l₁ : ℤ) - h₀) ((l₁ : ℤ) - h₀)
        = (k₂.board 0 kr₂).ent ((l₂ : ℤ) - h₀) ((l₂ : ℤ) - h₀) := by
    by_cases q : h₀ = c ∨ B h₀ = 0
    · exact diagonal q
    rw [not_or] at q
    exact ⟨sub_diag_opening H S₁ S₂ h0 hb q.1 q.2, sub_diag_closing H S₁ S₂ h0 hb q.1 q.2⟩
  have z := sub_first (T := 0) (x₁ := x₁) (x₂ := x₂) (h₀ := h₀) H.facts H.cb H.least S₁ S₂
    (translates_zero H) H.bA H.AN H.bdA H.cutA H.bC H.CN H.bdC H.cutC e b0 x0 y0 x1
    (by rwa [Nat.cast_zero, add_zero]) h0 (Or.inl hb) (by omega) (by omega) land (Or.inr d)
    outer₁ outer₂
  simpa only [Nat.cast_zero, add_zero] using z

/-- **A diagonal entry of nonzero level translates by the period** (`lem:two-cuts`, reach zero), at
private positions of the word not strictly inside a wide item. -/
theorem word_diag_translate (H : CutHeading h hreach b c A C B) {x : ℕ} (x1 : (x : ZMod b) ≠ 0)
    (x2 : (x : ZMod b) ≠ c) (nz : B x ≠ 0) (fit : x + b < N)
    (outer : ∀ y, y = x ∨ y = x + b → ∀ a' l',
      IsPositiveItem (wordX F) (wordY F) a' (a' + l') → a' + l' < N → b + c < l' →
        ¬(a' < y ∧ y < a' + l')) :
    (h.board 0 hreach).ent x x = (h.board 0 hreach).ent (x + b : ℕ) (x + b : ℕ) := by
  have root := Sub.root (hreach := hreach) H.facts H.two
  exact sub_diag H root root (by rw [Nat.cast_add, ZMod.natCast_self, add_zero]) x1 x2 nz
    (by omega) fit (outer x (Or.inl rfl)) (outer (x + b) (Or.inr rfl))

end SkewExistenceAyb.CutDomains
