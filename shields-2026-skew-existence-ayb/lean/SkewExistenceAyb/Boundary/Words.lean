/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Words.PropTwoSlots
import SkewRestorationClock.Words.Transform
import SkewRestorationClock.Words.Chart

/-!
# Boundary words of marked compositions

Formalizes `shields-2026-skew-existence-ayb.tex`, «Marked compositions and their boundary words»
(`sec:composition`).

The words `Y_A`, `X_A`, the support labels and the heights are `wordY`, `wordX`, `support` and
`heightB`.  This file adds the four site types, the charge, the items and `lem:two-positions`
with `eq:heights`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words

/-! ## Site types and charge -/

/-- The type of a position, read from its pair of support labels `(Y, 1 - X)`: `11`, `00`,
`10`, `01`. -/
inductive SiteType
  | plus
  | minus
  | a
  | b
  deriving DecidableEq

/-- The type of position `k` of a pair of words. -/
def siteType (X Y : ℕ → ℤ) (k : ℕ) : SiteType :=
  if support X Y .Y k = 1 then (if support X Y .X k = 1 then .plus else .a)
  else (if support X Y .X k = 1 then .b else .minus)

/-- The charge of a position: the population of its support pair minus one. -/
def charge (X Y : ℕ → ℤ) (k : ℕ) : ℤ := support X Y .X k + support X Y .Y k - 1

theorem charge_eq (X Y : ℕ → ℤ) (k : ℕ) : charge X Y k = Y k - X k :=
  support_sum_sub_one X Y k

/-- The height is the running sum of the charges. -/
theorem wordHeight_eq_sum_charge (X Y : ℕ → ℤ) (k : ℕ) :
    wordHeight X Y k = ∑ i ∈ Finset.range (k + 1), charge X Y i := by
  simp only [charge_eq]; rfl

/-! ## Turning -/

/-- Turning a diagram reverses the positions, exchanges the two support labels and complements
both. -/
theorem support_rotate {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : k ≤ span A) :
    support (wordX (rotate A)) (wordY (rotate A)) .Y k
        = 1 - support (wordX A) (wordY A) .X (span A - k) ∧
      support (wordX (rotate A)) (wordY (rotate A)) .X k
        = 1 - support (wordX A) (wordY A) .Y (span A - k) := by
  simp only [support, wordY_rotate hA hk, wordX_rotate hA hk]
  constructor <;> simp

/-! ## Cuts and items -/

/-- A positive item `[a, b]` of a pair of words: a cut before `a`, height one again at `b`,
and height at least two on `[a, b)`.  Equivalently its charge is zero and every nonempty
strict prefix has positive charge. -/
structure IsPositiveItem (X Y : ℕ → ℤ) (a b : ℕ) : Prop where
  /-- The item starts at a proper position. -/
  one_le : 1 ≤ a
  /-- The item has at least two positions. -/
  lt : a < b
  /-- The cut before `a`. -/
  cut : wordHeight X Y (a - 1) = 1
  /-- The first return to height one. -/
  ret : wordHeight X Y b = 1
  /-- No earlier return. -/
  above : ∀ k, a ≤ k → k < b → 1 < wordHeight X Y k

/-- A neutral singleton: a position between two cuts. -/
def IsNeutralItem (X Y : ℕ → ℤ) (a : ℕ) : Prop :=
  1 ≤ a ∧ wordHeight X Y (a - 1) = 1 ∧ wordHeight X Y a = 1

/-- Every cut before a proper position `a < N` starts an item ending at a proper position. -/
theorem exists_item_of_cut {N : ℕ} {X Y : ℕ → ℤ} (h : ClosedWord N X Y) {a : ℕ} (ha : 1 ≤ a)
    (haN : a < N) (hcut : wordHeight X Y (a - 1) = 1) :
    IsNeutralItem X Y a ∨ ∃ b, b < N ∧ IsPositiveItem X Y a b := by
  by_cases h1 : wordHeight X Y a = 1
  · exact Or.inl ⟨ha, hcut, h1⟩
  refine Or.inr ?_
  have hex : ∃ b, a ≤ b ∧ wordHeight X Y b = 1 :=
    ⟨N - 1, by omega, h.height_pred⟩
  classical
  let b := Nat.find hex
  have hb : a ≤ b ∧ wordHeight X Y b = 1 := Nat.find_spec hex
  have hbN : b ≤ N - 1 := Nat.find_min' hex ⟨by omega, h.height_pred⟩
  have hab : a < b := by
    rcases hb.1.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (heq ▸ hb.2) h1
  refine ⟨b, by omega, ha, hab, hcut, hb.2, fun k hak hkb => ?_⟩
  have hne : wordHeight X Y k ≠ 1 := fun hk => Nat.find_min hex hkb ⟨hak, hk⟩
  have := h.height_pos k (by omega)
  omega

/-- A positive item `[a, b]` strictly inside a closed word is itself the closed word of a
connected diagram, of span `b - a`. -/
theorem IsPositiveItem.closedWord {N : ℕ} {X Y : ℕ → ℤ} (h : ClosedWord N X Y) {a b : ℕ}
    (hab : IsPositiveItem X Y a b) (hbN : b < N) :
    ClosedWord (b - a) (fun k => X (a + k)) (fun k => Y (a + k)) := by
  have h1 := hab.one_le
  have h2 := hab.lt
  have hheight : ∀ k, wordHeight (fun k => X (a + k)) (fun k => Y (a + k)) k
      = wordHeight X Y (a + k) - 1 := by
    intro k
    have := sum_window X Y (a - 1) (k + 1)
    rw [show a - 1 + (k + 1) = a + k by omega, hab.cut] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a - 1 + 1 + i = a + i by omega]
  have hstep : ∀ k, 1 ≤ k → wordHeight X Y k = wordHeight X Y (k - 1) + (Y k - X k) := by
    intro k hk
    have := wordHeight_succ X Y (k - 1)
    rwa [show k - 1 + 1 = k by omega] at this
  have hcapa : Y a = 1 ∧ X a = 0 := by
    have hb := h.binary a h1 (by omega)
    have := hab.above a le_rfl h2
    rw [hstep a h1, hab.cut] at this
    rcases hb.1 with hx | hx <;> rcases hb.2 with hy | hy <;> rw [hx, hy] at this <;>
      first | exact ⟨hy, hx⟩ | omega
  have hcapb : Y b = 0 ∧ X b = 1 := by
    have hb := h.binary b (by omega) hbN
    have := hab.above (b - 1) (by omega) (by omega)
    have e := hstep b (by omega)
    rw [hab.ret] at e
    rcases hb.1 with hx | hx <;> rcases hb.2 with hy | hy <;> rw [hx, hy] at e <;>
      first | exact ⟨hy, hx⟩ | omega
  refine
    { pos := by omega
      cap_zero := by simpa using hcapa
      cap_span := by simpa [show a + (b - a) = b by omega] using hcapb
      binary := fun k _ hk2 => h.binary (a + k) (by omega) (by omega)
      height_pos := fun k hk => ?_
      height_span := ?_ }
  · rw [hheight]
    have := hab.above (a + k) (by omega) (by omega)
    omega
  · rw [hheight, show a + (b - a) = b by omega, hab.ret, sub_self]

/-! ## Two varying slots -/

/-- **`lem:two-positions`** with `eq:heights`.  A connected diagram `F` of span `N = M b + w`,
`b, M ≥ 2`, `w < b`, on which at most two slots (labeled residues modulo `b`) vary has exactly
two, both in phases at most `w` and both descending from one to zero in the support labels, and
`H(b - 1) = H(N - b) = 1`.  It has a proper legal chart at `b` whose inner carries the positions
`[0, b - 1]` and `[M b, N]` and whose outer heights are
`H_D(j) = H_F(j b + w) = H_F((j + 1) b - 1)`. -/
theorem two_positions {F : Diagram} (hF : IsConnectedSkew F) {b M w : ℕ} (hb : 2 ≤ b)
    (hM : 2 ≤ M) (hw : w < b) (hN : span F = M * b + w)
    (hV : (diagramVariesSet F b).card ≤ 2) :
    ((diagramVariesSet F b).card = 2 ∧
      (∀ v ∈ diagramVariesSet F b, v.2 ≤ w ∧ support (wordX F) (wordY F) v.1 v.2 = 1 ∧
        support (wordX F) (wordY F) v.1 (M * b + v.2) = 0) ∧
      heightB F (b - 1) = 1 ∧ heightB F (span F - b) = 1) ∧
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b ∧ χ.ω.width = w ∧
      span χ.D = M ∧ span χ.ω.E = b + w ∧ χ.D.card < F.card ∧ χ.ω.E.card < F.card ∧
      (∀ k, k ≤ b + w → wordX χ.ω.E k = innerSel b M (wordX F) k ∧
        wordY χ.ω.E k = innerSel b M (wordY F) k) ∧
      (∀ j, j < M → heightB χ.D j = heightB F (j * b + w) ∧
        heightB χ.D j = heightB F ((j + 1) * b - 1)) := by
  obtain ⟨h1, χ, c1, c2, c3, c4, c5, c6, -, -, c7, c8, c9, c10, -⟩ :=
    prop_two_slots hF hb hM hw hN hV
  exact ⟨h1, χ, c1, c2, c3, c4, c5, c6, c7, c8, c10,
    fun j hj => ⟨(c9 j hj).1, (c9 j hj).1.trans (c9 j hj).2.1⟩⟩

end SkewExistenceAyb
