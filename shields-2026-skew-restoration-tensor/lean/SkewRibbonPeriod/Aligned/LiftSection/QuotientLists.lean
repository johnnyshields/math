-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/QuotientLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/QuotientLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/QuotientLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.ResidueCompose

/-!
# The residue class of the source lists, through translation and rotation

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`).

`ListQuot E q J` is the list-level form of the core quotient `E = J ∘_η U` at an empty mark of
period `q`: the entries of `X_E` (`Y_E`) divisible by `q` are exactly `q` times the entries of
`X_J` (`Y_J`).  The beta lists are unchanged by translation and exchanged, up to the span, by the
half-turn, so `ListQuot` passes to translates and, with `J` rotated, to rotations of `E` of span
`span J * q`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **The list-level core quotient.**  The entries of the lists of `E` divisible by `q` are `q`
times the lists of `J`. -/
def ListQuot (E : Diagram) (q : ℤ) (J : Diagram) : Prop :=
  (∀ x : ℤ, (x ∈ betaX E ∧ q ∣ x) ↔ ∃ x' ∈ betaX J, x = q * x') ∧
  (∀ y : ℤ, (y ∈ betaY E ∧ q ∣ y) ↔ ∃ y' ∈ betaY J, y = q * y')

/-- The upper list is invariant under translation. -/
theorem mem_betaX_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) (x : ℤ) :
    x ∈ betaX (translate v D) ↔ x ∈ betaX D := by
  rw [mem_betaX_iff (isConnectedSkew_translate v hD), mem_betaX_iff hD,
    minContent_translate hD.2.1 v]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [IsEastEnd.translate_iff] at hc
    refine ⟨c - v, hc, ?_⟩
    rw [MarkedInner.content_sub]; ring
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c + v, ?_, ?_⟩
    · rw [IsEastEnd.translate_iff]; simpa using hc
    · rw [content_add]; ring

/-- The lower list is invariant under translation. -/
theorem mem_betaY_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) (y : ℤ) :
    y ∈ betaY (translate v D) ↔ y ∈ betaY D := by
  rw [mem_betaY_iff (isConnectedSkew_translate v hD), mem_betaY_iff hD,
    minContent_translate hD.2.1 v]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [IsWestEnd.translate_iff] at hc
    refine ⟨c - v, hc, ?_⟩
    rw [MarkedInner.content_sub]; ring
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c + v, ?_, ?_⟩
    · rw [IsWestEnd.translate_iff]; simpa using hc
    · rw [content_add]; ring

theorem isEastEnd_rotate_iff {D : Diagram} {c : ℤ × ℤ} :
    IsEastEnd (rotate D) c ↔ IsWestEnd D (-c) := by
  unfold IsEastEnd IsWestEnd
  rw [mem_rotate, mem_rotate]
  have : -((c.1, c.2 + 1) : ℤ × ℤ) = ((-c).1, (-c).2 - 1) := by
    ext <;> simp [sub_eq_add_neg, add_comm]
  rw [this]

theorem isWestEnd_rotate_iff {D : Diagram} {c : ℤ × ℤ} :
    IsWestEnd (rotate D) c ↔ IsEastEnd D (-c) := by
  unfold IsEastEnd IsWestEnd
  rw [mem_rotate, mem_rotate]
  have : -((c.1, c.2 - 1) : ℤ × ℤ) = ((-c).1, (-c).2 + 1) := by
    ext <;> simp [sub_eq_add_neg, add_comm]
  rw [this]

/-- The upper list of the half-turn is the reflected lower list. -/
theorem mem_betaX_rotate {D : Diagram} (hD : IsConnectedSkew D) (x : ℤ) :
    x ∈ betaX (rotate D) ↔ (span D : ℤ) - x ∈ betaY D := by
  rw [mem_betaX_iff (isConnectedSkew_rotate hD), mem_betaY_iff hD,
    minContent_rotate hD.2.1, span_eq_of_isConnectedSkew hD]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [isEastEnd_rotate_iff] at hc
    refine ⟨-c, hc, ?_⟩
    rw [MarkedInner.content_neg_cell]; ring
  · rintro ⟨c, hc, h⟩
    refine ⟨-c, ?_, ?_⟩
    · rw [isEastEnd_rotate_iff, neg_neg]; exact hc
    · rw [MarkedInner.content_neg_cell]; omega

/-- The lower list of the half-turn is the reflected upper list. -/
theorem mem_betaY_rotate {D : Diagram} (hD : IsConnectedSkew D) (y : ℤ) :
    y ∈ betaY (rotate D) ↔ (span D : ℤ) - y ∈ betaX D := by
  rw [mem_betaY_iff (isConnectedSkew_rotate hD), mem_betaX_iff hD,
    minContent_rotate hD.2.1, span_eq_of_isConnectedSkew hD]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [isWestEnd_rotate_iff] at hc
    refine ⟨-c, hc, ?_⟩
    rw [MarkedInner.content_neg_cell]; ring
  · rintro ⟨c, hc, h⟩
    refine ⟨-c, ?_, ?_⟩
    · rw [isWestEnd_rotate_iff, neg_neg]; exact hc
    · rw [MarkedInner.content_neg_cell]; omega

/-- `ListQuot` passes to a translate. -/
theorem listQuot_translate {E J : Diagram} {q : ℤ} (hE : IsConnectedSkew E) (v : ℤ × ℤ)
    (h : ListQuot E q J) : ListQuot (SkewGluing.translate v E) q J := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [mem_betaX_translate hE]; exact h.1 x
  · rw [mem_betaY_translate hE]; exact h.2 y

/-- `ListQuot` for a translate gives it for the original. -/
theorem listQuot_of_translate {E J : Diagram} {q : ℤ} (hE : IsConnectedSkew E) (v : ℤ × ℤ)
    (h : ListQuot (SkewGluing.translate v E) q J) : ListQuot E q J := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← mem_betaX_translate hE v]; exact h.1 x
  · rw [← mem_betaY_translate hE v]; exact h.2 y

/-- **The half-turn.**  If the half-turn of `E`, of span `span J * q`, has `J` as its list-level
quotient, then `E` has the half-turn of `J`. -/
theorem listQuot_of_rotate {E J : Diagram} {q : ℤ} (hE : IsConnectedSkew E)
    (hJ : IsConnectedSkew J) (hspan : (span E : ℤ) = span J * q)
    (h : ListQuot (rotate E) q J) : ListQuot E q (rotate J) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have e1 : x ∈ betaX E ↔ (span E : ℤ) - x ∈ betaY (rotate E) := by
      rw [mem_betaY_rotate hE]; simp
    have e2 : q ∣ x ↔ q ∣ (span E : ℤ) - x := by
      rw [hspan]
      exact (dvd_sub_right (Dvd.intro_left _ rfl)).symm
    rw [e1, e2, h.2]
    constructor
    · rintro ⟨y', hy', hy⟩
      refine ⟨(span J : ℤ) - y', ?_, ?_⟩
      · rw [mem_betaX_rotate hJ]; simpa using hy'
      · rw [hspan] at hy; nlinarith
    · rintro ⟨x', hx', hx⟩
      rw [mem_betaX_rotate hJ] at hx'
      refine ⟨(span J : ℤ) - x', hx', ?_⟩
      rw [hspan, hx]; ring
  · have e1 : y ∈ betaY E ↔ (span E : ℤ) - y ∈ betaX (rotate E) := by
      rw [mem_betaX_rotate hE]; simp
    have e2 : q ∣ y ↔ q ∣ (span E : ℤ) - y := by
      rw [hspan]
      exact (dvd_sub_right (Dvd.intro_left _ rfl)).symm
    rw [e1, e2, h.1]
    constructor
    · rintro ⟨x', hx', hx⟩
      refine ⟨(span J : ℤ) - x', ?_, ?_⟩
      · rw [mem_betaY_rotate hJ]; simpa using hx'
      · rw [hspan] at hx; nlinarith
    · rintro ⟨y', hy', hy⟩
      rw [mem_betaY_rotate hJ] at hy'
      refine ⟨(span J : ℤ) - y', hy', ?_⟩
      rw [hspan, hy]; ring

end SkewRibbonPeriod
