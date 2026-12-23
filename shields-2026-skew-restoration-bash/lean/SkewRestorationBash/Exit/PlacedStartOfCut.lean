/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedPrivateResidues

/-!
# A physical cut inside a placed positive component starts it

A placed positive component `[a, b]` of the proper forest of a diagram is connected: its matched
pairs overlap, so no physical square cut separates two of its positions.  If `x` is a seat with
`a ≤ x ≤ b` and the diagram has a square cut before `x`, then `a = x`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCoframeRigidity SkewCoframeRigidity.Coframe

/-- **A cut at a seat of a placed component is at its start.** -/
theorem placed_start_of_cut {D : Diagram} {a b x : ℕ}
    (hP : PlacedPositiveComponent (profileBetaDiagram (cellProfile D).2) a b)
    (hax : a ≤ x) (hxb : x ≤ b) (hcut : HasPhysicalSquareCutBefore D x) : a = x := by
  by_contra hne
  have hlt : a < x := lt_of_le_of_ne hax hne
  obtain ⟨m, E, hEc, hEn, hab, -, -, e, er, ec⟩ := hP
  have hEl : E.col (Fin.last m) = 0 := hEn
  have htop : E.row 0 = (span E : ℤ) := row_zero_eq E hEn
  -- the threshold
  have hside : ∀ i : Fin (m + 1), (E.row i < ((x - a : ℕ) : ℤ) ↔ E.col i < ((x - a : ℕ) : ℤ)) := by
    intro i
    have h := hcut (e i).val
    have h1 := er i
    have h2 := ec i
    have e1 : (x - a : ℕ) = (x : ℤ) - a := by push_cast [Nat.cast_sub hax]; ring
    rw [e1]
    constructor
    · intro hr
      have : rowPos (profileBetaDiagram (cellProfile D).2) (e i).val < x := by omega
      have := h.1 this
      omega
    · intro hc
      have : colPos (profileBetaDiagram (cellProfile D).2) (e i).val < x := by omega
      have := h.2 this
      omega
  set X : ℤ := ((x - a : ℕ) : ℤ) with hX
  have hXpos : 0 < X := by rw [hX]; omega
  have hXle : X ≤ E.row 0 := by rw [htop, hX]; omega
  -- no transition
  by_cases htrans : ∃ i : Fin (m + 1), ∃ hi : i.val + 1 < m + 1,
      X ≤ E.row i ∧ E.row ⟨i.val + 1, hi⟩ < X
  · obtain ⟨i, hi, h1, h2⟩ := htrans
    have hcn := hEc.2 i hi
    have hc : ¬ E.col i < X := fun hc => absurd ((hside i).2 hc) (not_lt.mpr h1)
    omega
  · push Not at htrans
    have hall : ∀ k (hk : k < m + 1), X ≤ E.row ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro hk; exact hXle
      | succ k ih =>
        intro hk
        exact htrans ⟨k, by omega⟩ hk (ih (by omega))
    have hl := hall m (by omega)
    have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast] at hl
    have hc : E.col (Fin.last m) < X := by rw [hEl]; exact hXpos
    exact absurd ((hside (Fin.last m)).2 hc) (not_lt.mpr hl)

end SkewRestorationBash
