/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropReducedClosing

/-! The tied selection, its actual projected subgroup and the four-head seam. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Offsets SkewGluing SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- Natural generators of the same integer subgroup coincide. -/
theorem tied_zmultiples_nat_unique {E E' : ℕ}
    (eq : AddSubgroup.zmultiples (E : ℤ) = AddSubgroup.zmultiples (E' : ℤ)) : E = E' := by
  have h1 : (E : ℤ) ∈ AddSubgroup.zmultiples (E' : ℤ) :=
    eq ▸ AddSubgroup.mem_zmultiples _
  have h2 : (E' : ℤ) ∈ AddSubgroup.zmultiples (E : ℤ) :=
    eq.symm ▸ AddSubgroup.mem_zmultiples _
  rw [Int.mem_zmultiples_iff] at h1 h2
  exact Nat.dvd_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)

/-- At the tied first site, the actual projected generator being Q forces
CaseA on this very box, including the boundary of the principal square. -/
theorem tied_projected_full_period_caseA {X' Y' : ℕ → ℕ → HField}
    {φ : PowerSeries HField} {m n Q d : ℕ} {G : ℤ → HField}
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (gen : AddSubgroup.closure
      (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
        AddSubgroup.zmultiples (Q : ℤ)) :
    CaseA (boxX X' m φ) (m : ℤ) Q Q := by
  obtain ⟨E, g, g0, dg, gE, EQ, genE, caps, per, gper, van⟩ :=
    noDrop_projected_firstSite T
  have eQ : E = Q := tied_zmultiples_nat_unique (genE.symm.trans gen)
  refine ⟨rfl, ?_⟩
  intro u i u0 uQ Qi bound
  by_contra ne
  have uE : u < E := by rw [eQ]; omega
  rcases caps u u0 uE i ne with first | last <;> omega

/-- Full selected pitch and its actual projected divisor are both Q. -/
theorem tied_full_selected_projected {Q b E : ℕ} (bE : b ∣ E) (EQ : E ∣ Q)
    (full : b = Q) : E = Q := by
  exact Nat.dvd_antisymm EQ (full ▸ bE)

/-- One selection supplies either all reduced physical inputs, or the
actual full-period CaseA on that same changed box. No carrier is reselected. -/
theorem selected_tied_reduced_or_full_caseA {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField) (E : ℕ),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      b ∣ E ∧ E ∣ Q ∧
      AddSubgroup.closure (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
        AddSubgroup.zmultiples (E : ℤ) ∧
      ((b < Q ∧ ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        2 * b ≤ Q ∧ NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
        NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b) ∨
       (b = Q ∧ E = Q ∧ CaseA (boxX X' m φ) (m : ℤ) Q Q)) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, T, bQ, projected, reduced⟩ :=
    selected_reduced_four_natural_heads FM OB pair c0 nm lose data interior gcd
  obtain ⟨E, g, g0, dg, gE, EQ, gen, caps, per, gper, van⟩ := noDrop_projected_firstSite T
  have bE := projected E gen
  refine ⟨X', Y', φ, d, G, b, Fu, E, ch, T, bE, EQ, gen, ?_⟩
  have ble : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  rcases lt_or_eq_of_le ble with small | full
  · exact Or.inl ⟨small, reduced small⟩
  · have eQ := tied_full_selected_projected bE EQ full
    have genQ : AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (Q : ℤ) := by simpa only [eQ] using gen
    exact Or.inr ⟨full, eQ, tied_projected_full_period_caseA T genQ⟩

/-- A fixed-box head join: the full branch uses the same box's proven CaseA,
while the proper branch uses the already-produced physical heads. -/
theorem tied_fixed_box_four_head_join {F B : Diagram} {m c n Q t q₀ d b E : ℕ}
    {h : Coequal F B (m + c)} {X' Y' : ℕ → ℕ → HField}
    {φ : PowerSeries HField} {G : ℤ → HField}
    (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (bE : b ∣ E) (EQ : E ∣ Q)
    (gen : AddSubgroup.closure (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
      AddSubgroup.zmultiples (E : ℤ))
    (reduced : b < Q → NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
      NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b) :
    NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
    NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b ∧
    2 * Q + 3 * b + c ≤ m + c := by
  have bQ := bE.trans EQ
  have ble : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  have room : 2 * Q + 3 * b + c ≤ m + c := by
    have five := T.five
    have five' : 5 * Q ≤ m := by exact_mod_cast five
    omega
  rcases lt_or_eq_of_le ble with small | full
  · exact ⟨(reduced small).1, (reduced small).2.1, (reduced small).2.2.1,
      (reduced small).2.2.2, room⟩
  · have eQ := tied_full_selected_projected bE EQ full
    have genQ : AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (Q : ℤ) := by simpa only [eQ] using gen
    have empty := tied_projected_full_period_caseA T genQ
    have heads := caseA_four_natural_heads FM OB pair (by omega) nm lose data interior ch low
      h0 h1 gcd norm T empty
    obtain ⟨hF, hB, hRF, hRB, _⟩ := heads
    subst b
    simp only [Nat.add_sub_cancel_left] at hF hB hRF hRB
    exact ⟨hF, hB, hRF, hRB, room⟩

/-- All tied natural-head placement inputs on one actual selected box, Carrier,
pitch and raw profile. The two-offset theorem and a chart are separate. -/
theorem selected_tied_all_natural_head_inputs {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField) (E : ℕ),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      (∃ C : Carrier HField d, C.m = m ∧ C.H = m - n ∧ C.c = c ∧
        C.X = X' ∧ C.Y = Y' ∧ ∀ i : ℤ, G i = C.g i) ∧
      b ∣ Q ∧ b ≤ Q ∧ b ∣ E ∧ E ∣ Q ∧
      AddSubgroup.closure (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
        AddSubgroup.zmultiples (E : ℤ) ∧
      ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
      NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
      NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b ∧
      2 * Q + 3 * b + c ≤ m + c := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, low, h0, h1, norm, T, carrier, bQ, projected,
    reduced, full⟩ :=
    selected_reduced_four_natural_heads_with_fields FM OB pair c0 nm lose data interior gcd
  obtain ⟨E, g, g0, dg, gE, EQ, gen, caps, per, gper, van⟩ := noDrop_projected_firstSite T
  have bE := projected E gen
  have heads := tied_fixed_box_four_head_join FM OB pair c0 nm lose data interior ch low h0 h1
    gcd norm T bE EQ gen (fun small => (reduced small).2.2.2)
  have ble : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  have lists : ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b := by
    rcases lt_or_eq_of_le ble with small | eq
    · exact ⟨(reduced small).1, (reduced small).2.1⟩
    · have eQ := tied_full_selected_projected bE EQ eq
      have genQ : AddSubgroup.closure
          (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
            AddSubgroup.zmultiples (Q : ℤ) := by simpa only [eQ] using gen
      exact full (tied_projected_full_period_caseA T genQ)
  exact ⟨X', Y', φ, d, G, b, Fu, E, ch, T, carrier, bQ, ble, bE, EQ, gen, lists.1, lists.2, heads⟩

end SkewExistenceAyb.OneShort
