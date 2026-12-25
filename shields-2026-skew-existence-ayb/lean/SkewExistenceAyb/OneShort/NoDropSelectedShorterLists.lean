/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropRawShorterLists
import SkewExistenceAyb.OneShort.NoDropRotatedHeads
import SkewExistenceAyb.OneShort.NoDropSelectedProfileRead

/-! The raw shorter lists from the one selected box witness. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- A physical natural head remains valid when its continuation is read at a smaller pitch. -/
theorem natural_head_of_pitch_le {A : Diagram} {N Q c b : ℕ}
    (head : NaturalHead A N Q c Q) (bQ : b ≤ Q) : NaturalHead A N Q c b := by
  refine ⟨head.cut_before, head.cut_after, head.initial_cut, head.contained, ?_⟩
  obtain ⟨L, cL, QL, fit, stop, words, closes⟩ := head.continuation
  exact ⟨L, cL, by omega, fit, stop, words, fun a z item ab => closes a z item (by omega)⟩

/-- The selected box witnesses yield raw physical `ShorterLists` and all four fitted heads
on that same witness if its selected first-site branch is `CaseA`. No assertion of `CaseA`
for arbitrary or all selections is made. -/
theorem selected_caseA_raw_shorter_heads_with_growth {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) ∧
      (m - n + 2 * c + 3 ≤ d) ∧
      (∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      (CaseA (boxX X' m φ) (m : ℤ) Q Q →
        ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField), b ∣ Q ∧
          ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
          NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
          NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b ∧
          2 * Q + 3 * b + c ≤ m + c) := by
  obtain ⟨X', Y', φ, p, d, G, ch, low, h0, h1, hp, norm, step, blank, carrier, lists⟩ :=
    exists_boxLists_with_carrier_fields pair h data (by omega) nm interior
  have pQ : p = Q := by
    have e := hp.symm.trans gcd
    have h₁ : (p : ℤ) ∈ AddSubgroup.zmultiples (Q : ℤ) := e ▸ AddSubgroup.mem_zmultiples _
    have h₂ : (Q : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := e.symm ▸ AddSubgroup.mem_zmultiples _
    rw [Int.mem_zmultiples_iff] at h₁ h₂
    exact Nat.dvd_antisymm (by exact_mod_cast h₂) (by exact_mod_cast h₁)
  subst p
  have prefRows := noDropRows (m + c) FM OB F B pair h m n Q t q₀ (by omega) nm lose data
    interior X' Y' φ ch low h0 h1 gcd norm
  have TL := lists (fun _ => prefRows)
  refine ⟨X', Y', φ, d, G, ch, low, h0, h1, norm, ?_, ?_, TL, ?_⟩
  · simpa only [Nat.add_sub_cancel_left] using step
  · simpa only [Nat.add_sub_cancel_left] using blank
  · intro empty
    obtain ⟨C, Cm, CH, Cc, CX, CY, CG⟩ := carrier
    have Cc' : C.c = c := by simpa only [Nat.add_sub_cancel_left] using Cc
    obtain ⟨b, Fu, bQ, chain, SL⟩ :=
      caseA_raw_shorter_of_carrier_with_chain FM OB pair c0 nm lose data interior ch low h0 h1
        gcd norm TL empty C Cm CH Cc' CX CY CG
    obtain ⟨Ψ, Ψ0, Ψ1, compX, compY, trivial, undo⟩ :=
      caseA_common_gauge_fitted_undo FM OB pair (by omega) nm lose data interior ch low h0 h1
        gcd norm empty
    have intChain : IntegerOffsetGrowth (selectedStableProfile Y' φ m n Q G) (m - n) d b b :=
      stable_period_chain_to_integer chain
    have growth := selected_integer_growth_to_offset c0 nm TL SL bQ undo intChain
    have b_le : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
    have heads := caseA_four_natural_heads FM OB pair (by omega) nm lose data interior ch low h0 h1
      gcd norm TL empty
    obtain ⟨headF, headB, headRF, headRB, _, _, headRoom, _⟩ := heads
    simp only [Nat.add_sub_cancel_left] at headF headB headRF headRB headRoom
    refine ⟨b, Fu, bQ, SL, growth, natural_head_of_pitch_le headF b_le,
      natural_head_of_pitch_le headB b_le, natural_head_of_pitch_le headRF b_le,
      natural_head_of_pitch_le headRB b_le, ?_⟩
    omega

/-- The selected raw lists and heads, projected from the same growth-certified selection. -/
theorem selected_caseA_raw_shorter_and_heads {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) ∧
      (m - n + 2 * c + 3 ≤ d) ∧
      (∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ (m - n : ℕ) + c → G i = 0) ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      (CaseA (boxX X' m φ) (m : ℤ) Q Q →
        ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField), b ∣ Q ∧
          ShorterLists h (m - n) b c d Fu ∧
          NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
          NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b ∧
          2 * Q + 3 * b + c ≤ m + c) := by
  obtain ⟨X', Y', φ, d, G, ch, low, h0, h1, norm, step, blank, TL, selected⟩ :=
    selected_caseA_raw_shorter_heads_with_growth FM OB pair c0 nm lose data interior gcd
  refine ⟨X', Y', φ, d, G, ch, low, h0, h1, norm, step, blank, TL, ?_⟩
  intro empty
  obtain ⟨b, Fu, bQ, SL, _, headF, headB, headRF, headRB, room⟩ := selected empty
  exact ⟨b, Fu, bQ, SL, headF, headB, headRF, headRB, room⟩

end SkewExistenceAyb.OneShort
