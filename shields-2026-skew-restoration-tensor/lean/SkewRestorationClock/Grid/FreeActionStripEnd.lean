/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionStripEnd.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionTermCell

/-!
# A source end or incident child of the strip chain, of any kind

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`).

`StripEnd fpr p a` collects what the strip chain uses of an end: the mark `ω`, the outers `A`, `R`
with the strip facts, and a `ChildDlog` whose signal is `diagU (ω ∘ A)` and whose neutral head, cast
to the width of `ω`, is `neutralHead ω R p a`.  `StripEnd.ofChild` makes one of every `EndData` or
`TermData` (`childOf`); `StripEnd.ofCell` makes one of a terminal head with the outer of span `a`, whose
only derivative input is the congruence `hcong` of the head blocks (`ownChild`), the only form
available for `a = 1 = t`, where no `TermData` exists.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- An end or child of the strip chain. -/
structure StripEnd (fpr : Lambda) (p a : ℕ) where
  ω : MarkedInner
  A : Diagram
  R : Diagram
  C : ChildDlog fpr p a
  s : ℕ
  t : ℕ
  N : ℕ
  hω : ω.IsLegal
  hp : ω.period = p
  hf2 : 2 ≤ p
  hph : ω.HasPhases s t
  hA : IsConnectedSkew A
  hR : IsConnectedSkew R
  hspR : span R = N
  hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0
  ha1 : 1 ≤ a
  haN : a < N
  hn : C.n = ω.width
  hU : C.U = diagU (ω.compose A)
  hBm : castMat hn C.Bm = neutralHead ω R p a

variable {fpr : Lambda} {p a : ℕ}

theorem StripEnd.constantCoeff_U (E : StripEnd fpr p a) : constantCoeff E.C.U = 1 := by
  rw [E.hU]; exact constantCoeff_diagU _

theorem StripEnd.facts (E : StripEnd fpr p a) :
    ∃ s t N : ℕ, E.ω.IsLegal ∧ E.ω.period = p ∧ 2 ≤ p ∧ E.ω.HasPhases s t ∧
      IsConnectedSkew E.A ∧ IsConnectedSkew E.R ∧ span E.R = N ∧
      (∀ i, 1 ≤ i → i ≤ N → wordY E.R i = 0) ∧ 1 ≤ a ∧ a < N :=
  ⟨E.s, E.t, E.N, E.hω, E.hp, E.hf2, E.hph, E.hA, E.hR, E.hspR, E.hRrow, E.ha1, E.haN⟩

theorem StripEnd.rotate_phases (E : StripEnd fpr p a) :
    ∃ s' t' : ℕ, E.ω.rotate.HasPhases s' t' := by
  have hω' := MarkedInner.isLegal_rotate E.hω
  obtain ⟨s0', t0', hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hω'
  obtain ⟨⟨hs0', -, ht0', -⟩, -⟩ := MarkedInner.HasPhases.facts hω' hph'
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0'
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0'
  exact ⟨s', t', hph'⟩

/-- Every `EndData` or `TermData` is a `StripEnd`. -/
noncomputable def StripEnd.ofChild (hf : Prime fpr) (E : EndData p a ⊕ TermData fpr p a) :
    StripEnd fpr p a :=
  let h := childStrip E
  { ω := childω E, A := childA E, R := childR E, C := childOf hf E
    s := h.choose, t := h.choose_spec.choose, N := h.choose_spec.choose_spec.choose
    hω := h.choose_spec.choose_spec.choose_spec.1
    hp := h.choose_spec.choose_spec.choose_spec.2.1
    hf2 := h.choose_spec.choose_spec.choose_spec.2.2.1
    hph := h.choose_spec.choose_spec.choose_spec.2.2.2.1
    hA := h.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    hR := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
    hspR := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
    hRrow := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
    ha1 := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1
    haN := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2
    hn := childOf_n hf E
    hU := childOf_U_eq hf E
    hBm := childOf_Bm hf E }

theorem StripEnd.ofChild_ω (hf : Prime fpr) (E : EndData p a ⊕ TermData fpr p a) :
    (StripEnd.ofChild hf E).ω = childω E := rfl
theorem StripEnd.ofChild_A (hf : Prime fpr) (E : EndData p a ⊕ TermData fpr p a) :
    (StripEnd.ofChild hf E).A = childA E := rfl
theorem StripEnd.ofChild_R (hf : Prime fpr) (E : EndData p a ⊕ TermData fpr p a) :
    (StripEnd.ofChild hf E).R = childR E := rfl

/-- **A terminal head of an outer of span `a`, over the congruence of the head blocks.** -/
noncomputable def StripEnd.ofCell {s t : ℕ} {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf2 : 2 ≤ p) (hph : ω.HasPhases s t) {A R : Diagram} {N : ℕ} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hMN : span A < N) (ha1 : 1 ≤ span A) (hspa : span A = a)
    (hf : Prime fpr) (W : LambdaField⟦X⟧)
    (hcong : ∃ u : Fin (ω.width + 1) → LambdaField, ∀ i j : Fin (ω.width + 1),
      FSmall fpr ((neutralHead ω R p (span A) - neutralHead ω A p (span A)) i j -
        u i * rhoRow ω.width W j)) :
    StripEnd fpr p a := by
  subst hspa
  exact
  { ω := ω, A := A, R := R, C := ownChild fpr hf hω hp hA R W hcong, s := s, t := t, N := N
    hω := hω, hp := hp, hf2 := hf2, hph := hph, hA := hA, hR := hR, hspR := hspR, hRrow := hRrow
    ha1 := ha1, haN := hMN, hn := rfl, hU := rfl
    hBm := by unfold ownChild; exact castMat_self _ _ }

end SkewRestorationClock.Grid
