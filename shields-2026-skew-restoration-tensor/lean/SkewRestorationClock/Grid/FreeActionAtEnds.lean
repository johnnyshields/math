/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionAtEnds.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionTermKappa
import SkewRestorationClock.Grid.FreeActionTermKinds

/-!
# Ends of either kind with the kind recorded, and the terminal monic from the Schur divisibility

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`): the incident child and the occurrence-type source ends are terminal at
the head.

`hkappa_of_dvd`: the hypothesis `hκ` of `exists_end_row` for an outer `A` of span `a` is
`termKappa_small`, given that the prime divides the Schur function of the composite `ω ∘ A`.
`exists_end_row_kind` is `exists_end_row` returning `EndKind` (the terminal datum is a
`TermDataStrip`), for an outer that is either longer than `a` or of span `a` with that divisibility.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- The kind of an end over the outer `A` at the head `a`: an `EndData` when `a < span A`, a
`TermDataStrip` when `a = span A`. -/
def EndKindAt {p : ℕ} {fpr : Lambda} (a : ℕ) (E : EndData p a ⊕ TermData fpr p a)
    (A : Diagram) : Prop :=
  (∃ E' : EndData p a, E = Sum.inl E' ∧ a < span A) ∨
    ∃ T : TermDataStrip fpr p a, E = Sum.inr T.toTermData ∧ a = span A

theorem EndKindAt.kind {p a : ℕ} {fpr : Lambda} {E : EndData p a ⊕ TermData fpr p a} {A : Diagram}
    (h : EndKindAt a E A) : EndKind E := by
  rcases h with ⟨E', h, -⟩ | ⟨T, h, -⟩
  · exact Or.inl ⟨E', h⟩
  · exact Or.inr ⟨T, h⟩

theorem EndKindAt.span_eq {p a : ℕ} {fpr : Lambda} {E : EndData p a ⊕ TermData fpr p a}
    {A : Diagram} (h : EndKindAt a E A) (T : TermDataStrip fpr p a)
    (hT : E = Sum.inr T.toTermData) : a = span A := by
  rcases h with ⟨E', h, -⟩ | ⟨T', -, h⟩
  · rw [hT] at h; exact absurd h (by simp)
  · exact h

/-- **`hκ` of a terminal end from the divisibility of its Schur function by the prime.** -/
theorem hkappa_of_dvd {p a N : ℕ} {fpr c₀ r₀ : Lambda} {S : ℕ+} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hMN : span A < N) (hf : Prime fpr) (hfe : fpr = c₀ * MvPolynomial.X S + r₀) (hc : c₀ ≠ 0)
    (hcS : S ∉ c₀.vars) (hr : S ∉ r₀.vars) (hSspan : (S : ℕ) = span A * p + ω.width)
    (hM2 : 2 ≤ span A) (hschur : fpr ∣ (cellProfile (ω.compose A)).2.schur) :
    a = span A → ∀ {s t : ℕ}, ω.HasPhases s t → ∀ (c : LambdaField⟦X⟧)
      (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
        LambdaField),
      (∀ i, coeff i c =
        coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) →
      IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
        (Finset.univ.image (Prof.properCol (cellProfile A).2))
        (Finset.univ.image (Prof.properRow (cellProfile A).2)) →
      FSmall fpr (algebraMap Lambda LambdaField 1 *
        (coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) / coeff 1 c)) :=
  fun _ _ _ hph c Lc hHc hLc =>
    termKappa_small hω hp hf2 hph hA hR hspR hRrow hMN hf hfe hc hcS hr hSspan hM2 hschur c Lc hHc
      hLc

/-- **`exists_end_row` with the kind recorded.**  Either `a < span A` (an `EndData`), or `a = span A`
and the terminal monic `hκ` (a `TermDataStrip`). -/
theorem exists_end_row_kind {p a N : ℕ} {fpr : Lambda} {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hMN : span A < N) (ha1 : 1 ≤ a) (haM : a ≤ span A) (hfpr : Prime fpr)
    (hκ : a = span A → ∀ {s t : ℕ}, ω.HasPhases s t → ∀ (c : LambdaField⟦X⟧)
      (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
        LambdaField),
      (∀ i, coeff i c =
        coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) →
      IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
        (Finset.univ.image (Prof.properCol (cellProfile A).2))
        (Finset.univ.image (Prof.properRow (cellProfile A).2)) →
      FSmall fpr (algebraMap Lambda LambdaField 1 *
        (coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) / coeff 1 c))) :
    ∃ E : EndData p a ⊕ TermData fpr p a, EndKindAt a E A ∧ childω E = ω ∧ childA E = A ∧
      childR E = R := by
  rcases lt_or_eq_of_le haM with h | h
  · obtain ⟨E, h1, h2, h3, -⟩ := exists_endData_row hω hp hf2 hA hR hspR hRrow hMN ha1 h
    exact ⟨Sum.inl E, Or.inl ⟨E, rfl, h⟩, h1, h2, h3⟩
  · obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
    obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    obtain ⟨T, h1, h2, h3, -⟩ := exists_termDataStrip_row hω hp hf2 hph hA hR hspR hRrow hMN ha1
      haM hfpr (hκ h hph)
    exact ⟨Sum.inr T.toTermData, Or.inr ⟨T, rfl, h⟩, h1, h2, h3⟩

/-- The prime divides the Schur function of the half-turned composite when it divides that of the
composite. -/
theorem dvd_schur_rotate_compose {fpr : Lambda} {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegal) (hD : IsConnectedSkew D)
    (h : fpr ∣ (cellProfile (ω.compose D)).2.schur) :
    fpr ∣ (cellProfile (ω.rotate.compose (rotate D))).2.schur := by
  rw [MarkedInner.rotate_compose hD.2.1 ω, cellProfile_rotate (hω.isConnectedSkew_compose hD)]
  change fpr ∣ ((cellProfile (ω.compose D)).2.rotate).schur
  rw [Profile.schur_rotate]
  exact h

/-- **An end of either kind over a given mark, outer and long row**, the outer being longer than
`a`, or of span `a` with the Schur divisibility that gives the terminal monic. -/
theorem exists_end_row_of_case {p a N : ℕ} {fpr c₀ r₀ : Lambda} {S : ℕ+} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hMN : span A < N) (ha2 : 2 ≤ a) (hf : Prime fpr)
    (hfe : fpr = c₀ * MvPolynomial.X S + r₀) (hc : c₀ ≠ 0) (hcS : S ∉ c₀.vars)
    (hr : S ∉ r₀.vars) (hSspan : (S : ℕ) = a * p + ω.width)
    (hcase : a < span A ∨ (a = span A ∧ fpr ∣ (cellProfile (ω.compose A)).2.schur)) :
    ∃ E : EndData p a ⊕ TermData fpr p a, EndKindAt a E A ∧ childω E = ω ∧ childA E = A ∧
      childR E = R := by
  refine exists_end_row_kind hω hp hf2 hA hR hspR hRrow hMN (by omega) ?_ hf ?_
  · rcases hcase with h | ⟨h, -⟩ <;> omega
  · rcases hcase with h | ⟨h, hdvd⟩
    · intro hEq
      exact absurd hEq (by omega)
    · exact hkappa_of_dvd hω hp hf2 hA hR hspR hRrow hMN hf hfe hc hcS hr
        (by rw [← h]; exact hSspan) (by omega) hdvd

end SkewRestorationClock.Grid
