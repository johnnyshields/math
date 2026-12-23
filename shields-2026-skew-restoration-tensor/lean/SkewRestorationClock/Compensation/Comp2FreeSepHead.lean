/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2FreeSepHead.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2FreeSepEnds

/-!
# `lem:free-action`: the degrees of `eq:normal-border` at the head `a = 1` and at `a = t`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "Let \(b\) be the fine opening of the first maximum in the current read.  For
\(a=1\) freeness gives \(b\ge2p\).  For \(a=t\) any positive grid start at most \(tp\) would cover
\(J_t\), so \(b\ge(t+1)p\).  In either case \(ap+w\le S\) and \(ap+w<b\).  Thus
\eqref{eq:normal-border} holds through degree \(ap+w\), including the incident terminal \(S\) when
\(a=t\)."

`head_bounds`: the arithmetic of the two cases.  The first maximum opens at a positive multiple `b`
of `p`; `J_a = [a p, a p + w]` is covered when `b ≤ a p` and `a p + w ≤ b + s`; freeness is the
negation.  `border_small_ends_head`: `Compensation.border_small_ends` at `m = a p + w` for
`a = 1` or `a = t`, with `s = t p + w`; the case `a = t` has `m = s`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Grid PowerSeries MvPolynomial

/-- **The arithmetic of the first maximum against a free head.** -/
theorem head_bounds {p w t a b s : ℕ} (hw : w < p) (ht : 1 ≤ t) (hs : s = t * p + w)
    (hb0 : 0 < b) (hgrid : p ∣ b) (ha : a = 1 ∨ a = t)
    (hfree : ¬ (b ≤ a * p ∧ a * p + w ≤ b + s)) :
    a * p + w ≤ s ∧ a * p + w < b := by
  obtain ⟨c, rfl⟩ := hgrid
  have hp : 0 < p := by omega
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hb0
    · exact h
  subst hs
  rcases ha with rfl | rfl
  · have hc2 : 2 ≤ c := by
      by_contra h
      have : c = 1 := by omega
      subst this
      exact hfree ⟨by simp, by nlinarith⟩
    refine ⟨by nlinarith, ?_⟩
    nlinarith
  · have hct : a + 1 ≤ c := by
      by_contra h
      have hle : c ≤ a := by omega
      have h1 : p * c ≤ a * p := by nlinarith
      exact hfree ⟨h1, by nlinarith⟩
    refine ⟨le_rfl, ?_⟩
    nlinarith

/-- **`eq:normal-border` at the head `a = 1` or `a = t`**: `Compensation.border_small_ends` at
`m = a p + w`.  `hgrid`, `hb0`: the first maximum of the mate opens at a positive multiple of `p`;
`hfree`: the head `J_a` is not covered by it. -/
theorem border_small_ends_head {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hε₁ : ∀ k, k < O₁.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hε₂ : ∀ k, k < O₂.r → ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    {p w t a : ℕ} (hw : w < p) (ht : 1 ≤ t) (hst : s = t * p + w)
    (hb0 : 0 < O₂.a 1) (hgrid : p ∣ O₂.a 1) (ha : a = 1 ∨ a = t)
    (hfree : ¬ (O₂.a 1 ≤ a * p ∧ a * p + w ≤ O₂.a 1 + s))
    {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegal) (hD : IsConnectedSkew D) {v : ℤ × ℤ}
    (hpar : P₁.cells = translate v (ω.compose D))
    (hocc₁ : ∀ (k : ℕ) (hk : k < O₁.r), ∃ (Dk : Diagram) (u : ℤ × ℤ), IsConnectedSkew Dk ∧
      (compProfile (O₁.flags.comp k hk)).cells = translate u (ω.compose Dk))
    {ωK : MarkedInner} {AK : Diagram} (hωK : ωK.IsLegal) (hAK : IsConnectedSkew AK) {u₀ : ℤ × ℤ}
    (hocc₂ : (compProfile (O₂.flags.comp 0 O₂.r_pos)).cells = translate u₀ (ωK.compose AK)) :
    ∃ (i : ℕ) (DL DR : Diagram), i ≤ O₁.r ∧ IsConnectedSkew DL ∧ IsConnectedSkew DR ∧
      (i = 0 ∧ DL = D ∨ ∃ (k : ℕ) (hk : k < O₁.r), i = k + 1 ∧ ∃ u : ℤ × ℤ,
        (compProfile (O₁.flags.comp k hk)).cells = translate u (ω.compose DL)) ∧
      (i = O₁.r ∧ DR = D ∨ ∃ (k : ℕ) (hk : k < O₁.r), i = k ∧ ∃ u : ℤ × ℤ,
        (compProfile (O₁.flags.comp k hk)).cells = translate u (ω.compose DR)) ∧
      SmallSeries f (a * p + w)
        (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
            diagU (ωK.rotate.compose (rotate AK)) -
          diagU (ω.compose DL) * diagU (ω.rotate.compose (rotate DR))) := by
  obtain ⟨h1, h2⟩ := head_bounds hw ht hst hb0 hgrid ha hfree
  exact border_small_ends hf hfs hs hd O₁ O₂ hM hMne hP hε₁ hε₂ (m := a * p + w) (by omega) h2
    hω hD hpar hocc₁ hωK hAK hocc₂

end SkewRestorationClock.Compensation
