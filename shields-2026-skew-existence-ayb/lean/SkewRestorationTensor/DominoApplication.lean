/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DominoApplication.lean (cited tensor)
import SkewRestorationTensor.DominoChartStrips
import SkewRestorationTensor.LineFiber

/-!
# The canonical strip pair in the domino case

If the two supplied inners differ up to half-turn, neither parent is a row. The actual
Schur-equal profiles thus have the same positive row index and satisfy the canonical strip
constructor, with no separate positivity premise on either profile.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Domino SkewRestorationClock.Operators
  SkewRestorationClock.Words

private theorem inner_in_row_of_parent_in_row {χ : Chart} (hχ : χ.IsProperLegal)
    (hrow : ∃ i : ℤ, ∀ x ∈ χ.parent, x.1 = i) : ∃ i : ℤ, ∀ x ∈ χ.ω.E, x.1 = i := by
  obtain ⟨d, hd⟩ := hχ.1.2.1
  obtain ⟨a, ha⟩ := hrow
  let t := χ.ω.origin χ.D d
  refine ⟨a - t.1, fun x hx => ?_⟩
  have hy : t + x ∈ χ.parent := by
    apply (MarkedInner.mem_compose hχ.1.2.1).mpr
    refine Or.inl ⟨d, hd, ?_⟩
    exact mem_translate.mpr (show t + x - t ∈ χ.ω.E by rwa [add_sub_cancel_left])
  have he := ha (t + x) hy
  change t.1 + x.1 = a at he
  omega

private theorem row_of_numRows_one {D : Diagram} (h : numRows D = 1) :
    ∃ i : ℤ, ∀ x ∈ D, x.1 = i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, fun x hx => ?_⟩
  have hx' : x.1 ∈ rowSet D := Finset.mem_image_of_mem _ hx
  rwa [hi, Finset.mem_singleton] at hx'

/-- A nonliteral pair with a domino outer has actual canonical strips in both readings; its
outer spans are both two. -/
theorem canonical_strips_of_domino_mismatch {χ θ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hp : χ.period = p) (hp' : θ.period = p)
    (hS : cellSchur χ.parent = cellSchur θ.parent) (ha : χ.D.card = 2)
    (hne : ¬ SameInnerUpToTurn χ.ω.E θ.ω.E) :
    span χ.D = 2 ∧ span θ.D = 2 ∧
      ∃ (r : ℕ) (P Q : Profile (r + 1)),
        cellProfile χ.parent = ⟨r + 1, P⟩ ∧ cellProfile θ.parent = ⟨r + 1, Q⟩ ∧
        ∃ S S' T T' : AnyStrip LambdaField p jtSeries,
          CanonicalStrips χ.parent θ.parent P Q S S' T T' := by
  have hF := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hH := hθ.2.2.2.isConnectedSkew_compose hθ.1
  have hf : span χ.D = 2 := by
    have h₁ := SkewGluing.two_le_span_of_two_le_card hχ.1 hχ.2.1
    have h₂ : span χ.D ≤ χ.D.card := Finset.card_image_le
    omega
  have hsp := span_eq_of_cellSchur_eq hF hH hS
  have hh : span θ.D = 2 := by
    calc
      span θ.D = span θ.parent / p := (chart_numerics hp'.symm hθ).2.2.2.2.2.1
      _ = span χ.parent / p := congrArg (· / p) hsp.symm
      _ = span χ.D := (chart_numerics hp.symm hχ).2.2.2.2.2.1.symm
      _ = 2 := hf
  have hrows : 2 ≤ numRows χ.parent := by
    by_contra! hlt
    have hpos : 0 < numRows χ.parent := Finset.card_pos.mpr (hF.2.1.image _)
    have hrow := inner_in_row_of_parent_in_row hχ (row_of_numRows_one (by omega))
    have hInner := chart_inner_schur_eq hχ hθ (hp.trans hp'.symm) hS
    have h := translate_of_row_schur_eq hχ.2.2.2.1.1 hθ.2.2.2.1.1 hrow hInner
    obtain ⟨t, ht⟩ := h
    exact hne ⟨t, Or.inl ht⟩
  have hr := numRows_eq_of_cellSchur_eq hF hH hS
  have hPF := (cellProfile_spec hF).1
  have hPH := (cellProfile_spec hH).1
  refine ⟨hf, hh, ?_⟩
  cases hP : cellProfile χ.parent with
  | mk rf P =>
    cases hQ : cellProfile θ.parent with
    | mk rh Q =>
      have hpf : rf + 1 = numRows χ.parent :=
        (congrArg (· + 1) (congrArg Sigma.fst hP)).symm.trans hPF
      have hph : rh + 1 = numRows θ.parent :=
        (congrArg (· + 1) (congrArg Sigma.fst hQ)).symm.trans hPH
      have he : rf = rh := Nat.add_right_cancel (hpf.trans (hr.trans hph.symm))
      subst rh
      cases rf with
      | zero => exact ((by decide : ¬ 2 ≤ (0 : ℕ) + 1) (hpf.symm ▸ hrows)).elim
      | succ r =>
        exact ⟨r, P, Q, rfl, rfl, canonical_strips_of_chart_pair hF hH hS hχ hθ
          ⟨0, translate_zero.symm⟩ ⟨0, translate_zero.symm⟩ hp hp' hf hP hQ⟩

end SkewRestorationTensor
