-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientAnti.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientAnti.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientAnti.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveResidueCompose

/-!
# The residue quotient through antitransposition

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): "A genuine ordinary gauge carries its outer involution
before these lists are read."

The closed words of the antitransposition are the complements of the words of the original
(`Xw_antitranspose`, `Yw_antitranspose`), so the upper list of `AT(P)` is `{x : 1 ≤ x ≤ N} `
minus the lower list of `P`, with the span kept, and symmetrically for the lower list
(`mem_betaX_antitranspose`, `mem_betaY_antitranspose`).  Hence a residue quotient `J` of `V`
at a phase strictly inside the width is the residue quotient `AT(J)` of `AT(V)` at the same phase
(`residueQuotient_antitranspose`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The upper list of the antitransposition. -/
theorem mem_betaX_antitranspose {P : Diagram} (hP : IsConnectedSkew P) (x : ℤ) :
    x ∈ betaX (antitranspose P) ↔
      1 ≤ x ∧ x ≤ (span P : ℤ) ∧ (x = span P ∨ x ∉ betaY P) := by
  have hA := isConnectedSkew_antitranspose hP
  rw [mem_betaX_iff_Xw hA, span_antitranspose]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    by_cases hx : x = span P
    · exact Or.inl hx
    · right
      rw [Xw_antitranspose hP (by omega) h2] at h3
      intro hy
      have := ((mem_betaY_iff_Yw hP x).1 hy).2.2
      omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [Xw_antitranspose hP (by omega) h2]
    rcases h3 with h3 | h3
    · rw [h3, Yw_span (span_pos hP)]; norm_num
    · rcases Yw_bit hP (by omega) h2 with h | h
      · omega
      · exfalso
        apply h3
        rw [mem_betaY_iff_Yw hP]
        refine ⟨by omega, ?_, h⟩
        rcases h2.lt_or_eq with h4 | h4
        · exact h4
        · rw [h4, Yw_span (span_pos hP)] at h; omega

/-- The lower list of the antitransposition. -/
theorem mem_betaY_antitranspose {P : Diagram} (hP : IsConnectedSkew P) (y : ℤ) :
    y ∈ betaY (antitranspose P) ↔
      0 ≤ y ∧ y < (span P : ℤ) ∧ (y = 0 ∨ y ∉ betaX P) := by
  have hA := isConnectedSkew_antitranspose hP
  rw [mem_betaY_iff_Yw hA, span_antitranspose]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    by_cases hy : y = 0
    · exact Or.inl hy
    · right
      rw [Yw_antitranspose hP h1 h2.le] at h3
      intro hx
      have := ((mem_betaX_iff_Xw hP y).1 hx).2.2
      omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [Yw_antitranspose hP h1 h2.le]
    rcases h3 with h3 | h3
    · rw [h3, Xw_zero]; norm_num
    · rcases Xw_bit hP h1 h2.le with h | h
      · omega
      · exfalso
        apply h3
        have hy1 : 1 ≤ y := by
          rcases h1.lt_or_eq with h4 | h4
          · omega
          · exfalso; rw [← h4, Xw_zero] at h; omega
        exact (mem_betaX_iff_Xw hP y).2 ⟨hy1, h2.le, h⟩

/-- **The residue quotient through antitransposition.**  If `J` is the residue quotient of `V` at
a phase strictly inside the width, `span V = R q + w`, then `AT(J)` is that of `AT(V)`. -/
theorem residueQuotient_antitranspose {V J : Diagram} {q ρ w : ℤ} {R : ℕ}
    (hV : IsConnectedSkew V) (hJ : IsConnectedSkew J) (hsV : (span V : ℤ) = R * q + w)
    (hsJ : span J = R) (hq : 0 < q) (hρ0 : 0 < ρ) (hρw : ρ < w) (hwq : w < q)
    (h : ResidueQuotient V q ρ J) :
    ResidueQuotient (antitranspose V) q ρ (antitranspose J) := by
  have hsJ' : (span J : ℤ) = R := by exact_mod_cast hsJ
  have hq0 : q ≠ 0 := hq.ne'
  have hR0 : (0 : ℤ) ∈ betaY J := (betaY_iff_word hJ 0).2 (Or.inl rfl)
  have hRX : (R : ℤ) ∈ betaX J := by rw [betaX_iff_word hJ]; left; exact hsJ'.symm
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [mem_betaX_antitranspose hV]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, c, hc⟩
      have hxc : x = q * c + ρ := by linarith
      have hc0 : 0 ≤ c := by
        by_contra hneg; replace hneg := not_le.1 hneg
        nlinarith
      have hcR : c ≤ R := by
        by_contra hneg; replace hneg := not_le.1 hneg
        have : (R + 1 : ℤ) ≤ c := by omega
        nlinarith
      have hxY : x ∉ betaY V := by
        rcases h3 with h3 | h3
        · exfalso
          have : x = R * q + w := by rw [h3, hsV]
          nlinarith
        · exact h3
      have hcY : c ∉ betaY J := fun hcy => hxY (((h.2 x).2 ⟨c, hcy, hxc⟩).1)
      refine ⟨c, ?_, hxc⟩
      rw [mem_betaX_antitranspose hJ, hsJ']
      refine ⟨?_, hcR, Or.inr hcY⟩
      rcases hc0.lt_or_eq with h4 | h4
      · omega
      · exfalso
        rw [← h4] at hcY
        exact hcY hR0
    · rintro ⟨x', hx', rfl⟩
      rw [mem_betaX_antitranspose hJ, hsJ'] at hx'
      obtain ⟨a1, a2, a3⟩ := hx'
      have hx'Y : x' ∉ betaY J := by
        rcases a3 with a3 | a3
        · rw [a3]; intro hy; have := (betaY_bounds hJ hy).2; omega
        · exact a3
      have hxY : q * x' + ρ ∉ betaY V := fun hy =>
        hx'Y (((h.2 _).1 ⟨hy, ⟨x', by ring⟩⟩).elim fun y' hy' => by
          have : y' = x' := mul_left_cancel₀ hq0 (by linarith [hy'.2])
          exact this ▸ hy'.1)
      refine ⟨⟨by nlinarith, by nlinarith, Or.inr hxY⟩, x', by ring⟩
  · rw [mem_betaY_antitranspose hV]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, c, hc⟩
      have hyc : y = q * c + ρ := by linarith
      have hc0 : 0 ≤ c := by
        by_contra hneg; replace hneg := not_le.1 hneg
        nlinarith
      have hyX : y ∉ betaX V := by
        rcases h3 with h3 | h3
        · exfalso; rw [h3] at hyc; nlinarith
        · exact h3
      have hcX : c ∉ betaX J := fun hcx => hyX (((h.1 y).2 ⟨c, hcx, hyc⟩).1)
      have hcR : c < R := by
        by_contra hneg; replace hneg := not_lt.1 hneg
        rcases hneg.lt_or_eq with h4 | h4
        · have : (R + 1 : ℤ) ≤ c := by omega
          nlinarith
        · exact hcX (h4 ▸ hRX)
      refine ⟨c, ?_, hyc⟩
      rw [mem_betaY_antitranspose hJ, hsJ']
      exact ⟨hc0, hcR, Or.inr hcX⟩
    · rintro ⟨y', hy', rfl⟩
      rw [mem_betaY_antitranspose hJ, hsJ'] at hy'
      obtain ⟨a1, a2, a3⟩ := hy'
      have hy'X : y' ∉ betaX J := by
        rcases a3 with a3 | a3
        · rw [a3]; intro hx; have := (betaX_bounds hJ hx).1; omega
        · exact a3
      have hyX : q * y' + ρ ∉ betaX V := fun hx =>
        hy'X (((h.1 _).1 ⟨hx, ⟨y', by ring⟩⟩).elim fun x' hx' => by
          have : x' = y' := mul_left_cancel₀ hq0 (by linarith [hx'.2])
          exact this ▸ hx'.1)
      refine ⟨⟨by nlinarith, by nlinarith, Or.inr hyX⟩, y', by ring⟩

end SkewRibbonPeriod
