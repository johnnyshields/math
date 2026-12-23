-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Reduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Reduction.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Reduction.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Defs

/-!
# Reduction to the distinct line case

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `thm:reduction`, `tab:reduction`, `eq:hard-domain`).

`reduction` applies the ordered table: the divisible exit (`integer_exit`), the coprime exit, the
empty, zero-remainder and coincident exits, the nonline-outer exit and the line entry, and ends
at `eq:hard-domain` by `hard_domain_of_gcd`.  The exits proved elsewhere in the paper are binders
named by their statements in `SkewRibbonPeriod.Reduction.Defs`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The surviving input of `thm:reduction`: two positive distinct marks, two line outers, and the
arithmetic of `eq:hard-domain` for `N = span F`. -/
def HardDomain {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : Prop :=
  markKind χ.ω = .distinct ∧ markKind χ'.ω = .distinct ∧ IsLine χ.D ∧ IsLine χ'.D ∧
    ∃ A B g L r : ℕ, c.p = A * g ∧ c.q = B * g ∧ B < A ∧ 2 ≤ B ∧ Nat.Coprime A B ∧
      span F = L * g + r ∧ 0 < r ∧ r < g

/-- **`thm:reduction`.**  Every strict-period original comparison is excluded by the ordered cases
of `tab:reduction` or has two positive distinct marks, two line outers and `eq:hard-domain`. -/
theorem reduction (hAR : AlignedReconstruction) (hOIM : OuterIndependentMinimality)
    (hCop : CoprimeExit) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentExit) (hOne : OneCoincidentExit)
    (hNon : NonlineOuterExit) (hLine : LineEntry)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') :
    HardDomain c := by
  have hdvd : ¬ c.q ∣ c.p := by
    rintro ⟨k, hk⟩
    have hq := c.q_pos
    have hlt := c.q_lt_p
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k ≤ 1 := by omega
      interval_cases k <;> simp at hk <;> omega
    refine integer_exit hAR hOIM c.jlower c.noLine c.schur c.area c.ribbon c.minF c.minH hk2 ?_
    have hpos : 0 ≤ χ.period := by
      have : 0 < χ.period := lt_trans c.minH.1.2.2.2.period_pos c.larger
      exact this.le
    have : (c.p : ℤ) = k * c.q := by rw [mul_comm]; exact_mod_cast hk
    have e1 : (c.p : ℤ) = χ.period := Int.toNat_of_nonneg hpos
    have e2 : (c.q : ℤ) = χ'.period := Int.toNat_of_nonneg c.minH.1.2.2.2.period_pos.le
    rw [← e1, ← e2]; exact this
  have hcop : ¬ Nat.Coprime c.p c.q := fun h => hCop c h
  have hmarks := marks_exhaust (markKind χ.ω) (markKind χ'.ω)
  have hdist : markKind χ.ω = .distinct ∧ markKind χ'.ω = .distinct := by
    rcases hmarks with ⟨h1, h2⟩ | ⟨hn, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | h
    · exact (hEmp c hdvd h1 h2).elim
    · refine (hZ1 c hdvd ?_).elim
      rcases h with h | h
      · exact Or.inl ⟨h, fun h' => hn ⟨h, h'⟩⟩
      · exact Or.inr ⟨fun h' => hn ⟨h', h⟩, h⟩
    · exact (hTwo c hdvd h1 h2).elim
    · exact (hOne c hdvd h1 h2 h4 h3).elim
    · exact h
  obtain ⟨hd1, hd2⟩ := hdist
  have hDline : IsLine χ.D := by
    by_contra hl
    exact hNon c hdvd hd1 hd2 hl
  have hCline : IsLine χ'.D := hLine c hdvd hcop hd1 hd2 hDline
  have hN : ¬ Nat.gcd c.p c.q ∣ span F := fun h =>
    hZ2 c hdvd hDline hCline h (Or.inl (by rw [hd1]; decide))
  obtain ⟨A, B, g, L, r, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hard_domain_of_gcd c.q_pos c.q_lt_p hdvd hN
  exact ⟨hd1, hd2, hDline, hCline, A, B, g, L, r, h1, h2, h3, h4, h5, h6, h7, h8⟩

end SkewRibbonPeriod
