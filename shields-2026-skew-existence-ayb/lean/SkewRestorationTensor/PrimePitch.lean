/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PrimePitch.lean (cited tensor)
import SkewRestorationTensor.CanonicalPhysicalStrips
import SkewRestorationTensor.RibbonRestoration

/-!
# Prime-pitch comparison and fibers

At prime pitch the proper leading period already contradicts a nonliteral domino pair. The
area descent then determines the literal inner without any propagation or rise hypothesis.
This yields the prime-pitch fiber on each class where restoration is available (`cor:fiber`).
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

private theorem no_prime_domino_mismatch {χ θ : Chart} {p : ℕ} (prime : p.Prime)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hp : χ.period = p) (hp' : θ.period = p)
    (hS : cellSchur χ.parent = cellSchur θ.parent) (hD : χ.D.card = 2)
    (hne : ¬ SameInnerUpToTurn χ.ω.E θ.ω.E) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel prime.pos).symm⟩
  obtain ⟨hd, hc, r, P, Q, hP, hQ, S, S', T, T', strips⟩ :=
    canonical_strips_of_domino_mismatch hχ hθ hp hp' hS hD hne
  have hB := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hH := hθ.2.2.2.isConnectedSkew_compose hθ.1
  obtain ⟨_, _, _, _, _, _, lead | lead⟩ :=
    canonical_exceptional_leading hB hH hS hχ hθ ⟨0, translate_zero.symm⟩
      ⟨0, translate_zero.symm⟩ hp hp' hd hc hP hQ S S' T T' strips hne
  · obtain ⟨q, hqp, hq, hlt, _⟩ := lead
    rcases (Nat.dvd_prime prime).mp hqp with e | e <;> omega
  · obtain ⟨q, hqp, hq, hlt, _⟩ := lead
    rcases (Nat.dvd_prime prime).mp hqp with e | e <;> omega

/-- At a prime pitch any two supplied legal proper charts of Schur-equal parents have the
same literal inner up to turn, independent of restoration or rise promotion. -/
theorem prime_pitch_inner_agreement {χ θ : Chart} {p : ℕ} (prime : p.Prime)
    (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal) (hp : χ.period = p) (hp' : θ.period = p)
    (hS : cellSchur χ.parent = cellSchur θ.parent) : SameInnerUpToTurn χ.ω.E θ.ω.E := by
  classical
  by_contra hne
  have step := compare_chart_pair_of_corner_and_domino_at corner_comparison_step
    (fun C H hC hH hCp hHp hs hd hn =>
      (no_prime_domino_mismatch prime hC hH hCp hHp hs hd hn).elim) hχ hθ hp hp' hS
  obtain ⟨g, hd, hg, hgp, _⟩ := step.2 hne
  rcases (Nat.dvd_prime prime).mp hd with e | e <;> omega

/-- For prime pitch, the actual class equality requires restoration alone. The literal inner
comparison uses no hypothesis about the unique-rise step. -/
theorem prime_pitch_fiber_class_eq {χ : Chart} {p : ℕ} (prime : p.Prime)
    (hχ : χ.IsProperLegal) (hp : χ.period = p)
    (restore : ∀ H, connectedClass (cellSchur χ.parent) H →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  apply fiber_class_eq_of_chart_comparison hχ
  · intro H hH
    obtain ⟨ψ, hψ, hψH, hψp⟩ := restore H hH
    exact ⟨ψ, hψ, hψH, hψp.trans hp.symm⟩
  · intro H ψ hH hψ ⟨t, ht⟩ hψp
    have hs := hH.2.symm
    rw [ht, cellSchur_translate] at hs
    exact prime_pitch_inner_agreement prime hχ hψ hp (hψp.trans hp) hs

/-- The prescribed fiber of a prime-pitch empty-overlap ribbon composition is unconditional. -/
theorem prime_empty_overlap_ribbon_class_eq {χ : Chart} {p : ℕ} (prime : p.Prime)
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  apply prime_pitch_fiber_class_eq prime hχ hp
  intro H hH
  have hF := hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨_, ψ, hψ, hψH, hψp, _⟩ := restore_empty_overlap_ribbon hF hH.1 hH.2.symm hχ
    ⟨0, translate_zero.symm⟩ hp hw ribbon
  exact ⟨ψ, hψ, hψH, hψp⟩

end SkewRestorationTensor
