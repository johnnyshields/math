/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.LabeledAlternative
import SkewRibbonCoarsenings.MainTheorems

/-!
# The repeated-pair unit refinement of the recognition theorems

Formalizes `shields-2026-skew-ribbon-coarsenings.tex`, sections `sec:algebra` and
`sec:recognition` (`lem:labels`, `thm:coarse`, `thm:main-recognition`).

A coarse certificate of `thm:coarse` or `thm:main-recognition` can be chosen so that, if its
distinguishing partition has a repeated pair, the ordinary discrepancy is `±1`.  The refinement is
not a corollary of the unrefined certificate; it is carried through the recognition induction
(`eq:coefficient-grid` preserves repeated-part multiplicities; reversal preserves `mult`), starting
from the labeled finite-output form `LabeledLocalAlternative`.  Sorry-free.
-/

namespace SkewRibbonCoarsenings

/-- A coarse certificate (`eq:coarse-certificate`) whose discrepancy is `±1` whenever the
distinguishing partition has a repeated pair (`lem:labels`, `thm:coarse`,
`thm:main-recognition`). -/
def UnitCertificate (H : ℕ → ℕ) (n : ℕ) (S S' : Finset ℕ) (lam : Multiset ℕ) : Prop :=
  CoarseCertificate H n S S' lam ∧
    (HasRepeatedPart lam →
      (mult n S lam : ℤ) - mult n S' lam = 1 ∨ (mult n S lam : ℤ) - mult n S' lam = -1)

/-- A repeated part value of the scaled multiset `p · λ` comes from one of `λ`
(`eq:coefficient-grid`). -/
lemma hasRepeatedPart_of_map_mul {p : ℕ} (hp : 0 < p) {lam : Multiset ℕ}
    (h : HasRepeatedPart (lam.map (p * ·))) : HasRepeatedPart lam := by
  have hinj : Function.Injective (p * · : ℕ → ℕ) := fun a b h => Nat.eq_of_mul_eq_mul_left hp h
  obtain ⟨j, hj, hc⟩ := h
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hj)
  rw [Multiset.count_map_eq_count' (p * ·) lam hinj i] at hc
  exact ⟨i, Multiset.mem_toFinset.2 hi, hc⟩

/-- Certificates with the unit refinement lift through the coefficient grid
(`eq:coefficient-grid`). -/
lemma UnitCertificate.scale {H : ℕ → ℕ} {m p : ℕ} {A A' E : Finset ℕ} {lam : Multiset ℕ}
    (hp : 0 < p) (hA : IsCutSet m A) (hA' : IsCutSet m A') (hE : IsCutSet p E)
    (hH : H m ≤ H (m * p)) (h : UnitCertificate H m A A' lam) :
    UnitCertificate H (m * p) (compCuts m A p E) (compCuts m A' p E) (lam.map (p * ·)) := by
  refine ⟨CoarseCertificate.scale hp hA hA' hE hH h.1, fun hrep => ?_⟩
  rw [mult_scale hp hA hE, mult_scale hp hA' hE]
  exact h.2 (hasRepeatedPart_of_map_mul hp hrep)

/-- Certificates with the unit refinement are unchanged by reversing the second composition. -/
lemma UnitCertificate.rev_right {H : ℕ → ℕ} {n : ℕ} {S S' : Finset ℕ} {lam : Multiset ℕ}
    (hn : 0 < n) (hS' : IsCutSet n S') (h : UnitCertificate H n S S' lam) :
    UnitCertificate H n S (revCuts n S') lam := by
  refine ⟨h.1.rev_right hn hS', fun hrep => ?_⟩
  rw [mult_revCuts hn hS' h.1.1]
  exact h.2 hrep

/-- `thm:coarse` and `prop:budget`, with the repeated-pair refinement, from the labeled
finite-output form of `prop:local-alternative`.  The proof is that of
`coarse_recognition_of_budget` with `UnitCertificate` in place of `CoarseCertificate`. -/
theorem coarse_recognition_unit_of_budget {H : ℕ → ℕ} (hH : MonotoneDvd H)
    (hLA : LabeledLocalAlternative H) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (S S' : Finset ℕ), IsCutSet n S → IsCutSet n S' →
      (FactorWitness n S S' ∧ Psi n S = Psi n S') ∨ ∃ lam, UnitCertificate H n S S' lam := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn S S' hS hS'
    rcases hLA n S S' hS hS' with h | h |
        ⟨p, d, A, A', E, S'', hp3, hpd, hpdle, hdn, hdlt, hA, hA', hE, hSeq, hor, hS''eq, -⟩ | hc
    · subst h
      have := FactorWitness.refl hn hS
      exact Or.inl ⟨this, this.Psi_eq⟩
    · subst h
      have := FactorWitness.rev_self hn hS
      exact Or.inl ⟨this, this.Psi_eq⟩
    · have hpn : p ∣ n := hpd.trans hdn
      have hpn' : p < n := by omega
      have hS'eq : S' = compCuts (n / p) A' p E ∨ revCuts n S' = compCuts (n / p) A' p E := by
        rcases hor with h | h
        · exact Or.inl (h ▸ hS''eq)
        · exact Or.inr (h ▸ hS''eq)
      have hp : 0 < p := by omega
      obtain ⟨m, hm⟩ : ∃ m, n / p = m := ⟨_, rfl⟩
      have hnm : n = m * p := by rw [← hm]; exact (Nat.div_mul_cancel hpn).symm
      rw [hm] at hSeq hS'eq hA hA'
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · simp at hnm; omega
        · exact h
      have hmn : m < n := by
        rw [hnm]
        nlinarith
      have hdvd : m ∣ n := ⟨p, hnm⟩
      have key : FactorWitness n S (compCuts m A' p E) ∨
          ∃ lam, UnitCertificate H n S (compCuts m A' p E) lam := by
        rcases ih m hmn hm1 A A' hA hA' with ⟨hw, _⟩ | ⟨lam, hc⟩
        · left
          rw [hSeq, hnm]
          exact hw.comp hp hE
        · right
          refine ⟨lam.map (p * ·), ?_⟩
          rw [hSeq, hnm]
          exact UnitCertificate.scale hp hA hA' hE (hnm ▸ hH m n hm1 hn hdvd) hc
      have hcomp : IsCutSet n (compCuts m A' p E) := by
        rw [hnm]; exact compCuts_isCutSet hp hA' hE
      rcases hS'eq with h | h
      · rw [h]
        rcases key with hw | hc
        · exact Or.inl ⟨hw, hw.Psi_eq⟩
        · exact Or.inr hc
      · have hS'r : S' = revCuts n (compCuts m A' p E) := by
          rw [← h, revCuts_revCuts hS']
        rw [hS'r]
        rcases key with hw | ⟨lam, hc⟩
        · have := hw.flip
          exact Or.inl ⟨this, this.Psi_eq⟩
        · exact Or.inr ⟨lam, hc.rev_right hn hcomp⟩
    · obtain ⟨lam, hl, hu⟩ := labeledCertificate_cert (by omega) hS hS' hc
      exact Or.inr ⟨lam, hl, hu⟩

/-- `prop:budget` with the repeated-pair refinement: exactly one of a factor-reversal witness with
equal substitution maps, and a coarse certificate with at most `H n` blocks, which has unit
discrepancy when its partition has a repeated pair. -/
theorem budget_recognition_unit {H : ℕ → ℕ} (hH : MonotoneDvd H)
    (hLA : LabeledLocalAlternative H) {n : ℕ} (hn : 1 ≤ n) {S S' : Finset ℕ} (hS : IsCutSet n S)
    (hS' : IsCutSet n S') :
    Xor (FactorWitness n S S' ∧ Psi n S = Psi n S') (∃ lam, UnitCertificate H n S S' lam) := by
  rcases coarse_recognition_unit_of_budget hH hLA n hn S S' hS hS' with h | h
  · exact Or.inl ⟨h, fun ⟨lam, hc⟩ => factorWitness_not_certificate hn hS hS' h.1 lam hc.1⟩
  · refine Or.inr ⟨h, fun hw => ?_⟩
    obtain ⟨lam, hc⟩ := h
    exact factorWitness_not_certificate hn hS hS' hw.1 lam hc.1

/-- `thm:coarse` with its final clause: for compositions of weight `n`, exactly one of a
factor-reversal witness with `Ψ_β = Ψ_γ`, and some `λ ⊢ n` with `ℓ(λ) ≤ Ω(n) + 2` and
`m_β(λ) - m_γ(λ) ∈ {-2, -1, 1, 2}` with distinct parts except possibly one repeated pair, in which
case the discrepancy is `±1`. -/
theorem thm_coarse_unit {n : ℕ} (hn : 1 ≤ n) {S S' : Finset ℕ} (hS : IsCutSet n S)
    (hS' : IsCutSet n S') :
    Xor (FactorWitness n S S' ∧ Psi n S = Psi n S')
      (∃ lam, UnitCertificate (fun n => ArithmeticFunction.cardFactors n + 2) n S S' lam) :=
  budget_recognition_unit monotoneDvd_omega labeledLocalAlternativeOmega hn hS hS'

/-- `thm:main-recognition` with its final clause: exactly one of equal inventories and a
certificate `λ ⊢ n` with `ℓ(λ) ≤ B(n)`, `Δm ∈ {-2, -1, 1, 2}`, distinct parts except possibly one
repeated pair, with `Δm = ±1` when a pair is repeated; and `B(n) ≤ Ω(n) + 2`. -/
theorem thm_main_recognition_unit {n : ℕ} (hn : 1 ≤ n) {S S' : Finset ℕ} (hS : IsCutSet n S)
    (hS' : IsCutSet n S') :
    Xor (G n S = G n S') (∃ lam, UnitCertificate arithBound n S S' lam) ∧
      arithBound n ≤ ArithmeticFunction.cardFactors n + 2 := by
  refine ⟨?_, arithBound_le_Omega_add_two hn⟩
  rcases budget_recognition_unit monotoneDvd_arithBound labeledLocalAlternativeB hn hS hS' with
    ⟨⟨hw, _⟩, hnc⟩ | ⟨hc, hnw⟩
  · exact Or.inl ⟨hw.G_eq, hnc⟩
  · refine Or.inr ⟨hc, fun hG => hnw ⟨?_, ?_⟩⟩
    · exact (G_eq_iff_factorWitness localAlternativeOmega hn hS hS').mp hG
    · exact ((G_eq_iff_Psi_eq localAlternativeOmega hn hn hS hS').mp hG)

end SkewRibbonCoarsenings
