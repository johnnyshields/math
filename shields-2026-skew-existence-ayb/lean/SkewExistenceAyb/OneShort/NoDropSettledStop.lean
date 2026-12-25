/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropProjectedFirstSite
import SkewExistenceAyb.OneShort.NaturalDrive

/-! The measured projected period supplies a physical stopped cutoff. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- The same box lists produce `StopData` through the measured projected divisor minus one.
If that divisor is `Q`, this is the whole required `Q-1` cutoff. -/
theorem no_drop_measured_stopped_cutoff {F B : Diagram} {N m n Q t q₀ d : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField} (mN : m < N) (nm : n ≤ m) (data : Entry h m n Q t Q q₀)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n))) :
    ∃ (E g : ℕ) (Ψ : PowerSeries HField), 0 < E ∧ 0 < g ∧ d ∣ g ∧ g ∣ E ∧ E ∣ Q ∧
      AddSubgroup.closure (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
        AddSubgroup.zmultiples (E : ℤ) ∧
      (E < Q → ∃ r, E ≤ r ∧ r < Q ∧
        (∃ I J, I ≤ m ∧ J ≤ m ∧ Q < I ∧ Q < J ∧ m < I + J ∧
          r = I + J - m ∧ substXY φ X' I J ≠ 0) ∧
        ∀ I J, I ≤ m → J ≤ m → Q < I → Q < J → m < I + J →
          I + J - m < Q → substXY φ X' I J ≠ 0 → r ≤ I + J - m) ∧
      StopData h Ψ m Q Q (N - m) (E - 1) ∧
      IsCut F (Q + (N - m)) ∧ IsCut B (Q + (N - m)) ∧
      (E = Q → StopData h Ψ m Q Q (N - m) (Q - 1)) := by
  obtain ⟨E, g, g0, dg, gE, EQ, gen, caps, _, _, _⟩ := noDrop_projected_firstSite T
  have Q0 := data.lag_pos
  have E0 : 0 < E := Nat.pos_of_dvd_of_pos EQ Q0
  have E_Q : E ≤ Q := Nat.le_of_dvd Q0 EQ
  have cutoff : E - 1 < Q := by omega
  have square : ∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ E - 1 → (Q : ℤ) ≤ i →
      i + u ≤ (m : ℤ) - Q → boxX X' m φ u i = 0 := by
    intro u i u0 uE Qi bound
    by_contra ne
    rcases caps u u0 (by omega) i ne with first | last <;> omega
  have missing : E < Q → ∃ I J, I ≤ m ∧ J ≤ m ∧ Q < I ∧ Q < J ∧
      m < I + J ∧ E ≤ I + J - m ∧ I + J - m < Q ∧ substXY φ X' I J ≠ 0 := by
    intro small
    have nonempty : ∃ z, z ∈ projectedExponents (substXY φ X') m Q := by
      by_contra no
      have empty : projectedExponents (substXY φ X') m Q = ∅ := by
        ext z
        simp only [Set.mem_empty_iff_false, iff_false]
        exact fun hz => no ⟨z, hz⟩
      rw [empty, insert_empty_eq, ← AddSubgroup.zmultiples_eq_closure] at gen
      have div : (Q : ℤ) ∣ (E : ℤ) := by
        apply Int.mem_zmultiples_iff.1
        rw [gen]
        exact AddSubgroup.mem_zmultiples _
      have div' : Q ∣ E := by exact_mod_cast div
      have := Nat.le_of_dvd E0 div'
      omega
    obtain ⟨z, I, J, Im, Jm, tot, top, QI, QJ, val, _⟩ := nonempty
    have grade : E ≤ I + J - m := by
      by_contra notE
      have e : boxX X' m φ (I + J - m) ((m : ℤ) - I) = substXY φ X' I J := by
        rw [boxX, ite_eq_left (by omega), show ((m : ℤ) - ((m : ℤ) - I)).toNat = I by omega,
          show ((m : ℤ) - I + ((I + J - m : ℕ) : ℤ)).toNat = J by omega]
      have nz : boxX X' m φ (I + J - m) ((m : ℤ) - I) ≠ 0 := by rwa [e]
      rcases caps (I + J - m) (by omega) (by omega) ((m : ℤ) - I) nz with a | a <;> omega
    exact ⟨I, J, Im, Jm, QI, QJ, tot, grade, by omega, val⟩
  have first : E < Q → ∃ r, E ≤ r ∧ r < Q ∧
      (∃ I J, I ≤ m ∧ J ≤ m ∧ Q < I ∧ Q < J ∧ m < I + J ∧
        r = I + J - m ∧ substXY φ X' I J ≠ 0) ∧
      ∀ I J, I ≤ m → J ≤ m → Q < I → Q < J → m < I + J →
        I + J - m < Q → substXY φ X' I J ≠ 0 → r ≤ I + J - m := by
    classical
    intro small
    obtain ⟨I, J, Im, Jm, QI, QJ, total, grade, top, val⟩ := missing small
    have ex : ∃ r, r < Q ∧ ∃ I J, I ≤ m ∧ J ≤ m ∧ Q < I ∧ Q < J ∧
        m < I + J ∧ r = I + J - m ∧ substXY φ X' I J ≠ 0 :=
      ⟨I + J - m, top, I, J, Im, Jm, QI, QJ, total, rfl, val⟩
    let r := Nat.find ex
    obtain ⟨rQ, I', J', I'ℓ, J'ℓ, QI', QJ', total', eq, val'⟩ := Nat.find_spec ex
    have Er : E ≤ r := by
      change E ≤ Nat.find ex
      rw [eq]
      by_contra notE
      have boxeq : boxX X' m φ (I' + J' - m) ((m : ℤ) - I') = substXY φ X' I' J' := by
        rw [boxX, ite_eq_left (by omega),
          show ((m : ℤ) - ((m : ℤ) - I')).toNat = I' by omega,
          show ((m : ℤ) - I' + ((I' + J' - m : ℕ) : ℤ)).toNat = J' by omega]
      have nz : boxX X' m φ (I' + J' - m) ((m : ℤ) - I') ≠ 0 := by rwa [boxeq]
      rcases caps (I' + J' - m) (by omega) (by omega) ((m : ℤ) - I') nz with a | a <;> omega
    refine ⟨r, Er, rQ, ⟨I', J', I'ℓ, J'ℓ, QI', QJ', total', eq, val'⟩, ?_⟩
    intro I' J' I'ℓ J'ℓ QI' QJ' total' top' val'
    exact Nat.find_min' ex ⟨top', I', J', I'ℓ, J'ℓ, QI', QJ', total', rfl, val'⟩
  obtain ⟨HQ, Qm, period, Ψ, Ψ0, Ψ1, -, lead, vanish⟩ :=
    drive_data mN nm data ch low h0 h1 gcd norm cutoff square
  have double := data.double
  obtain ⟨S, cov, -, cB⟩ := stopData_box (h := h) (H := N - m) Ψ0 Ψ1 (by omega)
    (by omega) HQ Qm double data.vX lead data.activeX data.minX period data.lag_eq data.lag_ne
    cutoff vanish
  have layer : LeadingLayer h Ψ m Q := ⟨lead, period⟩
  have cF := (natural_head layer Ψ0 Ψ1 (by omega) HQ dvd_rfl Q0 (by omega)
    data.activeX cov).2.1
  exact ⟨E, g, Ψ, E0, g0, dg, gE, EQ, gen, first, S, cF, cB, fun e => e ▸ S⟩

/-- In the actual empty-principal-square branch, the stop is settled through `Q-1`.
The branch condition is the `CaseA` alternative itself, not a consequence asserted for
arbitrary `TopLists`. -/
theorem no_drop_caseA_settled_stop {F B : Diagram} {N m n Q t q₀ : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    (mN : m < N) (nm : n ≤ m) (data : Entry h m n Q t Q q₀)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q) :
    ∃ Ψ : PowerSeries HField, StopData h Ψ m Q Q (N - m) (Q - 1) ∧
      IsCut F (Q + (N - m)) ∧ IsCut B (Q + (N - m)) := by
  have Q0 := data.lag_pos
  have cutoff : Q - 1 < Q := by omega
  have square : ∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ Q - 1 → (Q : ℤ) ≤ i →
      i + u ≤ (m : ℤ) - Q → boxX X' m φ u i = 0 := by
    intro u i u0 uQ Qi bound
    exact empty.2 u i u0 (by omega) Qi bound
  obtain ⟨HQ, Qm, period, Ψ, Ψ0, Ψ1, -, lead, vanish⟩ :=
    drive_data mN nm data ch low h0 h1 gcd norm cutoff square
  have double := data.double
  obtain ⟨S, cov, -, cB⟩ := stopData_box (h := h) (H := N - m) Ψ0 Ψ1 (by omega)
    (by omega) HQ Qm double data.vX lead data.activeX data.minX period data.lag_eq data.lag_ne
    cutoff vanish
  have layer : LeadingLayer h Ψ m Q := ⟨lead, period⟩
  have cF := (natural_head layer Ψ0 Ψ1 (by omega) HQ dvd_rfl Q0 (by omega)
    data.activeX cov).2.1
  exact ⟨Ψ, S, cF, cB⟩

end SkewExistenceAyb.OneShort
