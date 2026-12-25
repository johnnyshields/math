/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.WiderItem
import SkewExistenceAyb.CellsSec.Bounds

/-! The physical first head and its stopped literal interval in the tied case `p = Q`.
The remaining mask input is restricted to the mate on that interval and the first word on its
complement; no chart or mark is assumed. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewExistenceAyb.CellsSec SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- A vanishing principal square produces the real head at `Q`, and the first stopped
continuation is shared by the two physical words. -/
theorem no_drop_physical_stop {F B : Diagram} {N m n Q t q₀ c : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    (mN : m < N) (nm : n ≤ m) (data : Entry h m n Q t Q q₀)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (cQ : c < Q)
    (square : ∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → (Q : ℤ) ≤ i → i + u ≤ (m : ℤ) - Q →
      boxX X' m φ u i = 0) :
    ∃ e, N - m ≤ e ∧ c ≤ e ∧ e < Q + (N - m) ∧
      IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ∀ i, N - m < i → i ≤ e → wordX F (Q + i) = wordX B (Q + i) ∧
        wordY F (Q + i) = wordY B (Q + i) := by
  obtain ⟨HQ, Qm, period, Ψ, Ψ0, Ψ1, -, lead, vanish⟩ :=
    drive_data mN nm data ch low h0 h1 gcd norm cQ square
  have double := data.double
  have Q0 : 0 < Q := data.lag_pos
  obtain ⟨S, cov, -, cB⟩ := stopData_box (h := h) (H := N - m) Ψ0 Ψ1 (by omega)
    (by omega) HQ Qm double data.vX lead data.activeX data.minX period data.lag_eq data.lag_ne
    cQ vanish
  have layer : LeadingLayer h Ψ m Q := ⟨lead, period⟩
  have cF := (natural_head layer Ψ0 Ψ1 (by omega) HQ dvd_rfl Q0 (by omega)
    data.activeX cov).2.1
  obtain ⟨e₀, He, ce, eQ, stop⟩ := stop_exists S dvd_rfl cF cB (by omega)
  obtain ⟨e, He', ce', ee, f, b, words⟩ :=
    literal_tail layer Ψ0 Ψ1 (by omega) dvd_rfl cQ data.lag_eq le_rfl cF cB He ce eQ stop
  exact ⟨e, He', ce', lt_of_le_of_lt ee eQ, f, b, words⟩

/-- A stopped literal interval supplies the missing mask bounds there.  The undischarged input
is the ordered mask reading on the mate within the interval and on the first word outside it. -/
theorem chart_of_stopped_mask {F B : Diagram} {N Q H e b : ℕ} (h : Coequal F B N)
    (hb : 2 ≤ b) (hbN : b ≤ span F / 2) {lo up : Label → ℕ → ℤ}
    (free : TwoFree b lo up)
    (mate : ∀ ℓ i, Q + H < i → i ≤ Q + e →
      lo ℓ (i % b) ≤ support (wordX B) (wordY B) ℓ i ∧
      support (wordX B) (wordY B) ℓ i ≤ up ℓ (i % b))
    (outside : ∀ ℓ i, i ≤ span F → ¬(Q + H < i ∧ i ≤ Q + e) →
      lo ℓ (i % b) ≤ support (wordX F) (wordY F) ℓ i ∧
      support (wordX F) (wordY F) ℓ i ≤ up ℓ (i % b))
    (literal : ∀ j, H < j → j ≤ e → wordX F (Q + j) = wordX B (Q + j) ∧
      wordY F (Q + j) = wordY B (Q + j)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  apply exists_chart_of_obeys h.left hb hbN free
  intro ℓ i hi
  by_cases inside : Q + H < i ∧ i ≤ Q + e
  · have eq := literal (i - Q) (by omega) (by omega)
    have pos : Q + (i - Q) = i := by omega
    rw [pos] at eq
    have bound := mate ℓ i inside.1 inside.2
    cases ℓ <;> simpa [support, eq.1, eq.2] using bound
  · exact outside ℓ i hi inside

/-- At the tied first site, the checked no-drop rows and an actual stopped head coexist.
For each ordered mask pair, the still-open reading is exactly its validity on the mate
inside the stopped interval and on the first word outside it. -/
theorem no_drop_tied_reading {F B : Diagram} {N m n Q t q₀ c : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    (FM : FirstMarkBelow N) (OB : OrientedBelow N) (pair : IsNonrotationPair F B)
    (mN : m < N) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (cQ : c < Q)
    (square : ∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → (Q : ℤ) ≤ i → i + u ≤ (m : ℤ) - Q →
      boxX X' m φ u i = 0) :
    PrefixRows m Q (boxX X' m φ) ∧
    ∃ e, N - m ≤ e ∧ c ≤ e ∧ e < Q + (N - m) ∧
      IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ∀ (b : ℕ) (lo up : Label → ℕ → ℤ), 2 ≤ b → b ≤ span F / 2 →
        TwoFree b lo up →
        (∀ ℓ i, Q + (N - m) < i → i ≤ Q + e →
          lo ℓ (i % b) ≤ support (wordX B) (wordY B) ℓ i ∧
          support (wordX B) (wordY B) ℓ i ≤ up ℓ (i % b)) →
        (∀ ℓ i, i ≤ span F → ¬(Q + (N - m) < i ∧ i ≤ Q + e) →
          lo ℓ (i % b) ≤ support (wordX F) (wordY F) ℓ i ∧
          support (wordX F) (wordY F) ℓ i ≤ up ℓ (i % b)) →
        ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  refine ⟨noDropRows N FM OB F B pair h m n Q t q₀ mN nm lose data interior
    X' Y' φ ch low h0 h1 gcd norm, ?_⟩
  obtain ⟨e, He, ce, eQ, f, b, literal⟩ :=
    no_drop_physical_stop mN nm data ch low h0 h1 gcd norm cQ square
  refine ⟨e, He, ce, eQ, f, b, ?_⟩
  intro b lo up hb hbN free mate outside
  exact chart_of_stopped_mask h hb hbN free mate outside literal

end SkewExistenceAyb.OneShort
