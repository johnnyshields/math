/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.WiderItem
import SkewExistenceAyb.Caps.Labels

/-! Physical ordered cut tests at the tied first natural head. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- At the tied first site, both words have the true head cuts and a common stopped cut.
The physical rows vanish through the settled cutoff, and the individual ordered kernels vanish
across each of the three common cuts. -/
theorem tied_head_ordered_cut_tests {F B : Diagram} {N m n Q t q₀ c : ℕ}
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
    ∃ e, N - m ≤ e ∧ c ≤ e ∧ e < Q + (N - m) ∧
      (∀ k, k = Q - 1 ∨ k = Q + (N - m) ∨ k = Q + e →
        IsCut F k ∧ IsCut B k ∧
        ∀ i j, i ≤ k → k < j → j ≤ N →
          ent (cM h.left h.span_left) i (N - j) = 0 ∧
          ent (cM h.right h.span_right) i (N - j) = 0) ∧
      (∀ l, 1 ≤ l → l ≤ c → ∀ j ≤ N, ent h.xM (Q + l) j = 0) ∧
      (∃ gain loss : ℕ × Bool,
        gain.1 ≤ N - m ∧ loss.1 ≤ N - m ∧
        Caps.labels B Q e \ Caps.labels F Q e = {gain} ∧
        Caps.labels F Q e \ Caps.labels B Q e = {loss} ∧
        ∀ z, z ≠ gain → z ≠ loss →
          (z ∈ Caps.labels B Q e ↔ z ∈ Caps.labels F Q e)) ∧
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
  obtain ⟨beforeF, afterF, beforeB, afterB, one⟩ :=
    natural_head layer Ψ0 Ψ1 (by omega) HQ dvd_rfl Q0 (by omega) data.activeX cov
  obtain ⟨e₀, He, ce, eQ, stop⟩ := stop_exists S dvd_rfl afterF cB (by omega)
  obtain ⟨e, He', ce', ee, endF, endB, words⟩ :=
    literal_tail layer Ψ0 Ψ1 (by omega) dvd_rfl cQ data.lag_eq le_rfl afterF cB He ce eQ stop
  refine ⟨e, He', ce', lt_of_le_of_lt ee eQ, ?_, ?_, ?_, words⟩
  · intro k hk
    have cuts : IsCut F k ∧ IsCut B k := by
      rcases hk with rfl | rfl | rfl
      · exact ⟨beforeF, beforeB⟩
      · exact ⟨afterF, afterB⟩
      · exact ⟨endF, endB⟩
    refine ⟨cuts.1, cuts.2, ?_⟩
    intro i j ik kj jN
    exact ⟨cM_eq_zero_of_cut h.left h.span_left cuts.1 ik kj jN,
      cM_eq_zero_of_cut h.right h.span_right cuts.2 ik kj jN⟩
  · exact naturalDrive N FM OB F B pair h m n Q t q₀ mN nm lose data interior X' Y' φ ch low
      h0 h1 gcd norm c cQ square
  · have literal : ∀ i, N - m < i → i ≤ e →
        (Q + i ∈ boundaryY F ↔ Q + i ∈ boundaryY B) ∧
        (Q + i ∈ boundaryX F ↔ Q + i ∈ boundaryX B) := by
      intro i hi he
      have w := words i hi he
      simp [mem_boundaryY_iff, mem_boundaryX_iff, h.span_left, h.span_right, w.1, w.2]
    have one' := gain_of_literal He' one literal
    have gainCard : (Caps.labels B Q e \ Caps.labels F Q e).card = 1 := by
      rw [← Caps.sum_gain, one']
    have fCard := Caps.card_head h.left (p := Q) (c := e) Q0
      (by rw [h.span_left]; exact Nat.le_of_lt (h.span_left ▸ endF.1)) beforeF.2 endF.2
    have bCard := Caps.card_head h.right (p := Q) (c := e) Q0
      (by rw [h.span_right]; exact Nat.le_of_lt (h.span_right ▸ endB.1)) beforeB.2 endB.2
    have lossCard : (Caps.labels F Q e \ Caps.labels B Q e).card = 1 := by
      have a := Finset.card_sdiff_add_card_inter (Caps.labels B Q e) (Caps.labels F Q e)
      have b := Finset.card_sdiff_add_card_inter (Caps.labels F Q e) (Caps.labels B Q e)
      rw [Finset.inter_comm] at a
      omega
    obtain ⟨gain, hg⟩ := Finset.card_eq_one.mp gainCard
    obtain ⟨loss, hl⟩ := Finset.card_eq_one.mp lossCard
    have bound : ∀ v : ℕ × Bool, v ∈ Caps.labels B Q e \ Caps.labels F Q e ∨
        v ∈ Caps.labels F Q e \ Caps.labels B Q e → v.1 ≤ N - m := by
      rintro ⟨i, bit⟩ hv
      by_contra bad
      have ie : i ≤ e := by
        rcases hv with hv | hv
        · exact Caps.le_of_mem_labels (Finset.mem_sdiff.mp hv).1
        · exact Caps.le_of_mem_labels (Finset.mem_sdiff.mp hv).1
      have same := literal i (by omega) ie
      have eq : (i, bit) ∈ Caps.labels B Q e ↔ (i, bit) ∈ Caps.labels F Q e := by
        cases bit
        · rw [Caps.mem_labels_false, Caps.mem_labels_false, same.2]
        · rw [Caps.mem_labels_true, Caps.mem_labels_true, same.1]
      rcases hv with hv | hv
      · exact (Finset.mem_sdiff.mp hv).2 (eq.mp (Finset.mem_sdiff.mp hv).1)
      · exact (Finset.mem_sdiff.mp hv).2 (eq.mpr (Finset.mem_sdiff.mp hv).1)
    have gm : gain ∈ Caps.labels B Q e \ Caps.labels F Q e := by rw [hg]; simp
    have lm : loss ∈ Caps.labels F Q e \ Caps.labels B Q e := by rw [hl]; simp
    refine ⟨gain, loss, bound gain (Or.inl gm), bound loss (Or.inr lm), hg, hl, ?_⟩
    intro z zg zl
    constructor <;> intro hz
    · by_contra hn
      have : z ∈ Caps.labels B Q e \ Caps.labels F Q e := Finset.mem_sdiff.mpr ⟨hz, hn⟩
      rw [hg, Finset.mem_singleton] at this
      exact zg this
    · by_contra hn
      have : z ∈ Caps.labels F Q e \ Caps.labels B Q e := Finset.mem_sdiff.mpr ⟨hz, hn⟩
      rw [hl, Finset.mem_singleton] at this
      exact zl this

end SkewExistenceAyb.OneShort
