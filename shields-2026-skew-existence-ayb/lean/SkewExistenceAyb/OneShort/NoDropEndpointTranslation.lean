/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropPairedEndpoints

/-! Matching the paid physical endpoint against the first private row. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- The paid endpoint matches the translated entry's column on the overlap `j > N - Q`,
but not its row. The initial target entry is outside the paid column range. -/
theorem tied_endpoint_matches_target_column_tail {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H))
    (room : 2 * Q + 2 * H + 3 ≤ N) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      (∀ k, Q + (H + 1) ≤ k → k ≤ Q + e →
        Q + H - e ≤ 2 * Q + H - k ∧ 2 * Q + H - k < Q ∧
        Q + H < N - (2 * Q + H - k)) ∧
      ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
        Q ≤ N - (j - Q) ∧ H + 1 ≠ Q + (H + 1) ∧
        ent (cM h.left h.span_left) (H + 1) (N - j) = 0 ∧
        (∀ k, Q + (H + 1) ≤ k → k ≤ Q + e →
          N - (j - Q) ≠ 2 * Q + H - k) ∧
        (N - Q < j →
          ent (cM h.left h.span_left) (H + 1) (N - j) = 0) := by
  obtain ⟨e, he, eQ, f, b, paid⟩ := tied_active_endpoint_zero S headF headB room
  have stopN : Q + e < N := h.span_left ▸ f.1
  have sp := S.span
  have hp := S.tP
  refine ⟨e, he, eQ, f, b, ?_, ?_⟩
  · intro k lo hi
    omega
  · intro j jlo jhi
    have jN : j < N := by omega
    have q0 := S.Q0
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · exact cM_eq_zero_of_cut h.left h.span_left headF (by omega) (by omega) (by omega)
    · intro k klo khi
      omega
    · intro after
      let k : ℕ := 2 * Q + H + j - N
      have klo : Q + (H + 1) ≤ k := by dsimp [k]; omega
      have khi : k ≤ Q + e := by dsimp [k]; omega
      have eq : 2 * Q + H - k = N - j := by dsimp [k]; omega
      rw [← eq]
      exact paid k klo khi

end SkewExistenceAyb.OneShort
