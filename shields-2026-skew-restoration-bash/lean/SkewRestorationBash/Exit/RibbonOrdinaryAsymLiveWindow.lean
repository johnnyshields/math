/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLivePlain

/-!
# From a matching head at a pin window to the words of the whole diagram

A pin window with occupied top corner is a matching head; the recognition of coequal diagrams
identifies that head with the whole diagram \(U\) up to translation, and the closed words of a
diagram are translation invariant.  `OrdinaryLiveWindowHead` states the matching-head input in
exactly the form the corner needs, and `occupiedCornerIsPlain_of_windowHead` reads the words off it.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonRecognition.Comparison (Xw_translate Yw_translate)

/-- Every occupied top corner of a pin window is the corner of a connected head with the
window's closed words, and that head is the whole diagram \(U\) up to translation. -/
def OrdinaryLiveWindowHead {n : ℕ} (D : NoTailRead n) (p w k : ℕ) (U : Diagram) : Prop :=
  oneTailBand D p w k 0 (Fin.last w) ≠ 0 →
    ∃ (V : Diagram) (u : ℤ × ℤ), IsConnectedSkew V ∧ V = translate u U ∧
      ∀ c : ℕ, c ≤ w → Xw D.diagram ((k * p + c : ℕ) : ℤ) = Xw V c ∧
        Yw D.diagram ((k * p + c : ℕ) : ℤ) = Yw V c

/-- The closed words of a translate of `U` are those of `U`, at every position up to the span. -/
theorem words_of_translate {U : Diagram} (hU : IsConnectedSkew U) (u : ℤ × ℤ) {c : ℕ}
    (hc : c ≤ span U) :
    Xw (translate u U) c = Xw U c ∧ Yw (translate u U) c = Yw U c := by
  rcases Nat.eq_zero_or_pos c with rfl | h
  · simp [Xw_zero, Yw_zero]
  · exact ⟨Xw_translate hU u (by exact_mod_cast h) (by exact_mod_cast hc),
      Yw_translate hU u (by exact_mod_cast h) (by exact_mod_cast hc)⟩

/-- A matching head at an occupied window corner gives the words of `U` there. -/
theorem occupiedCornerIsPlain_of_windowHead {n : ℕ} (D : NoTailRead n) (p w k : ℕ)
    {U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w)
    (h : OrdinaryLiveWindowHead D p w k U) : OccupiedCornerIsPlain D p w k U := by
  intro hne c hc
  obtain ⟨V, u, -, hV, hw⟩ := h hne
  obtain ⟨h1, h2⟩ := hw c hc
  subst hV
  obtain ⟨e1, e2⟩ := words_of_translate hU u (c := c) (by omega)
  exact ⟨h1.trans e1, h2.trans e2⟩

end SkewRestorationBash
