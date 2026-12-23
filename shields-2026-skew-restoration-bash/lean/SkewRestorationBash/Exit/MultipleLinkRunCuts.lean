/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkGapCuts

/-!
# The cuts of a run of windows in the link

The adjacent equation of two consecutive nodes `t` and `t + 1` of a run in the link reads the
board at the cut `t p + w + 1` before the first window and the cut `(t + 2) p` after the second.  Each is a
`link_gap_cuts` cut at `t` and at `t + 1`.  The hypothesis on the earlier occurrence only
strengthens with the window, so it is stated once at the last node of the run.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

section Run

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- **The cuts of every node of a run in the link.**  For windows `t₀ ≤ t ≤ T` between the two
occurrences, with the parent cuts at the grids `a + t`, the link has the cuts at the start and at
the end of every window. -/
theorem link_run_cuts (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    {p w a t₀ T : ℕ} (hw : w < p)
    (hζL : P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ = ((a * p : ℕ) : ℤ))
    (hξ : P.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ = (((a + t₀) * p + w : ℕ) : ℤ))
    (hv1 : (((a + T + 1) * p : ℕ) : ℤ) ≤
      P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩)
    (hc : ∀ t, t₀ ≤ t → t ≤ T →
      HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
        ((a + t) * p + (w + 1)) ∧
      HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
        ((a + t + 1) * p)) :
    ∀ t, t₀ ≤ t → t ≤ T →
      HasPhysicalSquareCutBefore Q.cells (t * p + (w + 1)) ∧
        HasPhysicalSquareCutBefore Q.cells ((t + 1) * p) := by
  intro t h1 h2
  have hv1' : (((a + t + 1) * p : ℕ) : ℤ) ≤
      P.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩ := by
    refine le_trans ?_ hv1
    exact_mod_cast Nat.mul_le_mul_right p (by omega : a + t + 1 ≤ a + T + 1)
  obtain ⟨x1, x2, -⟩ := link_gap_cuts P h Q hQx hQz hw (t₀ := t₀) (t := t) h1 hζL hξ hv1'
    (hc t h1 h2).1 (hc t h1 h2).2
  exact ⟨x1, x2⟩

end Run

section CapRun

variable {m : ℕ} (P : SkewGluing.Profile m) {f l n' : ℕ}

/-- **The cuts of every node of a run in the top cap.** -/
theorem cap_run_cuts (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard P h).row) (hQz : Q.zeta = (capBoard P h).col)
    {p w a t₀ T : ℕ} (hw : w < p)
    (hζl : P.zeta ⟨l, by have := h.hl; omega⟩ = ((a * p : ℕ) : ℤ))
    (hξ : P.xi ⟨f + 1, by have := h.hl; have := h.hfl; omega⟩ = (((a + t₀) * p + w : ℕ) : ℤ))
    (hN : (((a + T + 1) * p : ℕ) : ℤ) ≤ P.xi 0)
    (hc : ∀ t, t₀ ≤ t → t ≤ T →
      HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
        ((a + t) * p + (w + 1)) ∧
      HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
        ((a + t + 1) * p)) :
    ∀ t, t₀ ≤ t → t ≤ T →
      HasPhysicalSquareCutBefore Q.cells (t * p + (w + 1)) ∧
        HasPhysicalSquareCutBefore Q.cells ((t + 1) * p) := by
  intro t h1 h2
  have hN' : (((a + t + 1) * p : ℕ) : ℤ) ≤ P.xi 0 := by
    refine le_trans ?_ hN
    exact_mod_cast Nat.mul_le_mul_right p (by omega : a + t + 1 ≤ a + T + 1)
  obtain ⟨x1, x2, -⟩ := cap_gap_cuts P h Q hQx hQz hw (t₀ := t₀) (t := t) h1 hζl hξ
    (hc t h1 h2).1 (hc t h1 h2).2 hN'
  exact ⟨x1, x2⟩

/-- **The cuts of every node of a run in the bottom cap.** -/
theorem bot_run_cuts (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col)
    {p w J : ℕ} (hw : w < p)
    (hζl : (((J + 1) * p : ℕ) : ℤ) ≤ P.zeta ⟨l, by have := h.hl; omega⟩)
    (hc : ∀ j, j ≤ J →
      HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
        (j * p + (w + 1)) ∧
      HasSquareCutBefore (rowPos (profileBetaDiagram P)) (colPos (profileBetaDiagram P))
        ((j + 1) * p)) :
    ∀ j, j ≤ J →
      HasPhysicalSquareCutBefore Q.cells (j * p + (w + 1)) ∧
        HasPhysicalSquareCutBefore Q.cells ((j + 1) * p) := by
  intro j hj
  have hζ' : (((j + 1) * p : ℕ) : ℤ) ≤ P.zeta ⟨l, by have := h.hl; omega⟩ := by
    refine le_trans ?_ hζl
    exact_mod_cast Nat.mul_le_mul_right p (by omega : j + 1 ≤ J + 1)
  obtain ⟨x1, x2, -⟩ := bot_gap_cuts P h Q hQx hQz hw (j := j) hζ' (hc j hj).1 (hc j hj).2
  exact ⟨x1, x2⟩

end CapRun

end SkewRestorationBash
