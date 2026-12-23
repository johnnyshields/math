/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChartPrivate.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartCuts
import SkewRestorationClock.Ribbon.PrivateWindows
import SkewRestorationClock.Operators.ChartVaries

/-!
# Repetition of the private windows of a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`: "by repetition"): for a proper legal chart of pitch
`p` and width `w` with `w + 2 ≤ p`, every start of a color of the source board in the first private
window `[w + 1, p)` repeats on the last one `[J + w + 1, J + p)`, `J = (M - 1) p` (`chart_hrep`), given the
balanced cuts of an increasing pairing at the window ends.  The slot phases `s, t ≤ w`
(`capTable_of_diagram`) avoid the private windows, so the words repeat (`winSel_repeat_slots`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

/-- `starts_repeat_of_sel` for one board with balanced cuts at the four window ends. -/
theorem starts_repeat_bal {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) {a a' w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hw' : a' + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))
    (hb1' : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a' → ((e c : Fin (m + 1)) : ℕ) < a')
    (hb2' : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a' + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a' + (w + 1))
    (hC : winSel a w hw C = winSel a' w hw' C) (hI : winSel a w hw I = winSel a' w hw' I)
    (s : Lambda) (y : ℕ) (hy : y < w + 1) :
    a + y ∈ startsColor e s ↔ a' + y ∈ startsColor e s :=
  startsColor_window_shift hw hw' he he (hwin_of_balanced hweak hb1 hb2) hb1 hb2
    (hwin_of_balanced hweak hb1' hb2') hb1' hb2' hC hI s y hy

/-- **Repetition of the private windows of a chart.** -/
theorem chart_hrep {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hw2 : χ.ω.width + 2 ≤ p)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    (hc1 : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1)
    (hcP : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < p → ((e c : Fin (Prof.span PF + 1)) : ℕ) < p)
    (hcD : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + (χ.ω.width + 1) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + (χ.ω.width + 1))
    (hcE : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + p →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < (span χ.D - 1) * p + p)
    (s : Lambda) {y : ℕ} (hy : y < p - (χ.ω.width + 1)) :
    χ.ω.width + 1 + y ∈ startsColor e s ↔
      (span χ.D - 1) * p + (χ.ω.width + 1) + y ∈ startsColor e s := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hB := PF.isConnectedSkew_cells
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hN : span PF.cells = span χ.D * p + χ.ω.width := by rw [Prof.span_cells]; exact hspanP
  have hV := varies_le_two_of_chartOf hχ hF hB v hFeq
  obtain ⟨cs, s0, t0, R, C0, hs0, ht0, -, hset, -⟩ :=
    capTable_of_diagram hB hp hM hw hN hV
  obtain ⟨k, hk⟩ : ∃ k, span χ.D = k + 1 := ⟨span χ.D - 1, by omega⟩
  have hJ : (span χ.D - 1) * p = k * p := by rw [hk]; simp
  set w := χ.ω.width with hww
  obtain ⟨L, hL⟩ : ∃ L, p = w + 1 + L + 1 := ⟨p - w - 2, by omega⟩
  have hspan : Prof.span PF = k * p + p + w := by
    rw [hspanP, hk]; simp [Nat.add_mul]
  have hwin1 : w + 1 + (L + 1) ≤ Prof.span PF + 1 := by omega
  have hwin2 : k * p + (w + 1) + (L + 1) ≤ Prof.span PF + 1 := by omega
  have hres : ∀ x, x ≤ L → (w + 1 + x) % p = w + 1 + x := fun x hx =>
    Nat.mod_eq_of_lt (by omega)
  have hrep := winSel_repeat_slots PF (cs := cs) (s := s0) (t := t0) (p := p) (a := w + 1)
    (a' := k * p + (w + 1)) (w := L) (by omega) hset hwin1 hwin2 (by omega) (by omega)
    (by omega) (by omega) (by
      rw [add_comm (k * p) (w + 1), Nat.add_mul_mod_self_right]) (fun x hx => by
        rw [hres x hx]; intro hmem
        have := rowSlots_le hs0 ht0 hmem; omega) (fun x hx => by
        rw [hres x hx]; intro hmem
        have := colSlots_le hs0 ht0 hmem; omega)
  rw [hJ] at hcD hcE ⊢
  exact starts_repeat_bal e hweak he hwin1 hwin2 hc1 (by rw [hL] at hcP; exact fun c hc => hcP c (by omega))
    (fun c hc => hcD c (by omega)) (by
      intro c hc; have := hcE c (by omega); omega) hrep.2 hrep.1 s y (by omega)

end SkewRestorationClock.Ribbon
