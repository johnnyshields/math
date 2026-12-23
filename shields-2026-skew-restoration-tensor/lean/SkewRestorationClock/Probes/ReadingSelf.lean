/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/ReadingSelf.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.EdgeLate
import SkewRestorationClock.Probes.PrivateReturnFinal4

/-!
# The layout of a reading that is its own trial

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`): "On a whole large interval the bare inverse is that of `T_K`."

When the trial of a reading `P` is the reading itself (ratios `S = R = R₂ = 1`), the data of
`ReadingLayout` follow from `StripHyp P n p w M` and the cuts of `P` at the ends of the large intervals
and at the window starts not covered: `readingLayout_self`.  The block formula is trivial, the nongrid
rows agree, and the boundary edge `hbdry` is `edge_of_packLate`, valid at any interval whose
after-window lies below `M`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- The cut of `P` at `d` is the cut of the compensated columns `P M_n` at `d`. -/
theorem cutK_of_cutP (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {d : ℕ}
    (hc : ∀ k j, k < d → d ≤ j → ext P k j = 0) :
    ∀ k j, k < d → d ≤ j → ext (P * mulMat m n) k j = 0 := by
  intro k l hk hl
  rw [ext_mul]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : l ≤ q
  · rw [hc k q hk (by omega), zero_mul]
  · rw [ext_mulMat, if_neg (fun h => hq h.1), mul_zero]

/-- **The `ReadingLayout` of a reading that is its own trial.** -/
theorem readingLayout_self {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {n : K⟦X⟧} {p w Mw : ℕ}
    (large : ℕ → ℕ → Prop) (hp : 0 < p) (hw : w + 2 ≤ p) (hMw : 1 ≤ Mw) (hm : m = Mw * p + w)
    (SH : StripHyp P n p w Mw)
    (hcut : ∀ j, j + 1 ≤ Mw → (∀ a l, large a l → ¬ (a ≤ j ∧ j < a + l)) → WinCut P p w j)
    (hint : ∀ a l, large a l →
      (∀ k j, k < a * p → a * p ≤ j → ext P k j = 0) ∧
      (∀ k j, k < a * p + (l * p + w) + 1 → a * p + (l * p + w) + 1 ≤ j → ext P k j = 0))
    (hfin : ∀ a l, large a l → a + l + 1 ≤ Mw) :
    ReadingLayout P n p w Mw large := by
  have hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j := by
    intro j hj i' k hi' hk
    have hjp : (j + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p hj
    have e : (j + 1) * p = j * p + p := by ring
    have hq : (j * p + (w + 1) + i') / p = j :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hnd : ¬ p ∣ j * p + (w + 1) + i' := by
      intro h
      have h' : p ∣ (w + 1) + i' :=
        (Nat.dvd_add_right (dvd_mul_left p j)).1 (by rwa [Nat.add_assoc] at h)
      have := Nat.le_of_dvd (by omega) h'
      omega
    exact SH.rows _ _ (by omega) hnd (by rw [hq]; exact hk)
  have hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0 := by
    intro d q hd hq
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact SH.row0 q
    · exact SH.rows d q (by nlinarith) (fun h => Nat.not_dvd_of_pos_of_lt hd0 hd h)
        (by rw [Nat.div_eq_of_lt hd]; omega)
  have hpackL : ∀ a l, large a l → CoveredPackLate P n p a l w := by
    intro a l hl
    obtain ⟨c1, c2⟩ := hint a l hl
    have hf := hfin a l hl
    have e : (a + l + 1) * p = a * p + l * p + p := by ring
    have hMp : (a + l + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p hf
    have hC : CoveredBlock P P (1 : K⟦X⟧) 1 p a l w Mw :=
      { hp := hp, hw := by omega, hbs := by omega
        hproj := by rw [mulMat_one]; simp
        cutP1 := c1, cutP2 := c2, cutT2 := c2, H1 := SH.rows, H2 := SH.per
        hTM := by omega, hSR := mul_one _
        gS := fun d _ hnd => by
          rw [coeff_one, if_neg (by rintro rfl; exact hnd (dvd_zero p))]
        gR := fun d _ hnd => by
          rw [coeff_one, if_neg (by rintro rfl; exact hnd (dvd_zero p))]
        ag := fun x _ _ q _ => rfl }
    have hK : CoveredCols P (P * mulMat m n) n 1 1 p a l w Mw :=
      { hp := hp, hw := by omega, hbs := by omega
        hprojK := by rw [mulMat_one]; simp
        hKT := SH.colsPriv, hmT := hm, hMtp := by nlinarith
        cutK1 := cutK_of_cutP P n c1
        gR2 := fun d _ hnd => by
          rw [coeff_one, if_neg (by rintro rfl; exact hnd (dvd_zero p))] }
    exact ⟨P, P * mulMat m n, 1, 1, 1, Mw, hC, hK, fun x _ _ q _ => rfl, hMp⟩
  exact
    { hrows := hrows, hrowsp := hrowsp, hn := SH.unit, hcut := hcut
      hpack := fun a l hl => (hpackL a l hl).toPack
      hbdry := fun v hv a l hl i0 h1 h2 hi =>
        edge_of_packLate P n hp (by omega) hi (by nlinarith) hrows hrowsp SH.unit (hpackL a l hl)
          h1 h2 hv
      hPP := SH.idem }

end SkewRestorationClock.Probes
