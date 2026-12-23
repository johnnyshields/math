/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopUniqueCaps.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FreeStopCapsLoc
import SkewRestorationClock.Cell.FreeStopCaps
import SkewRestorationClock.Operators.Tied2CapDerive

/-!
# `UniqueCaps` with the neutrality of two heads and without the ribbon hypothesis

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "The paired source heads have one terminal occurrence on `[c, w]`,
unchanged in the initial caps."

`uniqueCaps_of_free` is `uniqueCaps_of_data` with the ribbon hypothesis, the nonspanning hypothesis and the
chart cut families replaced by their uses: the equal heights of the outer at `t` and `M - t`, the source cuts
at the windows `0`, `t p`, `(M - t) p`, `M p`, the vanishing of the turned source corner at `t p`, and the
equality of the starts of `s` at the windows `(M - t) p` and `t p` (the neutrality of the pair).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **(R1), (R2) from the first head and its reflection, with `hcut` at four windows.** -/
theorem caps_starts_of_capStarts_single2 {m w p M σ c j₀ : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hCS : ColorSpan s σ) (hσ : σ + c = w) (hc : 0 < c) (hmM : m = M * p + w)
    (hcut : ∀ j, j ≤ M → (j = 0 ∨ j = j₀ ∨ j = M - j₀ ∨ j = M) →
      ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < j * p → ((e c' : Fin (m + 1)) : ℕ) < j * p)
    (hcut1 : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < w + 1 → ((e c' : Fin (m + 1)) : ℕ) < w + 1)
    (hj₀ : 1 ≤ j₀) (hj₀M : j₀ < M)
    (hN : ∀ y, y ≤ w → ((M - j₀) * p + y ∈ startsColor e s ↔ j₀ * p + y ∈ startsColor e s))
    (hsrc : startInd (startsColor e s) p j₀ 0 + startInd (startsColor (turnPair e) s) p j₀ 0 = 1)
    (hor : j₀ * p ∉ startsColor e s)
    (hcap : CapStarts e s p w j₀) :
    c ∈ startsColor e s ∧
      ∀ y, y ≤ w → (M * p + y ∈ startsColor e s ↔ (y ∈ startsColor e s ∧ y ≠ c)) := by
  obtain ⟨hc1, hc2⟩ := hcap
  -- the turned neutral starts are the reflected plain neutral starts
  have hTN : ∀ l, l ≤ w → (j₀ * p + l ∈ startsColor (turnPair e) s ↔
      (l ≤ c ∧ j₀ * p + (c - l) ∈ startsColor e s)) := by
    intro l hl
    have h := turn_indicator he hweak hs hCS (i := j₀) (j := M - j₀) (p := p) (w := w)
      (by rw [hmM]; have : j₀ * p + (M - j₀) * p = M * p := by
            rw [← add_mul]; congr 1; omega
          omega) (by omega) (hcut _ (by omega) (by omega)) hl
    rw [h, show w - σ = c by omega]
    refine and_congr_right fun hlc => ?_
    exact hN _ (by omega)
  -- the terminal starts are the reflected turned initial starts
  have hTI : ∀ l, l ≤ w → (l ∈ startsColor (turnPair e) s ↔
      (l ≤ c ∧ M * p + (c - l) ∈ startsColor e s)) := by
    intro l hl
    have h := turn_indicator he hweak hs hCS (i := 0) (j := M) (p := p) (w := w)
      (by rw [hmM]; simp) (by omega) (hcut _ le_rfl (by omega)) hl
    simpa [show w - σ = c by omega] using h
  have hc0 : j₀ * p + c ∈ startsColor e s := by
    have h1 : j₀ * p + 0 ∈ startsColor (turnPair e) s := by
      by_contra h
      unfold startInd at hsrc
      simp only [add_zero] at hsrc
      rw [if_neg hor, if_neg (by simpa using h)] at hsrc
      norm_num at hsrc
    have := (hTN 0 (by omega)).mp h1
    simpa using this.2
  refine ⟨(hc1 c (by omega)).mpr ⟨by omega, hc0⟩, fun y hy => ?_⟩
  by_cases hyc : y ≤ c
  · have e1 : M * p + y ∈ startsColor e s ↔ (c - y) ∈ startsColor (turnPair e) s := by
      rw [hTI (c - y) (by omega)]
      simp only [Nat.sub_le, true_and, show c - (c - y) = y by omega]
    rw [e1, hc2 _ (by omega), hc1 y hy]
    have e2 := hTN (c - y) (by omega)
    rw [e2]
    simp only [Nat.sub_le, true_and, show c - (c - y) = y by omega]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun h0 => hor (by simpa [h0] using h2), h2⟩, fun hyc' => h1 (by omega)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun h => h3 (by omega), h2⟩
  · have hnot : ¬ (M * p + y ∈ startsColor e s) := by
      intro h
      have := start_add_lt_of_cut he hweak hs hCS h (D := m + 1)
        (fun c' _ => ((e c' : Fin (m + 1))).isLt) (by omega)
      omega
    have hnot2 : ¬ (y ∈ startsColor e s) := by
      intro h
      have := start_add_lt_of_cut he hweak hs hCS h hcut1 (by omega)
      omega
    exact ⟨fun h => absurd h hnot, fun h => absurd h.1 hnot2⟩

theorem terminal_plain_start_false_r {m w p M σ c j₀ : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hCS : ColorSpan s σ) (hσ : σ + c = w) (hmM : m = M * p + w)
    (hcut : ∀ j, j ≤ M → (j = 0 ∨ j = j₀ ∨ j = M - j₀ ∨ j = M) → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < j * p →
      ((e c' : Fin (m + 1)) : ℕ) < j * p)
    (hj₀M : j₀ < M)
    (hcapT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair e) s ↔
      (y ≠ 0 ∧ j₀ * p + y ∈ startsColor (turnPair e) s)))
    (hno : (M - j₀) * p ∉ startsColor e s) : M * p ∉ startsColor e s := by
  intro h
  have h1 := turn_indicator he hweak hs hCS (i := 0) (j := M) (p := p) (w := w)
    (by rw [hmM]; simp) (by omega) (hcut M le_rfl (by omega)) (l := c) (by omega)
  have h1' : c ∈ startsColor (turnPair e) s := by
    simp only [zero_mul, zero_add] at h1
    refine h1.mpr ⟨by omega, ?_⟩
    rw [show w - σ - c = 0 by omega]; simpa using h
  obtain ⟨-, h2⟩ := (hcapT c (by omega)).mp h1'
  have h3 := turn_indicator he hweak hs hCS (i := j₀) (j := M - j₀) (p := p) (w := w)
    (by rw [hmM]; have : j₀ * p + (M - j₀) * p = M * p := by
            rw [← Nat.add_mul]; congr 1; omega
        omega) (by omega) (hcut _ (by omega) (by omega)) (l := c) (by omega)
  obtain ⟨-, h4⟩ := h3.mp h2
  rw [show w - σ - c = 0 by omega] at h4
  exact hno (by simpa using h4)

theorem terminal_turned_start_false_r {m w p M σ c j₀ : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hCS : ColorSpan s σ) (hσ : σ + c = w) (hmM : m = M * p + w)
    (hcut : ∀ j, j ≤ M → (j = 0 ∨ j = j₀ ∨ j = M - j₀ ∨ j = M) → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < j * p →
      ((e c' : Fin (m + 1)) : ℕ) < j * p)
    (hj₀M : j₀ < M)
    (hcapP : ∀ y, y ≤ w → (y ∈ startsColor e s ↔ (y ≠ 0 ∧ j₀ * p + y ∈ startsColor e s)))
    (hno : (M - j₀) * p ∉ startsColor (turnPair e) s) :
    M * p ∉ startsColor (turnPair e) s := by
  intro h
  have h1 := turn_indicator he hweak hs hCS (i := M) (j := 0) (p := p) (w := w)
    (by rw [hmM]; simp) (by omega) (hcut 0 (Nat.zero_le _) (by omega)) (l := 0) (by omega)
  have h1' : c ∈ startsColor e s := by
    have := h1.mp (by simpa using h)
    simpa [show w - σ = c by omega] using this.2
  obtain ⟨-, h2⟩ := (hcapP c (by omega)).mp h1'
  have h3 := turn_indicator he hweak hs hCS (i := M - j₀) (j := j₀) (p := p) (w := w)
    (by rw [hmM]; have : (M - j₀) * p + j₀ * p = M * p := by
            rw [← Nat.add_mul]; congr 1; omega
        omega) (by omega) (hcut _ (by omega) (by omega)) (l := 0) (by omega)
  apply hno
  simpa using h3.mpr ⟨by omega, by simpa [show w - σ = c by omega] using h2⟩

/-- **`UniqueCaps` without the ribbon hypothesis.** -/
theorem uniqueCaps_of_free {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (hw0 : 0 < χ.ω.width)
    (eF : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (heF : ∀ c d : (Finset.univ.image (Prof.properCol PF)), ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : (Finset.univ.image (Prof.properCol PF)), ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hjh : heightB χ.D (t - 1) = heightB χ.D t)
    (hjhR : heightB χ.D (span χ.D - t - 1) = heightB χ.D (span χ.D - t))
    (cutsF : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D)) →
      IsCut (Prof.properPaddedInverse PF) t' ∧
        IsCut (Prof.properPaddedInverse PF) (t' + (χ.ω.width + 1)))
    (cutsG : ∀ t', (∃ j, j ≤ span χ.D ∧ t' = j * p ∧
        (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D)) →
      IsCut (antiT (Prof.properPaddedInverse PF)) t' ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (t' + (χ.ω.width + 1)))
    (hz2 : blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0)
    {s : Lambda} {d : ℕ} (hprime : Prime s)
    (hd0 : 0 < d) (hCS : ColorSpan s d)
    (hrowS : ∀ t', (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t' = j * p) → ∀ y : Fin (χ.ω.width + 1),
      d < (y : ℕ) →
      blk (Prof.properPaddedInverse PF) t' t' (χ.ω.width + 1) 0 y = 0 ∧
        blk (antiT (Prof.properPaddedInverse PF)) t' t' (χ.ω.width + 1) 0 y = 0)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d')
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1)
    (hor : t * p ∉ startsColor eF s)
    (hN : ∀ y, y ≤ χ.ω.width →
      ((span χ.D - t) * p + y ∈ startsColor eF s ↔ t * p + y ∈ startsColor eF s)) :
    UniqueCaps eF (Prof.properPaddedInverse PF) s p (span χ.D) χ.ω.width d := by
  classical
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hF2, -, -⟩ := board_antiT hF (Prof.properPadded_zero_notMem PF) (Prof.properPadded_last_notMem PF)
  have heT := turnPair_mono eF heF
  have hwT := turnPair_weak eF hwF
  have hbd : ∀ i, i ≤ span χ.D → i * p ≤ span χ.D * p := fun i hi => Nat.mul_le_mul_right p hi
  have hcutE : ∀ j, j ≤ span χ.D → (j = 0 ∨ j = t ∨ j = span χ.D - t ∨ j = span χ.D) → ∀ c' : (Finset.univ.image (Prof.properCol PF)), ((c' : Fin (Prof.span PF + 1)) : ℕ) < j * p →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < j * p := fun j hj hS =>
    balanced_of_isCut heF hwF hF (cutsF _ ⟨j, hj, rfl, hS⟩).1
  have hcut1 : ∀ c' : (Finset.univ.image (Prof.properCol PF)), ((c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 := by
    have := balanced_of_isCut heF hwF hF (cutsF (0 * p) ⟨0, Nat.zero_le _, rfl, by omega⟩).2
    simpa using this
  -- the corners vanish, so `d < w`
  have hTstart : t * p ∈ startsColor (turnPair eF) s := by
    have := hsrc0 t ht1 ht
    unfold startInd at this
    simp only [add_zero] at this
    rw [if_neg hor] at this
    by_contra h
    rw [if_neg (by simpa using h)] at this
    norm_num at this
  have hdw : d < χ.ω.width := by
    by_contra hge
    have hdeq : d = χ.ω.width := by
      have := (startsColor_readSig heT hwT hF2 hprime hTstart hCS).2
      -- `d ≤ w` from the cut at `t p + (w + 1)`
      by_contra hne
      have hlt : χ.ω.width < d := by omega
      have hc := (cutsG _ ⟨t, ht.le, rfl, by omega⟩).2
      have := start_add_lt_of_cut heT hwT hprime hCS hTstart
        (balanced_of_isCut heT hwT hF2 hc) (D := t * p + (χ.ω.width + 1)) (by omega)
      omega
    subst hdeq
    exact (startsColor_readSig heT hwT hF2 hprime hTstart hCS).2.2 hz2
  have hcapOf : ∀ (s' : Lambda) (d' : ℕ), Prime s' → ColorSpan s' d' → d ≤ d' →
      CapStarts eF s' p χ.ω.width t := fun s' d' hs' hCS' hdd' =>
    capStarts_of_chart_loc hχ hF' PF v hFeq hF eF heF hwF ht1 ht hjh hjhR cutsF cutsG hs' hCS'
      (fun d'' h1 h2 => (hmax d'' (by omega) h2).1) (fun d'' h1 h2 => (hmax d'' (by omega) h2).2)
  obtain ⟨hR1, hR2⟩ := caps_starts_of_capStarts_single2 (c := χ.ω.width - d) (j₀ := t) heF hwF hprime hCS
    (by omega) (by omega) hspanP hcutE hcut1 ht1 ht hN (hsrc0 t ht1 ht) hor (hcapOf s d hprime hCS le_rfl)
  refine ⟨hR1, hR2, fun y hy => ⟨?_, ?_⟩⟩
  · -- the plain terminal first row
    have hno : ∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (span χ.D * p) d' := by
      intro d' h1 h2 hRS
      obtain ⟨s', hs', hst, hCS'⟩ := readSig_startsColor heF hwF hF (by omega)
        (cutsF _ ⟨span χ.D, le_rfl, rfl, by omega⟩).1 hRS
      have hcap' := hcapOf s' d' hs' hCS' (by omega)
      have hno1 : (span χ.D - t) * p ∉ startsColor eF s' := by
        intro h
        have hrs := (startsColor_readSig heF hwF hF hs' h hCS').2
        have := (hrowS ((span χ.D - t) * p) ⟨span χ.D - t, by omega, by omega, rfl⟩
          ⟨d', by omega⟩ h1).1
        apply hrs.2
        simpa [blk, Fin.last] using this
      exact terminal_plain_start_false_r heF hwF hs' hCS' (c := χ.ω.width - d') (j₀ := t)
        (by omega) hspanP hcutE ht hcap'.2 hno1 hst
    exact row0_vanish_above_of_maximal heF hwF hF (cutsF _ ⟨span χ.D, le_rfl, rfl, by omega⟩).1
      (cutsF _ ⟨span χ.D, le_rfl, rfl, by omega⟩).2 hno y hy
  · -- the turned terminal first row
    have hno : ∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (span χ.D * p) d' := by
      intro d' h1 h2 hRS
      obtain ⟨s', hs', hst, hCS'⟩ := readSig_startsColor heT hwT hF2 (by omega)
        (cutsG _ ⟨span χ.D, le_rfl, rfl, by omega⟩).1 hRS
      have hcap' := hcapOf s' d' hs' hCS' (by omega)
      have hno1 : (span χ.D - t) * p ∉ startsColor (turnPair eF) s' := by
        intro h
        have hrs := (startsColor_readSig heT hwT hF2 hs' h hCS').2
        have := (hrowS ((span χ.D - t) * p) ⟨span χ.D - t, by omega, by omega, rfl⟩
          ⟨d', by omega⟩ h1).2
        apply hrs.2
        simpa [blk, Fin.last] using this
      exact terminal_turned_start_false_r heF hwF hs' hCS' (c := χ.ω.width - d') (j₀ := t)
        (by omega) hspanP hcutE ht hcap'.1 hno1 hst
    exact row0_vanish_above_of_maximal heT hwT hF2 (cutsG _ ⟨span χ.D, le_rfl, rfl, by omega⟩).1
      (cutsG _ ⟨span χ.D, le_rfl, rfl, by omega⟩).2 hno y hy

end SkewRestorationClock.Operators
