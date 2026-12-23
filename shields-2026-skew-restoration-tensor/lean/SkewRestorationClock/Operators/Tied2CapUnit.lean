/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CapUnit.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CapDerive
import SkewRestorationClock.Ribbon.Homog.UnitStarts
import SkewRestorationClock.Ribbon.Homog.UnitSource

/-!
# The caps of the source for a unit signature

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): the case `d = 0`, "For units use the same tests with the actual indicator
values in place of residues", and `eq:suffix`: "At `a = 0` this prepends a unit or changes nothing."

The color is the isolated unit `1` of span `0`, `c = w`.  When no positive signature opens at the neutral
head (in either reading) the alteration point of the initial head against the neutral head is `0`
(`capStarts_window_boards_unit`: a point `a ≥ 1` gives a first neutral component of positive span, an
initial signature), so the starts of units of the initial head are those of the neutral head except `0`
(`CapStarts`).  `caps_starts_of_capStarts_unit` derives (R1) and (R2) as for a positive color.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog

/-- **(R1) and (R2) for units from `CapStarts`.** -/
theorem caps_starts_of_capStarts_unit {m w p M j₀ : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (hc : 0 < w)
    (hmM : m = M * p + w)
    (hcut : ∀ j, j ≤ M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < j * p →
      ((e c' : Fin (m + 1)) : ℕ) < j * p)
    (hcut1 : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < w + 1 → ((e c' : Fin (m + 1)) : ℕ) < w + 1)
    (hj₀ : 1 ≤ j₀) (hj₀M : j₀ < M)
    (hN : ∀ j, 1 ≤ j → j < M → ∀ y, y ≤ w → (j * p + y ∈ startsColor e 1 ↔
      j₀ * p + y ∈ startsColor e 1))
    (hsrc : startInd (startsColor e 1) p j₀ 0 + startInd (startsColor (turnPair e) 1) p j₀ 0 = 1)
    (hor : j₀ * p ∉ startsColor e 1)
    (hcap : CapStarts e 1 p w j₀) :
    w ∈ startsColor e 1 ∧
      ∀ y, y ≤ w → (M * p + y ∈ startsColor e 1 ↔ (y ∈ startsColor e 1 ∧ y ≠ w)) := by
  obtain ⟨hc1, hc2⟩ := hcap
  have hTN : ∀ l, l ≤ w → (j₀ * p + l ∈ startsColor (turnPair e) 1 ↔
      (l ≤ w ∧ j₀ * p + (w - l) ∈ startsColor e 1)) := by
    intro l hl
    have h := turn_indicator_unit he hweak (i := j₀) (j := M - j₀) (p := p) (w := w)
      (by rw [hmM]; have : j₀ * p + (M - j₀) * p = M * p := by
            rw [← add_mul]; congr 1; omega
          omega) (hcut _ (by omega)) hl
    rw [h]
    refine and_congr_right fun _ => ?_
    exact hN (M - j₀) (by omega) (by omega) _ (by omega)
  have hTI : ∀ l, l ≤ w → (l ∈ startsColor (turnPair e) 1 ↔
      (l ≤ w ∧ M * p + (w - l) ∈ startsColor e 1)) := by
    intro l hl
    have h := turn_indicator_unit he hweak (i := 0) (j := M) (p := p) (w := w)
      (by rw [hmM]; simp) (hcut _ le_rfl) hl
    simpa using h
  have hc0 : j₀ * p + w ∈ startsColor e 1 := by
    have h1 : j₀ * p + 0 ∈ startsColor (turnPair e) 1 := by
      by_contra h
      unfold startInd at hsrc
      simp only [add_zero] at hsrc
      rw [if_neg hor, if_neg (by simpa using h)] at hsrc
      norm_num at hsrc
    have := (hTN 0 (by omega)).mp h1
    simpa using this.2
  refine ⟨(hc1 w le_rfl).mpr ⟨by omega, hc0⟩, fun y hy => ?_⟩
  have e1 : M * p + y ∈ startsColor e 1 ↔ (w - y) ∈ startsColor (turnPair e) 1 := by
    rw [hTI (w - y) (by omega)]
    simp only [Nat.sub_le, true_and, show w - (w - y) = y by omega]
  rw [e1, hc2 _ (by omega), hc1 y hy]
  have e2 := hTN (w - y) (by omega)
  rw [e2]
  simp only [Nat.sub_le, true_and, show w - (w - y) = y by omega]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun h0 => hor (by simpa [h0] using h2), h2⟩, fun hyc' => h1 (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun h => h3 (by omega), h2⟩

open Classical in
/-- **Units of the initial head against the neutral head, alteration point `0`.** -/
theorem capStarts_window_boards_unit {w : ℕ} {CI II CN IN : Finset (Fin (w + 1))} {eI : CI ≃ II}
    {eN : CN ≃ IN}
    (heI : ∀ c d : CI, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eI c : Fin (w + 1)) : ℕ) < ((eI d : Fin (w + 1)) : ℕ))
    (hwI : ∀ c : CI, ((c : Fin (w + 1)) : ℕ) ≤ ((eI c : Fin (w + 1)) : ℕ))
    (heN : ∀ c d : CN, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eN c : Fin (w + 1)) : ℕ) < ((eN d : Fin (w + 1)) : ℕ))
    (hwN : ∀ c : CN, ((c : Fin (w + 1)) : ℕ) ≤ ((eN c : Fin (w + 1)) : ℕ))
    (halt : Alt (boardFlags eI) (boardFlags eN) 0) (h0I : (0 : Fin (w + 1)) ∉ CI) :
    ∀ y, y ≤ w → (y ∈ startsColor eI 1 ↔ (y ≠ 0 ∧ y ∈ startsColor eN 1)) := by
  intro y hy
  have h0st : 0 ∉ startsColor eI 1 := by
    intro h
    obtain ⟨c, -, hc⟩ := (mem_startsColor eI 1 0).mp h
    have h3 : (c : Fin (w + 1)) = 0 := Fin.ext hc
    exact h0I (h3 ▸ c.2)
  by_cases hy0 : y = 0
  · subst hy0
    exact ⟨fun h => absurd h h0st, fun h => absurd rfl h.1⟩
  · have hy1 : 0 < y := Nat.pos_of_ne_zero hy0
    rw [mem_startsUnit_flags heI hwI, mem_startsUnit_flags heN hwN]
    have hfl := halt.2 y hy1
    have hh := halt.1 y
    simp only [show ¬ (1 ≤ y ∧ y ≤ 0) by omega, ↓reduceIte, add_zero] at hh
    rw [hh, hfl.1, hfl.2]
    constructor
    · intro h; exact ⟨hy0, h⟩
    · intro h; exact h.2

open Classical in
/-- **`capStarts_global` for units.**  No initial signature of positive span at the window `a₀`. -/
theorem capStarts_global_unit {m w a₀ : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hwa : a₀ + (w + 1) ≤ m + 1)
    (hb01 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < 0 → ((e c : Fin (m + 1)) : ℕ) < 0)
    (hb02 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < 0 + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < 0 + (w + 1))
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a₀ → ((e c : Fin (m + 1)) : ℕ) < a₀)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a₀ + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a₀ + (w + 1))
    (h0C : (0 : Fin (m + 1)) ∉ C)
    (halt : ∃ a, Alt (boardFlags (headBoard e hweak hw0 hb01 hb02))
      (boardFlags (headBoard e hweak hwa hb1 hb2)) a)
    (hmax : ∀ d', 0 < d' → d' ≤ w → ¬ ReadSig L a₀ d') :
    ∀ y, y ≤ w → (y ∈ startsColor e 1 ↔ (y ≠ 0 ∧ a₀ + y ∈ startsColor e 1)) := by
  obtain ⟨a, halt⟩ := halt
  have hwin0 := hwin_of_balanced hweak hb01 hb02
  have hwina := hwin_of_balanced hweak hb1 hb2
  have h0I : (0 : Fin (w + 1)) ∉
      (Finset.univ.filter fun j => winEmb 0 w hw0 j ∈ C) := by
    intro h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h0C (by simpa [winEmb] using h)
  have heI := winPair_mono hw0 he hwin0
  have hwI := winPair_weak hweak hw0 hwin0
  have heN := winPair_mono hwa he hwina
  have hwN := winPair_weak hweak hwa hwina
  -- the alteration point is `0`
  have ha0 : a = 0 := by
    by_contra hne
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero hne
    obtain ⟨h0N, h0NI⟩ := alt_pos_zero hwI hwN ha1 halt h0I
    obtain ⟨B, hB⟩ := exists_posComp_zero (winPair hwa e hwina) hwN h0N h0NI
    have := first_component_le he hweak hL hwa hb1 hb2 hmax B hB
    have := hB.1
    omega
  subst ha0
  have key := capStarts_window_boards_unit heI hwI heN hwN halt h0I
  intro y hy
  have h1 := startsColor_window (hw := hw0) hwin0 hb01 hb02 1 y
  have h2 := startsColor_window (hw := hwa) hwina hb1 hb2 1 (a₀ + y)
  have e1 : y ∈ startsColor e 1 ↔ y ∈ startsColor (winPair hw0 e hwin0) 1 := by
    constructor
    · intro h
      obtain ⟨z, hz, hzy⟩ := h1.mp ⟨h, by omega, by omega⟩
      simpa [show z = y by omega] using hz
    · intro h
      exact (h1.mpr ⟨y, h, by simp⟩).1
  have e2 : a₀ + y ∈ startsColor e 1 ↔ y ∈ startsColor (winPair hwa e hwina) 1 := by
    constructor
    · intro h
      obtain ⟨z, hz, hzy⟩ := h2.mp ⟨h, by omega, by omega⟩
      simpa [show z = y by omega] using hz
    · intro h
      exact (h2.mpr ⟨y, h, rfl⟩).1
  rw [e1, e2]
  exact key y hy

end SkewRestorationClock.Operators
