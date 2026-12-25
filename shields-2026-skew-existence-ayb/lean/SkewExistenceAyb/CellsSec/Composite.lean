/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellsSec.Bounds
import SkewRestorationClock.Strip.WordsPorts
import SkewRestorationClock.Words.ChartInner

/-!
# The auxiliary word of the center

`lem:center-reading` (`sec:centers`): the auxiliary `A₀ ∘ L` for the outer
`A₀ = + + a − a −` (`eq:auxiliary-outer`), the two end windows shared by all composites through
one marked inner, and the transfer of ordered bounds from the auxiliary to every realization.

The marked inner `L` is `ω`, its pitch `f` and width `w`; a realization is `ω.compose A`.
-/

namespace SkewExistenceAyb.CellsSec

open Finset SkewGluing SkewRestorationClock.Words

/-! ## The outer `+ + a − a −` -/

/-- The outer `+ + a − a −` of `eq:long-auxiliary`. -/
def auxOuter : Diagram := {(-3, 1), (-2, 0), (-2, 1), (-1, 0), (-1, 1), (0, 0), (0, 1)}

private lemma connected_of_walk {m : ℕ} (g : Fin (m + 1) → ℤ × ℤ) (D : Diagram)
    (hD : D = univ.image g) (hs : IsSkew D)
    (adj : ∀ i : Fin m, CellAdj (g i.castSucc) (g i.succ) ∧ CellAdj (g i.succ) (g i.castSucc)) :
    IsConnectedSkew D := by
  refine ⟨hs, ⟨⟨g 0, hD ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ D ∧ b ∈ D ∧ CellAdj a b with hR
  have mem : ∀ i, g i ∈ D := fun i => hD ▸ mem_image_of_mem _ (mem_univ _)
  have walk : ∀ i, Relation.ReflTransGen R (g 0) (g i) ∧ Relation.ReflTransGen R (g i) (g 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, ih.2.head ⟨mem _, mem _, (adj i).2⟩⟩
  intro a ha b hb
  rw [hD, mem_image] at ha hb
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  exact (walk i).2.trans (walk j).1

lemma auxOuter_connected : IsConnectedSkew auxOuter :=
  connected_of_walk (m := 6) ![(-3, 1), (-2, 1), (-2, 0), (-1, 0), (-1, 1), (0, 1), (0, 0)] _
    (by unfold auxOuter; decide) (by unfold auxOuter; decide) (by unfold CellAdj; decide)

lemma span_auxOuter : span auxOuter = 5 := by unfold auxOuter; decide

/-- The support labels of `auxOuter` are `+ + a − a −`. -/
theorem auxOuter_support :
    ∀ i < 6, support (wordX auxOuter) (wordY auxOuter) .Y i = [1, 1, 1, 0, 1, 0].getD i 0 ∧
      support (wordX auxOuter) (wordY auxOuter) .X i = [1, 1, 0, 0, 0, 0].getD i 0 := by
  unfold auxOuter; decide

/-! ## Composites through one marked inner -/

variable {ω : MarkedInner} {f w : ℕ}

/-- The words of two composites through `ω` agree at positions of the first and of the last
window, and at the two ends. -/
theorem composite_windows (hω : ω.IsLegal) (hp : ω.period = f) (hwid : ω.width = w) (hw : w < f)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hsA : 2 ≤ span A)
    (hsB : 2 ≤ span B) :
    (∀ ℓ, ∀ r < f, support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ r
        = support (wordX (ω.compose B)) (wordY (ω.compose B)) ℓ r) ∧
      ∀ ℓ, ∀ r < f,
        support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ
            (lastPos (span (ω.compose A)) f r)
          = support (wordX (ω.compose B)) (wordY (ω.compose B)) ℓ
            (lastPos (span (ω.compose B)) f r) := by
  have hwZ : (ω.width : ℤ) = w := by exact_mod_cast hwid
  have key : ∀ C : Diagram, IsConnectedSkew C → 2 ≤ span C →
      IsConnectedSkew (ω.compose C) ∧ span (ω.compose C) = span C * f + w ∧
        2 * f ≤ span C * f := by
    intro C hC hsC
    refine ⟨hω.isConnectedSkew_compose hC, ?_, Nat.mul_le_mul_right _ hsC⟩
    rw [SkewRestorationClock.Strip.span_compose_nat hω hp hC, hwid]
  obtain ⟨cA, nA, mA⟩ := key A hA hsA
  obtain ⟨cB, nB, mB⟩ := key B hB hsB
  have sup : ∀ (i j : ℕ), wordX (ω.compose A) i = wordX (ω.compose B) j →
      wordY (ω.compose A) i = wordY (ω.compose B) j → ∀ ℓ,
      support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ i
        = support (wordX (ω.compose B)) (wordY (ω.compose B)) ℓ j := by
    intro i j hx hy ℓ
    cases ℓ
    · simp only [support, hx]
    · exact hy
  constructor
  · intro ℓ r hr
    refine sup r r ?_ ?_ ℓ
    all_goals
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp [wordX_zero, wordY_zero]
      have a := words_compose_first hω hA (k := (r : ℤ)) (by exact_mod_cast hr0)
        (by rw [hp]; omega)
      have b := words_compose_first hω hB (k := (r : ℤ)) (by exact_mod_cast hr0)
        (by rw [hp]; omega)
      have hrA : r < span (ω.compose A) := by omega
      have hrB : r < span (ω.compose B) := by omega
      rw [wordA_eq_wordY hr0 hrA, wordB_eq_wordX hr0 hrA] at a
      rw [wordA_eq_wordY hr0 hrB, wordB_eq_wordX hr0 hrB] at b
    · exact a.2.trans b.2.symm
    · exact a.1.trans b.1.symm
  · intro ℓ r hr
    -- the last position of phase `r` is `(M - 1) f + j`, with `j` independent of `M`
    have pos : ∀ C : Diagram, IsConnectedSkew C → 2 ≤ span C →
        lastPos (span (ω.compose C)) f r
          = (span C - 1) * f + (if r ≤ w then f + r else r) := by
      intro C hC hsC
      obtain ⟨-, nC, -⟩ := key C hC hsC
      obtain ⟨m, hm⟩ : ∃ m, span C = m + 1 := ⟨span C - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, lastPos, nC, hm, add_mul, one_mul]
      split_ifs with h
      · have : (m * f + f + w - r) / f = m + 1 := by
          refine Nat.div_eq_of_lt_le ?_ ?_
          · rw [add_mul, one_mul]; omega
          · rw [add_mul, add_mul, one_mul]; omega
        rw [this]; ring
      · have : (m * f + f + w - r) / f = m := by
          refine Nat.div_eq_of_lt_le ?_ ?_
          · omega
          · rw [add_mul, one_mul]; omega
        rw [this]; ring
    set j := if r ≤ w then f + r else r with hj
    have hj1 : w + 1 ≤ j := by rw [hj]; split_ifs <;> omega
    have hj2 : j ≤ f + w := by rw [hj]; split_ifs <;> omega
    have tail : ∀ C : Diagram, IsConnectedSkew C → 2 ≤ span C →
        (span C - 1) * f + j ≤ span (ω.compose C) ∧
        ((span C - 1) * f + j = span (ω.compose C) ↔ j = f + w) := by
      intro C hC hsC
      obtain ⟨-, nC, -⟩ := key C hC hsC
      obtain ⟨m, hm⟩ : ∃ m, span C = m + 1 := ⟨span C - 1, by omega⟩
      rw [nC, hm, Nat.add_sub_cancel, add_mul, one_mul]
      omega
    rw [pos A hA hsA, pos B hB hsB]
    by_cases hend : j = f + w
    · rw [(tail A hA hsA).2.mpr hend, (tail B hB hsB).2.mpr hend]
      refine sup _ _ ?_ ?_ ℓ
      · rw [wordX_span cA, wordX_span cB]
      · rw [wordY_span cA, wordY_span cB]
    have inner : ∀ C : Diagram, IsConnectedSkew C → 2 ≤ span C →
        wordX (ω.compose C) ((span C - 1) * f + j) = wordB ω.E j ∧
          wordY (ω.compose C) ((span C - 1) * f + j) = wordA ω.E j := by
      intro C hC hsC
      obtain ⟨-, nC, mC⟩ := key C hC hsC
      obtain ⟨t1, t2⟩ := tail C hC hsC
      have hlt : (span C - 1) * f + j < span (ω.compose C) :=
        lt_of_le_of_ne t1 fun h => hend (t2.mp h)
      have h1 : 1 ≤ (span C - 1) * f + j := by omega
      have e : (((span C - 1) * f + j : ℕ) : ℤ) = ((span C : ℤ) - 1) * ω.period + j := by
        rw [hp]; push_cast [show 1 ≤ span C by omega]; ring
      have h := hω.words_compose_last hC (k := (((span C - 1) * f + j : ℕ) : ℤ))
        (by rw [e, hwZ]; omega) (by omega)
      have e' : (((span C - 1) * f + j : ℕ) : ℤ) - ((span C : ℤ) - 1) * ω.period = j := by
        rw [e]; ring
      rw [e', wordA_eq_wordY h1 hlt, wordB_eq_wordX h1 hlt] at h
      exact ⟨h.2, h.1⟩
    obtain ⟨xa, ya⟩ := inner A hA hsA
    obtain ⟨xb, yb⟩ := inner B hB hsB
    exact sup _ _ (xa.trans xb.symm) (ya.trans yb.symm) ℓ

/-- **`lem:center-reading`, transfer.**  `ω` is a marked inner of pitch `f` and width `w < f`,
and `b ∣ f`.  If the composite with one outer `A₀` of span at least two obeys masks of period
`b`, so does the composite with every connected outer of span at least two. -/
theorem center_reading_obeys (hω : ω.IsLegal) (hp : ω.period = f) (hwid : ω.width = w)
    (hf : 2 ≤ f) (hw : w < f) {s t : ℕ} (hph : ω.HasPhases s t) {b : ℕ} (hbf : b ∣ f)
    {A₀ A : Diagram} (hA₀ : IsConnectedSkew A₀) (hA : IsConnectedSkew A) (hs₀ : 2 ≤ span A₀)
    (hs : 2 ≤ span A) {lo up : Label → ℕ → ℤ} (haux : Obeys b lo up (ω.compose A₀)) :
    Obeys b lo up (ω.compose A) := by
  obtain ⟨hfirst, hlast⟩ := composite_windows hω hp hwid hw hA hA₀ hs hs₀
  have hn₀ : f ≤ span (ω.compose A₀) + 1 := by
    have : 1 * f ≤ span A₀ * f := Nat.mul_le_mul_right _ (by omega)
    rw [SkewRestorationClock.Strip.span_compose_nat hω hp hA₀]; omega
  exact obeys_of_windows (hω.isConnectedSkew_compose hA) hf hbf hs hw
    (by rw [SkewRestorationClock.Strip.span_compose_nat hω hp hA, hwid])
    (SkewRestorationClock.Strip.card_diagramVariesSet_compose_le hω hp hf hph hA) hn₀ haux hfirst
      hlast

/-- **`lem:center-reading`, from the bounds on the paper's auxiliary.**  If `L ∘`-composite with
the outer `+ + a − a −` obeys masks of period `b ≥ 2`, differing in at most two labeled
positions, then every realization with an outer of span at least two has a proper chart at
`b`. -/
theorem center_reading (hω : ω.IsLegal) (hp : ω.period = f) (hwid : ω.width = w)
    (hw : w < f) {s t : ℕ} (hph : ω.HasPhases s t) {b : ℕ} (hb : 2 ≤ b) (hbf : b ∣ f)
    {lo up : Label → ℕ → ℤ} (hfree : TwoFree b lo up)
    (haux : Obeys b lo up (ω.compose auxOuter)) {A : Diagram} (hA : IsConnectedSkew A)
    (hs : 2 ≤ span A) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (ω.compose A) ∧ χ.period = b := by
  have hf0 : 0 < f := by omega
  have hbf' : b ≤ f := Nat.le_of_dvd hf0 hbf
  have hf : 2 ≤ f := hb.trans hbf'
  have h := center_reading_obeys hω hp hwid hf hw hph hbf auxOuter_connected hA
    (by rw [span_auxOuter]; norm_num) hs haux
  refine exists_chart_of_obeys (hω.isConnectedSkew_compose hA) hb ?_ hfree h
  have : 2 * f ≤ span A * f := Nat.mul_le_mul_right _ hs
  rw [SkewRestorationClock.Strip.span_compose_nat hω hp hA]
  omega

/-- The outer cuts of `eq:long-auxiliary`: in `ω ∘ (+ + a − a −)` the height is one just before
`f` and at `3 f + w`. -/
theorem aux_cuts (hω : ω.IsLegal) (hp : ω.period = f) (hwid : ω.width = w) (hf : 2 ≤ f)
    (hw : w < f) (hE : 2 ≤ ω.E.card) :
    heightB (ω.compose auxOuter) (f - 1) = 1 ∧ heightB (ω.compose auxOuter) (3 * f + w) = 1 := by
  set χ : Chart := ⟨auxOuter, ω⟩ with hχdef
  have h7 : 2 ≤ auxOuter.card := by unfold auxOuter; decide
  have hχ : χ.IsProperLegal := ⟨auxOuter_connected, h7, hE, hω⟩
  have hc := hω.isConnectedSkew_compose auxOuter_connected
  have hch : χ.IsChartOf (ω.compose auxOuter) := ⟨0, by
    change ω.compose auxOuter = SkewGluing.translate 0 (ω.compose auxOuter)
    simp [SkewGluing.translate]⟩
  have hN : span (ω.compose auxOuter) = 5 * f + w := by
    rw [SkewRestorationClock.Strip.span_compose_nat hω hp auxOuter_connected, span_auxOuter,
      hwid]
  obtain ⟨-, -, -, -, hh⟩ :=
    chart_facts hc hχ hch (p := f) (M := 5) (w := w) hp hwid hf (by norm_num) hw hN
  have h0 : heightB auxOuter 0 = 1 := by unfold auxOuter heightB wordHeight; decide
  have h3 : heightB auxOuter 3 = 1 := by unfold auxOuter heightB wordHeight; decide
  have a := hh 0 (by norm_num)
  have c := hh 3 (by norm_num)
  change heightB auxOuter 0 = _ ∧ _ at a
  change heightB auxOuter 3 = _ ∧ _ at c
  refine ⟨?_, by rw [← c.1, h3]⟩
  have := a.1.symm.trans h0
  rw [a.2.1] at this
  simpa using this

end SkewExistenceAyb.CellsSec
