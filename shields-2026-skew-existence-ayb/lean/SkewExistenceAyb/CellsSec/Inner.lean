/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellsSec.Composite
import SkewExistenceAyb.CellsSec.Witness

/-!
# The bound of `lem:center-reading` lives on the inner diagram

For `b ∣ f`, a composite `ω.compose A` through a marked inner of pitch `f` obeys masks of period
`b` exactly when the inner diagram `ω.E` does.  So the ordered bounds of `lem:center-reading`, on
the auxiliary or on any realization, are a statement about `ω.E` alone.
-/

namespace SkewExistenceAyb.CellsSec

open Finset SkewGluing SkewRestorationClock.Words

variable {ω : MarkedInner} {f w : ℕ}

/-- The inner diagram and a composite agree on the first and on the last window. -/
theorem inner_windows (hω : ω.IsLegal) (hp : ω.period = f) (hwid : ω.width = w)
    (hf : 2 ≤ f) (hw : w < f) (hE2 : 2 ≤ ω.E.card) {A : Diagram} (hA : IsConnectedSkew A)
    (hs : 2 ≤ span A) :
    IsConnectedSkew ω.E ∧ span ω.E = f + w ∧
      (∀ ℓ, ∀ r < f, support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ r
        = support (wordX ω.E) (wordY ω.E) ℓ r) ∧
      ∀ ℓ, ∀ r < f, support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ
          (lastPos (span (ω.compose A)) f r)
        = support (wordX ω.E) (wordY ω.E) ℓ (lastPos (span ω.E) f r) := by
  have hC := hω.isConnectedSkew_compose hA
  have hN := SkewRestorationClock.Strip.span_compose_nat hω hp hA
  rw [hwid] at hN
  have hMp : 2 * f ≤ span A * f := Nat.mul_le_mul_right _ hs
  have hD2 : 2 ≤ A.card := by
    have h : span A ≤ A.card := by
      unfold span contents
      exact Finset.card_image_le
    omega
  set χ : Chart := ⟨A, ω⟩ with hχdef
  have hχ : χ.IsProperLegal := ⟨hA, hD2, hE2, hω⟩
  have hch : χ.IsChartOf (ω.compose A) := ⟨0, by
    change ω.compose A = SkewGluing.translate 0 (ω.compose A)
    simp [SkewGluing.translate]⟩
  obtain ⟨-, hEs, -⟩ := chart_facts hC hχ hch (p := f) (M := span A) (w := w) hp hwid hf hs hw hN
  change span ω.E = f + w at hEs
  have hin := chart_inner_words hC hχ hch (p := f) (M := span A) (w := w) hp hwid hf hs hw hN
  have sup : ∀ (ℓ : Label) (k : ℕ), k ≤ f + w →
      support (wordX ω.E) (wordY ω.E) ℓ k = support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ
        (if k < f then k else (span A - 1) * f + k) := by
    intro ℓ k hk
    obtain ⟨hx, hy⟩ := hin k hk
    change wordX ω.E k = _ at hx
    change wordY ω.E k = _ at hy
    split_ifs with h
    · rw [innerSel_lt h] at hx hy
      cases ℓ
      · simp only [support, hx]
      · exact hy
    · rw [innerSel_ge (by omega)] at hx hy
      cases ℓ
      · simp only [support, hx]
      · exact hy
  refine ⟨hω.1.1, hEs, fun ℓ r hr => ?_, fun ℓ r hr => ?_⟩
  · rw [sup ℓ r (by omega), ite_eq_left hr]
  obtain ⟨m, hm⟩ : ∃ m, span A = m + 1 := ⟨span A - 1, by omega⟩
  have hNm : span (ω.compose A) = m * f + f + w := by rw [hN, hm, add_mul, one_mul]
  by_cases h : r ≤ w
  · have e1 : lastPos (span ω.E) f r = f + r := by
      have : (f + w - r) / f = 1 := by
        refine Nat.div_eq_of_lt_le ?_ ?_ <;> omega
      rw [hEs, lastPos, this, mul_one]
    have e2 : lastPos (span (ω.compose A)) f r = m * f + (f + r) := by
      have : (m * f + f + w - r) / f = m + 1 := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [add_mul, one_mul]; omega
        · rw [add_mul, add_mul, one_mul]; omega
      rw [hNm, lastPos, this, mul_add, mul_one, mul_comm f m]
      omega
    rw [e1, e2, sup ℓ (f + r) (by omega), ite_eq_right (by omega), hm, Nat.add_sub_cancel]
  · have e1 : lastPos (span ω.E) f r = r := by
      have : (f + w - r) / f = 0 := Nat.div_eq_of_lt (by omega)
      rw [hEs, lastPos, this, mul_zero, zero_add]
    have e2 : lastPos (span (ω.compose A)) f r = m * f + r := by
      have : (m * f + f + w - r) / f = m := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · omega
        · rw [add_mul, one_mul]; omega
      rw [hNm, lastPos, this, mul_comm]
    rw [e1, e2, sup ℓ r (by omega), ite_eq_left hr]
    -- beyond the width the phase `r` does not vary
    obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hω
    obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph0
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    obtain ⟨⟨-, hports, -⟩, -⟩ := two_positions hC hf hs hw hN
      (SkewRestorationClock.Strip.card_diagramVariesSet_compose_le hω hp hf hph0 hA)
    have hv : ¬ Varies (span (ω.compose A)) f (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ r :=
      fun hv => by
        have hm : ((ℓ, r) : Label × ℕ) ∈ diagramVariesSet (ω.compose A) f := by
          unfold diagramVariesSet
          rw [mem_variesSet]
          exact ⟨hr, hv⟩
        have := (hports _ hm).1
        dsimp only at this
        omega
    have e : word (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ (m * f + r)
        = word (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ r := by
      have hfm : f ≤ m * f := Nat.le_mul_of_pos_left f (by omega)
      exact not_varies_iff.mp hv _ _ (by omega) (by omega)
        (by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]) (Nat.mod_eq_of_lt hr)
    cases ℓ
    · simp only [word] at e
      simp only [support, e]
    · exact e

/-- **The bounds live on the inner.**  For `b ∣ f`, a composite through `ω` obeys masks of period
`b` if and only if `ω.E` does. -/
theorem obeys_inner_iff (hω : ω.IsLegal) (hp : ω.period = f) (hwid : ω.width = w) (hf : 2 ≤ f)
    (hw : w < f) (hE2 : 2 ≤ ω.E.card) {b : ℕ} (hbf : b ∣ f) {A : Diagram}
    (hA : IsConnectedSkew A) (hs : 2 ≤ span A) {lo up : Label → ℕ → ℤ} :
    Obeys b lo up (ω.compose A) ↔ Obeys b lo up ω.E := by
  obtain ⟨hEc, hEs, hfirst, hlast⟩ := inner_windows hω hp hwid hf hw hE2 hA hs
  have hN := SkewRestorationClock.Strip.span_compose_nat hω hp hA
  rw [hwid] at hN
  have hMp : 2 * f ≤ span A * f := Nat.mul_le_mul_right _ hs
  have hC := hω.isConnectedSkew_compose hA
  have hV : (diagramVariesSet (ω.compose A) f).card ≤ 2 := by
    obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hω
    obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph0
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    exact SkewRestorationClock.Strip.card_diagramVariesSet_compose_le hω hp hf hph0 hA
  constructor
  · intro h ℓ j hj
    rw [hEs] at hj
    by_cases hjf : j < f
    · rw [← hfirst ℓ j hjf]
      exact h ℓ j (by omega)
    obtain ⟨r, rfl⟩ : ∃ r, j = f + r := ⟨j - f, by omega⟩
    have hr : r < f := by omega
    have e1 : lastPos (span ω.E) f r = f + r := by
      have : (f + w - r) / f = 1 := by
        refine Nat.div_eq_of_lt_le ?_ ?_ <;> omega
      rw [hEs, lastPos, this, mul_one]
    have hmod : (f + r) % b = lastPos (span (ω.compose A)) f r % b := by
      rw [← Nat.mod_mod_of_dvd (f + r) hbf, ← Nat.mod_mod_of_dvd (lastPos _ f r) hbf,
        lastPos_mod hr, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    rw [← e1, ← hlast ℓ r hr, e1, hmod]
    exact h ℓ _ (lastPos_le (by omega))
  · intro h
    exact obeys_of_windows hC hf hbf hs hw hN hV (by omega) h hfirst hlast

/-- **A mark of the inner lifts to every realization.**  Let `b ∣ f` with `2 ≤ b`.  If the inner
diagram `ω.E` varies in at most two labeled positions modulo `b` and spans at least `2 b`, every
composite through `ω` has a proper chart at `b`. -/
theorem chart_of_inner_marked (hω : ω.IsLegal) (hp : ω.period = f) (hwid : ω.width = w)
    (hw : w < f) (hE2 : 2 ≤ ω.E.card) {b M v : ℕ} (hb : 2 ≤ b) (hbf : b ∣ f) (hM : 2 ≤ M)
    (hv : v < b) (hEN : span ω.E = M * b + v) (hEV : (diagramVariesSet ω.E b).card ≤ 2)
    {A : Diagram} (hA : IsConnectedSkew A) (hs : 2 ≤ span A) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (ω.compose A) ∧ χ.period = b := by
  have hf : 2 ≤ f := hb.trans (Nat.le_of_dvd (by omega) hbf)
  obtain ⟨lo, up, hfree, hE⟩ := exists_masks_of_marked hω.1.1 hb hM hv hEN hEV
  have h := (obeys_inner_iff hω hp hwid hf hw hE2 hbf hA hs).mpr hE
  refine exists_chart_of_obeys (hω.isConnectedSkew_compose hA) hb ?_ hfree h
  have : 2 * f ≤ span A * f := Nat.mul_le_mul_right _ hs
  have : b ≤ f := Nat.le_of_dvd (by omega) hbf
  rw [SkewRestorationClock.Strip.span_compose_nat hω hp hA]
  omega

/-! ## Non-vacuity, with `b < f` -/

/-- The empty-overlap mark on the row of four cells, of pitch `4`. -/
def rowFourMark : MarkedInner :=
  { E := {(0, 0), (0, 1), (0, 2), (0, 3)}, W := ∅, v := (0, 4), case := .a }

/-- The hypotheses of `chart_of_inner_marked` hold with `f = 4` and `b = 2 < f`, so every
composite of the row mark with a connected outer of span at least two has a chart at `2`. -/
theorem rowFourMark_chart {A : Diagram} (hA : IsConnectedSkew A) (hs : 2 ≤ span A) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (rowFourMark.compose A) ∧ χ.period = 2 := by
  have hsE : span rowFourMark.E = 4 := by decide +kernel
  exact chart_of_inner_marked (ω := rowFourMark) (f := 4) (w := 0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (b := 2) (M := 2)
    (v := 0) le_rfl (by norm_num) le_rfl (by norm_num) (by rw [hsE]) (by decide +kernel) hA hs

end SkewExistenceAyb.CellsSec
