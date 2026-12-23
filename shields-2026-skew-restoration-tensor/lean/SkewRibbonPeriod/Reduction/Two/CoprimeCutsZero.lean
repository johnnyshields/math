-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/CoprimeCutsZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/CoprimeCutsZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/CoprimeCutsZero.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.EmptyChartWords

/-!
# Two coprime cut sets with no remainder are empty or full

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:mark-pair`): "Setting those symbols to `1, 0` gives the entire canonical
polynomial of the actual `L`-cell ribbon cut precisely at class-`A` positions.  The original seam
assignment gives literal charts through `A₀`- and `B₀`-cell ribbon natives.  These are proper, of
coprime periods, and of strict area `L < n`.  The fresh-minimum/line-fiber argument in
`lem:empty-seams` makes both natives lines in the same orientation."

`coprime_cuts_whole_zero`: the two-coincident counterpart of `coprime_cuts_whole`.  With
`L = m A = j B` (no remainder, `m, j ≥ 2`) and `A, B ≥ 2` coprime, a cut set `C` that is
`A`-periodic away from the multiples of `A`, and a `B`-periodic cut set `C'` with one canonical
polynomial, `C` is empty or the whole of `(0, L)`.

**Differs from the paper's route.**  The ribbon of each cut set is given its empty chart of period
`A`, respectively `B` (`ribbon_chart_empty_w`); `coprime_charts_axis` puts the natives in one
orientation.  A row native makes the cut set of the ribbon lie in the multiples of its period, a
column native makes it contain every other position (`cuts_of_row_chart`,
`cuts_of_column_chart`).  The canonical polynomial then finishes by the degree-two component
(`symCount_eq`) and the cut count (`card_cuts_eq_of_ribQ`); no line is read off the natives.

Conditional on the cited ribbon classification.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset

/-- A `B`-periodic cut set containing a multiple of `B` contains `B`, and conversely. -/
theorem mem_of_mul_periodic {B L : ℕ} {C : Finset ℕ} (hB : 0 < B) (hC : PeriodicCuts B L C) :
    ∀ x, 0 < x → x < L → x % B = 0 → (x ∈ C ↔ B ∈ C) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx0 hxL hxB
    by_cases hxe : x = B
    · rw [hxe]
    · have hge : B ≤ x := Nat.le_of_dvd hx0 (Nat.dvd_of_mod_eq_zero hxB)
      have hx2 : B < x := lt_of_le_of_ne hge (Ne.symm hxe)
      have hm : (x - B) % B = 0 := by
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hxB) (dvd_refl B))
      have h1 := hC (x - B) (by omega) (by omega)
      rw [show x - B + B = x by omega] at h1
      rw [← h1]
      exact ih (x - B) (by omega) (by omega) (by omega) hm

theorem coprime_cuts_whole_zero (hRC : RibbonClassification) {A B L m j : ℕ} {C C' : Finset ℕ}
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hcop : Nat.Coprime A B) (hm : 2 ≤ m) (hj : 2 ≤ j)
    (hLA : L = m * A) (hLB : L = j * B)
    (hC : ∀ i, 0 < i → i + A < L → i % A ≠ 0 → (i ∈ C ↔ i + A ∈ C))
    (hC' : PeriodicCuts B L C') (h : ribQ C L = ribQ C' L) :
    (∀ i, 0 < i → i < L → i ∉ C) ∨ (∀ i, 0 < i → i < L → i ∈ C) := by
  have hL : 0 < L := by rw [hLA]; positivity
  have hR₁ := cutRibbon_conn (C := C) hL
  have hR₂ := cutRibbon_conn (C := C') hL
  have hI₁ := interior_cutRibbon (C := C) hL
  have hI₂ := interior_cutRibbon (C := C') hL
  have hsp₁ := span_cutRibbon (C := C) hL
  have hsp₂ := span_cutRibbon (C := C') hL
  have hw : ∀ {D : Finset ℕ} {x : ℕ}, 1 ≤ x → x < L → wordA (cutRibbon L D) x = cutWord D x :=
    fun h1 h2 => wordA_cutRibbon hL h1 h2
  obtain ⟨χ₁, h₁, c₁, p₁, w₁⟩ := ribbon_chart_empty_w hR₁ hI₁ hm hA (by rw [hsp₁, hLA])
    (fun x h1 h2 h0 => by
      rw [hsp₁] at h2
      rw [hw (by omega) h2, hw h1 (by omega)]
      simp only [cutWord, (hC x (by omega) h2 h0).symm])
  obtain ⟨χ₂, h₂, c₂, p₂, w₂⟩ := ribbon_chart_empty_w hR₂ hI₂ hj hB (by rw [hsp₂, hLB])
    (fun x h1 h2 _ => by
      rw [hsp₂] at h2
      rw [hw (by omega) h2, hw h1 (by omega)]
      simp only [cutWord, (hC' x (by omega) h2).symm])
  have hax := coprime_charts_axis hRC hR₁ hI₁ hR₂ (cellSchur_cutRibbon_eq hL h) h₁ h₂ c₁ c₂
    (by rw [p₁, p₂]; simpa using hcop)
  have q₁ : χ₁.ω.period.toNat = A := by
    have : χ₁.ω.period = (A : ℤ) := p₁
    rw [this]; simp
  have q₂ : χ₂.ω.period.toNat = B := by
    have : χ₂.ω.period = (B : ℤ) := p₂
    rw [this]; simp
  have hAL : A ∣ L := ⟨m, by rw [hLA, mul_comm]⟩
  have hBL : B ∣ L := ⟨j, by rw [hLB, mul_comm]⟩
  have hnAB : ¬ A ∣ B := fun hd => by
    have := Nat.Coprime.eq_one_of_dvd hcop hd
    omega
  have hcard := card_cuts_eq_of_ribQ hL h
  have hBL' : B < L := by rw [hLB]; nlinarith
  rcases hax with ⟨hr₁, hr₂⟩ | ⟨hc₁, hc₂⟩
  · -- row natives
    left
    have n₁ : ∀ x, 1 ≤ x → x < L → x % A ≠ 0 → x ∉ C := fun x h1 h2 h0 =>
      cuts_of_row_chart hL h₁ c₁ w₁ hr₁ h1 h2 (by rw [q₁]; exact h0)
    have n₂ : ∀ x, 1 ≤ x → x < L → x % B ≠ 0 → x ∉ C' := fun x h1 h2 h0 =>
      cuts_of_row_chart hL h₂ c₂ w₂ hr₂ h1 h2 (by rw [q₂]; exact h0)
    -- `C'` is empty
    have hC'e : ∀ i, 0 < i → i < L → i ∉ C' := by
      intro i hi hiL hiC
      have hiB : i % B = 0 := by
        by_contra hne; exact n₂ i hi hiL hne hiC
      have hBC : B ∈ C' := (mem_of_mul_periodic (by omega) hC' i hi hiL hiB).mp hiC
      have hs := symCount_eq hL h (t := B) (by omega) hBL'
      have hpos : 0 < symCount C' L B := by
        unfold symCount; simp [hBC]
      rw [← hs] at hpos
      unfold symCount at hpos
      by_cases hb : B ∈ C
      · have : B % A = 0 := by
          by_contra hne; exact n₁ B (by omega) hBL' hne hb
        exact hnAB (Nat.dvd_of_mod_eq_zero this)
      · have hb' : L - B ∈ C := by
          by_contra hb2; simp [hb, hb2] at hpos
        have : (L - B) % A = 0 := by
          by_contra hne; exact n₁ (L - B) (by omega) (by omega) hne hb'
        exact hnAB (by
          simpa [Nat.sub_sub_self hBL'.le] using Nat.dvd_sub hAL (Nat.dvd_of_mod_eq_zero this))
    -- hence so is `C`
    have h0 : ((Ioo 0 L).filter (· ∈ C')) = ∅ := by
      ext x; simp only [mem_filter, mem_Ioo, notMem_empty, iff_false, not_and]
      intro hx hxC; exact hC'e x hx.1 hx.2 hxC
    rw [h0, card_empty, card_eq_zero] at hcard
    intro i hi hiL hiC
    have : i ∈ (Ioo 0 L).filter (· ∈ C) := mem_filter.mpr ⟨mem_Ioo.mpr ⟨hi, hiL⟩, hiC⟩
    rw [hcard] at this; simp at this
  · -- column natives
    right
    have n₁ : ∀ x, 1 ≤ x → x < L → x % A ≠ 0 → x ∈ C := fun x h1 h2 h0 =>
      cuts_of_column_chart hL h₁ c₁ w₁ hc₁ h1 h2 (by rw [q₁]; exact h0)
    have n₂ : ∀ x, 1 ≤ x → x < L → x % B ≠ 0 → x ∈ C' := fun x h1 h2 h0 =>
      cuts_of_column_chart hL h₂ c₂ w₂ hc₂ h1 h2 (by rw [q₂]; exact h0)
    set T := Ioo 0 L with hT
    -- `B ∈ C'`
    have hBC : B ∈ C' := by
      by_contra hBn
      -- `C'` is `T` minus the multiples of `B`
      have e2 : T.filter (· ∈ C') ⊆ T.filter (fun x => x % B ≠ 0) := by
        intro x hx
        obtain ⟨hxT, hxC⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨hxT, fun h0 => ?_⟩
        have hx' := mem_Ioo.mp hxT
        exact hBn ((mem_of_mul_periodic (by omega) hC' x hx'.1 hx'.2 h0).mp hxC)
      -- `C` contains `T` minus the common multiples
      have e1 : T.filter (fun x => x % A ≠ 0 ∨ x % B ≠ 0) ⊆ T.filter (· ∈ C) := by
        intro x hx
        obtain ⟨hxT, hxo⟩ := mem_filter.mp hx
        have hx' := mem_Ioo.mp hxT
        refine mem_filter.mpr ⟨hxT, ?_⟩
        rcases hxo with hA0 | hB0
        · exact n₁ x hx'.1 hx'.2 hA0
        · have hs := symCount_eq hL h (t := x) hx'.1 hx'.2
          have h2 : symCount C' L x = 2 := by
            unfold symCount
            rw [ite_eq_left (n₂ x hx'.1 hx'.2 hB0),
              ite_eq_left (n₂ (L - x) (by omega) (by omega) ?_)]
            intro h0
            apply hB0
            have := Nat.dvd_sub hBL (Nat.dvd_of_mod_eq_zero h0)
            exact Nat.mod_eq_zero_of_dvd (by simpa [Nat.sub_sub_self (by omega : x ≤ L)] using this)
          rw [h2] at hs
          unfold symCount at hs
          by_contra hxn
          have : (if x ∈ C then 1 else 0) + (if L - x ∈ C then 1 else 0) ≤ 1 := by
            simp [hxn]; split_ifs <;> omega
          omega
      -- compare cardinalities
      have hsub : T.filter (fun x => x % B ≠ 0) ⊂ T.filter (fun x => x % A ≠ 0 ∨ x % B ≠ 0) := by
        refine ssubset_iff_of_subset (fun x hx => ?_) |>.mpr ⟨B, ?_, ?_⟩
        · obtain ⟨hxT, h0⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hxT, Or.inr h0⟩
        · refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, hBL'⟩, Or.inl fun h0 => hnAB ?_⟩
          exact Nat.dvd_of_mod_eq_zero h0
        · intro hx
          exact (mem_filter.mp hx).2 (Nat.mod_self B)
      have := card_lt_card hsub
      have := card_le_card e1
      have := card_le_card e2
      omega
    -- every multiple of `B` is then in `C'`
    have hall' : T ⊆ T.filter (· ∈ C') := by
      intro x hx
      have hx' := mem_Ioo.mp hx
      refine mem_filter.mpr ⟨hx, ?_⟩
      by_cases h0 : x % B = 0
      · exact (mem_of_mul_periodic (by omega) hC' x hx'.1 hx'.2 h0).mpr hBC
      · exact n₂ x hx'.1 hx'.2 h0
    have hfull' : T.filter (· ∈ C') = T :=
      eq_of_subset_of_card_le (filter_subset _ _) (card_le_card hall')
    have hfull : T.filter (· ∈ C) = T := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      rw [hcard, hfull']
    intro i hi hiL
    have : i ∈ T.filter (· ∈ C) := by
      rw [hfull]; exact mem_Ioo.mpr ⟨hi, hiL⟩
    exact (mem_filter.mp this).2

end SkewRibbonPeriod
