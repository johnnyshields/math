-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/CoprimeCutsCommon.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/CoprimeCutsCommon.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/CoprimeCutsCommon.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.CoprimeCutsZero

/-!
# Two coprime cut sets that are periodic only off their seams

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:mark-pair`): the literal charts of the class-indicator ribbons "of
coprime periods" have natives that are "lines in the same orientation", and "the row orientation
gives `B₀`-divisibility of every actual row length, and the column orientation gives its genuine
column version".

`coprime_cuts_common`: with `L = m A = j B` (no remainder, `m, j ≥ 2`) and `A, B ≥ 2` coprime, a
cut set `C` that is `A`-periodic away from the multiples of `A`, and a cut set `C'` that is
`B`-periodic away from the multiples of `B`, with one canonical polynomial, either `C` lies in the
multiples of `A B`, or `C` contains every position that is not a multiple of `A B`.  Neither cut
set is assumed periodic at its own seams, so the conclusion is the orientation dichotomy and no
more; it is not that `C` is empty or whole (`C = C' = {6}`, `A, B, L = 3, 2, 12` is a
counterexample to that).

Conditional on the cited ribbon classification.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Finset

theorem coprime_cuts_common (hRC : RibbonClassification) {A B L m j : ℕ} {C C' : Finset ℕ}
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hcop : Nat.Coprime A B) (hm : 2 ≤ m) (hj : 2 ≤ j)
    (hLA : L = m * A) (hLB : L = j * B)
    (hC : ∀ i, 0 < i → i + A < L → i % A ≠ 0 → (i ∈ C ↔ i + A ∈ C))
    (hC' : ∀ i, 0 < i → i + B < L → i % B ≠ 0 → (i ∈ C' ↔ i + B ∈ C'))
    (h : ribQ C L = ribQ C' L) :
    (∀ x, 0 < x → x < L → x ∈ C → A * B ∣ x) ∨
      (∀ x, 0 < x → x < L → x ∉ C → A * B ∣ x) := by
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
    (fun x h1 h2 h0 => by
      rw [hsp₂] at h2
      rw [hw (by omega) h2, hw h1 (by omega)]
      simp only [cutWord, (hC' x (by omega) h2 h0).symm])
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
  have hsym : ∀ x, 0 < x → x < L → (x ∈ C → x ∈ C' ∨ L - x ∈ C') ∧
      (x ∈ C' → x ∈ C ∨ L - x ∈ C) := by
    intro x hx0 hxL
    have hs := symCount_eq hL h hx0 hxL
    unfold symCount at hs
    constructor
    · intro hx; by_contra hn; push Not at hn
      simp only [hx, hn.1, hn.2, ite_true, ite_false] at hs
      split_ifs at hs <;> omega
    · intro hx; by_contra hn; push Not at hn
      simp only [hx, hn.1, hn.2, ite_true, ite_false] at hs
      split_ifs at hs <;> omega
  have hdvdsub : ∀ {d x : ℕ}, d ∣ L → x < L → (d ∣ L - x ↔ d ∣ x) := by
    intro d x hd hxL
    constructor
    · intro h1
      have := Nat.dvd_sub hd h1
      simpa [Nat.sub_sub_self hxL.le] using this
    · intro h1; exact Nat.dvd_sub hd h1
  rcases hax with ⟨hr₁, hr₂⟩ | ⟨hc₁, hc₂⟩
  · left
    intro x hx0 hxL hxC
    have n₁ : ∀ y, 1 ≤ y → y < L → y % A ≠ 0 → y ∉ C := fun y h1 h2 h0 =>
      cuts_of_row_chart hL h₁ c₁ w₁ hr₁ h1 h2 (by rw [q₁]; exact h0)
    have n₂ : ∀ y, 1 ≤ y → y < L → y % B ≠ 0 → y ∉ C' := fun y h1 h2 h0 =>
      cuts_of_row_chart hL h₂ c₂ w₂ hr₂ h1 h2 (by rw [q₂]; exact h0)
    have hAx : A ∣ x := Nat.dvd_of_mod_eq_zero (by
      by_contra hne; exact n₁ x hx0 hxL hne hxC)
    have hBx : B ∣ x := by
      rcases (hsym x hx0 hxL).1 hxC with h1 | h1
      · exact Nat.dvd_of_mod_eq_zero (by
          by_contra hne; exact n₂ x hx0 hxL hne h1)
      · have : B ∣ L - x := Nat.dvd_of_mod_eq_zero (by
          by_contra hne; exact n₂ (L - x) (by omega) (by omega) hne h1)
        exact (hdvdsub hBL hxL).mp this
    exact hcop.mul_dvd_of_dvd_of_dvd hAx hBx
  · right
    intro x hx0 hxL hxC
    have n₁ : ∀ y, 1 ≤ y → y < L → y % A ≠ 0 → y ∈ C := fun y h1 h2 h0 =>
      cuts_of_column_chart hL h₁ c₁ w₁ hc₁ h1 h2 (by rw [q₁]; exact h0)
    have n₂ : ∀ y, 1 ≤ y → y < L → y % B ≠ 0 → y ∈ C' := fun y h1 h2 h0 =>
      cuts_of_column_chart hL h₂ c₂ w₂ hc₂ h1 h2 (by rw [q₂]; exact h0)
    have hAx : A ∣ x := Nat.dvd_of_mod_eq_zero (by
      by_contra hne; exact hxC (n₁ x hx0 hxL hne))
    have hBx : B ∣ x := by
      by_contra hBn
      have hB1 : x % B ≠ 0 := fun h0 => hBn (Nat.dvd_of_mod_eq_zero h0)
      have hB2 : (L - x) % B ≠ 0 := fun h0 => hBn
        ((hdvdsub hBL hxL).mp (Nat.dvd_of_mod_eq_zero h0))
      have e1 := n₂ x hx0 hxL hB1
      have e2 := n₂ (L - x) (by omega) (by omega) hB2
      have hs := symCount_eq hL h hx0 hxL
      unfold symCount at hs
      simp only [e1, e2, ite_true] at hs
      by_cases hxx : x ∈ C
      · exact hxC hxx
      · by_cases hy : L - x ∈ C <;> simp [hxx, hy] at hs
    exact hcop.mul_dvd_of_dvd_of_dvd hAx hBx

end SkewRibbonPeriod
