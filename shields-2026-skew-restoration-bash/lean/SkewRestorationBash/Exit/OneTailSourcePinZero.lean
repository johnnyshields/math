/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBand
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBandRange
import SkewRestorationBash.OrdinaryCapLabels

/-!
# The initial block of an all-east source equals every interior block

At a zero coarse step the interior pin words of the source delete exactly the two contact flags,
the row at \(s\) and the column at \(0\); the initial words delete the row at \(s\) and keep the
column at \(0\), which the whole proper board never carries as a flag.  So the proper flags of the
initial window and of an interior zero window agree, and so do their blocks.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- **The initial block of the forward source equals an interior zero block.** -/
theorem source_band_zero_eq_interior {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (cF : OrdinaryRibbonGridCuts (χ.ω.compose χ.D) (span χ.D) χ.ω.period.toNat χ.ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false) :
    oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width 0 =
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
        χ.ω.width j := by
  set F := χ.ω.compose χ.D with hFdef
  set D := oneTailOriginalRead F hF hNF false with hDdef
  have hd : D.diagram = F := by simp [hDdef, oneTailOriginalRead]
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp' : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hp']; exact_mod_cast hχ.1.two_le_period
  have hp0 : 0 < χ.ω.period.toNat := by have := hχ.1.two_le_period; omega
  have hD' : IsConnectedSkew χ.D := hχ.1.1
  have hXD : Xw χ.D (j : ℤ) = 0 := by
    have a := Xw_bit hD' (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
    unfold ordinarySourceLiveBit at hbit
    rcases a with a | a
    · exact a
    · simp [a] at hbit
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    have hwp' : χ.ω.width < χ.ω.period.toNat := by
      have h := hχ.1.2.2.2.2.2.1.2
      change (χ.ω.width : ℤ) < χ.ω.period at h
      rw [← hp'] at h
      exact_mod_cast h
    omega
  have hM0 : 0 < span χ.D := by omega
  have h0 := hfit 0 hM0
  have hjb := hfit j hjM
  have e1 : oneTailBand D χ.ω.period.toNat χ.ω.width 0 =
      D.Q.submatrix (strideWindow h0) (strideWindow h0) := dite_eq_left h0
  have e2 : oneTailBand D χ.ω.period.toNat χ.ω.width j =
      D.Q.submatrix (strideWindow hjb) (strideWindow hjb) := dite_eq_left hjb
  rw [e1, e2]
  have hcF : OrdinaryRibbonGridCuts D.diagram (span χ.D) χ.ω.period.toNat χ.ω.width := by
    rw [hd]; exact cF
  have hcutL : HasPhysicalSquareCutBefore D.diagram (0 * χ.ω.period.toNat) := by
    rw [Nat.zero_mul]
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hcutR : HasPhysicalSquareCutBefore D.diagram (0 * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    have := hcF.2 0 hM0
    rwa [← Nat.add_assoc]
  have hcutL' := hcF.1 j hj hjM.le
  have hcutR' : HasPhysicalSquareCutBefore D.diagram (j * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    have := hcF.2 j hjM
    rwa [← Nat.add_assoc]
  -- the words
  have hint : ∀ k : ℕ, k ≤ χ.ω.width →
      Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw χ.ω.W k - (if (k : ℤ) = s then 1 else 0) ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw χ.ω.W k - (if k = 0 then 1 else 0) := by
    intro k hk
    have hc : (k : ℤ) ≤ χ.ω.widthZ := by change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk
    have h := ordinary_source_interior_driver_words hχ hW hHH hI hph
      (j := (j : ℤ)) (c := (k : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM)
      (by positivity) hc
    simp only [Nat.cast_add, Nat.cast_mul, hp]
    rw [h.1, h.2, hXD]
    simp
  have hfirst : ∀ k : ℕ, k ≤ χ.ω.width →
      Xw F (k : ℤ) = Xw χ.ω.W k - (if (k : ℤ) = s then 1 else 0) ∧ Yw F (k : ℤ) = Yw χ.ω.W k := by
    intro k hk
    have hc : (k : ℤ) ≤ χ.ω.widthZ := by change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk
    exact ordinary_first_mark_closed_words hω hHH hp2 hph hD' (by positivity) hc
  have hDF : IsConnectedSkew D.diagram := by rw [hd]; exact hF
  have memR : ∀ (q : ℕ) (hq : q < N + 1), (⟨q, hq⟩ : Fin (N + 1)) ∈
      Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (1 ≤ q ∧ Xw D.diagram (q : ℤ) = 1) := by
    intro q hq
    by_cases h0q : q = 0
    · subst h0q
      constructor
      · rintro ⟨i, hi⟩
        exact absurd (hi.trans rfl) (whole_proper_rows_ne_zero _ _ i)
      · intro h; omega
    · exact (proper_row_mem_iff_Xw D.diagram hDF D.top (by omega) (by omega) hq).trans
        ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  have memC : ∀ (q : ℕ) (hq : q < N + 1), (⟨q, hq⟩ : Fin (N + 1)) ∈
      Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (1 ≤ q ∧ Yw D.diagram (q : ℤ) = 1) := by
    intro q hq
    by_cases h0q : q = 0
    · subst h0q
      constructor
      · rintro ⟨i, hi⟩
        exact absurd (hi.trans rfl) (whole_proper_cols_ne_zero _ _ i)
      · intro h; omega
    · exact (proper_col_mem_iff_Yw D.diagram hDF D.top (by omega) (by omega) hq).trans
        ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  have hXn : ∀ q : ℕ, Xw D.diagram (q : ℤ) = Xw F (q : ℤ) := fun q => by rw [hd]
  have hYn : ∀ q : ℕ, Yw D.diagram (q : ℤ) = Yw F (q : ℤ) := fun q => by rw [hd]
  refine band_eq_of_window_flags D.diagram D.top h0 hjb hcutL hcutR hcutL' hcutR' ?_ ?_
  · intro x
    have hxw : x.val ≤ χ.ω.width := Nat.lt_succ_iff.mp x.isLt
    change (⟨0 * χ.ω.period.toNat + x.val, _⟩ : Fin (N + 1)) ∈ _ ↔
      (⟨j * χ.ω.period.toNat + x.val, _⟩ : Fin (N + 1)) ∈ _
    rw [memR, memR, hXn, hXn]
    obtain ⟨hi1, -⟩ := hint x.val hxw
    obtain ⟨hf1, -⟩ := hfirst x.val hxw
    by_cases hx0 : x.val = 0
    · rw [hx0] at hi1 ⊢
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.cast_zero, Xw_zero] at hi1 ⊢
      constructor
      · rintro ⟨h, -⟩; omega
      · rintro ⟨-, h⟩
        rw [hi1] at h
        split_ifs at h <;> omega
    · simp only [Nat.zero_mul, Nat.zero_add]
      rw [hf1, hi1]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
  · intro x
    have hxw : x.val ≤ χ.ω.width := Nat.lt_succ_iff.mp x.isLt
    change (⟨0 * χ.ω.period.toNat + x.val, _⟩ : Fin (N + 1)) ∈ _ ↔
      (⟨j * χ.ω.period.toNat + x.val, _⟩ : Fin (N + 1)) ∈ _
    rw [memC, memC, hYn, hYn]
    obtain ⟨-, hi2⟩ := hint x.val hxw
    obtain ⟨-, hf2⟩ := hfirst x.val hxw
    by_cases hx0 : x.val = 0
    · rw [hx0] at hi2 ⊢
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.cast_zero, Yw_zero] at hi2 ⊢
      constructor
      · rintro ⟨h, -⟩; omega
      · rintro ⟨-, h⟩
        rw [hi2] at h
        simp at h
    · simp only [Nat.zero_mul, Nat.zero_add]
      rw [hf2, hi2]
      simp only [hx0, if_false, sub_zero]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
