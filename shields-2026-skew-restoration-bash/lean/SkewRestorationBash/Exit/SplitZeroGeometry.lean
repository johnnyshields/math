/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NonspanningZero
import SkewRestorationBash.MixedPrivateSuffix

/-!
# The two end components of a split native zero board

Both genuine tails of an ordinary source delete the row `s` and the column `t` of its connected
mark.  If the resulting lists do not span, the deleted column precedes the deleted row, and the
weak prefix heights have a first positive component beginning at the retained column `0` and a
last positive component ending at the retained row `w`.  The two are disjoint.

The paper (`subsec:uniform-entering-edge-e46`): "The exact head table and closed native ports keep
the real column \(0\) and the real row \(w\) of \(W\) in \(Z\), with no row 0 or column \(w\).  Thus
neither closed extremum is a detached unit or a vacancy, and its positive component occupies a
genuine literal interval \([0,d_L]\) or \([w-d_R,w]\).  Since \(Z\) is split, these are different
components with disjoint closed intervals.  If \(t\ge s\), the actual weak heights of \(Z\) cannot
drop below those of the connected full \(W\); thus split implies \(t<s\)."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing
open SkewRibbonPeriod.Response (flagI flagC mem_flagI mem_flagC)

/-- **The end components of a split native zero board.**  The deleted column precedes the deleted
row, the first component is `[0, b]` and the last is `[a, w]`, with `b < a < w`. -/
theorem ordinary_split_zero_components {W : Diagram} (hW : IsConnectedSkew W) {s t : ℤ}
    (hs : s ∈ flagI W) (ht : t ∈ flagC W) (hnon : ¬ OrdinaryZeroSpans W s t) :
    t < s ∧ ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows W).erase s) ((ordinaryFullCols W).erase t) 0 b ∧
      PlacedWeakComponent ((ordinaryFullRows W).erase s) ((ordinaryFullCols W).erase t) a
        (span W : ℤ) ∧ b < a ∧ a < (span W : ℤ) := by
  classical
  obtain ⟨k, hk0, hkw, htk, hks, -, hkz⟩ := ordinary_nonspanning_zero_cut hW hs ht hnon
  set w : ℤ := (span W : ℤ) with hwdef
  set X := (ordinaryFullRows W).erase s with hXdef
  set Y := (ordinaryFullCols W).erase t with hYdef
  have hs' : s ∈ ordinaryFullRows W := Finset.mem_insert_of_mem hs
  have ht' : t ∈ ordinaryFullCols W := Finset.mem_insert_of_mem ht
  have hsb := mem_flagI.mp hs
  have htb := mem_flagC.mp ht
  have hsq : X.card = Y.card := by
    rw [hXdef, hYdef, Finset.card_erase_of_mem hs', Finset.card_erase_of_mem ht']
    have h1 : (ordinaryFullRows W).card = (ordinaryFullCols W).card := by
      have e1 : SkewRibbonPeriod.betaX W = ordinaryFullRows W := by
        ext i
        simp only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hW, ordinaryFullRows,
          Finset.mem_insert, mem_flagI]
      have e2 : SkewRibbonPeriod.betaY W = ordinaryFullCols W := by
        ext i
        simp only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hW, ordinaryFullCols,
          Finset.mem_insert, mem_flagC]
      rw [← e1, ← e2, SkewRibbonPeriod.betaX, SkewRibbonPeriod.betaY,
        Finset.card_image_of_injective _ (cellProfile W).2.xi_strictAnti.injective,
        Finset.card_image_of_injective _ (cellProfile W).2.zeta_strictAnti.injective]
    omega
  have hXb : ∀ x ∈ X, 1 ≤ x ∧ x ≤ w := by
    intro x hx
    have hmem : x ∈ ordinaryFullRows W := Finset.mem_of_mem_erase hx
    rcases Finset.mem_insert.mp hmem with rfl | hx'
    · have := span_pos hW
      omega
    · have := mem_flagI.mp hx'
      omega
  have hYb : ∀ y ∈ Y, 0 ≤ y ∧ y < w := by
    intro y hy
    have hmem : y ∈ ordinaryFullCols W := Finset.mem_of_mem_erase hy
    rcases Finset.mem_insert.mp hmem with rfl | hy'
    · have := span_pos hW
      omega
    · have := mem_flagC.mp hy'
      omega
  have hwX : w ∈ X :=
    Finset.mem_erase.mpr ⟨ne_of_gt hsb.2.1, Finset.mem_insert_self _ _⟩
  have h0Y : (0 : ℤ) ∈ Y :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_insert_self _ _⟩
  -- the weak heights
  have hweak : ∀ m : ℤ, 0 ≤ SkewRibbonPeriod.height X Y m := by
    intro m
    by_cases hm0 : m < 0
    · have e1 : X.filter (· ≤ m) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx => by have := hXb x hx; omega
      have e2 : Y.filter (· ≤ m) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx => by have := hYb x hx; omega
      simp [SkewRibbonPeriod.height, e1, e2]
    · by_cases hmw : m < w
      · have := ordinary_flag_height_pos hW (by omega) hmw
        rw [hXdef, hYdef, ordinary_deleted_height hs' ht']
        split_ifs <;> omega
      · have e1 : X.filter (· ≤ m) = X :=
          Finset.filter_eq_self.mpr fun x hx => by have := hXb x hx; omega
        have e2 : Y.filter (· ≤ m) = Y :=
          Finset.filter_eq_self.mpr fun x hx => by have := hYb x hx; omega
        simp [SkewRibbonPeriod.height, e1, e2, hsq]
  -- the first component
  obtain ⟨b, hbw, hb⟩ := exists_first_placed_weak_component (X := X) (Y := Y) (w := w)
    (by omega) (fun i hi => ⟨by have := hXb i hi; omega, (hXb i hi).2⟩)
    (fun i hi => ⟨(hYb i hi).1, by have := hYb i hi; omega⟩) hsq hweak h0Y
  have hbk : b ≤ k := by
    by_contra hlt
    have := hb.interior_pos k hk0 (by omega)
    omega
  -- the last component
  let Zs := (Finset.Icc (0 : ℤ) (w - 1)).filter fun m => SkewRibbonPeriod.height X Y m = 0
  have hkZ : k ∈ Zs := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0, by omega⟩, hkz⟩
  let z := Zs.max' ⟨k, hkZ⟩
  have hzmem : z ∈ Zs := Finset.max'_mem _ _
  have hz := Finset.mem_Icc.mp (Finset.mem_filter.mp hzmem).1
  have hzz := (Finset.mem_filter.mp hzmem).2
  have hkz' : k ≤ z := Finset.le_max' Zs k hkZ
  have hpos : ∀ m, z < m → m < w → 0 < SkewRibbonPeriod.height X Y m := by
    intro m hzm hmw
    have hnon0 := hweak m
    by_contra hn
    have hzero : SkewRibbonPeriod.height X Y m = 0 := by omega
    have hm : m ∈ Zs :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hzero⟩
    exact (not_le_of_gt hzm) (Finset.le_max' Zs m hm)
  -- the height just below the terminal row is one
  have hY1 : SkewRibbonPeriod.height X Y (w - 1) = 1 := by
    have e1 : X.filter (· ≤ w - 1) = X.erase w := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxw⟩
        exact ⟨by omega, hx⟩
      · rintro ⟨hne, hx⟩
        exact ⟨hx, by have := hXb x hx; omega⟩
    have e2 : Y.filter (· ≤ w - 1) = Y :=
      Finset.filter_eq_self.mpr fun y hy => by have := hYb y hy; omega
    unfold SkewRibbonPeriod.height
    rw [e1, e2, Finset.card_erase_of_mem hwX]
    have : 0 < X.card := Finset.card_pos.mpr ⟨_, hwX⟩
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt this)]
    rw [hsq]
    ring
  have hzw : z < w - 1 := by
    by_contra hge
    have : z = w - 1 := by omega
    rw [this] at hzz
    omega
  have hweakpos := hpos (z + 1) (by omega) (by omega)
  have hstep := SkewRibbonPeriod.height_step X Y (z + 1)
  have hstep' : SkewRibbonPeriod.indicator Y (z + 1) - SkewRibbonPeriod.indicator X (z + 1) =
      SkewRibbonPeriod.height X Y (z + 1) := by
    have e : z + 1 - 1 = z := by ring
    rw [e, hzz] at hstep
    omega
  have haY : z + 1 ∈ Y := by
    by_contra hn
    unfold SkewRibbonPeriod.indicator at hstep'
    rw [ite_eq_right hn] at hstep'
    split_ifs at hstep' <;> omega
  refine ⟨by omega, b, z + 1, hb, ⟨by omega, haY, hwX, ?_, ?_, ?_⟩, by omega, by omega⟩
  · have e : z + 1 - 1 = z := by ring
    rw [e]
    exact hzz
  · have e1 : X.filter (· ≤ w) = X :=
      Finset.filter_eq_self.mpr fun x hx => (hXb x hx).2
    have e2 : Y.filter (· ≤ w) = Y :=
      Finset.filter_eq_self.mpr fun y hy => by have := hYb y hy; omega
    simp [SkewRibbonPeriod.height, e1, e2, hsq]
  · intro m hm1 hm2
    exact hpos m (by omega) hm2

end SkewRestorationBash
