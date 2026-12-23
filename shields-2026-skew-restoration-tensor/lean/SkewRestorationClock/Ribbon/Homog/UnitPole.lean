/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitPole.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.UnitChain
import SkewRestorationClock.Ribbon.PoleStarts
import SkewRestorationClock.Ribbon.WindowShift

/-!
# The pole data of a board along its units

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold`: "For a unit use the coherent homogenization of `G`").

The units of a board `e` are the starts of the color `1`: the columns `c` with `e c = c`
(`mem_startsUnit`).  For the expansion `iotaInfField` of `LambdaField` at infinity along the positive
letters, the gauge `U_p = ι (coeff p (unitU m L jtSeries))` of a board has pole order at most the
number of units `≤ p` and is `LeadS _ i` at the `i`-th unit (`board_poleData_starts_unit`): the
hypotheses `hUB`, `hUE` of `firstDegree_isLeast` for the unit color.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries

section Units

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- A column of a board is a unit when it equals its row. -/
theorem mem_startsUnit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (x : ℕ) :
    x ∈ startsColor e 1 ↔ ∃ c : C, ((c : Fin (m + 1)) : ℕ) = x ∧ ((e c : Fin (m + 1)) : ℕ) = x := by
  classical
  rw [mem_startsColor]
  constructor
  · rintro ⟨c, ⟨-, hass⟩, rfl⟩
    rcases block_cases e he hweak (compIdx e c) ⟨c, rfl⟩ with ⟨c₀, hc₀, hone, hee⟩ | hP
    · have : c = c₀ := hone c rfl
      subst this
      exact ⟨c, rfl, hee⟩
    · exfalso
      obtain ⟨P⟩ := hP
      exact (P.irreducible he).not_isUnit (associated_one_iff_isUnit.mp hass.symm)
  · rintro ⟨c, hc, hec⟩
    refine ⟨c, ⟨?_, ?_⟩, hc⟩
    · intro d hd
      have := he d c hd
      omega
    · rcases block_cases e he hweak (compIdx e c) ⟨c, rfl⟩ with ⟨c₀, hc₀, hone, hee⟩ | hP
      · have h1 : bdet e (compIdx e c) = 1 := block_det_unit e (compIdx e) _ c₀ hc₀ hone hee
        rw [h1]
      · exfalso
        obtain ⟨P⟩ := hP
        obtain ⟨j, hj⟩ := P.φ.surjective ⟨c, rfl⟩
        rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj0
        · have hj0' : j = 0 := Fin.ext hj0
          subst hj0'
          have := P.hpos
          rw [hj] at this
          simp only at this
          omega
        · obtain ⟨t, ht⟩ : ∃ t : Fin P.n, t.succ = j := by
            refine ⟨⟨(j : ℕ) - 1, by have := j.2; omega⟩, Fin.ext ?_⟩
            simp; omega
          have h1 := P.hint t
          have h2 : ((((P.φ t.castSucc).1 : C) : Fin (m + 1)) : ℕ) < ((c : Fin (m + 1)) : ℕ) := by
            have : (P.φ t.castSucc) < (P.φ j) := P.φ.strictMono (by
              rw [← ht]; exact Fin.castSucc_lt_succ)
            rw [hj] at this
            exact this
          have h3 := he (P.φ t.castSucc).1 c h2
          rw [ht, hj] at h1
          simp only at h1
          omega

/-- The columns of a board as natural numbers. -/
def colSet (C : Finset (Fin (m + 1))) : Finset ℕ := C.image fun c : Fin (m + 1) => (c : ℕ)

theorem mem_colSet {k : ℕ} : k ∈ colSet C ↔ ∃ c : C, ((c : Fin (m + 1)) : ℕ) = k := by
  simp only [colSet, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c.1, c.2, rfl⟩

open Classical in
/-- The row of a column, as a function on natural numbers. -/
noncomputable def rowFn (e : C ≃ I) : ℕ → ℕ := fun k =>
  if h : ∃ c : C, ((c : Fin (m + 1)) : ℕ) = k then ((e (Classical.choose h) : Fin (m + 1)) : ℕ)
  else 0

theorem rowFn_apply (c : C) : rowFn e ((c : Fin (m + 1)) : ℕ) = ((e c : Fin (m + 1)) : ℕ) := by
  classical
  have h : ∃ c' : C, ((c' : Fin (m + 1)) : ℕ) = ((c : Fin (m + 1)) : ℕ) := ⟨c, rfl⟩
  simp only [rowFn, h, dite_true]
  have hc : Classical.choose h = c := Subtype.ext (Fin.ext (Classical.choose_spec h))
  rw [hc]

/-- The gauge of a board as a function on natural numbers, expanded at infinity. -/
noncomputable def gaugeW (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (k : ℕ) :
    LaurentSeries KK :=
  if k ≤ m then iotaInfField (coeff k (unitU m L jtSeries)) else 0

/-- **A board is a unit setting.** -/
theorem unitSetting_of_board
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) :
    UnitSetting (colSet C) (rowFn e) (gaugeW L) := by
  classical
  have hW0 : gaugeW L 0 = 1 := by
    have h := coeff_unitU_notMem hL (p := 0) (by omega) h0
    simp only [gaugeW, Nat.zero_le, if_true, h, if_true, map_one]
  refine ⟨?_, ?_, ?_, hW0, ?_, ?_⟩
  · intro hmem
    obtain ⟨c, hc⟩ := mem_colSet.mp hmem
    exact h0 (by
      have : (c : Fin (m + 1)) = 0 := Fin.ext hc
      rw [← this]; exact c.2)
  · intro c hc d hd hcd
    obtain ⟨c', rfl⟩ := mem_colSet.mp hc
    obtain ⟨d', rfl⟩ := mem_colSet.mp hd
    rw [rowFn_apply, rowFn_apply]
    exact he c' d' hcd
  · intro c hc
    obtain ⟨c', rfl⟩ := mem_colSet.mp hc
    rw [rowFn_apply]
    exact hweak c'
  · intro k hk hk0
    by_cases hkm : k ≤ m
    · have hkC : (⟨k, by omega⟩ : Fin (m + 1)) ∉ C := fun hmem =>
        hk (mem_colSet.mpr ⟨⟨_, hmem⟩, rfl⟩)
      have h := coeff_unitU_notMem hL (p := k) (by omega) hkC
      simp only [gaugeW, hkm, if_true, h, hk0, if_false, map_zero]
    · simp [gaugeW, hkm]
  · intro c hc
    obtain ⟨r, rfl⟩ := mem_colSet.mp hc
    have hsolve := board_solve hL h0 e r
    have hι := congrArg iotaInfField hsolve
    rw [map_sum, map_neg] at hι
    have hT := congrArg (fun z => HahnSeries.single (1 : ℤ) (1 : KK) * z) hι
    simp only [Finset.mul_sum, map_mul] at hT
    rw [Finset.sum_insert (by
      intro hmem
      obtain ⟨c0, hc0⟩ := mem_colSet.mp hmem
      exact h0 (by
        have : (c0 : Fin (m + 1)) = 0 := Fin.ext hc0
        rw [← this]; exact c0.2))]
    have hsum : ∑ k ∈ colSet C, NN (rowFn e ((r : Fin (m + 1)) : ℕ)) k * gaugeW L k =
        ∑ c' : C, NN ((e r : Fin (m + 1)) : ℕ) ((c' : Fin (m + 1)) : ℕ) *
          gaugeW L ((c' : Fin (m + 1)) : ℕ) := by
      rw [colSet, Finset.sum_image (s := C) (g := fun c : Fin (m + 1) => (c : ℕ))
        (f := fun k => NN (rowFn e ((r : Fin (m + 1)) : ℕ)) k * gaugeW L k)
        (fun a _ b _ hab => Fin.ext hab),
        ← Finset.sum_coe_sort C (fun c' : Fin (m + 1) =>
          NN (rowFn e ((r : Fin (m + 1)) : ℕ)) (c' : ℕ) * gaugeW L (c' : ℕ))]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [rowFn_apply]
    rw [hsum, hW0, mul_one]
    have hterm : ∀ c' : C, HahnSeries.single (1 : ℤ) (1 : KK) *
        (iotaInfField (algebraMap Lambda LambdaField (matΛ e r c')) *
          iotaInfField (gauge L c')) =
        NN ((e r : Fin (m + 1)) : ℕ) ((c' : Fin (m + 1)) : ℕ) *
          gaugeW L ((c' : Fin (m + 1)) : ℕ) := by
      intro c'
      rw [iotaInfField_algebraMap, matΛ_apply, ← mul_assoc, T_mul_iotaInf_hh]
      have hle : ((c' : Fin (m + 1)) : ℕ) ≤ m := by have := (c' : Fin (m + 1)).2; omega
      simp only [NN, gaugeW, hle, if_true, gauge]
    simp only [hterm] at hT
    have hlast : HahnSeries.single (1 : ℤ) (1 : KK) *
        iotaInfField (algebraMap Lambda LambdaField (hh (((e r : Fin (m + 1)) : ℕ) : ℤ))) =
        NN ((e r : Fin (m + 1)) : ℕ) 0 := by
      rw [iotaInfField_algebraMap, T_mul_iotaInf_hh]
      simp [NN]
    rw [rowFn_apply]
    linear_combination hT - hlast

theorem unitSet_board
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) :
    unitSet (colSet C) (rowFn e) = startsColor e 1 := by
  ext x
  rw [mem_unitSet, mem_startsUnit he hweak, mem_colSet]
  constructor
  · rintro ⟨⟨c, rfl⟩, h⟩
    rw [rowFn_apply] at h
    exact ⟨c, rfl, h⟩
  · rintro ⟨c, hc, hec⟩
    refine ⟨⟨c, hc⟩, ?_⟩
    rw [← hc, rowFn_apply]
    rw [← hc] at hec
    exact hec

open Classical in
/-- **The pole data of a board along its units.**  The strictly increasing list `x_1 < ⋯ < x_q` of
the starts of the color `1` (the units, the columns equal to their rows), with `x_0 = 0`; the gauge
`U_p`, expanded at infinity, has pole order at most the number of units `≤ p` and is `LeadS _ i` at
`x_i`. -/
theorem board_poleData_starts_unit
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) :
    ∃ (q : ℕ) (x : ℕ → ℕ), x 0 = 0 ∧ (∀ i j, i < j → j ≤ q → x i < x j) ∧
      startsColor e 1 = (Finset.Icc 1 q).image x ∧
      (∀ p, p ≤ m →
        PoleLE (iotaInfField (coeff p (unitU m L jtSeries))) ((poleOrd q x p : ℕ) : ℤ)) ∧
      (∀ i, i ≤ q → x i ≤ m → LeadS (iotaInfField (coeff (x i) (unitU m L jtSeries))) i) := by
  have hset := unitSetting_of_board he hweak h0 hL
  have hU := unitSet_board he hweak
  obtain ⟨x0, hx0⟩ := Enum.exists (unitSet (colSet C) (rowFn e))
  set q := (unitSet (colSet C) (rowFn e)).card with hq
  set x : ℕ → ℕ := fun i => if i = 0 then 0 else x0 i with hxdef
  have himg : (Finset.Icc 1 q).image x = (Finset.Icc 1 q).image x0 := by
    refine Finset.image_congr fun i hi => ?_
    have : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    simp [hxdef, this]
  have hx : Enum (unitSet (colSet C) (rowFn e)) q x := by
    refine ⟨fun i j hi hij hj => ?_, by rw [himg]; exact hx0.2⟩
    have hi0 : i ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    simp only [hxdef, hi0, hj0, if_false]
    exact hx0.1 i j hi hij hj
  have hxz : x 0 = 0 := by simp [hxdef]
  have hxpos : ∀ j, 1 ≤ j → j ≤ q → 0 < x j := fun j hj1 hjq => by
    have hmem := hx.mem hj1 hjq
    have := (mem_unitSet.mp hmem).1
    rcases Nat.eq_zero_or_pos (x j) with h | h
    · exact absurd (h ▸ this) hset.zero_notMem
    · exact h
  have hcard : ∀ p, ((unitSet (colSet C) (rowFn e)).filter (· ≤ p)).card = poleOrd q x p := by
    intro p
    rw [hx.2, Finset.filter_image, Finset.card_image_of_injOn]
    · rfl
    · intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hi hj
      exact hx.inj hi.1.1 hi.1.2 hj.1.1 hj.1.2 hij
  refine ⟨q, x, hxz, fun i j hij hj => ?_, by rw [← hU]; exact hx.2, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0; rw [hxz]; exact hxpos j (by omega) hj
    · exact hx.1 i j hi0 hij hj
  · intro p hp
    by_cases hpC : p ∈ colSet C
    · have := hset.poleLE p hpC
      rw [hcard] at this
      simpa [gaugeW, hp] using this
    · have hW : gaugeW L p = iotaInfField (coeff p (unitU m L jtSeries)) := by simp [gaugeW, hp]
      rw [← hW]
      by_cases hp0 : p = 0
      · subst hp0
        rw [hset.W0]
        exact (Regular.poleLE ⟨1, by simp⟩).mono (by positivity)
      · rw [hset.Wout p hpC hp0]
        exact PoleLE.zero _
  · intro i hi hxm
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [hxz]
      have := hset.W0
      simp only [gaugeW, Nat.zero_le, if_true] at this
      rw [this]
      exact ⟨1, by simp, by simp⟩
    · have := hset.leadS hx hxz i hi
      simpa [gaugeW, hxm] using this

end Units

end SkewRestorationClock.Ribbon.Homog
