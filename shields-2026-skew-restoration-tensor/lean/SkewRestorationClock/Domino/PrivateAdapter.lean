/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateAdapter.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateDict
import SkewRestorationClock.Compensation.Comp2PrivIntExt

/-!
# `LemPrivatePeriod` from `PrivatePeriodCriterion` and the one-sided identification

Formalizes `shields-2026-skew-restoration-clock.tex`, `prop:private-period` for the neutral readings
of the strips of a `SubgroupContext`, and its consumption in the proof of `prop:domino-minimum`.

The rows that occur in `prop:private-period` are the private rows `g ∤ i` and the rows off the
`d`-grid, `g ∣ d ∣ p`: none is a multiple of `p`.  So the dictionary needs to hold only on rows
`i` with `p ∤ i` (`NeutralDictOff`); the entries on the rows `p ∣ i` (the origin cut, column zero)
are not used.

* `OneSidedAgrees p P₀ M`: **the identification** of the one-sided projection with the cyclic matrix:
  `P₀(i, j) = sLevel M (i - j) j` for all `i, j` with `p ∤ i`.  This is the only statement relating the
  two vocabularies; it is where the cyclic strip data (`L`, `û`) is compared with the prefix padded
  inverse of the reading.
* `neutralDictOff_of_agrees`: it gives the dictionary `plist p P₀ t i = Lv p M t (i + t)` on the
  rows `p ∤ i` (the integer extension `IntExt` reads `P₀` after a translation by `p`, and `Lv` is
  `p`-periodic; across the cut both sides vanish).
* `privCrit_of_agrees`: `PrivatePeriodCriterion D` and `OneSidedAgrees` give `PrivCrit`.
* `StripDict p S`: a `NeutralReading` of the strip `S` satisfying the criterion and the
  identification with `cycProj S.L jtSeries S.û`.
* `lemPrivatePeriod_of_stripDict`: `LemPrivatePeriod` from `StripDict` for the four strips of every
  `SubgroupContext` (the gauge step is `privCrit_gauge`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix
open SkewRestorationClock.Compensation

variable {p : ℕ}

/-- **The identification** of a one-sided projection with a cyclic matrix on the rows `p ∤ i`. -/
def OneSidedAgrees (p : ℕ) (P₀ : ℕ → ℕ → LambdaField) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) :
    Prop :=
  ∀ i j : ℕ, ¬ p ∣ i → P₀ i j = sLevel M ((i : ℤ) - j) j

/-- The dictionary on the rows that are not multiples of `p`. -/
def NeutralDictOff (p : ℕ) (P₀ : ℕ → ℕ → LambdaField) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) :
    Prop :=
  ∀ t i : ℤ, ¬ (p : ℤ) ∣ i → plist p P₀ t i = Lv p M t (i + t)

theorem Lv_period_p (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (t y : ℤ) (k : ℕ) :
    Lv p M t (y + k * p) = Lv p M t y := by
  unfold Lv
  exact sZ_congr M (-t) (by simp [Int.ModEq])

theorem neutralDictOff_of_agrees (hp : 0 < p) {P₀ : ℕ → ℕ → LambdaField}
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (h : OneSidedAgrees p P₀ M) :
    NeutralDictOff p P₀ M := by
  intro t i hi
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  unfold plist IntExt
  by_cases hcut : i < 0 ∧ 0 ≤ i + t
  · rw [if_pos hcut]
    symm
    rw [Lv_eq_sLevel_toNat]
    unfold sLevel
    rw [if_neg]
    have h1 : (i + t) % (p : ℤ) ≤ i + t := by
      rw [Int.emod_def]
      have := Int.ediv_nonneg hcut.2 hpZ.le
      nlinarith
    have h2 : (((i + t) % (p : ℤ)).toNat : ℤ) = (i + t) % p :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have h3 : (((i + t) % (p : ℤ)).toNat : ℕ) % p = ((i + t) % (p : ℤ)).toNat := by
      apply Nat.mod_eq_of_lt
      have := Int.emod_lt_of_pos (i + t) hpZ
      omega
    rw [h3]
    omega
  · rw [if_neg hcut]
    obtain ⟨hs1, hs2⟩ := shiftCount_spec hp i (i + t)
    set k := shiftCount p i (i + t) with hk
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = i + k * p := ⟨_, Int.toNat_of_nonneg hs1⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = i + t + k * p := ⟨_, Int.toNat_of_nonneg hs2⟩
    rw [show (i + (k : ℤ) * p).toNat = a by omega, show (i + t + (k : ℤ) * p).toNat = b by omega]
    have hna : ¬ p ∣ a := by
      intro hd
      apply hi
      have : (p : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.2 hd
      rw [ha] at this
      have h5 : (p : ℤ) ∣ (i + k * p) - k * p := dvd_sub this (dvd_mul_left _ _)
      simpa using h5
    rw [h a b hna]
    rw [Lv_eq_sLevel_toNat]
    have hab : (a : ℤ) - b = -t := by omega
    rw [hab]
    apply sLevel_congr
    have e1 : (((i + t) % (p : ℤ)).toNat : ℤ) = (i + t) % p :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    rw [e1, hb]
    exact ((Int.mod_modEq _ _).symm.trans (by simp [Int.ModEq])).symm

theorem not_dvd_p_of {g c : ℕ} (hgp : g ∣ p) (hgc : g ∣ c) {i : ℤ} (hi : ¬ (g : ℤ) ∣ i) :
    ¬ (p : ℤ) ∣ i ∧ ¬ (p : ℤ) ∣ (i + c) := by
  have hg : (g : ℤ) ∣ (p : ℤ) := Int.natCast_dvd_natCast.2 hgp
  have hgc' : (g : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.2 hgc
  refine ⟨fun h => hi (dvd_trans hg h), fun h => hi ?_⟩
  have := dvd_trans hg h
  have h2 := dvd_sub this hgc'
  simpa using h2

/-- The list period of the integer extension gives the period off the grid of the cyclic levels,
from the dictionary on the rows `p ∤ i`. -/
theorem offGrid_of_plist_off (hp : 0 < p) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {P₀ : ℕ → ℕ → LambdaField} (hd : NeutralDictOff p P₀ M) {d : ℕ} (hdp : d ∣ p) (N : ℤ)
    (hper : ∀ t i : ℤ, ¬ (d : ℤ) ∣ i → plist p P₀ t (i + d) = plist p P₀ t i) :
    OffGridPeriodic N d M := by
  intro v i _ hpriv
  have := hper (-v) ((i : ℤ) + v) hpriv
  obtain ⟨n1, n2⟩ := not_dvd_p_of (c := d) hdp dvd_rfl hpriv
  rw [hd _ _ n2, hd _ _ n1] at this
  rw [show (i : ℤ) + v + d + -v = ((i + d : ℕ) : ℤ) by push_cast; ring,
    show (i : ℤ) + v + -v = (i : ℤ) by ring, Lv_neg_nat hp, Lv_neg_nat hp] at this
  exact this

/-- **`PrivatePeriodCriterion` and the dictionary on the rows `p ∤ i` give `PrivCrit`.** -/
theorem privCrit_of_dictOff (D : NeutralReading) (M : Matrix (Fin D.p) (Fin D.p) LambdaField⟦X⟧)
    (N : ℤ) (hdict : NeutralDictOff D.p D.P M) (hcrit : PrivatePeriodCriterion D) :
    PrivCrit N D.p M := by
  intro g Dd hg hgD hDp hJ
  have hp := D.hp
  have hgp : g ∣ D.p := dvd_trans hgD hDp
  have hper : ∀ (c : ℕ) (n : ℤ), g ∣ c → PrivJoint g c M n → ∀ t : ℤ, -t ≤ n → ∀ i : ℤ,
      ¬ (g : ℤ) ∣ i → plist D.p D.P t (i + c) = plist D.p D.P t i := by
    intro c n hgc hJc t ht i hi
    obtain ⟨n1, n2⟩ := not_dvd_p_of hgp hgc hi
    rw [hdict _ _ n2, hdict _ _ n1, show i + (c : ℤ) + t = i + t + c by ring]
    exact lv_period_of_privJoint hp hgp hJc (i + t) ht (by simpa using hi)
  have hDpos : 0 < Dd := Nat.pos_of_dvd_of_pos hDp hp
  have hDd2 : 2 ≤ Dd := le_trans hg (Nat.le_of_dvd hDpos hgD)
  obtain ⟨c1, c2, c3, c4⟩ := hcrit g Dd hg hgD hDp
  have hC1 : Cond1 D.p g Dd D.P := fun t ht i hi => hper Dd _ hgD hJ t (by omega) i hi
  obtain ⟨d0, hg0, hd0, hT0⟩ := c2.mp (c1.mp hC1)
  obtain ⟨d', hleast, hdeq, -⟩ := c3 ⟨d0, hg0, hd0, hT0⟩
  obtain ⟨hgd', hdD', hT'⟩ := hleast.1
  refine ⟨d', hgd', hdD', offGrid_of_plist_off hp hdict (dvd_trans hdD' hDp) N
    (c4 d' hgd' hdD' hT'), ?_⟩
  intro c hc hgc hJc
  rw [hdeq]
  apply eFun_le
  refine ⟨hc, hgc, fun t ht i hi => hper c _ hgc hJc t (by omega) i hi⟩

/-- A neutral reading of the strip `S`: it satisfies `prop:private-period` and its one-sided
projection is the cyclic projection of `S` on the rows `p ∤ i`. -/
def StripDict (p : ℕ) (S : AnyStrip LambdaField p jtSeries) : Prop :=
  ∃ D : NeutralReading, ∃ _ : D.p = p, PrivatePeriodCriterion D ∧
    OneSidedAgrees p D.P (cycProj S.L jtSeries S.û)

theorem privCrit_of_stripDict {S : AnyStrip LambdaField p jtSeries} (N : ℤ) (h : StripDict p S) :
    PrivCrit N p (cycProj S.L jtSeries S.û) := by
  obtain ⟨D, hDp, hcrit, hag⟩ := h
  subst hDp
  exact privCrit_of_dictOff D _ N (neutralDictOff_of_agrees D.hp hag) hcrit

/-- **`LemPrivatePeriod` from `PrivatePeriodCriterion` and the one-sided identification**, for the
four strips of every `SubgroupContext`. -/
theorem lemPrivatePeriod_of_stripDict
    (h : ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
        ∀ S ∈ [S₁, S₂, S₃, S₄], StripDict p S) : LemPrivatePeriod :=
  lemPrivatePeriod_of_ungauged fun p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS =>
    privCrit_of_stripDict _ (h p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS)

end SkewRestorationClock.Domino
