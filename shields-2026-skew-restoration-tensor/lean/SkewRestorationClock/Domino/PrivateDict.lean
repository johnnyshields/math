/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateDict.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateGauge
import SkewRestorationClock.Compensation.Comp2PrivCriterion

/-!
# From the finite-mask criterion to the cyclic lists

Formalizes `shields-2026-skew-restoration-clock.tex`, `prop:private-period` for one neutral reading,
as `Compensation.PrivatePeriodCriterion`, read on a cyclic strip matrix `M`.

* `NeutralDict p P₀ M`: **the dictionary.**  The list `p_t(i) = P(i, i + t)` of the integer
  extension of the one-sided projection `P₀` is the level list of `M` at the reach `t` and the input
  `i + t`: `plist p P₀ t i = Lv p M t (i + t)` for all integers `t, i`.  The row `i` is the output.
* `privCrit_of_dict`: `PrivatePeriodCriterion D` and the dictionary give `PrivCrit N D.p M`, for
  every `N`.
* `LemPrivatePeriodU`: the ungauged statement for `cycProj S.L jtSeries S.û`, with
  `lemPrivatePeriod_of_ungauged`: `LemPrivatePeriod` follows by the gauge step.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix
open SkewRestorationClock.Compensation

variable {p : ℕ}

/-- **The dictionary** between the integer extension of a one-sided projection and the level lists
of a cyclic matrix. -/
def NeutralDict (p : ℕ) (P₀ : ℕ → ℕ → LambdaField) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) :
    Prop :=
  ∀ t i : ℤ, plist p P₀ t i = Lv p M t (i + t)

theorem Lv_eq_sLevel_toNat (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (t y : ℤ) :
    Lv p M t y = sLevel M (-t) ((y % (p : ℤ)).toNat) := rfl

theorem Lv_neg_nat (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (n : ℕ) :
    Lv p M (-v) (n : ℤ) = sLevel M v n := by
  unfold Lv; rw [neg_neg, sLevel_eq_sZ hp]

theorem dvd_iff_of_modEq {a b : ℤ} {g : ℕ} (h : a ≡ b [ZMOD g]) : (g : ℤ) ∣ a ↔ (g : ℤ) ∣ b := by
  rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun h0 => h.symm.trans h0, fun h0 => h.trans h0⟩

/-- A joint period of the signed levels transfers to the integer inputs. -/
theorem lv_period_of_privJoint (hp : 0 < p) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {g c : ℕ} {n : ℤ} (hgp : g ∣ p) (hJ : PrivJoint g c M n) {t : ℤ} (y : ℤ) (ht : -t ≤ n)
    (hpriv : ¬ (g : ℤ) ∣ (y - t)) : Lv p M t (y + c) = Lv p M t y := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = y % p := ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')⟩
  have hky : (k : ℤ) ≡ y [ZMOD p] := by rw [hk]; exact Int.mod_modEq _ _
  have e1 : (y % (p : ℤ)).toNat = k := by omega
  have hpriv' : ¬ (g : ℤ) ∣ ((k : ℤ) + (-t)) := by
    intro hd
    apply hpriv
    have h1 : ((k : ℤ) + (-t)) ≡ y - t [ZMOD p] := by
      have := hky.add_right (-t); simpa [sub_eq_add_neg] using this
    exact (dvd_iff_of_modEq (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hgp) h1)).mp hd
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, (k' : ℤ) = (y + c) % p :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')⟩
  have hk'y : (k' : ℤ) ≡ k + c [ZMOD p] := by
    rw [hk']; exact (Int.mod_modEq _ _).trans (hky.add_right _).symm
  have e2 : ((y + c) % (p : ℤ)).toNat = k' := by omega
  rw [Lv_eq_sLevel_toNat, Lv_eq_sLevel_toNat, e1, e2]
  rw [sLevel_congr M (-t) (a := k') (b := k + c) (by exact_mod_cast hk'y)]
  exact hJ (-t) k ht hpriv'

/-- The list period of the integer extension gives the period off the grid of the cyclic levels. -/
theorem offGrid_of_plist (hp : 0 < p) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {P₀ : ℕ → ℕ → LambdaField} (hd : NeutralDict p P₀ M) {d : ℕ} (N : ℤ)
    (hper : ∀ t i : ℤ, ¬ (d : ℤ) ∣ i → plist p P₀ t (i + d) = plist p P₀ t i) :
    OffGridPeriodic N d M := by
  intro v i _ hpriv
  have := hper (-v) ((i : ℤ) + v) hpriv
  rw [hd, hd] at this
  rw [show (i : ℤ) + v + d + -v = ((i + d : ℕ) : ℤ) by push_cast; ring,
    show (i : ℤ) + v + -v = (i : ℤ) by ring, Lv_neg_nat hp, Lv_neg_nat hp] at this
  exact this

/-- **`PrivatePeriodCriterion` on a reading with a dictionary gives `PrivCrit`.** -/
theorem privCrit_of_dict (D : NeutralReading) (M : Matrix (Fin D.p) (Fin D.p) LambdaField⟦X⟧)
    (N : ℤ) (hdict : NeutralDict D.p D.P M) (hcrit : PrivatePeriodCriterion D) :
    PrivCrit N D.p M := by
  intro g Dd hg hgD hDp hJ
  have hp := D.hp
  have hgp : g ∣ D.p := dvd_trans hgD hDp
  have hper : ∀ (c : ℕ) (n : ℤ), PrivJoint g c M n → ∀ t : ℤ, -t ≤ n → ∀ i : ℤ,
      ¬ (g : ℤ) ∣ i → plist D.p D.P t (i + c) = plist D.p D.P t i := by
    intro c n hJc t ht i hi
    rw [hdict, hdict, show i + (c : ℤ) + t = i + t + c by ring]
    exact lv_period_of_privJoint hp hgp hJc (i + t) ht (by simpa using hi)
  have hDpos : 0 < Dd := Nat.pos_of_dvd_of_pos hDp hp
  have hDd2 : 2 ≤ Dd := le_trans hg (Nat.le_of_dvd hDpos hgD)
  obtain ⟨c1, c2, c3, c4⟩ := hcrit g Dd hg hgD hDp
  have hC1 : Cond1 D.p g Dd D.P := fun t ht i hi => hper Dd _ hJ t (by omega) i hi
  obtain ⟨d0, hg0, hd0, hT0⟩ := c2.mp (c1.mp hC1)
  obtain ⟨d', hleast, hdeq, -⟩ := c3 ⟨d0, hg0, hd0, hT0⟩
  obtain ⟨hgd', hdD', hT'⟩ := hleast.1
  refine ⟨d', hgd', hdD', offGrid_of_plist hp hdict N (c4 d' hgd' hdD' hT'), ?_⟩
  intro c hc hgc hJc
  rw [hdeq]
  apply eFun_le
  refine ⟨hc, hgc, fun t ht i hi => hper c _ hJc t (by omega) i hi⟩

/-- **The ungauged statement**: `PrivCrit` for the projections `cycProj S.L jtSeries S.û` of the four
strips of a `SubgroupContext`. -/
def LemPrivatePeriodU : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ S ∈ [S₁, S₂, S₃, S₄], PrivCrit ((p : ℤ) + w + 1) p (cycProj S.L jtSeries S.û)

/-- **`LemPrivatePeriod` from the ungauged statement**, by the gauge step. -/
theorem lemPrivatePeriod_of_ungauged (hU : LemPrivatePeriodU) : LemPrivatePeriod := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx M hM
  have hp : 0 < p := by have := ctx.setting.shift.hp; omega
  have hW : constantCoeff (normW S₁ S₂) ≠ 0 := by
    have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
    unfold normW
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  have key : ∀ S ∈ [S₁, S₂, S₃, S₄],
      PrivCrit ((p : ℤ) + w + 1) p (indOp S S₁ S₂) := fun S hS =>
    privCrit_gauge hp hW (hU p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS)
  simp only [fourOps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact key S₁ (by simp)
  · exact key S₃ (by simp)
  · exact key S₄ (by simp)
  · exact key S₂ (by simp)

end SkewRestorationClock.Domino
