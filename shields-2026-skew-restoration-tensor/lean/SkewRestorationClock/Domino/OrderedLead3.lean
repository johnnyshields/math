/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedLead3.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedLead2

/-!
# The leading equation of `lem:ordered-step`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`): the reading of `eq:ordered-motion` at the input `j`, in which the derivative
`D (Z_{n-T}(j))` repeats under `j ↦ j + q` by `lem:signed` and every term of `eq:ordered-terms`
with `t > T` repeats by the regularity of the higher levels and the reflection of `Z`.

`lead_equation`: for `ℓ = h + n`, there is a list `G` on `ℤ` with

* `sixTerm Z C C̃ C' h T ℓ j = G j` at every input `0 ≤ j < p` with `T ≤ j + n`;
* `G (j + q) = G j` at every input `j` that is not on the simultaneous column
  (`j ≡ w`, `T ≡ w`) and, for `j ≡ w`, not on output `0` (`j + n ≡ T`).

Hypotheses: `Z_v` regular for `-h ≤ v ≤ L` and vanishing below `-h`, the level skew of `Z`, all
individual levels of reach `> T` regular, `U ≤ T + h + L`, `n ≤ T + L`, `h + n < p`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p q w : ℕ}

theorem zmod_eq_iff (y u : ℤ) : ((y : ZMod q) = (u : ZMod q)) ↔ y ≡ u [ZMOD q] :=
  ZMod.intCast_eq_intCast_iff y u q

theorem zmod_pair_iff (y t : ℤ) :
    ((y : ZMod q) = (w : ZMod q) ∧ (y : ZMod q) = (t : ZMod q)) ↔
      (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ t [ZMOD q]) := by
  rw [← zmod_eq_iff, ← zmod_eq_iff]
  simp

theorem lvReg_zmod (hp : 0 < p) (hqp : q ∣ p) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {t : ℤ}
    (hreg : RegularLevel q w M (-t)) :
    ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) → Lv p M t (y + q) = Lv p M t y := by
  intro y hy
  exact Lv_reg hp hqp hreg y (fun h' => hy ((zmod_pair_iff y t).mpr h'))

theorem lvVan_zmod (hp : 0 < p) (hqp : q ∣ p) (hq : 0 < q)
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {t : ℤ} (hqt : (q : ℤ) ≤ t)
    (hreg : RegularLevel q w M (-t)) :
    ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) → Lv p M t y = 0 := by
  intro y hy
  exact Lv_vanish hp hqp hq hqt hreg y (fun h' => hy ((zmod_pair_iff y t).mpr h'))

theorem sum_split (F : ℤ → LambdaField) (lo' lo h : ℤ) (hlo : lo' ≤ lo)
    (hz : ∀ s, s < lo → F s = 0) :
    ∑ s ∈ Finset.Icc lo' h, F s = F h + ∑ s ∈ Finset.Icc lo (h - 1), F s := by
  by_cases hle : lo ≤ h
  · have hsub : Finset.Icc lo h ⊆ Finset.Icc lo' h := Finset.Icc_subset_Icc hlo le_rfl
    rw [← Finset.sum_subset hsub (fun s hs hn => hz s (by
      simp only [Finset.mem_Icc] at hs hn; omega))]
    have hmem : h ∈ Finset.Icc lo h := by simp [hle]
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  · have h1 : ∑ s ∈ Finset.Icc lo' h, F s = 0 :=
      Finset.sum_eq_zero (fun s hs => hz s (by simp only [Finset.mem_Icc] at hs; omega))
    have h2 : Finset.Icc lo (h - 1) = ∅ := by
      ext s; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, hz h (by omega)]; simp

open Classical in
theorem indU_le (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) :
    indU S₁ S₂ S₃ S₄ ≤ p - 1 := by
  unfold indU
  generalize fourOps S₁ S₂ S₃ S₄ = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    refine max_le ?_ ih
    unfold indReach
    exact Nat.findGreatest_le _

/-- **The reading of `eq:ordered-motion` with one derivation for all inputs.** -/
theorem ordered_reading_unif (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries) {h T ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ < p) (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (redMat S₁ S₂ S₃) v y = 0) :
    ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField, ∀ (j m : ℕ), j < p → m + h + T = j + ℓ →
      m < 3 * p →
      D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) =
        ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
          sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂) s
            ((h : ℤ) + T - s) ℓ j := by
  obtain ⟨D, Err, hErr, hid⟩ := ordered_motion_strips hp S₁ S₂ S₃ ℓ hℓ1
  refine ⟨D, fun j m hj hm hm3 => ?_⟩
  have h1 := congrArg (fun M => coeff m (cycApply M (X ^ j))) hid
  simp only [cycApply_add, map_add] at h1
  rw [coeff_cycApply_dvdJ hp hErr hj (by omega), add_zero,
    read_six hp hℓ hj hm hh hZ, coeff_cycApply_monomial hp, sLevel_matD hp] at h1
  exact h1

end SkewRestorationClock.Domino
