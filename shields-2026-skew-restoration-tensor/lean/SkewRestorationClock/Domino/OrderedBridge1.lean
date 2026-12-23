/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedBridge1.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedRead4

/-!
# Level lists: regularity, missing ends, linearity

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`): "At reach `t ≥ q` every residue meets a missing-end zero, so the individual
entries vanish except at simultaneous ends."

* `Lv_reg`: a regular level repeats under `y ↦ y + q` off the simultaneous residue.
* `Lv_vanish`: a regular level of reach `t ≥ q` vanishes at every nonsimultaneous input.
* `Lv_sub`, `Lv_add`: the level lists are additive in the matrix.
* `Lv_zero_of_indU`: the four individual matrices have no level of reach above `indU`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p q w : ℕ}

theorem Lv_reg (hp : 0 < p) (hqp : q ∣ p) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {t : ℤ}
    (hreg : RegularLevel q w M (-t)) (y : ℤ)
    (hy : ¬ (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ t [ZMOD q])) :
    Lv p M t (y + q) = Lv p M t y := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hqZ : (q : ℤ) ∣ p := by exact_mod_cast hqp
  set i : ℕ := (y % (p : ℤ)).toNat with hi
  have hic : (i : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hyi : y ≡ (i : ℤ) [ZMOD p] := by rw [hic]; exact (Int.mod_modEq y p).symm
  have hyiq : y ≡ (i : ℤ) [ZMOD q] := Int.ModEq.of_dvd hqZ hyi
  have e1 : Lv p M t y = sLevel M (-t) i := by
    unfold Lv sZ; rw [hi]
  have e2 : Lv p M t (y + q) = sLevel M (-t) (i + q) := by
    unfold Lv
    rw [sZ_congr M (-t) (show y + q ≡ ((i + q : ℕ) : ℤ) [ZMOD p] by push_cast; exact hyi.add_right _),
      sZ_nat hp]
  rw [e1, e2]
  apply hreg
  rintro ⟨h1, h2⟩
  apply hy
  have h3 : (i : ℤ) ≡ t [ZMOD q] := by
    rw [Int.modEq_iff_dvd]
    have := dvd_neg.mpr (Int.modEq_zero_iff_dvd.mp h2)
    convert this using 1; ring
  exact ⟨hyiq.trans h1, hyiq.trans h3⟩

/-- **Missing end**: a regular level of reach `t ≥ q` vanishes at every nonsimultaneous input. -/
theorem Lv_vanish (hp : 0 < p) (hqp : q ∣ p) (hq : 0 < q) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {t : ℤ} (hqt : (q : ℤ) ≤ t) (hreg : RegularLevel q w M (-t)) (y : ℤ)
    (hy : ¬ (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ t [ZMOD q])) : Lv p M t y = 0 := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hqZ : (q : ℤ) ∣ p := by exact_mod_cast hqp
  have hqp' : q ≤ p := Nat.le_of_dvd hp hqp
  have key : ∀ n : ℕ, ¬ ((n : ℤ) ≡ (w : ℤ) [ZMOD q] ∧ (n : ℤ) ≡ t [ZMOD q]) →
      sLevel M (-t) n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hnq : n < q
      · exact sLevel_zero_of_neg M (by omega) (by omega)
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + q := ⟨n - q, by omega⟩
        have hn' : ¬ ((n' : ℤ) ≡ (w : ℤ) [ZMOD q] ∧ (n' : ℤ) ≡ t [ZMOD q]) := by
          rintro ⟨a, b⟩
          apply hn
          push_cast
          exact ⟨(Int.modEq_iff_dvd.mpr (by
            have := Int.modEq_iff_dvd.mp a
            have h2 : (q : ℤ) ∣ q := dvd_refl _
            convert dvd_sub this h2 using 1 <;> ring) : _), (Int.modEq_iff_dvd.mpr (by
            have := Int.modEq_iff_dvd.mp b
            have h2 : (q : ℤ) ∣ q := dvd_refl _
            convert dvd_sub this h2 using 1 <;> ring) : _)⟩
        have := hreg n' (by
          rintro ⟨a, b⟩
          apply hn'
          refine ⟨a, ?_⟩
          have h3 : (q : ℤ) ∣ (n' : ℤ) + -t := Int.modEq_zero_iff_dvd.mp b
          rw [Int.modEq_iff_dvd]
          convert dvd_neg.mpr h3 using 1; ring)
        rw [this]
        exact ih n' (by omega) hn'
  have hic : (((y % (p : ℤ)).toNat : ℕ) : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hyi : y ≡ (((y % (p : ℤ)).toNat : ℕ) : ℤ) [ZMOD p] := by rw [hic]; exact (Int.mod_modEq y p).symm
  have hyiq := Int.ModEq.of_dvd hqZ hyi
  unfold Lv sZ
  apply key
  rintro ⟨a, b⟩
  exact hy ⟨hyiq.trans a, hyiq.trans b⟩

theorem sLevel_sub (A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (i : ℕ) :
    sLevel (A - B) v i = sLevel A v i - sLevel B v i := by
  unfold sLevel
  split_ifs
  · rw [cycApply_sub, map_sub]
  · simp

theorem sLevel_add (A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) (i : ℕ) :
    sLevel (A + B) v i = sLevel A v i + sLevel B v i := by
  unfold sLevel
  split_ifs
  · rw [cycApply_add, map_add]
  · simp

theorem Lv_sub (A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (t y : ℤ) :
    Lv p (A - B) t y = Lv p A t y - Lv p B t y := by
  unfold Lv sZ; exact sLevel_sub A B _ _

theorem Lv_add (A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (t y : ℤ) :
    Lv p (A + B) t y = Lv p A t y + Lv p B t y := by
  unfold Lv sZ; exact sLevel_add A B _ _

theorem regularLevel_sub {A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {v : ℤ}
    (hA : RegularLevel q w A v) (hB : RegularLevel q w B v) : RegularLevel q w (A - B) v := by
  intro i hi
  rw [sLevel_sub, sLevel_sub, hA i hi, hB i hi]

theorem regularLevel_add {A B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {v : ℤ}
    (hA : RegularLevel q w A v) (hB : RegularLevel q w B v) : RegularLevel q w (A + B) v := by
  intro i hi
  rw [sLevel_add, sLevel_add, hA i hi, hB i hi]

theorem Lv_zero_of_gt_indReach (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {t : ℤ}
    (ht : (indReach M : ℤ) < t) (y : ℤ) : Lv p M t y = 0 := by
  by_cases hpt : (p : ℤ) ≤ t
  · exact Lv_zero_of_ge hp M hpt y
  · have h0 : 0 ≤ t := by have := Nat.zero_le (indReach M); omega
    obtain ⟨t', rfl⟩ : ∃ t' : ℕ, t = (t' : ℤ) := ⟨t.toNat, by omega⟩
    have hlt : indReach M < t' := by exact_mod_cast ht
    have hle : t' ≤ p - 1 := by omega
    classical
    have hn := Nat.findGreatest_is_greatest hlt hle
    unfold Lv sZ
    by_contra hne
    exact hn ⟨_, hne⟩

theorem indReach_le_indU (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : M ∈ fourOps S₁ S₂ S₃ S₄) :
    indReach M ≤ indU S₁ S₂ S₃ S₄ := by
  unfold indU
  generalize fourOps S₁ S₂ S₃ S₄ = l at hM
  induction l with
  | nil => simp at hM
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons] at hM ⊢
    rcases hM with rfl | hM
    · exact le_max_left _ _
    · exact le_trans (ih hM) (le_max_right _ _)

theorem Lv_zero_of_indU (hp : 0 < p) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : M ∈ fourOps S₁ S₂ S₃ S₄) {t : ℤ}
    (ht : (indU S₁ S₂ S₃ S₄ : ℤ) < t) (y : ℤ) : Lv p M t y = 0 :=
  Lv_zero_of_gt_indReach hp M (lt_of_le_of_lt (by exact_mod_cast indReach_le_indU S₁ S₂ S₃ S₄ hM) ht) y

end SkewRestorationClock.Domino
