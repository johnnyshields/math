/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedScalar3.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedScalar2
import SkewRestorationClock.Domino.OrderedLead4

/-!
# The leading equation of `lem:ordered-step` at `h = 0`, `n = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:ordered-motion` at `ℓ = 0`).  `lead_equation_zero` is `lead_equation` for
the input `ℓ = h + n = 0`, with the scalar term of `eq:period-motion` in the derivative:
`D (Z_{-T}(j)) + κ Z_{-T}(j)` in place of `D (Z_{n-T}(j))`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p q w : ℕ}

theorem lead_equation_zero (hp : 0 < p) (hqp : q ∣ p) (hq : 0 < q)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) {h T n : ℕ} (L : ℤ)
    (hhw : (h : ℤ) ≡ w [ZMOD q])
    (hZ0 : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (redMat S₁ S₂ S₃) v y = 0)
    (hZreg : ∀ v : ℤ, -(h : ℤ) ≤ v → v ≤ L → RegularLevel q w (redMat S₁ S₂ S₃) v)
    (hSkew : LevelSkew p w (redMat S₁ S₂ S₃))
    (hreg : ∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ a, T < a → a < p → RegularLevel q w M (-(a : ℤ)))
    (hU : (indU S₁ S₂ S₃ S₄ : ℤ) ≤ T + h + L) (hL : L ≤ (p : ℤ) - 1)
    (hnL : (n : ℤ) ≤ T + L) (hh0 : h = 0) (hn0 : n = 0) (hh : h ≤ 2 * p) :
    ∃ G : ℤ → LambdaField, (∀ y, G (y + p) = G y) ∧
      (∀ j : ℕ, j < p →
        sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂)
          (h : ℤ) (T : ℤ) ((h + n : ℕ) : ℤ) (j : ℤ) = G j) ∧
      (∀ j : ℤ, ¬ ((j : ZMod q) = w ∧ (T : ZMod q) = w) →
        ¬ ((j : ZMod q) = w ∧ ((j + n - T : ℤ) : ZMod q) = 0) → G (j + q) = G j) := by
  have hℓ0 : ((h + n : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by simp [hh0, hn0]
  have hmemC : indOp S₁ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
  have hmemCt : indOp S₃ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
  have hmemCp : indOp S₂ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hUp := indU_le S₁ S₂ S₃ S₄
  obtain ⟨D, κ, hD⟩ := ordered_reading_zero hp S₁ S₂ S₃ (h := h) (T := T) hh hZ0
  obtain ⟨lo, hlo⟩ : ∃ lo : ℤ, lo = (h : ℤ) + T - indU S₁ S₂ S₃ S₄ := ⟨_, rfl⟩
  have hloL : -L ≤ lo := by omega
  have hhw' : ((h : ℤ) : ZMod q) = (w : ZMod q) := by
    simpa using (zmod_eq_iff (h : ℤ) (w : ℤ)).mpr hhw
  -- terms with reach above `U` vanish
  have hz : ∀ (s j : ℤ), s < lo → sixF S₁ S₂ S₃ h T n s j = 0 := by
    intro s j hs
    have ht : (indU S₁ S₂ S₃ S₄ : ℤ) < (h : ℤ) + T - s := by omega
    have e1 := fun y => Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hmemC ht y
    have e2 := fun y => Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hmemCt ht y
    have e3 := fun y => Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hmemCp ht y
    unfold sixF sixTerm
    simp [e1, e2, e3]
  refine ⟨fun j => (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) + κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) -
    ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s j, ?_, ?_, ?_⟩
  · intro y
    have e1 : (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) (y + p)) + κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) (y + p)) =
        (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) y) + κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) y) := by rw [Lv_period]
    have e2 : ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s (y + p) =
        ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s y := by
      apply Finset.sum_congr rfl
      intro s _
      unfold sixF
      rw [sixTerm_period]
    change (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) (y + p)) + κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) (y + p)) -
        ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s (y + p) =
      (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) y) + κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) y) -
        ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s y
    rw [e1, e2]
  · intro j hj
    by_cases hTj : T ≤ j + n
    swap
    · -- below the diagonal every term vanishes
      have hz0 : ∀ s : ℤ, sixF S₁ S₂ S₃ h T n s j = 0 := fun s => by
        unfold sixF
        exact sixTerm_zero_of_lt hp _ _ _ _ s _ _ _ h T (by ring) (by positivity) (by positivity)
          (by push_cast; omega)
      have hL0 : Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j = 0 := by
        apply Lv_zero_of_lt_nonneg hp _ _ _ (by positivity)
        omega
      have hL : sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂)
          (h : ℤ) (T : ℤ) ((h + n : ℕ) : ℤ) (j : ℤ) = 0 := by
        have := hz0 h
        unfold sixF at this
        rwa [add_sub_cancel_left] at this
      change _ = (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) + κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) -
        ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s j
      rw [hL, hL0, map_zero, mul_zero, add_zero, Finset.sum_eq_zero (fun s _ => hz0 s)]
      ring
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m + T = j + n := ⟨j + n - T, by omega⟩
    have hread := hD j m hj (by omega) (by omega)
    have e : sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j =
        Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j := by
      unfold Lv
      rw [sZ_nat hp]
      congr 1
      omega
    rw [e, ← hℓ0] at hread
    have hsplit := sum_split (fun s => sixF S₁ S₂ S₃ h T n s j) (-((m : ℤ) + p)) lo h
      (by omega) (fun s hs => hz s j hs)
    have hr' : (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) + κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) =
        ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ), sixF S₁ S₂ S₃ h T n s j := hread
    beta_reduce
    rw [hr', hsplit]
    have : sixF S₁ S₂ S₃ h T n h j = sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂)
        (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂) (h : ℤ) (T : ℤ) ((h + n : ℕ) : ℤ) (j : ℤ) := by
      unfold sixF
      rw [add_sub_cancel_left]
    simp only [this]
    ring
  · intro j hG1 hG2
    have hLv : Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) (j + q) =
        Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j := by
      by_cases hT : (h : ℤ) < (T : ℤ) - n
      · have z0 : ∀ y : ℤ, Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) y = 0 := fun y => by
          unfold Lv sZ; exact hZ0 _ (by omega) _
        rw [z0, z0]
      · apply lvReg_zmod hp hqp (hZreg (-((T : ℤ) - n)) (by omega) (by omega))
        rintro ⟨h1, h2⟩
        apply hG2
        refine ⟨h1, ?_⟩
        push_cast at h2 ⊢
        linear_combination h2
    have hDj : (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) (j + q)) +
          κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) (j + q)) =
        (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) +
          κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) := by
      rw [hLv]
    have hsum : ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s (j + q) =
        ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s j := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_Icc] at hs
      have ht1 : (T : ℤ) < (h : ℤ) + T - s := by omega
      have ht2 : (h : ℤ) + T - s < p := by omega
      have hRegM : ∀ M ∈ fourOps S₁ S₂ S₃ S₄, RegularLevel q w M (-((h : ℤ) + T - s)) := by
        intro M hM
        have := hreg M hM ((h : ℤ) + T - s).toNat (by omega) (by omega)
        rwa [show ((((h : ℤ) + T - s).toNat : ℕ) : ℤ) = (h : ℤ) + T - s by omega] at this
      have hZs : RegularLevel q w (redMat S₁ S₂ S₃) (-s) :=
        hZreg (-s) (by omega) (by omega)
      have hVan : ∀ M ∈ fourOps S₁ S₂ S₃ S₄, ((s : ℤ) : ZMod q) = w → ∀ y : ℤ,
          ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = (((h : ℤ) + T - s : ℤ) : ZMod q)) →
            Lv p M ((h : ℤ) + T - s) y = 0 := by
        intro M hM hsw
        have hd : (((h : ℤ) - s : ℤ) : ZMod q) = 0 := by
          rw [Int.cast_sub, hhw', hsw, sub_self]
        have hdv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hd
        have hle : (q : ℤ) ≤ (h : ℤ) - s := Int.le_of_dvd (by omega) hdv
        exact lvVan_zmod hp hqp hq (by omega) (hRegM M hM)
      exact sixTerm_periodic_good (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂)
        (indOp S₂ S₁ S₂) s ((h : ℤ) + T - s) ((h + n : ℕ) : ℤ) j (h : ℤ) (T : ℤ) (by ring) hhw'
        (lvReg_zmod hp hqp hZs) (lvReg_zmod hp hqp (hRegM _ hmemC))
        (lvReg_zmod hp hqp (hRegM _ hmemCt)) (hVan _ hmemC) (hVan _ hmemCt) (hVan _ hmemCp)
        (lv_refl hp hSkew (by omega)) (by simpa using hG1)
        (by
          have e : j + (((h + n : ℕ) : ℤ)) - h - T = j + n - T := by push_cast; ring
          rw [e]; exact hG2)
    change (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) (j + q)) + κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) (j + q)) -
        ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s (j + q) =
      (D (Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) + κ * Lv p (redMat S₁ S₂ S₃) ((T : ℤ) - n) j) -
        ∑ s ∈ Finset.Icc lo ((h : ℤ) - 1), sixF S₁ S₂ S₃ h T n s j
    rw [hDj, hsum]

end SkewRestorationClock.Domino
