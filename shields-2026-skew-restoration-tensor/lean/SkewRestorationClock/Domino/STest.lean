/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/STest.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.STestMotion
import SkewRestorationClock.Domino.LiftHorizonS4

/-!
# The `S` test of `lem:joint-transfer`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, the proof): "For `S` average `eq:ordered-motion` for `C - C̃` and `C̃' - C'`.
They represent the same `Z` through the measured degrees.  The first members average to `S + Z/2`,
the second to `S - Z/2`, and the quadratic red terms cancel."

With `Ŝ = C + C' = 2S`, for one variation `D` of `f = W⁻¹ z^ℓ`:

`2 D(Z_{m-j}(j)) = Σ_s 𝒮(Z, Ŝ; s, h + T - s; ℓ, j)`, `𝒮 = sixTerm p Z Ŝ Ŝ Ŝ`,

the six-term expression of the averaged identity
`∂Z + λZ = M_{Ze}S + M_{Se}Z + Z M_{Se} - S M_{Ze} - Z M_e S - S M_e Z`.

* `Qf`: the quadratic red terms, `Qf a b = - Qf b a`.
* `sixTerm_pair`: the pointwise identity `sixTerm(C, C̃, C') + sixTerm(C̃', C', C̃) = 𝒮 + Qf`.
* `sTest_equation`: the averaged reading in a `ShiftContext`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The quadratic red terms of the sum of the two ordered-motion identities. -/
noncomputable def Qf (p : ℕ) (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (a b ℓ j : ℤ) :
    LambdaField :=
  Lv p Z a ℓ * Lv p Z b j - Lv p Z b ℓ * Lv p Z a j - Lv p Z a (j + ℓ - b) * Lv p Z b ℓ +
    Lv p Z a ℓ * Lv p Z b (j + ℓ - a) - Lv p Z a (j + ℓ - b) * Lv p Z b j +
    Lv p Z b (j + ℓ - a) * Lv p Z a j

theorem Qf_swap (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (a b ℓ j : ℤ) :
    Qf p Z b a ℓ j = - Qf p Z a b ℓ j := by
  unfold Qf; ring

theorem sixTerm_pair {Z Z' C C' C₃ C₄ S : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (s t ℓ j : ℤ)
    (hZ : ∀ y, Lv p Z' s y = Lv p Z s y)
    (h3 : ∀ y, Lv p C₃ t y = Lv p C t y - Lv p Z t y)
    (h4 : ∀ y, Lv p C₄ t y = Lv p C' t y + Lv p Z t y)
    (hS : ∀ y, Lv p S t y = Lv p C t y + Lv p C' t y) :
    sixTerm p Z C C₃ C' s t ℓ j + sixTerm p Z' C₄ C' C₃ s t ℓ j =
      sixTerm p Z S S S s t ℓ j + Qf p Z s t ℓ j := by
  unfold sixTerm Qf
  simp only [hZ, h3, h4, hS]
  ring

/-- **The quadratic red terms cancel**: the sum over the reaches is antisymmetric under
`s ↦ h + T - s`. -/
theorem sum_Qf_zero (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {h : ℕ} {T lo : ℤ} (ℓ j : ℤ)
    (hZ0 : ∀ t : ℤ, (h : ℤ) < t → ∀ y, Lv p Z t y = 0) (hlo : lo ≤ T) :
    ∑ s ∈ Finset.Icc lo (h : ℤ), Qf p Z s ((h : ℤ) + T - s) ℓ j = 0 := by
  have hsub : Finset.Icc T (h : ℤ) ⊆ Finset.Icc lo (h : ℤ) := Finset.Icc_subset_Icc hlo le_rfl
  rw [← Finset.sum_subset hsub (fun s hs hn => ?_)]
  · refine Finset.sum_involution (fun s _ => (h : ℤ) + T - s) (fun s _ => ?_) (fun s _ hne => ?_)
      (fun s hs => ?_) (fun s _ => by simp)
    · rw [show (h : ℤ) + T - ((h : ℤ) + T - s) = s by ring, Qf_swap Z s, add_neg_cancel]
    · intro hfix
      apply hne
      rw [hfix]
      have h1 := Qf_swap Z s s ℓ j
      have h2 : (2 : LambdaField) * Qf p Z s s ℓ j = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · simp only [Finset.mem_Icc] at hs ⊢
      omega
  · simp only [Finset.mem_Icc] at hs hn
    have : (h : ℤ) < (h : ℤ) + T - s := by omega
    unfold Qf
    simp [hZ0 _ this]

/-- **The `S` test equation** (`lem:joint-transfer`): for one variation `D` of `f = W⁻¹ z^ℓ`, at the
entry of input `j` and output `m` of the red level `Z_{m - j}`, `m + h + T = j + ℓ`,
`2 D (Z_{m-j}(j)) = Σ_s sixTerm Z Ŝ Ŝ Ŝ` with `Ŝ = C + C'`.  The reaches `T ≥ -p` and the bound
`U ≤ T + h + p + w + 1` on the greatest individual reach keep every red level used at the signed
degrees `≤ p + w + 1`. -/
theorem sTest_equation (hThm : ThmPitch) {p r w q h b : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄)
    {ℓ j m : ℕ} {T : ℤ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ < p) (hj : j < p)
    (hm : (m : ℤ) + h + T = j + ℓ) (hmj : (m : ℤ) - j ≤ (p : ℤ) + w + 1)
    (hTp : -(p : ℤ) ≤ T) (hUT : (indU S₁ S₂ S₃ S₄ : ℤ) ≤ T + h + ((p : ℤ) + w + 1))
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ)) :
    2 * D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂)
          (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) s
          ((h : ℤ) + T - s) ℓ j := by
  have hsh := ctx.setting
  have hp : 0 < p := by have := hsh.hp; omega
  have hw := hsh.hw
  have hhp : h < p := by rw [hsh.hh]; exact greatestReach_lt hp _
  obtain ⟨-, hPS, -, hcs⟩ := liftHorizonS_basic hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  set Z := redMat S₁ S₂ S₃ with hZ
  set N : ℤ := (p : ℤ) + w + 1 with hN
  have hZ0 : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel Z v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := h) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← hsh.hh]; exact ha) ha'
  have hZsub : ∀ v c, sLevel Z v c = sLevel (indOp S₁ S₁ S₂) v c - sLevel (indOp S₃ S₁ S₂) v c := by
    intro v c; rw [hZ, redMat_eq, sLevel_sub]
  have hcsub : ∀ v c, sLevel (compSum S₁ S₂ S₃ S₄) v c =
      sLevel (indOp S₁ S₁ S₂) v c + sLevel (indOp S₂ S₁ S₂) v c - sLevel (indOp S₃ S₁ S₂) v c -
        sLevel (indOp S₄ S₁ S₂) v c := by
    intro v c; unfold compSum; rw [sLevel_sub, sLevel_sub, sLevel_add]
  have hZ'eq : ∀ v : ℤ, v ≤ N → ∀ c, sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) v c = sLevel Z v c := by
    intro v hv c
    have := hcs v c hv
    rw [hcsub] at this
    rw [sLevel_sub, hZsub]
    linear_combination -this
  have hZ'0 : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) v y = 0 :=
    fun v hv y => by rw [hZ'eq v (by omega)]; exact hZ0 v hv y
  have hA := ordered_reading_A hp S₁ S₂ S₃ (h := h) (T := T) hℓ1 hℓ hj hm (by omega) (by omega)
    hZ0 D hD
  have hB := ordered_reading_B hp hw S₁ S₂ S₃ S₄ hPS (h := h) (T := T) hℓ hj hm hmj (by omega)
    hZ'0 D hD
  have hL : D (sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) ((m : ℤ) - j) j) =
      D (sLevel Z ((m : ℤ) - j) j) := by rw [hZ'eq _ hmj]
  rw [hL] at hB
  -- the reaches above `U`
  have hvan : ∀ t : ℤ, (indU S₁ S₂ S₃ S₄ : ℤ) < t → ∀ y,
      Lv p (indOp S₁ S₁ S₂) t y = 0 ∧ Lv p (indOp S₂ S₁ S₂) t y = 0 ∧
        Lv p (indOp S₃ S₁ S₂) t y = 0 ∧ Lv p (indOp S₄ S₁ S₂) t y = 0 := by
    intro t ht y
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact Lv_zero_of_indU hp S₁ S₂ S₃ S₄ (by simp [fourOps]) ht y
  have hpt : ∀ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
      sixTerm p Z (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂) s ((h : ℤ) + T - s) ℓ j +
        sixTerm p (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) (indOp S₄ S₁ S₂) (indOp S₂ S₁ S₂)
          (indOp S₃ S₁ S₂) s ((h : ℤ) + T - s) ℓ j =
      sixTerm p Z (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂)
        (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) s ((h : ℤ) + T - s) ℓ j +
        Qf p Z s ((h : ℤ) + T - s) ℓ j := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    by_cases hlow : s < -N
    · have hv := hvan ((h : ℤ) + T - s) (by omega)
      have v1 := fun y => (hv y).1
      have v2 := fun y => (hv y).2.1
      have v3 := fun y => (hv y).2.2.1
      have v4 := fun y => (hv y).2.2.2
      have vZ : ∀ y, Lv p Z ((h : ℤ) + T - s) y = 0 := fun y => by
        show Lv p (redMat S₁ S₂ S₃) _ y = 0
        rw [redMat_eq, Lv_sub, v1 y, v3 y, sub_zero]
      have vS : ∀ y, Lv p (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) ((h : ℤ) + T - s) y = 0 := fun y => by
        rw [Lv_add, v1 y, v2 y, add_zero]
      simp [sixTerm, Qf, v1, v2, v3, v4, vZ, vS]
    · have hs' : -N ≤ s := not_lt.mp hlow
      refine sixTerm_pair s _ ℓ j ?_ ?_ ?_ ?_
      · intro y
        unfold Lv sZ
        exact hZ'eq (-s) (by omega) _
      · intro y
        unfold Lv sZ
        rw [hZsub]
        ring
      · intro y
        unfold Lv sZ
        have := hZ'eq (-((h : ℤ) + T - s)) (by omega) ((y % (p : ℤ)).toNat)
        rw [sLevel_sub] at this
        linear_combination this
      · intro y
        exact Lv_add _ _ _ _
  have hZvan : ∀ t : ℤ, (h : ℤ) < t → ∀ y, Lv p Z t y = 0 := fun t ht y => by
    unfold Lv sZ; exact hZ0 (-t) (by omega) _
  have hQ0 := sum_Qf_zero Z (h := h) (T := T) (lo := -((m : ℤ) + p)) ℓ j hZvan (by omega)
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linear_combination hA + hB + hsum + hQ0

/-- The sum `Ŝ = C + C' = 2S` of the two source readings in the common gauge. -/
noncomputable def sSum {p : ℕ} (S₁ S₂ : AnyStrip LambdaField p jtSeries) :
    Matrix (Fin p) (Fin p) LambdaField⟦X⟧ :=
  indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂

theorem Lv_skew_of {p w : ℕ} {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {N : ℤ}
    (hp : 0 < p) (hsk : LevelSkewTo N p w P) {t y y' : ℤ} (ht : -t ≤ N)
    (hc : y + y' ≡ (w : ℤ) + t [ZMOD p]) : Lv p P t y = - Lv p P t y' := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  unfold Lv sZ
  apply hsk (-t) _ _ ht
  have e1 : (((y % (p : ℤ)).toNat : ℕ) : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have e2 : (((y' % (p : ℤ)).toNat : ℕ) : ℤ) = y' % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  rw [e1, e2]
  have := ((Int.mod_modEq y p).add (Int.mod_modEq y' p)).trans hc
  simpa using this

theorem Lv_symm_of {p w : ℕ} {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {N : ℤ}
    (hp : 0 < p) (hsy : LevelSymmTo N p w P) {t y y' : ℤ} (ht : -t ≤ N)
    (hc : y + y' ≡ (w : ℤ) + t [ZMOD p]) : Lv p P t y = Lv p P t y' := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  unfold Lv sZ
  apply hsy (-t) _ _ ht
  have e1 : (((y % (p : ℤ)).toNat : ℕ) : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have e2 : (((y' % (p : ℤ)).toNat : ℕ) : ℤ) = y' % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  rw [e1, e2]
  have := ((Int.mod_modEq y p).add (Int.mod_modEq y' p)).trans hc
  simpa using this

/-- **`eq:midpoint`**: the `S` test in the form of the paper.  With `k = w - m` (the partner of the
output `m = i + j - h - T`) and `t = h + T - s`,

`2 D (Z_{m-j}(j)) = Σ_s { Z_s(i) (Ŝ_t(j) - Ŝ_t(k)) + Z_s(j) (Ŝ_t(i) - Ŝ_t(k))
  - Z_s(k) (Ŝ_t(i) - Ŝ_t(j)) }`, `Ŝ = C + C'`, `i = ℓ` the pulse. -/
theorem sTest_midpoint (hThm : ThmPitch) {p r w q h b : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄)
    {ℓ j m : ℕ} {T : ℤ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ < p) (hj : j < p)
    (hm : (m : ℤ) + h + T = j + ℓ) (hmj : (m : ℤ) - j ≤ (p : ℤ) + w + 1)
    (hTp : -(p : ℤ) ≤ T) (hUT : (indU S₁ S₂ S₃ S₄ : ℤ) ≤ T + h + ((p : ℤ) + w + 1))
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ)) :
    2 * D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        (Lv p (redMat S₁ S₂ S₃) s ℓ *
            (Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) j - Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) ((w : ℤ) - m)) +
          Lv p (redMat S₁ S₂ S₃) s j *
            (Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) ℓ - Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) ((w : ℤ) - m)) -
          Lv p (redMat S₁ S₂ S₃) s ((w : ℤ) - m) *
            (Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) ℓ - Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) j)) := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hmain := sTest_equation hThm ctx hℓ1 hℓ hj hm hmj hTp hUT D hD
  rw [hmain]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_Icc] at hs
  simp only [sSum]
  have hsk := (levelSkewHorizon_ofW hThm lastHeadGeometryS p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx).1
  have hsy := levelSymmHorizon_of hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  by_cases hlow : s < -((p : ℤ) + w + 1)
  · have hv : ∀ y, Lv p (indOp S₁ S₁ S₂) ((h : ℤ) + T - s) y = 0 ∧
        Lv p (indOp S₂ S₁ S₂) ((h : ℤ) + T - s) y = 0 := fun y =>
      ⟨Lv_zero_of_indU hp S₁ S₂ S₃ S₄ (by simp [fourOps]) (by omega) y,
        Lv_zero_of_indU hp S₁ S₂ S₃ S₄ (by simp [fourOps]) (by omega) y⟩
    have vS : ∀ y, Lv p (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) ((h : ℤ) + T - s) y = 0 := fun y => by
      rw [Lv_add, (hv y).1, (hv y).2, add_zero]
    simp [sixTerm, vS]
  · have hs' : -((p : ℤ) + w + 1) ≤ s := not_lt.mp hlow
    have hz : Lv p (redMat S₁ S₂ S₃) s ((j : ℤ) + ℓ - ((h : ℤ) + T - s)) =
        - Lv p (redMat S₁ S₂ S₃) s ((w : ℤ) - m) := by
      apply Lv_skew_of hp hsk (by omega)
      have : (j : ℤ) + ℓ - ((h : ℤ) + T - s) + ((w : ℤ) - m) = w + s := by omega
      rw [this]
    have hy : Lv p (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) ((h : ℤ) + T - s) ((j : ℤ) + ℓ - s) =
        Lv p (indOp S₁ S₁ S₂ + indOp S₂ S₁ S₂) ((h : ℤ) + T - s) ((w : ℤ) - m) := by
      apply Lv_symm_of hp hsy (by omega)
      have : (j : ℤ) + ℓ - s + ((w : ℤ) - m) = w + ((h : ℤ) + T - s) := by omega
      rw [this]
    unfold sixTerm
    rw [hz, hy]
    ring

end SkewRestorationClock.Domino
