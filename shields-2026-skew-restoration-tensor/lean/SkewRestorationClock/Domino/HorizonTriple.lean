/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HorizonTriple.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.MixedHead
import SkewRestorationClock.Domino.HorizonMotion
import SkewRestorationClock.Domino.HorizonChi

/-!
# `lem:lift-horizon`, the triple identity: the mixed identity on the horizon

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): "Differentiate to obtain the mixed identity on that horizon.  The
error ideal `z^{2p+w+1}` is preserved by multiplication by nonnegative series and by all these
projections, by the same after-cut."

* `cycApply_L_preserves`: a matrix over `K⟦t⟧` whose `t = 0` entries `L(j, i)` vanish for
  `j ≤ w < i` maps the ideal `(z^{2p+w+1})` into itself.
* `cycProj_preserves`: so does the projection `P = M_{1/û} L M_{𝓗 û}` of a strip with a cut after
  `w`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem cycApply_L_preserves (hp : 0 < p) {w : ℕ} (hw : w < p)
    (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (hcut : ∀ j i : Fin p, (j : ℕ) ≤ w → w < (i : ℕ) → constantCoeff (L j i) = 0)
    {z : LambdaField⟦X⟧} (hz : z ∈ IM LambdaField (2 * p + w + 1)) :
    cycApply L z ∈ IM LambdaField (2 * p + w + 1) := by
  rw [mem_IM] at hz ⊢
  intro n hn
  have hnp : n = (n / p) * p + ((⟨n % p, Nat.mod_lt _ hp⟩ : Fin p) : ℕ) := by
    simp only; rw [mul_comm]; exact (Nat.div_add_mod n p).symm
  have ha : n / p ≤ 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred hp]; omega
  rw [hnp, coeff_cycApply]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  simp only [phaseVec, coeff_phase]
  by_cases hbi : x.2 * p + (i : ℕ) < 2 * p + w + 1
  · rw [hz _ hbi, mul_zero]
  · -- the exceptional case: level 2 of the input, phase beyond `w`
    have hb2 : x.2 = 2 := by
      by_contra hne
      have : x.2 ≤ 1 := by omega
      have h1 : x.2 * p ≤ 1 * p := Nat.mul_le_mul_right p this
      have := i.2
      omega
    have hx1 : x.1 = 0 := by omega
    have hiw : w < (i : ℕ) := by
      rw [hb2] at hbi; omega
    have hjw : n % p ≤ w := by
      have h3 : n / p = 2 := by omega
      have h4 := Nat.div_add_mod n p
      rw [h3] at h4
      nlinarith [h4]
    have := hcut ⟨n % p, Nat.mod_lt _ hp⟩ i hjw hiw
    rw [hx1, coeff_zero_eq_constantCoeff_apply, this, zero_mul]

theorem cycProj_preserves (hp : 0 < p) {w : ℕ} (hw : w < p)
    (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (H û : LambdaField⟦X⟧)
    (hcut : ∀ j i : Fin p, (j : ℕ) ≤ w → w < (i : ℕ) → constantCoeff (L j i) = 0)
    {z : LambdaField⟦X⟧} (hz : z ∈ IM LambdaField (2 * p + w + 1)) :
    cycApply (cycProj L H û) z ∈ IM LambdaField (2 * p + w + 1) := by
  unfold cycProj
  rw [cycApply_mulMat, cycApply_mulMat, cycApply_phaseMat hp, cycApply_phaseMat hp]
  have h1 : (H * û) * z ∈ IM LambdaField (2 * p + w + 1) := Ideal.mul_mem_left _ _ hz
  have h2 := cycApply_L_preserves hp hw L hcut h1
  exact Ideal.mul_mem_left _ _ h2

/-- The strip projection of a strip with head data preserves the ideal `(z^{2p+w+1})`. -/
theorem strip_cycHom_preserves (hp : 0 < p) {w : ℕ} (hw : w < p)
    (S : AnyStrip LambdaField p jtSeries) (h : HeadData w S) :
    ∀ x ∈ IM LambdaField (2 * p + w + 1),
      cycHom (cycProj S.L jtSeries S.û) x ∈ IM LambdaField (2 * p + w + 1) := fun x hx =>
  cycProj_preserves hp hw S.L jtSeries S.û
    (fun j i hj hi => strip_cut_zero S h hj hi) hx

/-- **The mixed identity on the horizon, for `D = P₁ - P₃`, `B = P₁ - P₄`.** -/
theorem mixed_horizon {r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p)
    (hPS : HorizonPeriodSum) (hMo : HorizonMotion)
    (h₁ : HeadData w S₁) (h₂ : HeadData w S₂) (h₃ : HeadData w S₃) (h₄ : HeadData w S₄)
    (X' Y' : LambdaField⟦X⟧) {n : ℕ} (hn : n ≤ 2 * p + w) :
    coeff n (mixErrA (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û)
      (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) X' Y') = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have p1 := strip_cycHom_preserves hp hw S₁ h₁
  have p2 := strip_cycHom_preserves hp hw S₂ h₂
  have p3 := strip_cycHom_preserves hp hw S₃ h₃
  have p4 := strip_cycHom_preserves hp hw S₄ h₄
  refine mixed_modM hp _ _ _ _ p1 p2 p3 p4 ?_ ?_ X' Y' (by omega : n < 2 * p + w + 1)
  · -- the common sum on every input
    intro z m hm
    set N := 2 * p + w + 1 with hN
    set Δ := (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
      (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û) with hΔ
    have hmono : ∀ k : ℕ, ∀ c : LambdaField, coeff m (cycApply Δ (C c * X ^ k)) = 0 := by
      intro k c
      have := hPS p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx k m (by omega)
      rw [cycApply_C_mul, coeff_C_mul]
      have e : Δ = cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
          cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û := by rw [hΔ]; abel
      rw [e, this, mul_zero]
    have hpoly : coeff m (cycApply Δ (∑ k ∈ Finset.range N, C (coeff k z) * X ^ k)) = 0 := by
      have hh : cycApply Δ (∑ k ∈ Finset.range N, C (coeff k z) * X ^ k) =
          ∑ k ∈ Finset.range N, cycApply Δ (C (coeff k z) * X ^ k) :=
        map_sum (cycHom Δ) _ _
      rw [hh, map_sum]
      exact Finset.sum_eq_zero fun k _ => hmono k _
    have hdec : ∃ g : LambdaField⟦X⟧, z = (∑ k ∈ Finset.range N, C (coeff k z) * X ^ k) +
        X ^ N * g := by
      have : (X : LambdaField⟦X⟧) ^ N ∣ z - ∑ k ∈ Finset.range N, C (coeff k z) * X ^ k := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro n hn
        rw [map_sub, map_sum]
        simp only [coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hn'; exfalso; exact hn' (Finset.mem_range.mpr hn)
      obtain ⟨g, hg⟩ := this
      exact ⟨g, by rw [← hg]; ring⟩
    obtain ⟨g, hg⟩ := hdec
    have hmem : (X : LambdaField⟦X⟧) ^ N * g ∈ IM LambdaField N :=
      Ideal.mem_span_singleton.mpr ⟨g, rfl⟩
    have htail : cycApply Δ ((X : LambdaField⟦X⟧) ^ N * g) ∈ IM LambdaField N := by
      rw [hΔ, cycApply_sub, cycApply_add, cycApply_add]
      exact Ideal.sub_mem _ (Ideal.add_mem _ (p1 _ hmem) (p2 _ hmem))
        (Ideal.add_mem _ (p3 _ hmem) (p4 _ hmem))
    rw [hg, cycApply_arg_add, map_add, hpoly, zero_add]
    exact (mem_IM.mp htail) m hm
  · intro f y m hm
    exact hMo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx f y m (by omega)

theorem mixErrA_mul_phaseMat (hp : 0 < p) (D B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (g x y : LambdaField⟦X⟧) :
    mixErrA (D * phaseMat p g) (B * phaseMat p g) x y = mixErrA D B (g * x) (g * y) := by
  unfold mixErrA
  simp only [cycApply_mulMat, cycApply_phaseMat hp]
  have e1 : g * (x * cycApply B (g * y) + y * cycApply B (g * x)) =
      g * x * cycApply B (g * y) + g * y * cycApply B (g * x) := by ring
  have e2 : g * (x * cycApply D (g * y) + y * cycApply D (g * x)) =
      g * x * cycApply D (g * y) + g * y * cycApply D (g * x) := by ring
  rw [e1, e2]

/-- **The mixed identity on the horizon for `Z` and `B₀`.** -/
theorem mixed_horizon_redblue {r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p)
    (hPS : HorizonPeriodSum) (hMo : HorizonMotion)
    (h₁ : HeadData w S₁) (h₂ : HeadData w S₂) (h₃ : HeadData w S₃) (h₄ : HeadData w S₄)
    (X' Y' : LambdaField⟦X⟧) {n : ℕ} (hn : n ≤ 2 * p + w) :
    coeff n (mixErrA (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) X' Y') = 0 := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  unfold redMat blueMat
  rw [mixErrA_mul_phaseMat hp]
  exact mixed_horizon ctx hw hPS hMo h₁ h₂ h₃ h₄ _ _ hn

end SkewRestorationClock.Domino
