/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CeilReach.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CeilTop
import SkewRestorationClock.Ribbon.CompInv

/-!
# The extreme corner of the greatest individual reach

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`): "Thus a greatest corner has simultaneous ends by the missing-end zeros.  It is an
extreme of an actual weak component: the outside cuts bound the reach, and the lower unit gauges
preserve its reciprocal monic."

The individual matrices are `indOp S = M_{1/û} L M_{𝓗 û} M_{1/W}`.  At `t = 0` the two gauges are
lower triangular Toeplitz matrices (`toep`) with nonzero diagonal, so a level of reach `a` of
`indOp S` is the entry `(i - a, i)` of `A L₀ B`, `L₀ = constM S.L` the `t = 0` padded inverse of
the neutral square.

* `gauge_zero_above`, `gauge_extreme`: if `L₀` has no entry of reach above `R`, neither has
  `A L₀ B`, and at reach exactly `R` the entry is `A_{xx} (L₀)_{xy} B_{yy}`.
* `L0_reach_le`: for each of the four strips, `L₀` has no nonzero entry of reach above `U`.
* `top_corner`: when `U > 0`, some strip `S` has `(L₀)_{a b} ≠ 0` with `b = a + U`; this is the
  greatest corner.  `top_corner_simultaneous` adds `b ≡ w`, `a ≡ 0 (mod q)` when `U ≥ q`.
* `strip_headData`, `L0_cut_zero`: the neutral lists of each of the four strips have a cut after
  `w`, so `(L₀)_{x y} = 0` for `x ≤ w < y`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

section Generic

variable {K : Type*} [Field K] {n : ℕ}

/-- If `L` has no entry of reach above `R`, neither has `A L B` for lower triangular `A`, `B`. -/
theorem gauge_zero_above (A L B : Matrix (Fin n) (Fin n) K) (hA : IsLower A) (hB : IsLower B)
    {R : ℕ} (hL : ∀ x y : Fin n, (x : ℕ) + R < y → L x y = 0) (x y : Fin n)
    (hxy : (x : ℕ) + R < y) : (A * L * B) x y = 0 := by
  by_contra h
  obtain ⟨x', y', hx', hy', hne⟩ := SkewRestorationClock.Ribbon.proj_entry_exists A L B hA hB x y h
  refine hne (hL x' y' ?_)
  have h1 := Fin.le_def.mp hx'
  have h2 := Fin.le_def.mp hy'
  omega

/-- At reach exactly `R`, the lower triangular gauges contribute their diagonal. -/
theorem gauge_extreme (A L B : Matrix (Fin n) (Fin n) K) (hA : IsLower A) (hB : IsLower B)
    {R : ℕ} (hL : ∀ x y : Fin n, (x : ℕ) + R < y → L x y = 0) (x y : Fin n)
    (hxy : (x : ℕ) + R = y) : (A * L * B) x y = A x x * L x y * B y y := by
  refine SkewRestorationClock.Ribbon.proj_entry_extreme A L B hA hB x y ?_
  intro x' y' hx hy hne
  have h1 := Fin.le_def.mp hx
  have h2 := Fin.le_def.mp hy
  have h3 : ¬ ((x' : ℕ) + R < y') := fun h => hne (hL x' y' h)
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

end Generic

variable {p : ℕ}

/-- A nonzero signed level of reach `a` gives a nonzero entry `(i - a, i)` of the `t = 0` matrix. -/
theorem sLevel_ne_zero_entry (hp : 0 < p) {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {a n : ℕ}
    (hn : sLevel M (-(a : ℤ)) n ≠ 0) :
    ∃ (i : ℕ) (hai : a ≤ i) (hip : i < p),
      constM M ⟨i - a, by omega⟩ ⟨i, hip⟩ ≠ 0 ∧ sLevel M (-(a : ℤ)) i ≠ 0 := by
  have hmod : sLevel M (-(a : ℤ)) n = sLevel M (-(a : ℤ)) (n % p) := by
    unfold sLevel; rw [Nat.mod_mod]
  have hip : n % p < p := Nat.mod_lt _ hp
  have hai : a ≤ n % p := by
    by_contra h
    exact hn (by rw [hmod]; exact sLevel_zero_of_neg M hip (by omega))
  refine ⟨n % p, hai, hip, ?_, by rwa [← hmod]⟩
  have := sLevel_neg M hai hip
  rw [hmod, this] at hn
  exact hn

/-- The `t = 0` matrix of an individual operator is the Toeplitz gauges around the `t = 0` inverse. -/
theorem constM_indOp (S S₁ S₂ : AnyStrip LambdaField p jtSeries) :
    constM (indOp S S₁ S₂) =
      toep p (S.û)⁻¹ * constM S.L *
        (toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹) := by
  unfold indOp cycProj toep
  rw [constM_mul, constM_mul, constM_mul]
  exact Matrix.mul_assoc _ _ _

theorem isLower_toep (g : LambdaField⟦X⟧) : IsLower (toep p g) :=
  isLower_constM_phaseMat g

theorem toep_diag (g : LambdaField⟦X⟧) (i : Fin p) : toep p g i i = constantCoeff g :=
  constM_phaseMat_diag g i

theorem normW_const_ne (hp : 0 < p) (S₁ S₂ : AnyStrip LambdaField p jtSeries) :
    constantCoeff (normW S₁ S₂) ≠ 0 := by
  unfold normW
  rw [map_mul, map_mul, constantCoeff_jtSeries, one_mul]
  exact mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp)

/-- The product of the two diagonal gauge factors of `constM (indOp S)` is nonzero. -/
theorem gauge_diag_ne (hp : 0 < p) (S S₁ S₂ : AnyStrip LambdaField p jtSeries) (x y : Fin p) :
    toep p (S.û)⁻¹ x x * (toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹) y y ≠ 0 := by
  rw [mul_diag_lower (isLower_toep _) (isLower_toep _), toep_diag, toep_diag, toep_diag,
    PowerSeries.constantCoeff_inv, map_mul, constantCoeff_jtSeries, one_mul,
    PowerSeries.constantCoeff_inv]
  have h1 := S.û_const_ne hp
  have h2 := normW_const_ne hp S₁ S₂
  simp [h1, h2]

/-- `M ∈ fourOps` is the individual operator of one of the four strips. -/
theorem mem_fourOps_iff {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} :
    M ∈ fourOps S₁ S₂ S₃ S₄ ↔ M = indOp S₁ S₁ S₂ ∨ M = indOp S₃ S₁ S₂ ∨ M = indOp S₄ S₁ S₂ ∨
      M = indOp S₂ S₁ S₂ := by
  simp [fourOps]

/-- **No entry of the `t = 0` inverse of a strip has reach above `U`.** -/
theorem L0_reach_le (hp : 0 < p) (S₁ S₂ S₃ S₄ S : AnyStrip LambdaField p jtSeries)
    (hS : indOp S S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄) (x y : Fin p)
    (hxy : (x : ℕ) + indU S₁ S₂ S₃ S₄ < y) : constM S.L x y = 0 := by
  classical
  by_contra hne
  set F : Finset (Fin p × Fin p) := Finset.univ.filter
    (fun xy => (xy.1 : ℕ) + indU S₁ S₂ S₃ S₄ < xy.2 ∧ constM S.L xy.1 xy.2 ≠ 0) with hF
  have hmem : (x, y) ∈ F := by simp [hF, hxy, hne]
  obtain ⟨⟨x0, y0⟩, hx0F, hmax⟩ := Finset.exists_max_image F
    (fun xy : Fin p × Fin p => (xy.2 : ℕ) - xy.1) ⟨(x, y), hmem⟩
  simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hx0F
  obtain ⟨hx0lt, hx0ne⟩ := hx0F
  set R : ℕ := (y0 : ℕ) - x0 with hR
  have hRL : ∀ x' y' : Fin p, (x' : ℕ) + R < y' → constM S.L x' y' = 0 := by
    intro x' y' h'
    by_contra hne'
    have hm' : (x', y') ∈ F := by
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hne'⟩
    have := hmax (x', y') hm'
    simp only at this
    omega
  have hxyR : (x0 : ℕ) + R = y0 := by omega
  have hext := gauge_extreme _ _ _ (isLower_toep (S.û)⁻¹)
    (isLower_mul (isLower_toep (jtSeries * S.û)) (isLower_toep (normW S₁ S₂)⁻¹)) hRL x0 y0 hxyR
  have hprod : constM (indOp S S₁ S₂) x0 y0 ≠ 0 := by
    rw [constM_indOp, hext]
    exact mul_ne_zero (mul_ne_zero (by
      rw [toep_diag, PowerSeries.constantCoeff_inv]
      exact inv_ne_zero (S.û_const_ne hp)) hx0ne) (by
      have := gauge_diag_ne hp S S₁ S₂ x0 y0
      exact right_ne_zero_of_mul this)
  have hyR : R ≤ (y0 : ℕ) := by omega
  have hlev := sLevel_neg (indOp S S₁ S₂) hyR y0.2
  have hx0eq : (⟨(y0 : ℕ) - R, by omega⟩ : Fin p) = x0 :=
    Fin.ext (by show (y0 : ℕ) - R = (x0 : ℕ); omega)
  have hne2 : sLevel (indOp S S₁ S₂) (-(R : ℤ)) y0 ≠ 0 := by
    rw [hlev, hx0eq]; exact hprod
  have hle : R ≤ indReach (indOp S S₁ S₂) := by
    unfold indReach
    exact Nat.le_findGreatest (by have := y0.2; omega) ⟨y0, hne2⟩
  have := indReach_le_indU S₁ S₂ S₃ S₄ hS
  omega

/-- **The greatest corner**: when `U > 0` some strip `S` has `(L₀)_{a b} ≠ 0` at reach exactly
`U`; further `b ≡ w` and `a ≡ 0 (mod q)` when `U ≥ q`. -/
theorem top_corner (hO : OrderedStep) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (hU : 0 < indU S₁ S₂ S₃ S₄) :
    ∃ S : AnyStrip LambdaField p jtSeries, (S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) ∧
      indOp S S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ ∧
      ∃ a c : Fin p, (a : ℕ) + indU S₁ S₂ S₃ S₄ = c ∧ constM S.L a c ≠ 0 ∧
        (q ≤ indU S₁ S₂ S₃ S₄ →
          (c : ℤ) ≡ w [ZMOD q] ∧ (c : ℤ) ≡ (indU S₁ S₂ S₃ S₄ : ℤ) [ZMOD q]) := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  obtain ⟨M, hM, n, hn⟩ := exists_top_entry S₁ S₂ S₃ S₄ hU
  obtain ⟨i, hai, hip, hent, hlev⟩ := sLevel_ne_zero_entry hp hn
  have hM' := hM
  rw [mem_fourOps_iff] at hM'
  have key : ∀ S : AnyStrip LambdaField p jtSeries, (S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) →
      M = indOp S S₁ S₂ →
      ∃ S : AnyStrip LambdaField p jtSeries, (S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) ∧
      indOp S S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ ∧
      ∃ a c : Fin p, (a : ℕ) + indU S₁ S₂ S₃ S₄ = c ∧ constM S.L a c ≠ 0 ∧
        (q ≤ indU S₁ S₂ S₃ S₄ →
          (c : ℤ) ≡ w [ZMOD q] ∧ (c : ℤ) ≡ (indU S₁ S₂ S₃ S₄ : ℤ) [ZMOD q]) := by
    intro S hSm hMS
    subst hMS
    refine ⟨S, hSm, hM, ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩, ⟨i, hip⟩, by simp; omega, ?_, ?_⟩
    · have hRL := L0_reach_le hp S₁ S₂ S₃ S₄ S hM
      have hext := gauge_extreme _ _ _ (isLower_toep (S.û)⁻¹)
        (isLower_mul (isLower_toep (jtSeries * S.û)) (isLower_toep (normW S₁ S₂)⁻¹)) hRL
        ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩ ⟨i, hip⟩ (by simp; omega)
      have h1 : constM (indOp S S₁ S₂) ⟨i - indU S₁ S₂ S₃ S₄, by omega⟩ ⟨i, hip⟩ ≠ 0 := hent
      rw [constM_indOp, hext] at h1
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    · intro hUq
      exact top_entry_simultaneous hO ctx hUq hM i hlev
  rcases hM' with h | h | h | h
  · exact key S₁ (Or.inl rfl) h
  · exact key S₃ (Or.inr (Or.inr (Or.inl rfl))) h
  · exact key S₄ (Or.inr (Or.inr (Or.inr rfl))) h
  · exact key S₂ (Or.inr (Or.inl rfl)) h

/-- The four strips of a lift context carry the head data with the cut after `w`. -/
theorem strip_headData {r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) :
    HeadData w S₁ ∧ HeadData w S₂ ∧ HeadData w S₃ ∧ HeadData w S₄ := by
  obtain ⟨T₃, T₄, hcan, hor⟩ := ctx.strips
  unfold CanonicalStrips at hcan
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4⟩ := hcan
  have eF : Prof.span PF - 2 * p = w := by rw [ctx.spanF]; omega
  have eH : Prof.span PH - 2 * p = w := by rw [ctx.spanH]; omega
  rw [eF] at h1 h2
  rw [eH] at h3 h4
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, h2, h4, h3⟩

/-- **The cut after `w`**: for a strip with head data, `(L₀)_{x y} = 0` for `x ≤ w < y`. -/
theorem L0_cut_zero {w : ℕ} {S : AnyStrip LambdaField p jtSeries} (hS : HeadData w S)
    {x y : Fin p} (hx : (x : ℕ) ≤ w) (hy : w < (y : ℕ)) : constM S.L x y = 0 := by
  have key : ∃ C I : Finset (Fin p), IsPaddedInverse (phaseMat p jtSeries) S.L C I ∧
      cnt I w = cnt C w := by
    cases S with
    | inp S => exact ⟨S.C, S.I, S.hL, hS.2.2.2⟩
    | out S => exact ⟨S.C, S.I, S.hL, hS.2.2.2⟩
  obtain ⟨C, I, hL, hc⟩ := key
  exact L_cut_zero (SkewRestorationClock.Domino.IsPaddedInverse.constM hL)
    (fun i c hic => isLower_constM_phaseMat jtSeries i c hic) hc hx hy

end SkewRestorationClock.Domino
