/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyComponent.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.CopyCuts

/-!
# `lem:component-copy`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:component-copy`, `eq:copy`).

For the four readings of a lift context, `U = indU` is the greatest individual reach, and a nonzero
entry `(a, c)`, `c = a + U`, of one of them is an individual entry of reach `U`.

* `component_copy`: if `U > h, b`, then `Z^{[h]}(a + n) = Z^{[h]}(n)` for `0 < n < U - h`
  (`eq:copy`), where `Z^{[h]}(m) = Z_{-h}(h + m)`.  It follows from `thm:pitch`.  The hypotheses
  `w < c` and `c + U < p` of the paper are not used by this part (here `c + U < p` reads
  `c < p`).
* `row_ge_of_copy`: if `U > h + x`, `q ∣ a` and `w < a`, then `x ≤ a`.  If the row list meets the
  head then `h + x ≤ w < a`.  Otherwise `a < x` would put `n = x - a` below the least active
  shift, and `eq:copy` would equate `θ_x ≠ 0` with `θ_n = 0`.
* `component_copy_bound`: if the entry is simultaneous modulo `q` (`c ≡ w`, `c ≡ U`), `w < a` and
  `U > h + x` (`ℓ = h + x`), then `U ≤ p + w - 2 x`.  The row of the reflected entry in the turn
  (`TurnTail`) is `a* = p + w - c`, and `a + U + a* = p + w`.
* `ceiling_of_component_copy`: `lem:ceiling` from `thm:pitch`, `OrderedStep` and the level skew of
  `Z`, by `component_copy_bound` in place of the symmetry of the greatest corner.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- **`eq:copy` of `lem:component-copy`** from `thm:pitch`: a nonzero individual entry `(a, a + U)`
of top reach `U > h, b` copies the contrast levels `Z_{-h}(h + a + n) = Z_{-h}(h + n)`,
`0 < n < U - h`. -/
theorem component_copy (hThm : ThmPitch) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (hhU : (h : ℤ) < indU S₁ S₂ S₃ S₄) (hbU : (b : ℤ) < indU S₁ S₂ S₃ S₄)
    {S : AnyStrip LambdaField p jtSeries} (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄)
    {a c : Fin p} (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c) (hne : constM S.L a c ≠ 0)
    {n : ℕ} (hn0 : 0 < n) (hnU : n + h < indU S₁ S₂ S₃ S₄) :
    sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + a + n) =
      sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + n) := by
  have hs := ctx.setting
  have hp : 0 < p := by have := hs.hp; omega
  have hPS := horizonPeriodSum_of_pitch hThm
  have heq := fun y => top_Lv_eq hPS ctx (t := (indU S₁ S₂ S₃ S₄ : ℤ)) hhU hbU y
  have hSmem := mem_four_of hSm
  have hS1 := mem_four_of (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄) (Or.inl rfl)
  have hS3 := mem_four_of (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄) (Or.inr (Or.inr (Or.inl rfl)))
  have hlv : Lv p (indOp S S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) (c : ℤ) ≠ 0 :=
    (Lv_top_ne_iff S₁ S₂ S₃ S₄ S hp hSmem hac).mpr hne
  have hlvS : ∀ y, Lv p (indOp S S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) y =
      Lv p (indOp S₁ S₁ S₂) (indU S₁ S₂ S₃ S₄ : ℤ) y := by
    intro y
    rcases hSm with rfl | rfl | rfl | rfl
    · rfl
    · exact (heq y).2.2
    · exact (heq y).1
    · exact (heq y).2.1
  have hne1 : constM S₁.L a c ≠ 0 := by
    rw [← Lv_top_ne_iff S₁ S₂ S₃ S₄ S₁ hp hS1 hac, ← hlvS c]; exact hlv
  have hne3 : constM S₃.L a c ≠ 0 := by
    rw [← Lv_top_ne_iff S₁ S₂ S₃ S₄ S₃ hp hS3 hac, (heq c).1, ← hlvS c]; exact hlv
  have comp : ∀ T : AnyStrip LambdaField p jtSeries, indOp T S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ →
      constM T.L a c ≠ 0 → ∃ C I : Finset (Fin p),
        CompData (toep p jtSeries) (constM T.L) C I a c := by
    intro T hT hTne
    obtain ⟨C, I, hL⟩ := strip_padded_toep T
    obtain ⟨hcl, hcr⟩ := cornerCuts p (constM T.L) C I hL (indU S₁ S₂ S₃ S₄) a c
      (fun x k hxk => L0_reach_le hp S₁ S₂ S₃ S₄ T hT x k hxk) hac hTne
    refine ⟨C, I, ⟨fun i k hik => isLower_toep _ i k hik, hL, hcl, hcr, ?_, ?_, ?_, hTne⟩⟩
    · by_contra hC; exact hTne (hL.row_eq_zero a hC c)
    · by_contra hI; exact hTne (hL.col_eq_zero a c hI)
    · exact Fin.le_def.mpr (by omega)
  obtain ⟨C1, I1, h1⟩ := comp S₁ hS1 hne1
  obtain ⟨C3, I3, h3⟩ := comp S₃ hS3 hne3
  have hZ : ∀ x k : Fin p, (x : ℕ) + h < (k : ℕ) →
      constM (indOp S₁ S₁ S₂) x k = constM (indOp S₃ S₁ S₂) x k := by
    intro x k hxk
    have := Z_Lv_zero ctx (t := (((k : ℕ) - x : ℕ) : ℤ)) (by omega) (k : ℤ)
    rw [Lv_entry hp _ x k (by omega), redMat_eq] at this
    have h' : constM (indOp S₁ S₁ S₂ - indOp S₃ S₁ S₂) x k =
        constM (indOp S₁ S₁ S₂) x k - constM (indOp S₃ S₁ S₂) x k := rfl
    rw [h'] at this
    exact sub_eq_zero.mp this
  have hder := hder_jtSeries p
  have key := copy_identity hp h1 h3 hZ hder (hh := h) hn0 (by omega)
  have hxk : (c : ℕ) < p := c.2
  have hz1 : (h : ℕ) ≤ h + a + n := by omega
  have e1 : sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + a + n) =
      constM (redMat S₁ S₂ S₃) ⟨a + n, by omega⟩ ⟨a + (n + h), by omega⟩ := by
    rw [sLevel_neg _ hz1 (by omega)]
    have e : (⟨h + a + n - h, by omega⟩ : Fin p) = ⟨a + n, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have e' : (⟨h + a + n, by omega⟩ : Fin p) = ⟨a + (n + h), by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e, e']
    rfl
  have e2 : sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + n) =
      constM (redMat S₁ S₂ S₃) ⟨n, by omega⟩ ⟨n + h, by omega⟩ := by
    rw [sLevel_neg _ (by omega : (h : ℕ) ≤ h + n) (by omega)]
    have e : (⟨h + n - h, by omega⟩ : Fin p) = ⟨n, by omega⟩ := Fin.ext (by simp only; omega)
    have e' : (⟨h + n, by omega⟩ : Fin p) = ⟨n + h, by omega⟩ := Fin.ext (by simp only; omega)
    rw [e, e']
    rfl
  rw [e1, e2, redMat_eq]
  exact key

/-- **A top entry opens at row at least `x`.**  With `U > h + x`, a nonzero individual entry
`(a, a + U)` with `w < a` and `q ∣ a` has `x ≤ a`. -/
theorem row_ge_of_copy (hThm : ThmPitch) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (hℓ : ((h + x : ℕ) : ℤ) < indU S₁ S₂ S₃ S₄)
    {S : AnyStrip LambdaField p jtSeries} (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄)
    {a c : Fin p} (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c) (hne : constM S.L a c ≠ 0)
    (hwa : w < (a : ℕ)) (hqa : q ∣ (a : ℕ)) : x ≤ (a : ℕ) := by
  have hs := ctx.setting
  obtain ⟨hx0, hxp, hqx, hxh⟩ := hs.chosen_lt
  have hq := hs.hq
  have hbq := hs.hbq
  have hqx' : q ≤ x := Nat.le_of_dvd hx0 hqx
  by_cases hHM : HeadMeets (redMat S₁ S₂ S₃) h q w
  · have := hs.chosen.2.1 hHM
    omega
  · by_contra hlt
    push Not at hlt
    have hcp := component_copy hThm ctx (by omega) (by omega) hSm hac hne
      (n := x - a) (by omega) (by omega)
    have hqn : q ∣ x - (a : ℕ) := Nat.dvd_sub hqx hqa
    have hθn : theta (redMat S₁ S₂ S₃) h q (x - a) = 0 := by
      by_contra hne'
      have hact : ActiveShift (redMat S₁ S₂ S₃) h q (x - a) := ⟨by omega, by omega, hne'⟩
      have := hs.chosen.2.2 hHM _ hact
      omega
    have hθn' : sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + (x - a)) = 0 := by
      have := hθn
      unfold theta at this
      rwa [if_pos hqn] at this
    rw [hθn'] at hcp
    have hxa : h + (a : ℕ) + (x - a) = h + x := by omega
    rw [hxa] at hcp
    have hθx := hs.chosen.1.2.2
    unfold theta at hθx
    rw [if_pos hqx] at hθx
    exact hθx hcp

/-- The partner of a strip under the turn: `S₁ ↔ S₂`, `S₃ ↔ S₄`. -/
theorem turn_partner {w : ℕ} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ht12 : TurnTail w S₁ S₂) (ht34 : TurnTail w S₃ S₄)
    {S : AnyStrip LambdaField p jtSeries} (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄) :
    ∃ S' : AnyStrip LambdaField p jtSeries, (S' = S₁ ∨ S' = S₂ ∨ S' = S₃ ∨ S' = S₄) ∧
      TurnTail w S S' := by
  rcases hSm with rfl | rfl | rfl | rfl
  · exact ⟨S₂, Or.inr (Or.inl rfl), ht12⟩
  · exact ⟨S₁, Or.inl rfl, ht12.symm⟩
  · exact ⟨S₄, Or.inr (Or.inr (Or.inr rfl)), ht34⟩
  · exact ⟨S₃, Or.inr (Or.inr (Or.inl rfl)), ht34.symm⟩

/-- **The second statement of `lem:component-copy`**: a simultaneous individual entry
`(a, c)`, `c = a + U`, `w < a`, with `U > h + x` has `U ≤ p + w - 2 x`. -/
theorem component_copy_bound (hThm : ThmPitch) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (hℓ : ((h + x : ℕ) : ℤ) < indU S₁ S₂ S₃ S₄)
    {S : AnyStrip LambdaField p jtSeries} (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄)
    {a c : Fin p} (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c) (hne : constM S.L a c ≠ 0)
    (hwa : w < (a : ℕ)) (hsim1 : (c : ℤ) ≡ w [ZMOD q])
    (hsim2 : (c : ℤ) ≡ (indU S₁ S₂ S₃ S₄ : ℤ) [ZMOD q]) :
    indU S₁ S₂ S₃ S₄ + 2 * x ≤ p + w := by
  have hs := ctx.setting
  obtain ⟨ht12, ht34⟩ := turnTail_of_ctx hThm ctx hs.hw
  obtain ⟨S', hS'm, hturn⟩ := turn_partner ht12 ht34 hSm
  have hcp : (c : ℕ) < p := c.2
  have hqa : q ∣ (a : ℕ) := by
    have h1 : ((a : ℕ) : ℤ) = (c : ℕ) - (indU S₁ S₂ S₃ S₄ : ℕ) := by omega
    have haZ : ((a : ℕ) : ℤ) ≡ 0 [ZMOD q] := by
      rw [h1]
      simpa using hsim2.sub_right (indU S₁ S₂ S₃ S₄ : ℤ)
    exact_mod_cast Int.modEq_zero_iff_dvd.mp haZ
  have h1 := row_ge_of_copy hThm ctx hℓ hSm hac hne hwa hqa
  -- the reflected entry
  have hwc : w < (c : ℕ) := by omega
  have hr : w + p - (c : ℕ) < p := by omega
  have hc' : w + p - (a : ℕ) < p := by omega
  have hac' : (w + p - (c : ℕ)) + indU S₁ S₂ S₃ S₄ = w + p - (a : ℕ) := by omega
  have hne' : constM S'.L ⟨w + p - (c : ℕ), hr⟩ ⟨w + p - (a : ℕ), hc'⟩ ≠ 0 := by
    rw [hturn _ _ (by omega) hr (by omega) hc']
    have e1 : (⟨w + p - (w + p - (a : ℕ)), by omega⟩ : Fin p) = a := Fin.ext (by simp only; omega)
    have e2 : (⟨w + p - (w + p - (c : ℕ)), by omega⟩ : Fin p) = c := Fin.ext (by simp only; omega)
    rw [e1, e2]
    exact hne
  have hqr : q ∣ w + p - (c : ℕ) := by
    have hp0 : (p : ℤ) ≡ 0 [ZMOD q] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hs.hqd)
    have h2 : ((w + p - (c : ℕ) : ℕ) : ℤ) ≡ 0 [ZMOD q] := by
      have e : ((w + p - (c : ℕ) : ℕ) : ℤ) = (w : ℤ) + p - c := by omega
      rw [e]
      have := ((Int.ModEq.refl (w : ℤ)).add hp0).sub hsim1
      simpa using this
    have := Int.modEq_zero_iff_dvd.mp h2
    exact_mod_cast this
  have h2 := row_ge_of_copy hThm ctx hℓ hS'm (a := ⟨w + p - (c : ℕ), hr⟩) hac' hne'
    (by simp only; omega) hqr
  simp only at h2
  omega

/-- **`lem:ceiling` from `thm:pitch`, `OrderedStep` and the level skew of `Z`, through
`lem:component-copy`**: the greatest corner is private and simultaneous, so
`U ≤ p + w - 2 x`, which contradicts `U > p + w - x`.  No symmetry statement for the corner is
used. -/
theorem ceiling_of_component_copy (hThm : ThmPitch) (hSk : LevelSkewHorizon) (hO : OrderedStep) :
    Ceiling := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  by_contra hgt
  push Not at hgt
  have hs := ctx.setting
  have hZsk := (hSk p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx).1
  obtain ⟨hx0, hxp, hqx, hxh⟩ := hs.chosen_lt
  have hq2 := hs.hq
  have hq : 0 < q := by omega
  have h2q := two_mul_le_of_dvd_lt hq hs.hqp hs.hqd
  have hwp := hs.hw
  have e1 := Nat.div_add_mod w q
  have e2 : w % q < q := Nat.mod_lt _ hq
  have e3 : 2 * (w / q + 1) * q = 2 * (q * (w / q)) + 2 * q := by ring
  by_cases hxk : x ≤ 2 * (w / q + 1) * q
  · have hL1 : (q : ℤ) ≤ depthL1 p w q h b x := by
      by_cases hHM : HeadMeets (redMat S₁ S₂ S₃) h q w
      · exact depthL1_ge_q_head hs (hs.chosen.2.1 hHM)
      · obtain ⟨h2x, hpriv⟩ := private_lt_reflect hs hZsk hHM
        exact depthL1_ge_q_private hs h2x hpriv
    have hUq : q ≤ indU S₁ S₂ S₃ S₄ := by omega
    exact absurd (case1_arith hq h2q hwp hxp hxk (top_reach_bound hO ctx hUq)) (not_le.mpr hgt)
  · push Not at hxk
    have hHM : ¬ HeadMeets (redMat S₁ S₂ S₃) h q w := fun hm => by
      have := hs.chosen.2.1 hm
      rw [e3] at hxk
      omega
    obtain ⟨h2x, hpriv⟩ := private_lt_reflect hs hZsk hHM
    rw [e3] at hxk
    have hxw : w < x := by omega
    have hx2q : 2 * q ≤ x := by omega
    have hL1 := depthL1_ge_reflect (b := b) hxw hx2q hxh
    have hUgt : (p : ℤ) + w - x < indU S₁ S₂ S₃ S₄ := by omega
    have hUq : q ≤ indU S₁ S₂ S₃ S₄ := by omega
    obtain ⟨S, hSm, -, a, c, hac, hne, hsim⟩ := top_corner hO ctx (by omega)
    obtain ⟨hbw, hbU⟩ := hsim hUq
    obtain ⟨h1, h2, h3, h4⟩ := strip_headData ctx
    have hHD : HeadData w S := by
      rcases hSm with rfl | rfl | rfl | rfl <;> assumption
    have hwa : w < (a : ℕ) := by
      by_contra hcon
      push Not at hcon
      have hcw : (c : ℕ) ≤ w := by
        by_contra h'
        push Not at h'
        exact hne (L0_cut_zero hHD hcon h')
      omega
    have := component_copy_bound hThm ctx (by omega) hSm hac hne hwa hbw hbU
    omega

end SkewRestorationClock.Domino
