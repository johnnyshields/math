/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.CopyAssemble

/-!
# `eq:copy` of `lem:ceiling` from the copy identity

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`, `eq:copy`).

`CornerCuts` is the one statement about the greatest corner that is not proved here: a nonzero
entry `(a, c)` of maximal reach `R` of the `t = 0` padded inverse `L` of the Toeplitz block is the
extreme of a weak component, that is, `L` has the two outside cuts at `a` and at `c + 1`
("the outside cuts bound the reach").  Given it, `ceilCopy_of_cuts` derives `CeilCopy` from
`ThmPitch` by `copy_identity` applied to the readings `S₁, S₃`, whose difference `Z` has reach at
most `h < U`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- **The greatest corner is the extreme of a weak component** (input): if the padded inverse `L`
of the Toeplitz block has no entry of reach above `R` and a nonzero entry `(a, c)` of reach `R`,
then `L` has the cuts `L x k = 0` for `x < a ≤ k` and for `x ≤ c < k`. -/
def CornerCuts : Prop :=
  ∀ (p : ℕ) (L : Matrix (Fin p) (Fin p) LambdaField) (C I : Finset (Fin p)),
    IsPaddedInverse (toep p jtSeries) L C I → ∀ (R : ℕ) (a c : Fin p),
      (∀ x k : Fin p, (x : ℕ) + R < (k : ℕ) → L x k = 0) → (a : ℕ) + R = c → L a c ≠ 0 →
      (∀ x k : Fin p, x < a → a ≤ k → L x k = 0) ∧ (∀ x k : Fin p, x ≤ c → c < k → L x k = 0)

/-- The entry `(x, k)` of the `t = 0` matrix is the level of reach `k - x`. -/
theorem Lv_entry (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (x k : Fin p)
    (hxk : (x : ℕ) ≤ k) :
    Lv p M (((k : ℕ) - x : ℕ) : ℤ) (k : ℤ) = constM M x k := by
  have h1 : Lv p M (((k : ℕ) - x : ℕ) : ℤ) (k : ℤ) =
      sLevel M (-(((k : ℕ) - x : ℕ) : ℤ)) (k : ℕ) := by
    unfold Lv; exact sZ_nat hp _ _ _
  rw [h1, sLevel_neg M (by omega) k.2]
  have : (⟨(k : ℕ) - ((k : ℕ) - x), by omega⟩ : Fin p) = x := Fin.ext (by simp only; omega)
  rw [this]
  rfl

/-- **`eq:copy` from the greatest-corner cuts.** -/
theorem ceilCopy_of_cuts (hThm : ThmPitch) (hCuts : CornerCuts) : CeilCopy := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hgt S hSm a c hac hne _ _ _ _ n hn0 hnU
  have hs := ctx.setting
  have hp : 0 < p := by have := hs.hp; omega
  have hL1 := hs.depthL1_nonneg
  obtain ⟨hx0, hxp, hqx, hxh⟩ := hs.chosen_lt
  have h2q := two_mul_le_of_dvd_lt (by have := hs.hq; omega) hs.hqp hs.hqd
  have hbq := hs.hbq
  have hL1b : (b : ℤ) ≤ depthL1 p w q h b x := by
    unfold depthL1
    omega
  have hhU : (h : ℤ) < indU S₁ S₂ S₃ S₄ := by omega
  have hbU : (b : ℤ) < indU S₁ S₂ S₃ S₄ := by omega
  have hPS := horizonPeriodSum_of_pitch hThm
  have heq := fun y => top_Lv_eq hPS ctx (t := (indU S₁ S₂ S₃ S₄ : ℤ)) hhU hbU y
  -- the corner is nonzero in the readings `S₁`, `S₃`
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
  -- the component data of the two readings
  have comp : ∀ T : AnyStrip LambdaField p jtSeries, indOp T S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ →
      constM T.L a c ≠ 0 → ∃ C I : Finset (Fin p),
        CompData (toep p jtSeries) (constM T.L) C I a c := by
    intro T hT hTne
    obtain ⟨C, I, hL⟩ := strip_padded_toep T
    obtain ⟨hcl, hcr⟩ := hCuts p (constM T.L) C I hL (indU S₁ S₂ S₃ S₄) a c
      (fun x k hxk => L0_reach_le hp S₁ S₂ S₃ S₄ T hT x k hxk) hac hTne
    refine ⟨C, I, ⟨fun i k hik => isLower_toep _ i k hik, hL, hcl, hcr, ?_, ?_, ?_, hTne⟩⟩
    · by_contra hC; exact hTne (hL.row_eq_zero a hC c)
    · by_contra hI; exact hTne (hL.col_eq_zero a c hI)
    · exact Fin.le_def.mpr (by omega)
  obtain ⟨C1, I1, h1⟩ := comp S₁ hS1 hne1
  obtain ⟨C3, I3, h3⟩ := comp S₃ hS3 hne3
  -- the reach bound of `Z`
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
  -- translate the levels
  have hz1 : (h : ℕ) ≤ h + a + n := by omega
  have e1 : sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + a + n) =
      constM (redMat S₁ S₂ S₃) ⟨a + n, by omega⟩ ⟨a + (n + h), by omega⟩ := by
    rw [sLevel_neg _ hz1 (by omega)]
    have e : (⟨h + a + n - h, by omega⟩ : Fin p) = ⟨a + n, by omega⟩ := Fin.ext (by simp only; omega)
    have e' : (⟨h + a + n, by omega⟩ : Fin p) = ⟨a + (n + h), by omega⟩ := Fin.ext (by simp only; omega)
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

end SkewRestorationClock.Domino
