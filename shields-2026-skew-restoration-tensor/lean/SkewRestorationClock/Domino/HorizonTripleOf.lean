/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HorizonTripleOf.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.HorizonAssembly

/-!
# `HorizonTriple` from the mixed identity on the horizon and the level skew

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`, `eq:triple`).

* `LevelSkewHorizon`: the level skew `P_v(c) = - P_v(c')` for `c + c' ≡ w - v (mod p)`, `v ≤ p`,
  of the red matrix `Z` and the blue matrix `B₀` of a lift context.
* `horizonTriple_of`: `HorizonTriple` from `HorizonPeriodSum`, `HorizonMotion`,
  `LastHeadGeometry` and `LevelSkewHorizon`.

The degree `i + j + τ` read is made nonnegative and at most `2p + w` by representing the inputs
modulo `p`, the one of them at most `p + w + 1 - τ` being one of the two read.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

/-- **The level skew of `Z` and `B₀`** on a lift context: the entries of each level at inputs
`c, c'` with `c + c' ≡ w - v (mod p)` are negatives of each other, for every level `v ≤ p`. -/
def LevelSkewHorizon : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      LevelSkew p w (redMat S₁ S₂ S₃) ∧ LevelSkew p w (blueMat S₁ S₂ S₄)

open Classical in
theorem levelPoly_eq_zero_of_gt {K : Type*} [Field K] {D0 : ℕ → ℕ → K} {p a : ℕ}
    (h : greatestReach D0 p < a) (ha : a < p) : levelPoly D0 p a = 0 := by
  by_contra hne
  unfold greatestReach at h
  exact Nat.findGreatest_is_greatest (P := fun a => levelPoly D0 p a ≠ 0) h (by omega) hne

theorem ysym_rot (f g : ℕ → LambdaField) (i j l : ℕ) : ysym f g l i j = ysym f g i j l := by
  unfold ysym; ring

theorem ysym_swap (f g : ℕ → LambdaField) (i j l : ℕ) : ysym f g j i l = ysym f g i j l := by
  unfold ysym; ring

theorem horizonTriple_of (hPS : HorizonPeriodSum) (hMo : HorizonMotion)
    (hGeo : LastHeadGeometry) (hSk : LevelSkewHorizon) : HorizonTriple := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx τ i j l hijl hτb hτh hsm
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hw := ctx.setting.hw
  obtain ⟨g1, g2, g3, g4⟩ := hGeo p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  obtain ⟨hsZ, hsB⟩ := hSk p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hP : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel (redMat S₁ S₂ S₃) v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := h) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← ctx.setting.hh]; exact ha) ha'
  have hQ : ∀ v : ℤ, v < -(b : ℤ) → ∀ c, sLevel (blueMat S₁ S₂ S₄) v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := b) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← ctx.setting.hb]; exact ha) ha'
  -- the read at representatives `a ≡ x`, `b' ≡ y`
  have aux : ∀ (x y z : ℕ), (x : ℤ) + y + z ≡ (w : ℤ) - τ [ZMOD p] →
      ∀ (a b' n : ℕ), (a : ℤ) ≡ x [ZMOD p] → (b' : ℤ) ≡ y [ZMOD p] →
        (n : ℤ) = a + b' + τ → n ≤ 2 * p + w →
        ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b),
          ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (τ - v)) x y z = 0 := by
    intro x y z hxyz a b' n ha hb hn hn2
    have hl : (a : ℤ) + b' + z ≡ (w : ℤ) - τ [ZMOD p] :=
      (((ha.add hb).add_right (z : ℤ))).trans hxyz
    have hmix := mixed_horizon_redblue ctx hw hPS hMo g1 g2 g3 g4 (X ^ a) (X ^ b') hn2
    have key := ysym_sum_of_mixErr hp hP hQ hsZ hsB τ a b' z n hn hl hτb hτh hmix
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
    unfold ysym
    rw [sLevel_congr (redMat S₁ S₂ S₃) v ha.symm, sLevel_congr (redMat S₁ S₂ S₃) v hb.symm,
      sLevel_congr (blueMat S₁ S₂ S₄) (τ - v) ha.symm,
      sLevel_congr (blueMat S₁ S₂ S₄) (τ - v) hb.symm]
  -- the representatives
  have core : ∀ (x y z : ℕ), (x : ℤ) + y + z ≡ (w : ℤ) - τ [ZMOD p] →
      (x : ℤ) ≤ p + w + 1 - τ →
        ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b),
          ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (τ - v)) x y z = 0 := by
    intro x y z hxyz hx
    have hx0 : x % p ≤ x := Nat.mod_le x p
    have hy0 := Nat.mod_lt y hp
    have hxm : ((x % p : ℕ) : ℤ) ≡ x [ZMOD p] := by
      rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    have hym : ((y % p : ℕ) : ℤ) ≡ y [ZMOD p] := by
      rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    generalize x % p = a0 at hx0 hxm
    generalize y % p = b0 at hy0 hym
    by_cases hs : 0 ≤ (a0 : ℤ) + b0 + τ
    · exact aux x y z hxyz a0 b0 ((a0 : ℤ) + b0 + τ).toNat hxm hym (by omega) (by omega)
    · have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      have hpp : (0 : ℤ) < p := by exact_mod_cast hp
      have hdiv := Int.mul_ediv_add_emod ((a0 : ℤ) + b0 + τ) p
      have hr0 := Int.emod_nonneg ((a0 : ℤ) + b0 + τ) hp'
      have hr1 := Int.emod_lt_of_pos ((a0 : ℤ) + b0 + τ) hpp
      generalize ((a0 : ℤ) + b0 + τ) / p = q' at hdiv
      generalize ((a0 : ℤ) + b0 + τ) % p = r' at hdiv hr0 hr1
      have hq : q' ≤ -1 := by
        by_contra hq
        push_neg at hq
        have : 0 ≤ (p : ℤ) * q' := mul_nonneg hpp.le (by omega)
        omega
      have hk : (((-q').toNat : ℕ) : ℤ) = -q' := Int.toNat_of_nonneg (by omega)
      have hmod : ((a0 + (-q').toNat * p : ℕ) : ℤ) ≡ a0 [ZMOD p] :=
        Int.modEq_iff_dvd.mpr ⟨(q' : ℤ) + 0, by push_cast; rw [hk]; ring⟩
      refine aux x y z hxyz (a0 + (-q').toNat * p) b0 r'.toNat (hmod.trans hxm) hym ?_ ?_
      · rw [Int.toNat_of_nonneg hr0]; push_cast; rw [hk]; linear_combination hdiv
      · omega
  rcases hsm with hi | hj | hl'
  · exact core i j l hijl hi
  · have := core j i l (by rw [show (j : ℤ) + i + l = i + j + l by ring]; exact hijl) hj
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) this
    exact (ysym_swap _ _ i j l).symm
  · have := core l i j (by rw [show (l : ℤ) + i + j = i + j + l by ring]; exact hijl) hl'
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) this
    exact (ysym_rot _ _ i j l).symm

end SkewRestorationClock.Domino
