/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HorizonMotion.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CyclicMotionJ
import SkewRestorationClock.Domino.HorizonCyclic
import SkewRestorationClock.Domino.LiftHorizonSum

/-!
# `lem:lift-horizon`: the mixed derivative through degree `2p + w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): "Now `eq:period-motion` gives the common sum on positive inputs
through the last head ... Differentiate to obtain the mixed identity on that horizon.  The error
ideal ... is preserved by multiplication by nonnegative series and by all these projections."

A matrix `M` over `K⟦t⟧` is `PatHead w` when the coefficient of `t^a` of every entry vanishes for
`a ≤ 1` and, for the rows `j ≤ w`, for `a = 2`: the pattern of the physical degrees `≤ 2p + w`.
The paired projection identity gives it for `P₁ + P₂ - P₃ - P₄`; a derivation preserves it; the
motion formula modulo `t³` (`cycProj_matD_motionJ`) transfers it to the motion sum for the
monomials, and multiplication by `t` and the linear extension to every `f`.

* `horizonMotion_of`: `HorizonPeriodSum` gives `HorizonMotion`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The pattern of the physical degrees `≤ 2p + w`. -/
def PatHead (w : ℕ) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  ∀ (j i : Fin p) (a : ℕ), (a ≤ 1 ∨ (a = 2 ∧ (j : ℕ) ≤ w)) → coeff a (M j i) = 0

theorem PatHead.add {w : ℕ} {M N : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : PatHead w M)
    (hN : PatHead w N) : PatHead w (M + N) := fun j i a ha => by
  rw [Matrix.add_apply, map_add, hM j i a ha, hN j i a ha, add_zero]

theorem PatHead.sub {w : ℕ} {M N : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : PatHead w M)
    (hN : PatHead w N) : PatHead w (M - N) := fun j i a ha => by
  rw [Matrix.sub_apply, map_sub, hM j i a ha, hN j i a ha, sub_zero]

theorem PatHead.zero {w : ℕ} : PatHead w (0 : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) :=
  fun j i a _ => by simp

theorem PatHead.smul_C {w : ℕ} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : PatHead w M)
    (c : LambdaField) : PatHead w ((C c : LambdaField⟦X⟧) • M) := fun j i a ha => by
  rw [Matrix.smul_apply, smul_eq_mul, coeff_C_mul, hM j i a ha, mul_zero]

theorem PatHead.of_dvd {w : ℕ} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : DvdJ 3 M) :
    PatHead w M := fun j i a ha => by
  have := (PowerSeries.X_pow_dvd_iff.mp (hM j i)) a (by omega)
  exact this

/-- Multiplication by `t` of a `PatHead` matrix is divisible by `t³`. -/
theorem PatHead.smul_X {w : ℕ} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : PatHead w M) :
    DvdJ 3 ((X : LambdaField⟦X⟧) • M) := fun j i => by
  rw [Matrix.smul_apply, smul_eq_mul, PowerSeries.X_pow_dvd_iff]
  intro a ha
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simp
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [coeff_succ_X_mul]
    exact hM j i b (by omega)

theorem PatHead.matD {w : ℕ} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : PatHead w M)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField) : PatHead w (matD (serDer D) M) :=
  fun j i a ha => by
    rw [matD_apply, serDer_apply, coeff_serD, hM j i a ha, map_zero]

theorem coeff_cycApply_X_pow (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (i j : Fin p) (a : ℕ) :
    coeff (a * p + j) (cycApply M (X ^ (i : ℕ))) = coeff a (M j i) := by
  have h1 : phase p (cycApply M (X ^ (i : ℕ))) j = M j i := by
    have := congrFun (phaseVec_cycApply M (X ^ (i : ℕ))) j
    simp only [phaseVec] at this
    rw [this]
    have h2 : phaseVec p (X ^ (i : ℕ) : LambdaField⟦X⟧) = fun l => if l = i then 1 else 0 :=
      funext fun l => phase_X_pow i l
    rw [h2]
    simp [Matrix.mulVec, dotProduct]
  have := congrArg (coeff a) h1
  rwa [coeff_phase] at this

theorem coeff_cycApply (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (y : LambdaField⟦X⟧) (j : Fin p)
    (a : ℕ) : coeff (a * p + j) (cycApply M y) = coeff a ((M *ᵥ phaseVec p y) j) := by
  have h1 : phase p (cycApply M y) j = (M *ᵥ phaseVec p y) j := by
    have := congrFun (phaseVec_cycApply M y) j
    simpa [phaseVec] using this
  have := congrArg (coeff a) h1
  rwa [coeff_phase] at this

/-- **Extension from the monomials `z^l`, `l < p`, to every `f`.** -/
theorem motSum_pat_of_basis (hp : 0 < p) (w : ℕ)
    (P1 P2 P3 P4 : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (hbase : ∀ l, l < p → PatHead w (motSum P1 P2 P3 P4 (X ^ l))) (f : LambdaField⟦X⟧) :
    PatHead w (motSum P1 P2 P3 P4 f) := by
  have hmono : ∀ m, m < 3 * p → PatHead w (motSum P1 P2 P3 P4 (X ^ m)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases h : m < p
      · exact hbase m h
      · have e : (X : LambdaField⟦X⟧) ^ m = X ^ p * X ^ (m - p) := by
          rw [← pow_add]; congr 1; omega
        rw [e, motSum_X_pow_mul hp]
        exact PatHead.of_dvd (PatHead.smul_X (ih (m - p) (by omega) (by omega)))
  have hhigh : ∀ g : LambdaField⟦X⟧, PatHead w (motSum P1 P2 P3 P4 (X ^ (3 * p) * g)) := by
    intro g
    rw [show (X : LambdaField⟦X⟧) ^ (3 * p) * g = X ^ p * (X ^ p * (X ^ p * g)) by ring,
      motSum_X_pow_mul hp, motSum_X_pow_mul hp, motSum_X_pow_mul hp]
    refine PatHead.of_dvd fun j i => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ]
    exact dvd_mul_right _ _
  have hpoly : ∀ N, N ≤ 3 * p →
      PatHead w (motSum P1 P2 P3 P4 (∑ m ∈ Finset.range N, C (coeff m f) * X ^ m)) := by
    intro N
    induction N with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, motSum_zero]
      exact PatHead.zero
    | succ N ih =>
      intro hN
      rw [Finset.sum_range_succ, motSum_add, motSum_C_mul]
      exact (ih (by omega)).add ((hmono N (by omega)).smul_C _)
  have hdec : ∃ g : LambdaField⟦X⟧,
      f = (∑ m ∈ Finset.range (3 * p), C (coeff m f) * X ^ m) + X ^ (3 * p) * g := by
    have : (X : LambdaField⟦X⟧) ^ (3 * p) ∣
        f - ∑ m ∈ Finset.range (3 * p), C (coeff m f) * X ^ m := by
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
  rw [hg, motSum_add]
  exact (hpoly _ le_rfl).add (hhigh g)

theorem DvdJ.sub {J : ℕ} {M N : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : DvdJ J M)
    (hN : DvdJ J N) : DvdJ J (M - N) := fun j i => by
  rw [Matrix.sub_apply]; exact dvd_sub (hM j i) (hN j i)

/-- **`HorizonMotion` from the paired projection identity through degree `2p + w`.** -/
theorem horizonMotion_of (hPS : HorizonPeriodSum) : HorizonMotion := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx f y n hn
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hw := ctx.setting.hw
  have hΔ : PatHead w ((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
      (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) := by
    intro j i a ha
    have hb : a * p + (j : ℕ) ≤ 2 * p + w := by
      have := j.2
      rcases ha with ha | ⟨rfl, hj⟩
      · have : a * p ≤ 1 * p := Nat.mul_le_mul_right p ha
        omega
      · omega
    have := hPS p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx i (a * p + j) hb
    rw [show cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û =
      (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
        (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û) by abel] at this
    rwa [coeff_cycApply_X_pow] at this
  have hidem : ∀ S : AnyStrip LambdaField p jtSeries,
      cycProj S.L jtSeries S.û * cycProj S.L jtSeries S.û = cycProj S.L jtSeries S.û := by
    intro S
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    exact cycProj_idem hL (S.û_const_ne hp)
  have hmot : ∀ (S : AnyStrip LambdaField p jtSeries)
      (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
      (l : ℕ), IsVariation D (3 * p) jtSeries ((X : LambdaField⟦X⟧) ^ l) →
      ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧, DvdJ 3 Err ∧
        matD (serDer D) (cycProj S.L jtSeries S.û) =
          motMat (cycProj S.L jtSeries S.û) (X ^ l) + Err := by
    intro S D l hD
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    exact cycProj_matD_motionJ hp 3 D hL S.isCycSignal (S.û_const_ne hp) hD
  have hbase : ∀ l, l < p → PatHead w (motSum (cycProj S₁.L jtSeries S₁.û)
      (cycProj S₂.L jtSeries S₂.û) (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û)
      (X ^ l)) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [pow_zero]
      unfold motSum
      rw [motMat_one (hidem S₁) (by
          rw [S₁.cycApply_one hp]; by_cases h : S₁.isInp <;> simp [h]),
        motMat_one (hidem S₂) (by
          rw [S₂.cycApply_one hp]; by_cases h : S₂.isInp <;> simp [h]),
        motMat_one (hidem S₃) (by
          rw [S₃.cycApply_one hp]; by_cases h : S₃.isInp <;> simp [h]),
        motMat_one (hidem S₄) (by
          rw [S₄.cycApply_one hp]; by_cases h : S₄.isInp <;> simp [h])]
      simp only [add_zero, sub_zero]
      exact PatHead.zero
    · obtain ⟨D, hD⟩ := hder_jtSeries_to (3 * p) l hl0
      obtain ⟨E1, hE1, h1⟩ := hmot S₁ D l hD
      obtain ⟨E2, hE2, h2⟩ := hmot S₂ D l hD
      obtain ⟨E3, hE3, h3⟩ := hmot S₃ D l hD
      obtain ⟨E4, hE4, h4⟩ := hmot S₄ D l hD
      have hd := hΔ.matD D
      rw [matD_sub, matD_add, matD_add, h1, h2, h3, h4] at hd
      have e : motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
          (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) (X ^ l) =
          ((motMat (cycProj S₁.L jtSeries S₁.û) (X ^ l) + E1 +
            (motMat (cycProj S₂.L jtSeries S₂.û) (X ^ l) + E2)) -
          (motMat (cycProj S₃.L jtSeries S₃.û) (X ^ l) + E3 +
            (motMat (cycProj S₄.L jtSeries S₄.û) (X ^ l) + E4))) -
          ((E1 + E2) - (E3 + E4)) := by
        unfold motSum; abel
      rw [e]
      exact hd.sub (PatHead.of_dvd (((hE1.add hE2).sub (hE3.add hE4))))
  have hM := motSum_pat_of_basis hp w _ _ _ _ hbase f
  -- the coefficient of the output
  set M := motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
    (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) f with hMdef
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
  rw [hM ⟨n % p, Nat.mod_lt _ hp⟩ i x.1 (by
    rcases Nat.lt_or_ge x.1 2 with h2 | h2
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      have : n / p = 2 := by omega
      have h3 : n = 2 * p + n % p := by
        have := Nat.div_add_mod n p; rw [this] at *; nlinarith
      simp only; omega), zero_mul]

end SkewRestorationClock.Domino
