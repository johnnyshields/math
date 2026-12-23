/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeBordered
import SkewRestorationBash.Exit.NativeExtSeries

/-!
# The denominators of the kernels are nonzero

For the baseline coframe `γ` of an exterior, the entries `γ_q` (`q ∈ C`) and the responses
`ρ_q = (H γ)_q` (`q < p`, `q ∉ I`) are nonzero.  `γ_q` is minus an entry of the source vector of the
all-baseline profile, and `ρ_q` is its Schur complement at the new row `q`
(`srcU_ne_zero`, `srcF_ne_zero`), so no hypothesis remains on the denominators of the kernels.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response BandUnion PeriodBand

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band}

/-- **The nonvanishing of the kernel denominators holds for every exterior.** -/
theorem ext_nonvanishing (h : ExtOK p I C lab k) (hk : 0 < k) :
    Nonvanishing p I C (baseCoframe h hk) := by
  classical
  set P := extProfile h.baseline hk with hP
  have hCpos : ∀ i : Fin (unionAt p k (rowsB I (fun _ => Band.absent) k)).card,
      0 < wholeProperColFlags P i := by
    intro i
    change 0 < P.zeta i.castSucc
    have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    have := P.zeta_last
    omega
  have hcoef : ∀ c, baseCoframe h hk c =
      (if c = 0 then 1 else 0) - ∑ j, if (wholeProperColFlags P j).toNat = c then
        srcU (wholeProperRowFlags P) (wholeProperColFlags P) j else 0 :=
    fun c => coeff_srcR _ _ c
  have hρ : StrictAnti (wholeProperRowFlags P) := P.minor_strictAnti.1
  have hγ : StrictAnti (wholeProperColFlags P) := P.minor_strictAnti.2
  have hle : ∀ i, wholeProperColFlags P i ≤ wholeProperRowFlags P i :=
    fun i => P.zeta_le_xi_succ i
  refine ⟨fun q hq => ?_, fun q hqp hqI => ?_⟩
  · have hq1 : 0 < q := (Finset.mem_Icc.mp (h.hC hq)).1
    have hmemC : q ∈ unionAt p k (colsB C (fun _ => Band.absent) k) := by
      refine mem_unionAt_iff.mpr ⟨0, hk, q, ?_, by simp⟩
      simp [colsB, bandOf, Band.cols, hk, hq]
    obtain ⟨i, hi⟩ := (flagProfile_col_mem _ _ _ _ _ _ _ _ _ _ _ q hq1).mpr hmemC
    rw [hcoef q, if_neg hq1.ne', zero_sub, neg_ne_zero]
    rw [Finset.sum_eq_single i]
    · have : (wholeProperColFlags P i).toNat = q := by
        have hi' : P.zeta i.castSucc = (q : ℤ) := hi
        change (P.zeta i.castSucc).toNat = q
        rw [hi']; simp
      rw [if_pos this]
      exact srcU_ne_zero _ _ hρ hγ hCpos hle i
    · intro j _ hji
      rw [if_neg]
      intro hj
      apply hji
      have h1 : wholeProperColFlags P j = wholeProperColFlags P i := by
        have a := hCpos j
        have b := hCpos i
        change P.zeta j.castSucc = P.zeta i.castSucc
        change 0 < P.zeta j.castSucc at a
        change P.zeta i.castSucc = (q : ℤ) at hi
        have : P.zeta j.castSucc = (q : ℤ) := by
          change (wholeProperColFlags P j) = (q : ℤ)
          omega
        omega
      exact hγ.injective h1
    · intro hn; exact absurd (Finset.mem_univ i) hn
  · have hrho : rhoOf iotaLetters (baseCoframe h hk) q =
        srcF (wholeProperRowFlags P) (wholeProperColFlags P) (q : ℤ) := by
      unfold rhoOf
      simp only [hcoef]
      rw [conv_srcR_aux _ hCpos _ q]
      unfold srcF srcW srcU
      have e : iotaLetters q = iota (hh (q : ℤ)) := by
        rw [iotaLetters_eq _ (Nat.cast_nonneg _), Int.toNat_natCast]
      rw [e]
      rfl
    rw [hrho]
    refine srcF_ne_zero _ _ hρ hγ hCpos hle _ (Nat.cast_nonneg _) fun i hi => ?_
    have hrow : ∃ i : Fin (unionAt p k (rowsB I (fun _ => Band.absent) k)).card,
        P.xi i.succ = (q : ℤ) := ⟨i, hi⟩
    have hmem := (flagProfile_row_mem _ _ _ _ _ _ _ _ _ _ _ q).mp hrow
    obtain ⟨m, hm, z, hz, hzq⟩ := mem_unionAt_iff.mp hmem
    have hmk : m < k := hm
    unfold rowsB at hz
    rw [if_pos hmk] at hz
    by_cases hm0 : m = 0
    · subst hm0
      simp only [bandOf, if_true, Band.rows] at hz
      have : z = q := by omega
      exact hqI (this ▸ hz)
    · have : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega)
      omega

end Recurrence

end SkewRestorationBash
