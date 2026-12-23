/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleChainRule

/-!
# The pivot weight of a gap spectator is fixed by every chart derivative of index at least `p`

A spectator `δ` of the residue field with driver `d` below the pivot `A = M p + w` of the `M`-period
row probe, fixing the coarse generator of that probe, has a pivot weight `π = δ(h_A)` with
`res ∂_d F_M + res ∂_A F_M · π = 0`, where `F_M` is the modified generator.  Both derivatives lie in
the polynomials in letters below `p`: `∂_A F_M` is the product of the normal marks
(`pderiv_modifiedGenerator_top`), and `∂_d F_M` for `d` within `p` of the top is the gradient of the
probe determinant (`rowSchur_pderiv_mem_lowKernel`).  So every chart derivative along an index at
least `p` fixes `π`: the paper's "a low quantity fixed by 𝒟_q, since 0 < A − u < p".
-/

open MvPolynomial Finset

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate SkewRibbonPeriod SkewGluing

/-- A polynomial of span below `p` lies in `lowKernel p`. -/
theorem mem_lowKernel_of_span {p : ℕ} {f : CornerGluing.Lambda}
    (h : SkewCornerDescent.Matrix.polynomialSpan f < p) : f ∈ lowKernel p := by
  intro j hj
  apply pderiv_eq_zero_of_notMem_vars
  intro hmem
  have h2 : (j : ℕ) ≤ SkewCornerDescent.Matrix.polynomialSpan f :=
    Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hmem
  omega

/-- A nonzero polynomial of span below `p ≤ c.top` has nonzero residue. -/
theorem residue_ne_zero_of_span {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {p : ℕ} (hp : p ≤ (c.top : ℕ)) {f : CornerGluing.Lambda}
    (hf : f ≠ 0) (h : SkewCornerDescent.Matrix.polynomialSpan f < p) : c.residueMap f ≠ 0 := by
  apply (c.residueMap_ne_zero_iff _).mpr
  apply c.not_dvd_lower hf
  apply mem_supported.mpr
  intro j hj
  have h2 : (j : ℕ) ≤ SkewCornerDescent.Matrix.polynomialSpan f :=
    Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hj
  have h3 : (j : ℕ) < c.top := by omega
  exact h3

section Pivot

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

set_option maxHeartbeats 1600000 in
/-- **The pivot weight of a gap spectator is fixed by every chart derivative of index at least
`p`.** -/
theorem spectator_pivot_killed {ω : MarkedInner} (hω : ω.IsLegal) (hp2 : 2 ≤ ω.period)
    (hhigh : ω.period ≤ (c.top : ℤ)) {M : ℕ} (hM : 2 ≤ M) (A d : ℕ+)
    (hA : (A : ℤ) = (M : ℤ) * ω.period + ω.width) (hdp : (A : ℤ) - ω.period < (d : ℤ))
    (hdA : d < A) (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hfix : δ (c.residueMap ((toCornerMark ω).modifiedGenerator (toCornerMark_isLegal hω)
      ⟨M, by omega⟩)) = 0)
    (hvals : ∀ k : ℕ+, k < A → δ (c.residueMap (MvPolynomial.X k)) = if k = d then 1 else 0)
    (j : ℕ+) (hj : ω.period ≤ (j : ℤ)) :
    residueChartDeriv c.top j (δ (c.residueMap (MvPolynomial.X A))) = 0 := by
  have hωc := toCornerMark_isLegal hω
  have hpz : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  set p := ω.period.toNat with hpdef
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw0 : (0 : ℤ) ≤ ω.width := by positivity
  have hM' : (2 : ℤ) ≤ M := by exact_mod_cast hM
  have hAp : ((M : ℤ) - 1) * ω.period ≤ (A : ℤ) - ω.period := by
    rw [hA]; nlinarith
  have hpd : (p : ℤ) ≤ d := by nlinarith
  have hpc : p ≤ (c.top : ℕ) := by exact_mod_cast hpz ▸ hhigh
  have hjp : p ≤ (j : ℕ) := by exact_mod_cast hpz ▸ hj
  set F := (toCornerMark ω).modifiedGenerator hωc ⟨M, by omega⟩ with hF
  -- the factors
  have hperc : (toCornerMark ω).period = ω.period := rfl
  have hwidc : (toCornerMark ω).width = ω.width := rfl
  obtain ⟨hAne, hBne, hCne, hTne⟩ := hωc.normal_factors_ne_zero
  have hspA : polynomialSpan ((toCornerMark ω).normalA hωc) < p := by
    have := hωc.normal_mark_spans.1.trans_lt (hwidc ▸ hperc ▸ hw)
    omega
  have hspB : polynomialSpan ((toCornerMark ω).normalB hωc) < p := by
    have := hωc.normal_mark_spans.2.trans_lt (hwidc ▸ hperc ▸ hw)
    omega
  have hp0 : 0 < ω.period := by omega
  have hspC : polynomialSpan ((toCornerMark ω).normalC hωc) < p := by
    have := hωc.normalC_span_le.trans_lt (max_lt (hperc ▸ hp0) (by rw [hwidc, hperc]; omega))
    omega
  have hspT : polynomialSpan ((toCornerMark ω).normalTheta hωc) < p := by
    have := hωc.normalTheta_span_le.trans_lt (max_lt (hperc ▸ hp0) (by rw [hwidc, hperc]; omega))
    omega
  have hAmem := mem_lowKernel_of_span hspA
  -- the top derivative of the generator
  have hAF_eq := hωc.pderiv_modifiedGenerator_top ⟨M, by omega⟩ A hA
  have hpAp : p ≤ (A : ℕ) := by
    have : (p : ℤ) ≤ A := by nlinarith
    exact_mod_cast this
  have hdN : p ≤ (d : ℕ) := by exact_mod_cast hpd
  have hAd0 : pderiv d ((toCornerMark ω).normalA hωc) = 0 := hAmem d hdN
  -- the derivative at the driver
  have hu : ((M * p + ω.width : ℕ) : ℤ) - p < (d : ℤ) := by
    push_cast; rw [hpz, ← hA]; exact hdp
  have hRd := rowSchur_pderiv_mem_lowKernel hω hp2 hM d hu
  have hd : pderiv d F ∈ lowKernel p := by
    have hFdef : F = (toCornerMark ω).normalA hωc ^ ((M : ℕ) - 1) *
        (toCornerMark ω).rowSchur hωc ⟨M, by omega⟩ := rfl
    rw [hFdef, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow, hAd0]
    simp only [smul_zero, mul_zero, add_zero]
    exact (lowKernel p).mul_mem ((lowKernel p).pow_mem hAmem _) hRd
  have hAF : pderiv A F ∈ lowKernel p := by
    rw [hAF_eq]
    refine (lowKernel p).mul_mem ((lowKernel p).pow_mem hAmem _) ((lowKernel p).mul_mem
      ((lowKernel p).pow_mem ((lowKernel p).neg_mem (lowKernel p).one_mem) _) ?_)
    exact (lowKernel p).mul_mem ((lowKernel p).mul_mem (mem_lowKernel_of_span hspT)
      ((lowKernel p).pow_mem (mem_lowKernel_of_span hspC) _))
      ((lowKernel p).pow_mem (mem_lowKernel_of_span hspB) _)
  have hne : c.residueMap (pderiv A F) ≠ 0 := by
    rw [hAF_eq]
    have hrA := residue_ne_zero_of_span c hpc hAne hspA
    have hrB := residue_ne_zero_of_span c hpc hBne hspB
    have hrC := residue_ne_zero_of_span c hpc hCne hspC
    have hrT := residue_ne_zero_of_span c hpc hTne hspT
    simp only [map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ hrA) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mul_ne_zero (mul_ne_zero hrT (pow_ne_zero _ hrC)) (pow_ne_zero _ hrB)))
  have hFvars : ∀ k ∈ F.vars, k ≤ A := by
    intro k hk
    have := hωc.modifiedGenerator_var_le ⟨M, by omega⟩ k hk
    have h2 : (k : ℤ) ≤ A := by
      rw [hA]; exact_mod_cast (show ((k : ℕ) : ℤ) ≤ _ from this)
    exact_mod_cast h2
  exact pivot_weight_killed c δ hpc j hjp F A d hFvars hdA hfix hvals hd hAF hne

end Pivot

/-- **A family spectator has the pivot values the weight argument reads.**  A derivation vanishing on
the letters below the driver `d` and equal to the Kronecker delta of `d` on every off-pivot letter
has the values `[k = d]` on the residue image of `X k` for every `k` below the first pivot
`A = M p + w` after `d`, when `A - p < d < A`. -/
theorem family_values_below_pivot {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {p w M : ℕ} (hw : w < p) (A d : ℕ+) (hA : (A : ℕ) = M * p + w)
    (hdp : (A : ℕ) < d + p) (hdA : d < A)
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hlow : ∀ k < (d : ℕ), δ (residuePhysicalLetters c k) = 0)
    (hoff : ∀ k : ℕ, k % p ≠ w → δ (residuePhysicalLetters c k) = if k = (d : ℕ) then 1 else 0)
    (hdmod : (d : ℕ) % p ≠ w) :
    ∀ k : ℕ+, k < A → δ (c.residueMap (MvPolynomial.X k)) = if k = d then 1 else 0 := by
  intro k hk
  have hlet : residuePhysicalLetters c (k : ℕ) = c.residueMap (MvPolynomial.X k) := by
    unfold residuePhysicalLetters
    rw [show (((k : ℕ) : ℕ) : ℤ) = ((k : ℕ+) : ℤ) from rfl, CornerGluing.hh_pnat k]
  rw [← hlet]
  have hkA : (k : ℕ) < A := hk
  by_cases hkd : k = d
  · subst hkd
    rw [hoff _ hdmod, if_pos rfl, if_pos rfl]
  · rw [if_neg hkd]
    have hne : (k : ℕ) ≠ d := fun h => hkd (PNat.coe_injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlow _ hlt
    · rw [hoff _ ?_, if_neg hne]
      intro hmod
      have hAmod : (A : ℕ) % p = w := by
        rw [hA, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
      have h1 : ((A : ℕ) - k) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq (hAmod.trans hmod.symm)
      have h2 : p ∣ (A : ℕ) - k := Nat.dvd_of_mod_eq_zero h1
      have h3 : 0 < (A : ℕ) - k := by omega
      have h4 := Nat.le_of_dvd h3 h2
      omega

end SkewRestorationBash
