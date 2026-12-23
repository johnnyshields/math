/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LastHeadAlg.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OddFeas
import SkewRestorationClock.Domino.PaddedTwist
import SkewRestorationClock.Domino.TildeGeneric

/-!
# The weak head block of a padded inverse is injective

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): "the cut weak head solve is unique".

Let `L` be a padded inverse of a lower triangular `M` on `(C, I)` over a field, with a cut at `x`
(`cnt I x = cnt C x`).  The square block `M[I ∩ [0,x], C ∩ [0,x]]` is invertible: its rows are
independent because `M L = 1` on `I` and `M` vanishes above the diagonal (`block_inj`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Finset Matrix SkewRestorationClock.Operators

variable {p : ℕ}

/-- **The weak head block is injective.** -/
theorem block_inj {K : Type*} [Field K] {M L : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse M L C I) (hlow : ∀ i c : Fin p, i < c → M i c = 0) {x : ℕ}
    (hcut : cnt I x = cnt C x) (z : Fin p → K)
    (hz : ∀ c : Fin p, (c ∉ C ∨ x < (c : ℕ)) → z c = 0)
    (hker : ∀ i ∈ I, (i : ℕ) ≤ x → ∑ c, M i c * z c = 0) : z = 0 := by
  classical
  set Ix := I.filter fun i : Fin p => (i : ℕ) ≤ x with hIx
  set Cx := C.filter fun c : Fin p => (c : ℕ) ≤ x with hCx
  have hcard : Fintype.card Ix = Fintype.card Cx := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have := hcut; unfold cnt at this; rw [hIx, hCx]; exact this
  let e : Ix ≃ Cx := Fintype.equivOfCardEq hcard
  let N : Matrix Ix Ix K := Matrix.of fun i i' => M i (e i' : Fin p)
  have hdet : N.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hvN⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hv
    let lam : Fin p → K := fun i => if h : i ∈ Ix then v ⟨i, h⟩ else 0
    have hlam : ∀ i : Ix, lam i = v i := fun i => by simp [lam, i.2]
    have hrow : ∀ c ∈ C, ∑ i ∈ Ix, lam i * M i c = 0 := by
      intro c hc
      by_cases hcx : (c : ℕ) ≤ x
      · have hcC : c ∈ Cx := mem_filter.mpr ⟨hc, hcx⟩
        obtain ⟨i', hi'⟩ : ∃ i', (e i' : Fin p) = c := ⟨e.symm ⟨c, hcC⟩, by simp⟩
        have := congrFun hvN i'
        simp only [Matrix.vecMul, dotProduct, N, Matrix.of_apply, Pi.zero_apply] at this
        rw [← hi', ← this, ← Finset.sum_coe_sort Ix]
        exact Finset.sum_congr rfl fun i _ => by rw [hlam i]
      · refine Finset.sum_eq_zero fun i hi => ?_
        have hix := (mem_filter.mp hi).2
        rw [hlow i c (by simp only [Fin.lt_def]; omega), mul_zero]
    funext i'
    have hI' : (i' : Fin p) ∈ I := (mem_filter.mp i'.2).1
    have h1 : ∑ c ∈ C, (∑ i ∈ Ix, lam i * M i c) * L c i' = 0 :=
      Finset.sum_eq_zero fun c hc => by rw [hrow c hc, zero_mul]
    have h2 : ∑ c ∈ C, (∑ i ∈ Ix, lam i * M i c) * L c i' =
        ∑ i ∈ Ix, lam i * (if i = (i' : Fin p) then 1 else 0) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hL.right i (mem_filter.mp hi).1 i' hI', Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [h2, Finset.sum_eq_single (i' : Fin p) (fun b _ hb => by simp [hb])
      (fun h => absurd i'.2 h)] at h1
    rw [hlam] at h1
    simpa using h1
  have hv : N *ᵥ (fun i : Ix => z (e i : Fin p)) = 0 := by
    funext i
    have hiI := mem_filter.mp i.2
    have := hker i hiI.1 hiI.2
    simp only [Matrix.mulVec, dotProduct, N, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    have e1 : ∑ i' : Ix, M i (e i' : Fin p) * z (e i' : Fin p) =
        ∑ c : Cx, M i (c : Fin p) * z (c : Fin p) :=
      Equiv.sum_comp e (fun c : Cx => M i (c : Fin p) * z (c : Fin p))
    rw [e1, Finset.sum_coe_sort Cx (fun c => M i c * z c)]
    refine Finset.sum_subset (fun c _ => mem_univ c) fun c _ hc => ?_
    rw [hz c (by
      by_contra hne
      push Not at hne
      exact hc (mem_filter.mpr ⟨hne.1, by omega⟩)), mul_zero]
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  funext c
  by_cases hc : c ∈ Cx
  · obtain ⟨i', hi'⟩ : ∃ i', (e i' : Fin p) = c := ⟨e.symm ⟨c, hc⟩, by simp⟩
    have := congrFun h0 i'
    rw [← hi']; simpa using this
  · exact hz c (by
      by_contra hne
      push Not at hne
      exact hc (mem_filter.mpr ⟨hne.1, by omega⟩))

open PowerSeries

/-- The level-2 residual vector of a finite signal `U` and a scaled cyclic signal `a û` that agree
below `2p`. -/
noncomputable def headDiff {K : Type*} [Field K] (p w : ℕ) (U û : K⟦X⟧) (a : K) (c : ℕ) : K :=
  if c ≤ w then coeff (2 * p + c) U - a * coeff (2 * p + c) û else 0

/-- **The convolution of the level-2 residual**: for `i ≤ w`, the head block applied to the
residual is the residual `[z^{2p+i}] 𝓗 (U - a û)`. -/
theorem head_conv {K : Type*} [Field K] {H : K⟦X⟧} {w : ℕ} {U û : K⟦X⟧} {a : K}
    (hUû : ∀ n, n < 2 * p → coeff n U = a * coeff n û) (i : Fin p) (hiw : (i : ℕ) ≤ w) :
    ∑ c : Fin p, toep p H i c * headDiff p w U û a c =
      coeff (2 * p + (i : ℕ)) (H * U) - a * coeff (2 * p + (i : ℕ)) (H * û) := by
  classical
  have hip := i.2
  set zt := headDiff p w U û a with hzt
  have h1 : ∑ c : Fin p, toep p H i c * zt c =
      ∑ j ∈ range ((i : ℕ) + 1), coeff j H * zt ((i : ℕ) - j) := by
    have e : ∀ c : Fin p, toep p H i c * zt c =
        (fun c : ℕ => if c ≤ (i : ℕ) then coeff ((i : ℕ) - c) H * zt c else 0) c := by
      intro c
      rw [toep, constM_phaseMat]
      by_cases h : (c : ℕ) ≤ i
      · simp [h]
      · simp [h]
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun c : ℕ => if c ≤ (i : ℕ) then coeff ((i : ℕ) - c) H * zt c
      else 0) p]
    rw [← Finset.sum_filter, ]
    have : (range p).filter (fun c => c ≤ (i : ℕ)) = range ((i : ℕ) + 1) := by
      ext c; simp only [mem_filter, mem_range]; omega
    rw [this]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show (i : ℕ) + 1 - 1 - j = (i : ℕ) - j by omega]
    rw [show (i : ℕ) - ((i : ℕ) - j) = j by omega]
  rw [h1, coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsplit : range (2 * p + (i : ℕ) + 1) = range ((i : ℕ) + 1) ∪
      Finset.Ico ((i : ℕ) + 1) (2 * p + (i : ℕ) + 1) := by
    ext j; simp only [mem_union, mem_range, mem_Ico]; omega
  have hdisj : Disjoint (range ((i : ℕ) + 1)) (Finset.Ico ((i : ℕ) + 1) (2 * p + (i : ℕ) + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [mem_range, mem_Ico] at hj1 hj2; omega
  simp only [Nat.succ_eq_add_one]
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ j ∈ Finset.Ico ((i : ℕ) + 1) (2 * p + (i : ℕ) + 1),
      (coeff j H * coeff (2 * p + (i : ℕ) - j) U -
        a * (coeff j H * coeff (2 * p + (i : ℕ) - j) û)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := mem_Ico.mp hj
    rw [hUû _ (by omega)]; ring
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  simp only [hzt, headDiff]
  rw [if_pos (by omega)]
  have : 2 * p + (i : ℕ) - j = 2 * p + ((i : ℕ) - j) := by omega
  rw [this]; ring

/-- **The third level, with a given residual.**  If a vector `y` supported on the allowed phases
`C` up to `w` solves the head block against the residual of the prohibited rows `i ≤ w`, it is the
level-2 difference of the signals. -/
theorem third_level_sol {K : Type*} [Field K] (hp : 0 < p) {H : K⟦X⟧}
    {Lc : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (toep p H) Lc C I) {w : ℕ} (hcut : cnt I w = cnt C w)
    {U û : K⟦X⟧} {a : K} (hUû : ∀ n, n < 2 * p → coeff n U = a * coeff n û)
    (hUs : ∀ c : Fin p, (c : ℕ) ≤ w → c ∉ C → coeff (2 * p + c) U = 0)
    (hûs : ∀ c : Fin p, c ∉ C → coeff (2 * p + c) û = 0) (y : Fin p → K)
    (hy : ∀ c : Fin p, (c ∉ C ∨ w < (c : ℕ)) → y c = 0)
    (hres : ∀ i ∈ I, (i : ℕ) ≤ w → ∑ c : Fin p, toep p H i c * y c =
      coeff (2 * p + (i : ℕ)) (H * U) - a * coeff (2 * p + (i : ℕ)) (H * û)) :
    ∀ c : Fin p, (c : ℕ) ≤ w →
      coeff (2 * p + c) U - a * coeff (2 * p + c) û = y c := by
  classical
  have hlow : ∀ i c : Fin p, i < c → toep p H i c = 0 := by
    intro i c h
    rw [toep, constM_phaseMat, if_neg (by simp only [Fin.lt_def] at h; omega)]
  have hz : ∀ c : Fin p, (c ∉ C ∨ w < (c : ℕ)) →
      headDiff p w U û a c - y c = 0 := by
    intro c hc
    rw [hy c hc]
    simp only [headDiff]
    by_cases hcw : (c : ℕ) ≤ w
    · rw [if_pos hcw]
      rcases hc with hc | hc
      · rw [hUs c hcw hc, hûs c hc]; ring
      · omega
    · rw [if_neg hcw]; ring
  have hker : ∀ i ∈ I, (i : ℕ) ≤ w →
      ∑ c : Fin p, toep p H i c * (headDiff p w U û a c - y c) = 0 := by
    intro i hi hiw
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [head_conv hUû i hiw, hres i hi hiw]; ring
  have := block_inj hL hlow hcut (fun c => headDiff p w U û a c - y c) hz hker
  intro c hc
  have h3 := congrFun this c
  simp only [headDiff, if_pos hc, Pi.zero_apply] at h3
  exact sub_eq_zero.mp h3

/-- **The third level.**  Let a finite signal `U` and a cyclic signal `û` (scaled by `a`) agree below
`2p`, both be supported on the allowed phases `C` at positions `2p + c`, `c ≤ w`, and have
`H U`, `H û` vanishing at the positions `2p + i` for the prohibited outputs `i ≤ w`.  If the
neutral lists have a cut after `w`, they agree at the positions `2p + c`, `c ≤ w`. -/
theorem third_level {K : Type*} [Field K] (hp : 0 < p) {H : K⟦X⟧} {Lc : Matrix (Fin p) (Fin p) K}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (toep p H) Lc C I) {w : ℕ}
    (hcut : cnt I w = cnt C w) {U û : K⟦X⟧} {a : K}
    (hUû : ∀ n, n < 2 * p → coeff n U = a * coeff n û)
    (hUs : ∀ c : Fin p, (c : ℕ) ≤ w → c ∉ C → coeff (2 * p + c) U = 0)
    (hûs : ∀ c : Fin p, c ∉ C → coeff (2 * p + c) û = 0)
    (hUv : ∀ i ∈ I, (i : ℕ) ≤ w → coeff (2 * p + i) (H * U) = 0)
    (hûv : ∀ i ∈ I, (i : ℕ) ≤ w → coeff (2 * p + i) (H * û) = 0) :
    ∀ c : Fin p, (c : ℕ) ≤ w → coeff (2 * p + c) U = a * coeff (2 * p + c) û := by
  classical
  have hlow : ∀ i c : Fin p, i < c → toep p H i c = 0 := by
    intro i c h
    rw [toep, constM_phaseMat, if_neg (by simp only [Fin.lt_def] at h; omega)]
  let zt : ℕ → K := fun c => if c ≤ w then coeff (2 * p + c) U - a * coeff (2 * p + c) û else 0
  have hz : ∀ c : Fin p, (c ∉ C ∨ w < (c : ℕ)) → zt c = 0 := by
    intro c hc
    simp only [zt]
    by_cases hcw : (c : ℕ) ≤ w
    · rw [if_pos hcw]
      rcases hc with hc | hc
      · rw [hUs c hcw hc, hûs c hc]; ring
      · omega
    · rw [if_neg hcw]
  have hker : ∀ i ∈ I, (i : ℕ) ≤ w → ∑ c : Fin p, toep p H i c * zt c = 0 := by
    intro i hi hiw
    have hip := i.2
    have h1 : ∑ c : Fin p, toep p H i c * zt c = ∑ j ∈ range ((i : ℕ) + 1), coeff j H * zt ((i : ℕ) - j) := by
      have e : ∀ c : Fin p, toep p H i c * zt c =
          (fun c : ℕ => if c ≤ (i : ℕ) then coeff ((i : ℕ) - c) H * zt c else 0) c := by
        intro c
        rw [toep, constM_phaseMat]
        by_cases h : (c : ℕ) ≤ i
        · simp [h]
        · simp [h]
      simp only [e]
      rw [Fin.sum_univ_eq_sum_range (fun c : ℕ => if c ≤ (i : ℕ) then coeff ((i : ℕ) - c) H * zt c
        else 0) p]
      rw [← Finset.sum_filter, ]
      have : (range p).filter (fun c => c ≤ (i : ℕ)) = range ((i : ℕ) + 1) := by
        ext c; simp only [mem_filter, mem_range]; omega
      rw [this]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [show (i : ℕ) + 1 - 1 - j = (i : ℕ) - j by omega]
      rw [show (i : ℕ) - ((i : ℕ) - j) = j by omega]
    have h2 : coeff (2 * p + (i : ℕ)) (H * U) - a * coeff (2 * p + (i : ℕ)) (H * û) = 0 := by
      rw [hUv i hi hiw, hûv i hi hiw]; ring
    rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, ← Finset.sum_sub_distrib]
      at h2
    rw [h1, ← h2]
    have hsplit : range (2 * p + (i : ℕ) + 1) = range ((i : ℕ) + 1) ∪
        Finset.Ico ((i : ℕ) + 1) (2 * p + (i : ℕ) + 1) := by
      ext j; simp only [mem_union, mem_range, mem_Ico]; omega
    have hdisj : Disjoint (range ((i : ℕ) + 1)) (Finset.Ico ((i : ℕ) + 1) (2 * p + (i : ℕ) + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [mem_range, mem_Ico] at hj1 hj2; omega
    simp only [Nat.succ_eq_add_one]
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ j ∈ Finset.Ico ((i : ℕ) + 1) (2 * p + (i : ℕ) + 1),
        (coeff j H * coeff (2 * p + (i : ℕ) - j) U - a * (coeff j H * coeff (2 * p + (i : ℕ) - j) û)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := mem_Ico.mp hj
      rw [hUû _ (by omega)]; ring
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    simp only [zt]
    rw [if_pos (by omega)]
    have : 2 * p + (i : ℕ) - j = 2 * p + ((i : ℕ) - j) := by omega
    rw [this]; ring
  have := block_inj hL hlow hcut (fun c => zt c) hz hker
  intro c hc
  have h3 := congrFun this c
  simp only [zt, if_pos hc, Pi.zero_apply] at h3
  exact sub_eq_zero.mp h3

/-- **The discrepancy of the signals on the last head.**  Let the neutral lists have a cut after `w`
(`Lc (·, w) = 0` if `w ∉ I`).  If the finite rows `2p + i`, `i < w`, vanish for `𝓗 U` and
the cyclic signal solves all the neutral rows, then at the positions `2p + c`, `c ≤ w`,
`U - a û` is `[z^{2p+w}] 𝓗 U` times the column `w` of the neutral inverse. -/
theorem last_head_disc {K : Type*} [Field K] (hp : 0 < p) {H : K⟦X⟧}
    {Lc : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (toep p H) Lc C I) {w : ℕ} (hw : w < p)
    (hcut : cnt I w = cnt C w) {U û : K⟦X⟧} {a : K}
    (hUû : ∀ n, n < 2 * p → coeff n U = a * coeff n û)
    (hUs : ∀ c : Fin p, (c : ℕ) ≤ w → c ∉ C → coeff (2 * p + c) U = 0)
    (hûs : ∀ c : Fin p, c ∉ C → coeff (2 * p + c) û = 0)
    (hUv : ∀ i ∈ I, (i : ℕ) < w → coeff (2 * p + i) (H * U) = 0)
    (hûv : ∀ i ∈ I, (i : ℕ) ≤ w → coeff (2 * p + i) (H * û) = 0) :
    ∀ c : Fin p, (c : ℕ) ≤ w → coeff (2 * p + c) U - a * coeff (2 * p + c) û =
      coeff (2 * p + w) (H * U) * Lc c ⟨w, hw⟩ := by
  classical
  intro c0 hc0
  have key := third_level_sol hp hL hcut hUû hUs hûs
    (fun c => if (c : ℕ) ≤ w then coeff (2 * p + w) (H * U) * Lc c ⟨w, hw⟩ else 0) ?_ ?_ c0 hc0
  · rw [key, if_pos hc0]
  · intro c hc
    by_cases hcw : (c : ℕ) ≤ w
    · rw [if_pos hcw]
      rcases hc with hc | hc
      · rw [hL.row_eq_zero c hc, mul_zero]
      · omega
    · rw [if_neg hcw]
  · intro i hi hiw
    have h1 : ∑ c : Fin p, toep p H i c *
        (if (c : ℕ) ≤ w then coeff (2 * p + w) (H * U) * Lc c ⟨w, hw⟩ else 0) =
        coeff (2 * p + w) (H * U) * ∑ c : Fin p, toep p H i c * Lc c ⟨w, hw⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hcw : (c : ℕ) ≤ w
      · rw [if_pos hcw]; ring
      · have : toep p H i c = 0 := by
          rw [toep, constM_phaseMat, if_neg (by omega)]
        rw [if_neg hcw, this]; ring
    have h2 : ∑ c : Fin p, toep p H i c * Lc c ⟨w, hw⟩ = if i = ⟨w, hw⟩ then 1 else 0 := by
      have := (hL.mul_apply_right i ⟨w, hw⟩)
      rw [Matrix.mul_apply] at this
      rw [this]
      by_cases hwI : (⟨w, hw⟩ : Fin p) ∈ I
      · rw [hL.right i hi _ hwI]
      · have hne : ¬ i = ⟨w, hw⟩ := fun h => hwI (h ▸ hi)
        rw [if_neg hne]
        exact Finset.sum_eq_zero fun c _ => by rw [hL.col_eq_zero c _ hwI, mul_zero]
    rw [h1, h2]
    by_cases hiw' : (i : ℕ) = w
    · have : i = ⟨w, hw⟩ := Fin.ext hiw'
      rw [if_pos this, hûv i hi hiw, mul_one, mul_zero, sub_zero, ← hiw']
    · have : ¬ i = ⟨w, hw⟩ := fun h => hiw' (by rw [h])
      rw [if_neg this, hUv i hi (by omega), hûv i hi hiw]; ring

/-- **Rows up to a cut vanish beyond it**: for a padded inverse of a lower triangular matrix with a
cut after `x`, `L c i = 0` for `c ≤ x < i`. -/
theorem L_cut_zero {K : Type*} [Field K] {M L : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse M L C I) (hlow : ∀ i c : Fin p, i < c → M i c = 0) {x : ℕ}
    (hcut : cnt I x = cnt C x) {c i' : Fin p} (hcx : (c : ℕ) ≤ x) (hxi : x < (i' : ℕ)) :
    L c i' = 0 := by
  classical
  have := block_inj hL hlow hcut (fun c => if (c : ℕ) ≤ x then L c i' else 0) ?_ ?_
  · have h3 := congrFun this c
    simpa [hcx] using h3
  · intro c hc
    by_cases hcx' : (c : ℕ) ≤ x
    · rcases hc with hc | hc
      · simp [hcx', hL.row_eq_zero c hc i']
      · omega
    · simp [hcx']
  · intro i hi hix
    have h1 : ∑ c : Fin p, M i c * (if (c : ℕ) ≤ x then L c i' else 0) =
        ∑ c : Fin p, M i c * L c i' := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hcx' : (c : ℕ) ≤ x
      · simp [hcx']
      · have : M i c = 0 := hlow i c (by simp only [Fin.lt_def]; omega)
        simp [hcx', this]
    rw [h1]
    have h2 := hL.mul_apply_right i i'
    rw [Matrix.mul_apply] at h2
    rw [h2]
    by_cases hi' : i' ∈ I
    · rw [hL.right i hi i' hi', if_neg]
      intro h; subst h; omega
    · exact Finset.sum_eq_zero fun c _ => by rw [hL.col_eq_zero c i' hi', mul_zero]

end SkewRestorationClock.Domino
