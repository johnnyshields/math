/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly

/-!
# Residue of a matching head at the live pole (`lem:ordinary-live-cap`)

A spanning head whose affine monic pole is the selected root \(\alpha\) has the cleared residue
\(-uv\) with \(u=\rho(g^{-1}r)\) and \(v=\rho(l\,g)\), where \(r\) and \(l\) are the window series of
the placed anchor output and input.  Both factors have constant coefficient one and
\(uv=\rho(rl)\).  When the cap multiplier specializes to \(r\) at the pole, the factors are
\(1\) and \(\rho(rl)\), which is the source tensor.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

/-- When the cap multiplier specializes to the anchor output at the pole, the matching head's
residue is the source tensor: the output factor is one and the input factor is the product
\(\rho(rl)\). -/
theorem matching_head_source_tensor {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hroot : liveSchurRoot a rows cols B = α)
    (g : (PowerSeries L[X])ˣ) (hg : PowerSeries.constantCoeff (g : PowerSeries L[X]) = 1) :
    let H := affineHeadRaw w a
    let D := B.map (C : L →+* L[X])
    let ρ := evalRingHom α
    let r := PowerSeries.map ρ (windowSeries (placedAnchorOutput cols D
      (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ())))))
    let l := PowerSeries.map ρ (windowSeries (fun j => placedAnchorInput rows D
      (fun i => H (rows (Sum.inr ())) (cols (Sum.inl i))) j.rev))
    PowerSeries.map ρ (g : PowerSeries L[X]) = r →
    HasClearedLiveMatrix e α (normalizedInverse (liveGauge w e g)
      (embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹))
      (-coframeTensor w 1 (r * l)) := by
  intro H D ρ r l hgr
  obtain ⟨h, -, -, -⟩ := matching_head_cleared_live_matrix e he α a rows cols hr hc B hAB hroot g hg
  have hU : PowerSeries.map ρ (↑g⁻¹ : PowerSeries L[X]) * r = 1 := by
    rw [← hgr, ← map_mul, Units.inv_mul, map_one]
  have hV : l * PowerSeries.map ρ (g : PowerSeries L[X]) = r * l := by
    rw [hgr, mul_comm]
  have key : -coframeTensor w 1 (r * l) = -coframeTensor w
      (PowerSeries.map ρ (↑g⁻¹ : PowerSeries L[X]) * r) (l * PowerSeries.map ρ (g : PowerSeries L[X])) := by
    rw [hU, hV]
  rw [key]
  exact h

/-- A matching head together with a head carrying a zero cleared residue has the sum's residue
equal to the matching head's. -/
theorem cleared_live_matrix_add_zero (e : L[X] →+* K) (α : L)
    {Q Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (hQ : HasClearedLiveMatrix e α Q V) (hZ : HasClearedLiveMatrix e α Z 0) :
    HasClearedLiveMatrix e α (Q + Z) V := by
  simpa using cleared_live_matrix_add e α hQ hZ

/-- **The one-occurrence branch from its heads.**  The head of `σ` matches the selected root with
cap multiplier `gp`, whose image in the lower field is the cap gauge `g σ`, and its anchor output
is the coframe `r σ`.  The source `F` is a matching head whose multiplier specializes to its anchor
output, plus heads with zero residue; the other head of the pair also has zero residue. -/
theorem live_cap_branch_one_of_heads {I Is : Type*} [Fintype I] [DecidableEq I]
    [Fintype Is] [DecidableEq Is]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (F : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (H : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (g : Bool → (PowerSeries L)ˣ) (r : Bool → PowerSeries L) (S : PowerSeries L) (σ : Bool)
    -- the matching head of `σ`
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hroot : liveSchurRoot a rows cols B = α)
    (gp : (PowerSeries L[X])ˣ) (hgp : PowerSeries.constantCoeff (gp : PowerSeries L[X]) = 1)
    (hHσ : H σ = normalizedInverse (liveGauge w e gp)
      (embeddedNegativeInverse rows cols (((affineHeadRaw w a).submatrix rows cols).map e)⁻¹))
    (hgσ : g σ = Units.map (PowerSeries.map (evalRingHom α)).toMonoidHom gp)
    (hrσ : r σ = PowerSeries.map (evalRingHom α) (windowSeries (placedAnchorOutput cols
      (B.map (C : L →+* L[X]))
      (fun i => affineHeadRaw w a (rows (Sum.inl i)) (cols (Sum.inr ()))))))
    -- the other head of the pair
    (hZ : HasClearedLiveMatrix e α (H (!σ)) 0)
    -- the source
    (as : ℕ → L) (rowss colss : (Is ⊕ Unit) ↪ Fin (w + 1))
    (hrs : rowss (Sum.inr ()) = Fin.last w) (hcs : colss (Sum.inr ()) = 0) (Bs : Matrix Is Is L)
    (hABs : (Shields.toeplitzLower as (w + 1)).submatrix (rowss ∘ Sum.inl) (colss ∘ Sum.inl) * Bs = 1)
    (hroots : liveSchurRoot as rowss colss Bs = α)
    (gs : (PowerSeries L[X])ˣ) (hgs : PowerSeries.constantCoeff (gs : PowerSeries L[X]) = 1)
    (hgrs : PowerSeries.map (evalRingHom α) (gs : PowerSeries L[X]) =
      PowerSeries.map (evalRingHom α) (windowSeries (placedAnchorOutput colss
        (Bs.map (C : L →+* L[X]))
        (fun i => affineHeadRaw w as (rowss (Sum.inl i)) (colss (Sum.inr ()))))))
    (Fz : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hFz : HasClearedLiveMatrix e α Fz 0)
    (hFeq : F = normalizedInverse (liveGauge w e gs)
      (embeddedNegativeInverse rowss colss
        (((affineHeadRaw w as).submatrix rowss colss).map e)⁻¹) + Fz)
    (hS : S = PowerSeries.map (evalRingHom α) (windowSeries (placedAnchorOutput colss
        (Bs.map (C : L →+* L[X]))
        (fun i => affineHeadRaw w as (rowss (Sum.inl i)) (colss (Sum.inr ()))))) *
      PowerSeries.map (evalRingHom α) (windowSeries (fun j => placedAnchorInput rowss
        (Bs.map (C : L →+* L[X]))
        (fun i => affineHeadRaw w as (rowss (Sum.inr ())) (colss (Sum.inl i))) j.rev))) :
    LiveCapResidueBranch e α F H g r S := by
  obtain ⟨hHm, -, hv, -⟩ := matching_head_cleared_live_matrix e he α a rows cols hr hc B hAB hroot
    gp hgp
  have hFm := matching_head_source_tensor e he α as rowss colss hrs hcs Bs hABs hroots gs hgs hgrs
  refine .one σ (PowerSeries.map (evalRingHom α) (windowSeries (fun j => placedAnchorInput rows
      (B.map (C : L →+* L[X]))
      (fun i => affineHeadRaw w a (rows (Sum.inr ())) (cols (Sum.inl i))) j.rev)) *
      PowerSeries.map (evalRingHom α) (gp : PowerSeries L[X])) ?_ ?_ hZ hv
  · rw [hFeq, hS]
    exact cleared_live_matrix_add_zero e α hFm hFz
  · rw [hHσ, hgσ, hrσ]
    exact hHm

/-- **The two-occurrence branch from its heads.**  Both heads of the pair match the selected root.
Each source occurrence is a matching head whose multiplier specializes to its anchor output, and
each occurrence's output-input product agrees with the common series `S` through degree `w`. -/
theorem live_cap_branch_two_of_heads {I₀ I₁ Is₀ Is₁ : Type*} [Fintype I₀] [DecidableEq I₀]
    [Fintype I₁] [DecidableEq I₁] [Fintype Is₀] [DecidableEq Is₀] [Fintype Is₁] [DecidableEq Is₁]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (F : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (H : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (g : Bool → (PowerSeries L)ˣ) (r : Bool → PowerSeries L) (S : PowerSeries L)
    -- the two matching heads
    (a : Bool → ℕ → L)
    (rows₀ cols₀ : (I₀ ⊕ Unit) ↪ Fin (w + 1)) (rows₁ cols₁ : (I₁ ⊕ Unit) ↪ Fin (w + 1))
    (hr₀ : rows₀ (Sum.inr ()) = Fin.last w) (hc₀ : cols₀ (Sum.inr ()) = 0)
    (hr₁ : rows₁ (Sum.inr ()) = Fin.last w) (hc₁ : cols₁ (Sum.inr ()) = 0)
    (B₀ : Matrix I₀ I₀ L) (B₁ : Matrix I₁ I₁ L)
    (hAB₀ : (Shields.toeplitzLower (a false) (w + 1)).submatrix (rows₀ ∘ Sum.inl)
      (cols₀ ∘ Sum.inl) * B₀ = 1)
    (hAB₁ : (Shields.toeplitzLower (a true) (w + 1)).submatrix (rows₁ ∘ Sum.inl)
      (cols₁ ∘ Sum.inl) * B₁ = 1)
    (hroot₀ : liveSchurRoot (a false) rows₀ cols₀ B₀ = α)
    (hroot₁ : liveSchurRoot (a true) rows₁ cols₁ B₁ = α)
    (gp : Bool → (PowerSeries L[X])ˣ)
    (hgp : ∀ σ, PowerSeries.constantCoeff (gp σ : PowerSeries L[X]) = 1)
    (hH₀ : H false = normalizedInverse (liveGauge w e (gp false))
      (embeddedNegativeInverse rows₀ cols₀ (((affineHeadRaw w (a false)).submatrix rows₀ cols₀).map e)⁻¹))
    (hH₁ : H true = normalizedInverse (liveGauge w e (gp true))
      (embeddedNegativeInverse rows₁ cols₁ (((affineHeadRaw w (a true)).submatrix rows₁ cols₁).map e)⁻¹))
    (hg : ∀ σ, g σ = Units.map (PowerSeries.map (evalRingHom α)).toMonoidHom (gp σ))
    (hr₀' : r false = PowerSeries.map (evalRingHom α) (windowSeries (placedAnchorOutput cols₀
      (B₀.map (C : L →+* L[X]))
      (fun i => affineHeadRaw w (a false) (rows₀ (Sum.inl i)) (cols₀ (Sum.inr ()))))))
    (hr₁' : r true = PowerSeries.map (evalRingHom α) (windowSeries (placedAnchorOutput cols₁
      (B₁.map (C : L →+* L[X]))
      (fun i => affineHeadRaw w (a true) (rows₁ (Sum.inl i)) (cols₁ (Sum.inr ()))))))
    (hprod₀ : PowerSeries.trunc (w + 1) (r false *
      PowerSeries.map (evalRingHom α) (windowSeries (fun j => placedAnchorInput rows₀
        (B₀.map (C : L →+* L[X]))
        (fun i => affineHeadRaw w (a false) (rows₀ (Sum.inr ())) (cols₀ (Sum.inl i))) j.rev))) =
      PowerSeries.trunc (w + 1) S)
    (hprod₁ : PowerSeries.trunc (w + 1) (r true *
      PowerSeries.map (evalRingHom α) (windowSeries (fun j => placedAnchorInput rows₁
        (B₁.map (C : L →+* L[X]))
        (fun i => affineHeadRaw w (a true) (rows₁ (Sum.inr ())) (cols₁ (Sum.inl i))) j.rev))) =
      PowerSeries.trunc (w + 1) S)
    -- the source: two matching heads with the common product `S`
    (Fs₀ Fs₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hFs₀ : HasClearedLiveMatrix e α Fs₀ (-coframeTensor w 1 S))
    (hFs₁ : HasClearedLiveMatrix e α Fs₁ (-coframeTensor w 1 S))
    (hFeq : F = Fs₀ + Fs₁) :
    LiveCapResidueBranch e α F H g r S := by
  obtain ⟨hHm₀, -, hv₀, hp₀⟩ := matching_head_cleared_live_matrix e he α (a false) rows₀ cols₀
    hr₀ hc₀ B₀ hAB₀ hroot₀ (gp false) (hgp false)
  obtain ⟨hHm₁, -, hv₁, hp₁⟩ := matching_head_cleared_live_matrix e he α (a true) rows₁ cols₁
    hr₁ hc₁ B₁ hAB₁ hroot₁ (gp true) (hgp true)
  refine .two _ _ ?_ ?_ ?_ hv₀ hv₁ ?_ ?_
  · rw [hFeq, neg_add]
    exact cleared_live_matrix_add e α hFs₀ hFs₁
  · rw [hH₀, hg, hr₀']; exact hHm₀
  · rw [hH₁, hg, hr₁']; exact hHm₁
  · rw [hg false, hr₀']
    have h := hp₀
    refine Eq.trans ?_ (hr₀' ▸ hprod₀)
    exact congrArg (PowerSeries.trunc (w + 1)) h
  · rw [hg true, hr₁']
    have h := hp₁
    refine Eq.trans ?_ (hr₁' ▸ hprod₁)
    exact congrArg (PowerSeries.trunc (w + 1)) h

/-- **Coframes of a matching occurrence.**  If the head of `σ` matches the selected root and the
cleared residue of the source `F = H σ + H (!σ)` is the source tensor `-coframeTensor w 1 S`, with
`H (!σ)` of zero residue, then the cap multiplier of the matching head equals its anchor output
through degree `w` (`R_V = g_H|_{χ=0}`), and the output-input product `R_V L_V` equals `S` through
degree `w`, where `L_V` is the head's input series. -/
theorem matching_occurrence_coframes {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (F : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (H : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (g : Bool → (PowerSeries L)ˣ) (r : Bool → PowerSeries L) (S : PowerSeries L) (σ : Bool)
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hroot : liveSchurRoot a rows cols B = α)
    (gp : (PowerSeries L[X])ˣ) (hgp : PowerSeries.constantCoeff (gp : PowerSeries L[X]) = 1)
    (hHσ : H σ = normalizedInverse (liveGauge w e gp)
      (embeddedNegativeInverse rows cols (((affineHeadRaw w a).submatrix rows cols).map e)⁻¹))
    (hgσ : g σ = Units.map (PowerSeries.map (evalRingHom α)).toMonoidHom gp)
    (hrσ : r σ = PowerSeries.map (evalRingHom α) (windowSeries (placedAnchorOutput cols
      (B.map (C : L →+* L[X]))
      (fun i => affineHeadRaw w a (rows (Sum.inl i)) (cols (Sum.inr ()))))))
    (hZ : HasClearedLiveMatrix e α (H (!σ)) 0)
    (hpair : F = H σ + H (!σ))
    (hS : PowerSeries.constantCoeff S = 1)
    (hF : HasClearedLiveMatrix e α F (-coframeTensor w 1 S)) :
    let l := PowerSeries.map (evalRingHom α) (windowSeries (fun j => placedAnchorInput rows
      (B.map (C : L →+* L[X]))
      (fun i => affineHeadRaw w a (rows (Sum.inr ())) (cols (Sum.inl i))) j.rev))
    PowerSeries.trunc (w + 1) (g σ : PowerSeries L) = PowerSeries.trunc (w + 1) (r σ) ∧
    PowerSeries.trunc (w + 1) (r σ * l) = PowerSeries.trunc (w + 1) S := by
  intro l
  obtain ⟨hHm, hu, hv, -⟩ := matching_head_cleared_live_matrix e he α a rows cols hr hc B hAB
    hroot gp hgp
  have hHm' : HasClearedLiveMatrix e α (H σ)
      (-coframeTensor w ((↑(g σ)⁻¹ : PowerSeries L) * r σ) (l * (g σ : PowerSeries L))) := by
    rw [hHσ, hgσ, hrσ]
    exact hHm
  have hsum := cleared_live_matrix_add e α hHm' hZ
  rw [← hpair, add_zero] at hsum
  have ht := cleared_live_matrix_unique e he α hsum hF
  have htensor : coframeTensor w 1 S = coframeTensor w ((↑(g σ)⁻¹ : PowerSeries L) * r σ) (l * (g σ : PowerSeries L)) :=
    (neg_injective ht).symm
  have hu' : PowerSeries.constantCoeff ((↑(g σ)⁻¹ : PowerSeries L) * r σ) = 1 := by
    rw [hgσ, hrσ]; exact hu
  have hv' : PowerSeries.constantCoeff (l * (g σ : PowerSeries L)) = 1 := by
    rw [hgσ]; exact hv
  obtain ⟨h1, h2⟩ := trunc_factors_of_normalized_coframe_tensor_eq w (map_one _) hS hu' hv' htensor
  have hg : PowerSeries.trunc (w + 1) (g σ : PowerSeries L) = PowerSeries.trunc (w + 1) (r σ) := by
    have hh := congrArg (fun p : L[X] =>
      PowerSeries.trunc (w + 1) ((g σ : PowerSeries L) * (p : PowerSeries L))) h1
    simpa only [PowerSeries.trunc_mul_trunc, ← mul_assoc, Units.mul_inv, one_mul, mul_one] using
      hh
  refine ⟨hg, ?_⟩
  have h3 : PowerSeries.trunc (w + 1) (r σ * l) = PowerSeries.trunc (w + 1) ((g σ : PowerSeries L) * l) := by
    rw [mul_comm (r σ), mul_comm (g σ : PowerSeries L)]
    have := congrArg (fun p : L[X] => PowerSeries.trunc (w + 1) ((p : PowerSeries L) * l)) hg
    simpa only [PowerSeries.trunc_trunc_mul, PowerSeries.trunc_mul_trunc, mul_comm] using this.symm
  rw [h3, mul_comm]
  exact h2.symm

/-- **At least one matching occurrence.**  A source whose cleared residue is the source tensor
`-coframeTensor w 1 S` with `S` of constant coefficient one is nonzero at the pole.  If the source
is the sum of the mate's heads, some head therefore has a nonzero cleared residue.  The residue of
a nonmatching head is zero, so that head matches.  This is how a live site of the source gives a
count of matching occurrences of at least one. -/
theorem exists_head_residue_ne_zero {ι : Type*} [Fintype ι]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (F : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (H : ι → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (V : ι → Matrix (Fin (w + 1)) (Fin (w + 1)) L) (S : PowerSeries L)
    (hS : PowerSeries.constantCoeff S = 1)
    (hF : HasClearedLiveMatrix e α F (-coframeTensor w 1 S))
    (hH : ∀ i, HasClearedLiveMatrix e α (H i) (V i)) (hsum : F = ∑ i, H i) :
    ∃ i, V i ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hzero : HasClearedLiveMatrix e α (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) 0 :=
    hasClearedLiveMatrix_of_exact e α (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) L[X])
      (by simp) (by simp)
  have hall : ∀ T : Finset ι, HasClearedLiveMatrix e α (∑ i ∈ T, H i) 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hzero
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      have := cleared_live_matrix_add e α (hcon a ▸ hH a) ih
      simpa using this
  have hu := cleared_live_matrix_unique e he α (hsum ▸ hF) (hall Finset.univ)
  have h0 := congrFun (congrFun hu 0) (Fin.last w)
  simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last, hS] at h0

/-- The cleared residues of a finite family of heads add. -/
theorem hasClearedLiveMatrix_sum {ι : Type*} [Fintype ι] (e : L[X] →+* K) (α : L)
    (H : ι → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (V : ι → Matrix (Fin (w + 1)) (Fin (w + 1)) L)
    (hH : ∀ i, HasClearedLiveMatrix e α (H i) (V i)) :
    HasClearedLiveMatrix e α (∑ i, H i) (∑ i, V i) := by
  classical
  have hzero : HasClearedLiveMatrix e α (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) 0 :=
    hasClearedLiveMatrix_of_exact e α (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) L[X])
      (by simp) (by simp)
  have : ∀ T : Finset ι, HasClearedLiveMatrix e α (∑ i ∈ T, H i) (∑ i ∈ T, V i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hzero
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact cleared_live_matrix_add e α (hH a) ih
  exact this Finset.univ

variable [CharZero L]

open scoped Classical in
/-- **The number of matching heads equals the source's live count.**  The source is the sum of the
heads and has cleared residue `−c · coframeTensor w 1 S` with `constantCoeff S = 1`.  Each head
has cleared residue `0` (nonmatching) or `−coframeTensor w u v` with `u₀ = v_w = 1` (matching).
Comparing the `(0, last)` entries, the number of heads with nonzero residue is `c`. -/
theorem matching_head_count {ι : Type*} [Fintype ι]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L) (c : ℕ)
    (F : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (H : ι → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (V : ι → Matrix (Fin (w + 1)) (Fin (w + 1)) L) (S : PowerSeries L)
    (hS : PowerSeries.constantCoeff S = 1)
    (hF : HasClearedLiveMatrix e α F ((-(c : L)) • coframeTensor w 1 S))
    (hH : ∀ i, HasClearedLiveMatrix e α (H i) (V i)) (hsum : F = ∑ i, H i)
    (hform : ∀ i, V i = 0 ∨ ∃ u v : PowerSeries L, PowerSeries.constantCoeff u = 1 ∧
      PowerSeries.constantCoeff v = 1 ∧ V i = -coframeTensor w u v) :
    (Finset.univ.filter fun i => V i ≠ 0).card = c := by
  classical
  have hu := cleared_live_matrix_unique e he α (hsum ▸ hF) (hasClearedLiveMatrix_sum e α H V hH)
  have h0 := congrFun (congrFun hu 0) (Fin.last w)
  have hent : ∀ i, V i 0 (Fin.last w) = if V i = 0 then 0 else -1 := by
    intro i
    by_cases hz : V i = 0
    · simp [hz]
    · rw [if_neg hz]
      rcases hform i with h | ⟨u, v, hu1, hv1, h⟩
      · exact absurd h hz
      · rw [h]
        simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last,
          hu1, hv1]
  have hT : (coframeTensor w 1 S) 0 (Fin.last w) = 1 := by
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last, hS]
  rw [Matrix.smul_apply, hT, smul_eq_mul, mul_one, Matrix.sum_apply] at h0
  simp only [hent] at h0
  have h1 : (∑ i, if V i = 0 then (0 : L) else -1) = -((Finset.univ.filter fun i => V i ≠ 0).card : L) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    simp [Finset.filter_not]
  have h3 : ((Finset.univ.filter fun i => V i ≠ 0).card : L) = c := by
    have := h0.trans h1
    linear_combination this
  exact_mod_cast h3

end SkewRestorationBash
