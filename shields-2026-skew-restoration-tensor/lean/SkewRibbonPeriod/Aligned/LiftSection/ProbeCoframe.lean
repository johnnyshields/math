-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/ProbeCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/ProbeCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/ProbeCoframe.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.SectionSeries
import SkewRibbonPeriod.Aligned.LiftSection.SchurComplement

/-!
# The row-probe coframe at the empty section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:empty-section`): on every row probe the complete
coframe is `G†/S`, the residual at the top pivot is `Y_j`, and so the source determinant is the
proper determinant times `Y_j`.

`evalSeries H` is the ring homomorphism `Λ → K` sending `h_m` to the coefficient of `z^m` in `H`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing MvPolynomial

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The raw labels read off a series: `h_m ↦ [z^m] H`. -/
noncomputable def evalSeries (H : K⟦X⟧) : Lambda →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) fun k => coeff (k : ℕ) H

theorem evalSeries_hh {H : K⟦X⟧} (hH : constantCoeff H = 1) (m : ℤ) :
    evalSeries H (hh m) = if m < 0 then 0 else coeff m.toNat H := by
  unfold hh
  split_ifs with h
  · simp
  · unfold hPos
    split_ifs with h0
    · simp only [evalSeries, MvPolynomial.coe_eval₂Hom]
      exact MvPolynomial.eval₂_X _ _ _
    · have : m.toNat = 0 := by omega
      simp [this, coeff_zero_eq_constantCoeff, hH]


section Series

variable {q : ℕ} (hq : q ≠ 0) {g l Y S : K⟦X⟧}

/-- The inverse of `S(z^q)`. -/
noncomputable def invExpand (q : ℕ) (hq : q ≠ 0) (S : K⟦X⟧) : K⟦X⟧ := (expand q hq S)⁻¹

theorem invExpand_eq (hS : constantCoeff S = 1) : invExpand q hq S = expand q hq S⁻¹ := by
  rw [invExpand, PowerSeries.inv_eq_iff_mul_eq_one (by simp [hS])]
  rw [← map_mul, PowerSeries.inv_mul_cancel _ (by simp [hS])]
  simp

theorem expand_mul_invExpand (hS : constantCoeff S = 1) :
    expand q hq S * invExpand q hq S = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [hS])

theorem coeff_invExpand (hS : constantCoeff S = 1) (n : ℕ) :
    coeff n (invExpand q hq S) = if q ∣ n then coeff (n / q) S⁻¹ else 0 := by
  rw [invExpand_eq hq hS, coeff_expand]

/-- A series of degree below `q`, times `1 / S(z^q)`: the coefficient at `r + m q`. -/
theorem coeff_mul_invExpand (hS : constantCoeff S = 1) {a : K⟦X⟧}
    (ha : ∀ k, q ≤ k → coeff k a = 0) (n : ℕ) :
    coeff n (a * invExpand q hq S) = coeff (n % q) a * coeff (n / q) S⁻¹ := by
  have hq' : 0 < q := Nat.pos_of_ne_zero hq
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n % q, q * (n / q))]
  · simp only
    rw [coeff_invExpand hq hS, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hq']
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.mem_antidiagonal] at hxy
    simp only at hxy ⊢
    by_cases hx : q ≤ x
    · rw [ha x hx, zero_mul]
    · rw [coeff_invExpand hq hS]
      by_cases hy : q ∣ y
      · exfalso
        obtain ⟨c, rfl⟩ := hy
        apply hne
        have h1 : n % q = x := by
          rw [← hxy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : n / q = c := by
          rw [← hxy, Nat.add_mul_div_left _ _ hq', Nat.div_eq_of_lt (by omega), zero_add]
        rw [h1, h2]
      · rw [if_neg hy, mul_zero]
  · intro h
    exfalso; apply h
    rw [Finset.mem_antidiagonal]
    simp only
    have := Nat.mod_add_div n q
    omega

end Series


section Probe

variable {q : ℕ} (hq : q ≠ 0) {g l Y S : K⟦X⟧}

/-- The native coframe `G†/S = 1 + (g - 1)/S(z^q)` of the row probes. -/
noncomputable def probeCoframe (q : ℕ) (hq : q ≠ 0) (g S : K⟦X⟧) : K⟦X⟧ :=
  1 + (g - 1) * invExpand q hq S

theorem probeCoframe_eq (hg : constantCoeff g = 1) (hS : constantCoeff S = 1) :
    emptySectionG q hq g S * invExpand q hq S = probeCoframe q hq g S := by
  unfold emptySectionG probeCoframe
  have := expand_mul_invExpand hq hS
  linear_combination this

/-- **The residual series of the probe.**  `H† (G†/S) = (l - 1)/S + Y(z^q)`. -/
theorem emptySectionH_mul_probeCoframe (hg : constantCoeff g = 1) (hS : constantCoeff S = 1) :
    emptySectionH q hq g l Y S * probeCoframe q hq g S =
      (l - 1) * invExpand q hq S + expand q hq Y := by
  rw [← probeCoframe_eq hq hg hS, ← mul_assoc, emptySectionH_mul_G hg hS]
  unfold emptySectionNum
  have := expand_mul_invExpand hq hS
  linear_combination (expand q hq Y) * this

theorem coeff_probeCoframe (hS : constantCoeff S = 1) (hgd : ∀ k, q ≤ k → coeff k g = 0)
    {n : ℕ} (hn : n ≠ 0) :
    coeff n (probeCoframe q hq g S) = coeff (n % q) (g - 1) * coeff (n / q) S⁻¹ := by
  unfold probeCoframe
  rw [map_add, PowerSeries.coeff_one, if_neg hn, zero_add]
  exact coeff_mul_invExpand hq hS (fun k hk => by
    rw [map_sub, hgd k hk, PowerSeries.coeff_one, if_neg (by omega)]; simp) n

theorem coeff_residual (hS : constantCoeff S = 1) (hld : ∀ k, q ≤ k → coeff k l = 0) (n : ℕ) :
    coeff n ((l - 1) * invExpand q hq S + expand q hq Y) =
      coeff (n % q) (l - 1) * coeff (n / q) S⁻¹ + (if q ∣ n then coeff (n / q) Y else 0) := by
  rw [map_add, coeff_mul_invExpand hq hS (fun k hk => by
    rw [map_sub, hld k hk, PowerSeries.coeff_one, if_neg (by have := Nat.pos_of_ne_zero hq; omega)]; simp) n,
    coeff_expand]

end Probe


section Main

variable {n : ℕ} (P : Profile n) {q j : ℕ} (hq : q ≠ 0) (XE YE : Finset ℤ)
  {g l Y S : K⟦X⟧}

/-- The shape of the beta lists of the row probe, read from the lists of `E`. -/
structure ProbeShape (P : Profile n) (q j : ℕ) (XE YE : Finset ℤ) : Prop where
  X : ∀ x, x ∈ Finset.univ.image P.xi ↔
    x = j * q ∨ ∃ t : ℕ, t < j ∧ ∃ y ∈ XE, y ≠ q ∧ x = y + t * q
  Y : ∀ y, y ∈ Finset.univ.image P.zeta ↔
    y = 0 ∨ ∃ t : ℕ, t < j ∧ ∃ z ∈ YE, z ≠ 0 ∧ y = z + t * q
  XE : ∀ y ∈ XE, y ≠ q → 1 ≤ y ∧ y < q
  YE : ∀ z ∈ YE, z ≠ 0 → 1 ≤ z ∧ z < q

/-- The coefficient hypotheses on the lower coframe `g` and its image `l`. -/
structure SectionData (q : ℕ) (XE YE : Finset ℤ) (g l : K⟦X⟧) : Prop where
  g1 : constantCoeff g = 1
  l1 : constantCoeff l = 1
  gdeg : ∀ k, q ≤ k → coeff k g = 0
  ldeg : ∀ k, q ≤ k → coeff k l = 0
  gsupp : ∀ k : ℕ, k ≠ 0 → coeff k g ≠ 0 → (k : ℤ) ∈ YE
  lrows : ∀ y ∈ XE, y ≠ q → coeff y.toNat l = 0

theorem ProbeShape.xi_zero (hs : ProbeShape P q j XE YE) (hj : 1 ≤ j) (hq' : 0 < q) :
    P.xi 0 = j * q := by
  have h1 : (j : ℤ) * q ∈ Finset.univ.image P.xi := (hs.X _).2 (Or.inl rfl)
  obtain ⟨i, hi⟩ := Finset.mem_image.1 h1
  have h2 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have h3 : P.xi 0 ∈ Finset.univ.image P.xi := Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
  rcases (hs.X _).1 h3 with h | ⟨t, ht, y, hy, hyq, h⟩
  · exact h
  · exfalso
    have := hs.XE y hy hyq
    have ht' : (t : ℤ) + 1 ≤ j := by exact_mod_cast ht
    have hq0 : (0 : ℤ) < q := by exact_mod_cast hq'
    nlinarith

end Main


section Rows

variable {n : ℕ} {P : Profile n} {q j : ℕ} (hq : q ≠ 0) {XE YE : Finset ℤ} {g l Y S : K⟦X⟧}

/-- A nonzero coefficient of `G†/S` below the top sits at a column of the probe. -/
theorem probeCoframe_support (hs : ProbeShape P q j XE YE) (hd : SectionData q XE YE g l)
    (hS : constantCoeff S = 1) {k : ℕ} (hk : coeff k (probeCoframe q hq g S) ≠ 0)
    (hkj : k ≤ j * q) : (k : ℤ) ∈ Finset.univ.image P.zeta := by
  have hq' : 0 < q := Nat.pos_of_ne_zero hq
  by_cases hk0 : k = 0
  · subst hk0; rw [hs.Y]; left; simp
  · rw [coeff_probeCoframe hq hS hd.gdeg hk0] at hk
    have h1 : coeff (k % q) (g - 1) ≠ 0 := left_ne_zero_of_mul hk
    have h2 : k % q ≠ 0 := by
      intro h0; apply h1; rw [h0, map_sub]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hd.g1]
    have h3 : coeff (k % q) g ≠ 0 := by
      intro h0; apply h1; rw [map_sub, h0, PowerSeries.coeff_one, if_neg h2]; simp
    have h4 := hd.gsupp _ h2 h3
    have h5 := hs.YE _ h4 (by exact_mod_cast h2)
    rw [hs.Y]; right
    refine ⟨k / q, ?_, _, h4, by exact_mod_cast h2, ?_⟩
    · by_contra hlt
      have : j ≤ k / q := by omega
      have h6 : j * q ≤ (k / q) * q := Nat.mul_le_mul_right q this
      have h7 := Nat.mod_add_div k q
      have h8 : k % q < q := Nat.mod_lt _ hq'
      have : 1 ≤ k % q := Nat.pos_of_ne_zero h2
      nlinarith
    · have h7 := Nat.mod_add_div k q
      have key : ∀ r m : ℕ, k = r + q * m → (k : ℤ) = r + m * q := by
        intro r m h; rw [h]; push_cast; ring
      linarith [key (k % q) (k / q) h7.symm]

/-- **The column sum is a coefficient of the product.** -/
theorem probe_sum_cols (hs : ProbeShape P q j XE YE) (hd : SectionData q XE YE g l)
    (hS : constantCoeff S = 1) {H : K⟦X⟧} {x : ℤ} (hx0 : 0 ≤ x) (hxj : x ≤ j * q) :
    ∑ i, coeff (P.zeta i).toNat (probeCoframe q hq g S) *
        (if x - P.zeta i < 0 then 0 else coeff (x - P.zeta i).toNat H) =
      coeff x.toNat (probeCoframe q hq g S * H) := by
  set Gs := probeCoframe q hq g S
  set F : ℤ → K := fun z =>
    coeff z.toNat Gs * (if x - z < 0 then 0 else coeff (x - z).toNat H) with hF
  have e1 : ∑ i, coeff (P.zeta i).toNat Gs *
        (if x - P.zeta i < 0 then 0 else coeff (x - P.zeta i).toNat H) =
      ∑ z ∈ Finset.univ.image P.zeta, F z := by
    rw [Finset.sum_image (fun a _ b _ h => P.zeta_strictAnti.injective h)]
  rw [e1]
  have e2 : coeff x.toNat (Gs * H) = ∑ z ∈ (Finset.range (x.toNat + 1)).image (fun k : ℕ => (k : ℤ)), F z := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < x.toNat + 1 := Finset.mem_range.1 hk
    simp only [hF, Int.toNat_natCast]
    rw [if_neg (by omega)]
    congr 3
    omega
  rw [e2]
  set Yset := Finset.univ.image P.zeta
  set T := (Finset.range (x.toNat + 1)).image (fun k : ℕ => (k : ℤ))
  have hsub1 : ∑ z ∈ Yset, F z = ∑ z ∈ Yset ∪ T, F z := by
    refine Finset.sum_subset Finset.subset_union_left fun z hz hzY => ?_
    have hzT : z ∈ T := (Finset.mem_union.1 hz).resolve_left hzY
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hzT
    have hk' : k < x.toNat + 1 := Finset.mem_range.1 hk
    simp only [hF]
    by_cases hc : coeff k Gs = 0
    · simp [hc]
    · exfalso; apply hzY
      exact probeCoframe_support hq hs hd hS hc (by omega)
  have hsub2 : ∑ z ∈ T, F z = ∑ z ∈ Yset ∪ T, F z := by
    refine Finset.sum_subset Finset.subset_union_right fun z hz hzT => ?_
    have hzY : z ∈ Yset := (Finset.mem_union.1 hz).resolve_right hzT
    simp only [hF]
    have hz0 : 0 ≤ z := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hzY
      exact P.zeta_nonneg i
    have : x < z := by
      by_contra hle
      apply hzT
      refine Finset.mem_image.2 ⟨z.toNat, Finset.mem_range.2 (by omega), by omega⟩
    rw [if_pos (by omega), mul_zero]
  exact hsub1.trans hsub2.symm

end Rows


section Calibration

variable {n : ℕ} {P : Profile n} {q j : ℕ} (hq : q ≠ 0) {XE YE : Finset ℤ} {g l Y S : K⟦X⟧}

theorem emptySectionH_const (hg : constantCoeff g = 1) (hl : constantCoeff l = 1)
    (hY : constantCoeff Y = 1) (hS : constantCoeff S = 1) :
    constantCoeff (emptySectionH q hq g l Y S) = 1 := by
  have h := emptySectionH_mul_G (hq := hq) (l := l) (Y := Y) hg hS
  have := congrArg PowerSeries.constantCoeff h
  simp [emptySectionNum, emptySectionG, hg, hl, hY, hS] at this
  simpa using this

theorem probeCoframe_const (hg : constantCoeff g = 1) :
    constantCoeff (probeCoframe q hq g S) = 1 := by
  unfold probeCoframe
  rw [map_add, map_mul, map_sub, hg]
  simp

/-- **The source determinant of the row probe at the empty section.**
`φ(s_{P_j}) = (-1)^n det A · Y_j`, where `A` is the proper matrix of the probe at `φ`. -/
theorem eval_schur_probe (hs : ProbeShape P q j XE YE) (hd : SectionData q XE YE g l)
    (hj : 1 ≤ j) (hY : constantCoeff Y = 1) (hS : constantCoeff S = 1) :
    evalSeries (emptySectionH q hq g l Y S) P.schur = (-1) ^ n *
      ((jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map
        (evalSeries (emptySectionH q hq g l Y S))).det * coeff j Y := by
  have hq' : 0 < q := Nat.pos_of_ne_zero hq
  set H := emptySectionH q hq g l Y S with hHdef
  have hH0 : constantCoeff H = 1 := emptySectionH_const hq hd.g1 hd.l1 hY hS
  set Gs := probeCoframe q hq g S with hGs
  have hxi0 := ProbeShape.xi_zero P XE YE hs hj hq'
  have hres := emptySectionH_mul_probeCoframe hq (l := l) (Y := Y) hd.g1 hS
  have hcol : ∀ x : ℤ, 0 ≤ x → x ≤ j * q →
      ∑ i, coeff (P.zeta i).toNat Gs *
        (if x - P.zeta i < 0 then 0 else coeff (x - P.zeta i).toNat H) =
      coeff x.toNat ((l - 1) * invExpand q hq S + expand q hq Y) := by
    intro x hx0 hxj
    rw [probe_sum_cols hq hs hd hS hx0 hxj, mul_comm, hres]
  have hsum : ∀ x : ℤ, 0 ≤ x → x ≤ j * q →
      ∑ i, coeff (P.zeta i).toNat Gs * evalSeries H (hh (x - P.zeta i)) =
      coeff x.toNat ((l - 1) * invExpand q hq S + expand q hq Y) := by
    intro x hx0 hxj
    rw [← hcol x hx0 hxj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalSeries_hh hH0]
  have := eval_schur_eq_of_coframe P (evalSeries H) (fun i => coeff (P.zeta i).toNat Gs)
    (by simp only [P.zeta_last]; simpa using probeCoframe_const hq hd.g1)
    (by
      intro i
      have hxi : 0 < P.xi i.succ := P.xi_pos _
      have hlt : P.xi i.succ < P.xi 0 :=
        P.xi_strictAnti (Fin.succ_pos i)
      rw [hxi0] at hlt
      have hmem : P.xi i.succ ∈ Finset.univ.image P.xi := Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
      rw [hsum _ hxi.le hlt.le, coeff_residual hq hS hd.ldeg]
      rcases (hs.X _).1 hmem with h | ⟨t, ht, y, hy, hyq, h⟩
      · exact absurd h hlt.ne
      · have hb := hs.XE y hy hyq
        lift y to ℕ using (by omega)
        have hx : (P.xi i.succ).toNat = y + q * t := by
          rw [h]
          have : ((y : ℤ) + (t : ℤ) * (q : ℤ)) = ((y + q * t : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        have hmod : (P.xi i.succ).toNat % q = y := by
          rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hnd : ¬ q ∣ (P.xi i.succ).toNat := by
          rw [Nat.dvd_iff_mod_eq_zero, hmod]; omega
        rw [hmod, if_neg hnd, add_zero, map_sub, PowerSeries.coeff_one,
          if_neg (by omega)]
        have := hd.lrows y hy (by exact_mod_cast hyq)
        simp only [Int.toNat_natCast] at this
        simp [this])
  rw [this]
  congr 1
  rw [hxi0]
  simp only [Function.comp, evalSeries_hh hH0] at *
  have h2 := hsum (j * q) (by positivity) le_rfl
  have h3 : ((j : ℤ) * q).toNat = j * q := by
    rw [← Nat.cast_mul]; exact Int.toNat_natCast _
  rw [h3, coeff_residual hq hS hd.ldeg] at h2
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hq', if_pos (dvd_mul_left _ _), map_sub,
    PowerSeries.coeff_one, if_pos rfl] at h2
  have hl0 : coeff 0 l = 1 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hd.l1
  rw [hl0] at h2
  simpa [hH0] using h2

end Calibration

end SkewRibbonPeriod
