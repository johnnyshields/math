-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidualRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidualRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidualRows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveResidualSeries
import SkewRibbonPeriod.Aligned.LiftSection.PositiveResidualClosure
import SkewRibbonPeriod.Aligned.LiftSection.PositiveSectionAssemble

/-!
# The row residuals of the positive section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`): all fixed native rows vanish, and
row `j q + τ` has residual `l_τ Y_j`.

For a row probe whose beta lists have the shape `PositiveListShape` at coincident phases `(τ, τ)`,
with the list closure `PositiveClosure` of the inner, and native data `PositiveNative`, the vector
`G†/S(z^q)` has last coordinate one and solves every row of the proper system of the probe except
the contact row `j q + τ`, whose residual is `l_τ Y_j`
(`positive_probe_residual`; `scripts/check_positive_residual_rows.py`).

The rows below `q` are the native rows of `E` (`lrows`); the rows at `y + k q` with `y > q` reduce
to the row `y - q` of `E` by `PositiveClosure.X_shift`; the columns of the vector up to the top
row are columns of the probe by `PositiveClosure.q_mem` and `PositiveClosure.Y_shift`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing

variable {K : Type*} [Field K] [Algebra ℚ K]

omit [Algebra ℚ K] in
/-- **The column sum is a coefficient of the product**, for a series whose nonzero coefficients up
to the row are columns of the profile. -/
theorem sum_cols_of_support {n : ℕ} (P : Profile n) (C H : K⟦X⟧) {x : ℤ} (hx0 : 0 ≤ x)
    (hsupp : ∀ k : ℕ, coeff k C ≠ 0 → (k : ℤ) ≤ x → (k : ℤ) ∈ Finset.univ.image P.zeta) :
    ∑ i, coeff (P.zeta i).toNat C *
        (if x - P.zeta i < 0 then 0 else coeff (x - P.zeta i).toNat H) =
      coeff x.toNat (C * H) := by
  set F : ℤ → K := fun z =>
    coeff z.toNat C * (if x - z < 0 then 0 else coeff (x - z).toNat H) with hF
  have e1 : ∑ i, coeff (P.zeta i).toNat C *
        (if x - P.zeta i < 0 then 0 else coeff (x - P.zeta i).toNat H) =
      ∑ z ∈ Finset.univ.image P.zeta, F z := by
    rw [Finset.sum_image (fun a _ b _ h => P.zeta_strictAnti.injective h)]
  rw [e1]
  have e2 : coeff x.toNat (C * H) =
      ∑ z ∈ (Finset.range (x.toNat + 1)).image (fun k : ℕ => (k : ℤ)), F z := by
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
    by_cases hc : coeff k C = 0
    · simp [hc]
    · exfalso; apply hzY
      exact hsupp k hc (by omega)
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

section Main

variable {n : ℕ} {P : Profile n} {XE YE : Finset ℤ} {q j τ : ℕ} {w : ℤ} {g l Y S : K⟦X⟧}

/-- Every row of the probe lies in `(0, j q + w]`. -/
theorem positive_row_le (hs : PositiveListShape (Finset.univ.image P.xi)
      (Finset.univ.image P.zeta) XE YE q τ τ j) (hcl : PositiveClosure XE YE q w τ)
    (hτw : (τ : ℤ) < w) (hj : 1 ≤ j) (hq0 : 0 < q) {x : ℤ}
    (hx : x ∈ Finset.univ.image P.xi) : x ≤ j * q + w := by
  rcases (hs.X x).1 hx with rfl | ⟨k, y, hk, hy, -, hc, rfl⟩
  · omega
  · have hkj : (k : ℤ) + 1 ≤ j := by exact_mod_cast hk
    have hyw := hcl.X_le y hy
    have hq0' : (0 : ℤ) < q := by exact_mod_cast hq0
    rcases hc with hc | hc
    · nlinarith
    · have : (k : ℤ) = j - 1 := by rw [hc]; push_cast [Nat.cast_sub hj]; ring
      rw [this]; nlinarith

/-- Every column of the vector up to a row of the probe is a column of the probe. -/
theorem positive_columns (hq : q ≠ 0) (hj : 1 ≤ j) (hτ0 : 0 < τ) (hτw : (τ : ℤ) < w)
    (hwq : w < q)
    (hs : PositiveListShape (Finset.univ.image P.xi)
      (Finset.univ.image P.zeta) XE YE q τ τ j) (hcl : PositiveClosure XE YE q w τ)
    (hd : PositiveNative q τ XE YE g l) (hS : constantCoeff S = 1) {x : ℤ}
    (hx : x ∈ Finset.univ.image P.xi) {k : ℕ}
    (hk : coeff k (positiveCoframe q hq τ g S) ≠ 0) (hkx : (k : ℤ) ≤ x) :
    (k : ℤ) ∈ Finset.univ.image P.zeta := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq
  have hq0' : (0 : ℤ) < q := by exact_mod_cast hq0
  have hτq : τ < q := by
    have : (τ : ℤ) < q := by omega
    exact_mod_cast this
  have hxle := positive_row_le hs hcl hτw hj hq0 hx
  by_cases hk0 : k = 0
  · subst hk0
    exact Finset.mem_image.2 ⟨Fin.last n, Finset.mem_univ _, by simpa using P.zeta_last⟩
  by_cases hkτ : k = τ
  · subst hkτ
    exact (hs.Y _).2 (Or.inl rfl)
  obtain ⟨hmod, hg⟩ := positiveCoframe_support hq hS hd.gdeg hτq hk hkτ
  have hdm := Nat.mod_add_div k q
  have hrq : k % q < q := Nat.mod_lt _ hq0
  set r := k % q with hr
  set m := k / q with hm
  have hkz : (k : ℤ) = r + m * q := by
    have : k = r + q * m := hdm.symm
    rw [this]; push_cast; ring
  have hmj : (m : ℤ) ≤ j := by
    by_contra hlt
    have : (j : ℤ) + 1 ≤ m := by omega
    have h1 : (0 : ℤ) ≤ r := by positivity
    nlinarith
  by_cases hr0 : r = 0
  · have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exfalso; apply hk0; rw [← hdm, hr0, h]; simp
      · exact h
    refine (hs.Y _).2 (Or.inr ⟨m - 1, q, ?_, hcl.q_mem, ?_, Or.inr (Or.inl ⟨by omega, le_rfl⟩), ?_⟩)
    · have : (m : ℤ) ≤ j := hmj
      omega
    · rw [Int.emod_self]; omega
    · rw [hkz, hr0]; push_cast [Nat.cast_sub hm1]; ring
  · have hrY : (r : ℤ) ∈ YE := hd.gsupp r hr0 hg
    have hrz : (r : ℤ) % q = r := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hrq)
    have hrτ : (r : ℤ) ≠ τ := by exact_mod_cast hmod
    rcases lt_or_ge m j with hmlt | hmge
    · refine (hs.Y _).2 (Or.inr ⟨m, r, hmlt, hrY, ?_, Or.inr (Or.inl ⟨?_, ?_⟩), ?_⟩)
      · rw [hrz]; exact hrτ
      · have : 1 ≤ r := Nat.pos_of_ne_zero hr0
        exact_mod_cast this
      · exact_mod_cast hrq.le
      · rw [hkz]
    · have hmj' : m = j := by
        have : (m : ℤ) ≤ j := hmj
        omega
      have hrw : (r : ℤ) ≤ w := by
        have h1 : (m : ℤ) = j := by exact_mod_cast hmj'
        rw [h1] at hkz
        omega
      have hr1 : (0 : ℤ) < r := by
        have : 0 < r := Nat.pos_of_ne_zero hr0
        exact_mod_cast this
      obtain ⟨-, hrYq⟩ := hcl.Y_shift r hrY hr1 hrw hrτ
      refine (hs.Y _).2 (Or.inr ⟨j - 1, r + q, by omega, hrYq, ?_,
        Or.inr (Or.inr ⟨by omega, rfl⟩), ?_⟩)
      · rw [Int.add_emod_right, hrz]; exact hrτ
      · rw [hkz, hmj']; push_cast [Nat.cast_sub hj]; ring

/-- The row sum at a row of the probe is the coefficient of the residual series. -/
theorem positive_rowSum (hq : q ≠ 0) (hj : 1 ≤ j) (hτ0 : 0 < τ) (hτw : (τ : ℤ) < w)
    (hwq : w < q)
    (hs : PositiveListShape (Finset.univ.image P.xi)
      (Finset.univ.image P.zeta) XE YE q τ τ j) (hcl : PositiveClosure XE YE q w τ)
    (hd : PositiveNative q τ XE YE g l) (hS : constantCoeff S = 1) (i : Fin (n + 1)) :
    ∑ k, coeff (P.zeta k).toNat (positiveCoframe q hq τ g S) *
        evalSeries (positiveSectionH q hq τ g l Y S) (hh (P.xi i - P.zeta k)) =
      coeff (P.xi i).toNat (positiveSectionNum q hq τ l Y S * invExpand q hq S) := by
  have hH0 : constantCoeff (positiveSectionH q hq τ g l Y S) = 1 :=
    constantCoeff_positiveSectionH hq hd.g1 hd.l1 (Nat.pos_iff_ne_zero.1 hτ0)
  have hx : P.xi i ∈ Finset.univ.image P.xi := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hx0 : 0 ≤ P.xi i := (P.xi_pos i).le
  have e1 : ∑ k, coeff (P.zeta k).toNat (positiveCoframe q hq τ g S) *
        evalSeries (positiveSectionH q hq τ g l Y S) (hh (P.xi i - P.zeta k)) =
      ∑ k, coeff (P.zeta k).toNat (positiveCoframe q hq τ g S) *
        (if P.xi i - P.zeta k < 0 then 0 else
          coeff (P.xi i - P.zeta k).toNat (positiveSectionH q hq τ g l Y S)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evalSeries_hh hH0]
  rw [e1, sum_cols_of_support P _ _ hx0
    (fun k hk hkx => positive_columns hq hj hτ0 hτw hwq hs hcl hd hS hx hk hkx), mul_comm,
    positiveSectionH_mul_coframe hq hd.g1 (Nat.pos_iff_ne_zero.1 hτ0)]

/-- **The row residuals of the positive section.**  The vector `G†/S(z^q)` has last coordinate one
and solves every row of the proper system of the row probe except the contact row
`j q + τ`, where the residual is `l_τ Y_j`. -/
theorem positive_probe_residual (hq : q ≠ 0) (hj : 1 ≤ j) (hτ0 : 0 < τ) (hτw : (τ : ℤ) < w)
    (hwq : w < q)
    (hs : PositiveListShape (Finset.univ.image P.xi)
      (Finset.univ.image P.zeta) XE YE q τ τ j) (hcl : PositiveClosure XE YE q w τ)
    (hd : PositiveNative q τ XE YE g l) (hS : constantCoeff S = 1) :
    coeff (P.zeta (Fin.last n)).toNat (positiveCoframe q hq τ g S) = 1 ∧
    ∃ i₀ : Fin (n + 1), P.xi i₀ = j * q + τ ∧ ∀ i : Fin (n + 1),
      ∑ k, coeff (P.zeta k).toNat (positiveCoframe q hq τ g S) *
        evalSeries (positiveSectionH q hq τ g l Y S) (hh (P.xi i - P.zeta k)) =
      if i = i₀ then coeff τ l * coeff j Y else 0 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq
  have hq0' : (0 : ℤ) < q := by exact_mod_cast hq0
  have hτq : τ < q := by
    have : (τ : ℤ) < q := by omega
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · rw [P.zeta_last, Int.toNat_zero, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_positiveCoframe hq hd.g1 hS (Nat.pos_iff_ne_zero.1 hτ0)
  have hmem : ((j : ℤ) * q + τ) ∈ Finset.univ.image P.xi := (hs.X _).2 (Or.inl rfl)
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.1 hmem
  refine ⟨i₀, hi₀, fun i => ?_⟩
  rw [positive_rowSum hq hj hτ0 hτw hwq hs hcl hd hS i]
  by_cases hi : i = i₀
  · subst hi
    rw [if_pos rfl, hi₀]
    have : ((j : ℤ) * q + τ).toNat = τ + q * j := by
      have : ((j : ℤ) * q + τ) = ((τ + q * j : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [this, coeff_positiveResidual_contact hq hS hd.ldeg hτq]
  · rw [if_neg hi]
    have hne : P.xi i ≠ j * q + τ := fun h => hi (P.xi_strictAnti.injective (h.trans hi₀.symm))
    have hxm : P.xi i ∈ Finset.univ.image P.xi := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨k, y, hk, hy, hys, hc, hx⟩ := ((hs.X _).1 hxm).resolve_left hne
    obtain ⟨hy1, hy2⟩ := hs.XE y hy
    lift y to ℕ using (by omega)
    have hxn : (P.xi i).toNat = y + q * k := by
      rw [hx]
      have : ((y : ℤ) + k * q) = ((y + q * k : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have hmodx : (y + q * k) % q = y % q := by rw [Nat.add_mul_mod_self_left]
    have hdivne : y % q ≠ τ := by
      intro h; apply hys
      have : ((y % q : ℕ) : ℤ) = y % q := by push_cast; rfl
      rw [← this, h]
    rw [hxn, coeff_positiveResidual_off hq hS hd.ldeg hτq (by rw [hmodx]; exact hdivne)]
    have hyq : y ≠ q := by
      rintro rfl
      exact hcl.q_not_mem hy
    rcases lt_or_gt_of_ne hyq with hlt | hgt
    · have h1 : y % q = y := Nat.mod_eq_of_lt hlt
      have := hd.lrows (y : ℤ) hy (by omega) (by exact_mod_cast hlt)
      rw [hmodx, h1]
      simp only [Int.toNat_natCast] at this
      rw [this, zero_mul]
    · have hysub : ((y : ℤ) % q) ≠ τ := hys
      have hy' : (y : ℤ) - q ∈ XE := hcl.X_shift y hy (by exact_mod_cast hgt) hys
      have h1 : y % q = y - q := by
        have : y = (y - q) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      have h2 := hd.lrows ((y : ℤ) - q) hy' (by omega) (by omega)
      have h3 : ((y : ℤ) - q).toNat = y - q := by omega
      rw [h3] at h2
      rw [hmodx, h1, h2, zero_mul]

/-- **The probe matrix against the native vector**, in the form read by
`det_eq_of_mulVec_single`: the matrix `(h_{ξ_i - ζ_k})` evaluated at `H†` times the vector
`(c_k) = ([z^{ζ_k}] G†/S(z^q))` is `l_τ Y_j` at the contact row `i₀` and zero elsewhere, and the
last coordinate of the vector is one. -/
theorem positive_probe_mulVec (hq : q ≠ 0) (hj : 1 ≤ j) (hτ0 : 0 < τ) (hτw : (τ : ℤ) < w)
    (hwq : w < q)
    (hs : PositiveListShape (Finset.univ.image P.xi)
      (Finset.univ.image P.zeta) XE YE q τ τ j) (hcl : PositiveClosure XE YE q w τ)
    (hd : PositiveNative q τ XE YE g l) (hS : constantCoeff S = 1) :
    ∃ i₀ : Fin (n + 1), P.xi i₀ = j * q + τ ∧
      (fun k => coeff (P.zeta k).toNat (positiveCoframe q hq τ g S)) (Fin.last n) = 1 ∧
      ∀ i : Fin (n + 1),
        ((jtMatrix P.xi P.zeta).map (evalSeries (positiveSectionH q hq τ g l Y S))).mulVec
          (fun k => coeff (P.zeta k).toNat (positiveCoframe q hq τ g S)) i =
        if i = i₀ then coeff τ l * coeff j Y else 0 := by
  obtain ⟨hlast, i₀, hi₀, hrows⟩ := positive_probe_residual (Y := Y) hq hj hτ0 hτw hwq hs hcl hd hS
  refine ⟨i₀, hi₀, hlast, fun i => ?_⟩
  rw [← hrows i]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, jtMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end Main

section Mark

open MarkedInner

variable {ω : MarkedInner} {g l S : K⟦X⟧}

/-- **The row residuals at a legal ordinary-(a) coincident mark.**  For the row probe
`Row_j ∘_ω E` of a legal nonempty ordinary-(a) mark with phases `(τ, τ)` and the native data
`PositiveNative` of `E`, the vector `G†/S(z^q)` has last coordinate one and the proper system of
the probe, evaluated at `H†`, has residual `l_τ Y_j` at the contact row `j q + τ` and zero at
every other row. -/
theorem positive_probe_mulVec_of_mark (h : ω.IsLegalNonempty) (hca : ω.case = .a) {q τ : ℕ}
    (hqz : (q : ℤ) = ω.period) (hph : ω.IsPhases τ τ) {j : ℕ} (hj : 1 ≤ j)
    (hd : PositiveNative q τ (betaX ω.E) (betaY ω.E) g l) (hS : constantCoeff S = 1) (Y : K⟦X⟧)
    (hq : q ≠ 0) :
    ∃ i₀ : Fin ((cellProfile (ω.compose (rowCells 0 (j : ℤ)))).1 + 1),
      (cellProfile (ω.compose (rowCells 0 (j : ℤ)))).2.xi i₀ = j * q + τ ∧
      (fun k => coeff ((cellProfile (ω.compose (rowCells 0 (j : ℤ)))).2.zeta k).toNat
        (positiveCoframe q hq τ g S)) (Fin.last _) = 1 ∧
      ∀ i : Fin ((cellProfile (ω.compose (rowCells 0 (j : ℤ)))).1 + 1),
        ((jtMatrix (cellProfile (ω.compose (rowCells 0 (j : ℤ)))).2.xi
            (cellProfile (ω.compose (rowCells 0 (j : ℤ)))).2.zeta).map
          (evalSeries (positiveSectionH q hq τ g l Y S))).mulVec
          (fun k => coeff ((cellProfile (ω.compose (rowCells 0 (j : ℤ)))).2.zeta k).toNat
            (positiveCoframe q hq τ g S)) i =
        if i = i₀ then coeff τ l * coeff j Y else 0 := by
  have hs := positive_listShape_rowProbe h hca hph hj
  have hcl := positive_closure h hca hph
  rw [← hqz] at hs hcl
  have hw := h.width_pos
  have hwq := h.width_lt_period
  obtain ⟨hs1, -, -, ht2, -, -⟩ := id hph
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  exact positive_probe_mulVec (P := (cellProfile (ω.compose (rowCells 0 (j : ℤ)))).2)
    hq hj (by omega) (by omega) (by omega) hs hcl hd hS

end Mark

end SkewRibbonPeriod
