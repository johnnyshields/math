-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/EmptySection.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/EmptySection.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/EmptySection.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.ProbeDet
import SkewRibbonPeriod.Aligned.LiftSection.ProbeLists
import SkewRibbonPeriod.Aligned.LiftSection.RowMap

/-!
# The calibration of the empty section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:empty-section`, `eq:phi`): at an empty mark the
section `h_m ↦ [z^m] H†` sends `Φ_η(h_j)` to `ξ^j Y_j`, with `ξ` the signed proper determinant of
the inner `E` at the low labels.

`coframeSeries` is the lower coframe `g` of `E` at the low labels, `sectionLow` its image
`l = [H g]_{<q}`; `sectionData_of_solution` checks the hypotheses of `eval_schur_probe` for them.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing MvPolynomial

variable {K : Type*} [Field K] [Algebra ℚ K] {nE : ℕ}

/-- The raw labels `∑ φ₀(h_m) z^m`. -/
noncomputable def rawSeries (φ₀ : Lambda →+* K) : K⟦X⟧ := PowerSeries.mk fun m => φ₀ (hh m)

/-- The coframe `∑_i c_i z^{ζ_i}` of a profile. -/
noncomputable def coframeSeries (PE : Profile nE) (c : Fin (nE + 1) → K) : K⟦X⟧ :=
  ∑ i, PowerSeries.C (c i) * PowerSeries.X ^ (PE.zeta i).toNat

/-- The image `l = [H₀ g]_{<q}`. -/
noncomputable def sectionLow (q : ℕ) (H₀ g : K⟦X⟧) : K⟦X⟧ := ((PowerSeries.trunc q (H₀ * g) : Polynomial K) : K⟦X⟧)

theorem constantCoeff_rawSeries (φ₀ : Lambda →+* K) : constantCoeff (rawSeries φ₀) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [rawSeries]

theorem coeff_coframeSeries (PE : Profile nE) (c : Fin (nE + 1) → K) (k : ℕ) :
    coeff k (coframeSeries PE c) = ∑ i, if (PE.zeta i).toNat = k then c i else 0 := by
  unfold coframeSeries
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all

theorem coeff_mul_coframeSeries (PE : Profile nE) (c : Fin (nE + 1) → K) (H : K⟦X⟧) (y : ℕ) :
    coeff y (H * coframeSeries PE c) =
      ∑ i, c i * (if (PE.zeta i).toNat ≤ y then coeff (y - (PE.zeta i).toNat) H else 0) := by
  unfold coframeSeries
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : H * (PowerSeries.C (c i) * PowerSeries.X ^ (PE.zeta i).toNat) =
      PowerSeries.C (c i) * (H * PowerSeries.X ^ (PE.zeta i).toNat) := by ring
  rw [e, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']


section Data

variable {PE : Profile nE} {q : ℕ}

theorem zeta_lt_q (hPE0 : PE.xi 0 = q) (i : Fin (nE + 1)) : PE.zeta i < q := by
  have h1 : PE.zeta i < PE.xi i := by
    have := PE.r_pos i
    have h2 := PE.xi_sub_zeta i
    omega
  have h3 : PE.xi i ≤ PE.xi 0 := PE.xi_strictAnti.antitone (Fin.zero_le _)
  omega

theorem zeta_pos_of_ne_last {i : Fin (nE + 1)} (hi : i ≠ Fin.last nE) : 0 < PE.zeta i := by
  have := PE.zeta_strictAnti (lt_of_le_of_ne (Fin.le_last i) hi)
  rw [PE.zeta_last] at this
  exact this

theorem coeff_rawSeries (φ₀ : Lambda →+* K) (m : ℕ) : coeff m (rawSeries φ₀) = φ₀ (hh m) := by
  simp [rawSeries]

/-- **The hypotheses of `eval_schur_probe` for the lower coframe of `E`.** -/
theorem sectionData_of_solution (hq : 0 < q) (hPE0 : PE.xi 0 = q) (φ₀ : Lambda →+* K)
    (c : Fin (nE + 1) → K) (hlast : c (Fin.last nE) = 1)
    (hrows : ∀ i : Fin nE, ∑ i', c i' * φ₀ (hh (PE.xi i.succ - PE.zeta i')) = 0) :
    SectionData q (Finset.univ.image PE.xi) (Finset.univ.image PE.zeta)
      (coframeSeries PE c) (sectionLow q (rawSeries φ₀) (coframeSeries PE c)) := by
  have hz0 : ∀ i, (PE.zeta i).toNat = 0 ↔ i = Fin.last nE := by
    intro i
    constructor
    · intro h
      by_contra hne
      have := zeta_pos_of_ne_last (PE := PE) hne
      omega
    · rintro rfl; have h := PE.zeta_last; omega
  have hg1 : constantCoeff (coframeSeries PE c) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_coframeSeries,
      Finset.sum_eq_single (Fin.last nE)]
    · rw [if_pos ((hz0 _).2 rfl), hlast]
    · intro i _ hi
      rw [if_neg (fun h => hi ((hz0 i).1 h))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoef : ∀ k, coeff k (sectionLow q (rawSeries φ₀) (coframeSeries PE c)) =
      if k < q then coeff k (rawSeries φ₀ * coframeSeries PE c) else 0 := by
    intro k
    unfold sectionLow
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  refine ⟨hg1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hcoef, if_pos hq, coeff_zero_eq_constantCoeff_apply,
      map_mul, constantCoeff_rawSeries, hg1, one_mul]
  · intro k hk
    rw [coeff_coframeSeries]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    have := zeta_lt_q hPE0 i
    have := PE.zeta_strictAnti
    omega
  · intro k hk
    rw [hcoef, if_neg (by omega)]
  · intro k hk0 hk
    rw [coeff_coframeSeries] at hk
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have hi' : (PE.zeta i).toNat = k := by by_contra h; exact hi (by rw [if_neg h])
    refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
    have := PE.zeta_nonneg i
    omega
  · intro y hy hyq
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show k ≠ 0 from fun h0 => hyq (by rw [h0, hPE0]))
    have hlt : PE.xi i.succ < q := by
      have := PE.xi_strictAnti (Fin.succ_pos i); rw [hPE0] at this; exact this
    have hpos := PE.xi_pos i.succ
    rw [hcoef, if_pos (by omega), coeff_mul_coframeSeries]
    refine Eq.trans (Finset.sum_congr rfl fun i' _ => ?_) (hrows i)
    congr 1
    by_cases hle : (PE.zeta i').toNat ≤ (PE.xi i.succ).toNat
    · rw [if_pos hle, coeff_rawSeries]
      have hz := PE.zeta_nonneg i'
      have : PE.xi i.succ - PE.zeta i' = (((PE.xi i.succ).toNat - (PE.zeta i').toNat : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hle]; omega
      rw [this, hh_natCast]
    · rw [if_neg hle]
      have hz := PE.zeta_nonneg i'
      rw [hh_of_neg (by omega), map_zero]

end Data


section Calibration

variable {PE : Profile nE} {q : ℕ}

/-- **The low raw labels are unchanged** by the section built from `l = [H₀ g]_{<q}`. -/
theorem emptySectionH_low (hq : q ≠ 0) {H₀ g Y S : K⟦X⟧} (hg : constantCoeff g = 1)
    (hl : constantCoeff (sectionLow q H₀ g) = 1) (hY : constantCoeff Y = 1)
    (hS : constantCoeff S = 1) {m : ℕ} (hm : m < q) :
    coeff m (emptySectionH q hq g (sectionLow q H₀ g) Y S) = coeff m H₀ := by
  have h1 := emptySectionH_congr (hq := hq) hg hl hY hS
  have hg0 : constantCoeff g ≠ 0 := by simp [hg]
  have hgi : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hg0
  have h2 : PowerSeries.X ^ q ∣ sectionLow q H₀ g - H₀ * g := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    unfold sectionLow
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hk, sub_self]
  have h3 : emptySectionH q hq g (sectionLow q H₀ g) Y S - H₀ =
      (emptySectionH q hq g (sectionLow q H₀ g) Y S - sectionLow q H₀ g * g⁻¹) +
        (sectionLow q H₀ g - H₀ * g) * g⁻¹ := by
    linear_combination H₀ * hgi
  have h4 : PowerSeries.X ^ q ∣ emptySectionH q hq g (sectionLow q H₀ g) Y S - H₀ := by
    rw [h3]; exact dvd_add h1 (Dvd.dvd.mul_right h2 _)
  rw [PowerSeries.X_pow_dvd_iff] at h4
  have := h4 m hm
  rw [map_sub] at this
  exact sub_eq_zero.1 this

end Calibration


section Exists

variable {PE : Profile nE} {q : ℕ}

/-- The proper matrix of `E`. -/
noncomputable abbrev properMatrix (PE : Profile nE) : Matrix (Fin nE) (Fin nE) Lambda :=
  jtMatrix (PE.xi ∘ Fin.succ) (PE.zeta ∘ Fin.castSucc)

/-- **The empty section.**  For a mark whose inner `E` has proper determinant nonzero at the low
labels `φ₀`, every pair of series `Y`, `S` with constant term one gives a specialization `ψ` of
`Λ` that keeps the low labels and sends the source determinant of each row probe `P_j` to
`ξ^j Y_j`, `ξ = (-1)^{n_E} det A_E`. -/
theorem exists_empty_section (hq : 0 < q) (hPE0 : PE.xi 0 = q) (φ₀ : Lambda →+* K)
    (hdet : ((properMatrix PE).map φ₀).det ≠ 0) (Y S : K⟦X⟧) (hY : constantCoeff Y = 1)
    (hS : constantCoeff S = 1) :
    ∃ ψ : Lambda →+* K, (∀ m : ℕ, m < q → ψ (hh m) = φ₀ (hh m)) ∧
      ∀ {n j : ℕ} (P : Profile n), 1 ≤ j →
        ProbeShape P q j (Finset.univ.image PE.xi) (Finset.univ.image PE.zeta) →
        ψ P.schur = ((-1) ^ nE * ((properMatrix PE).map φ₀).det) ^ j * coeff j Y := by
  set A := (properMatrix PE).map φ₀ with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  let b : Fin nE → K := fun i => φ₀ (hh (PE.xi i.succ))
  let u : Fin nE → K := A⁻¹.mulVec b
  have hAu : A.mulVec u = b := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  let c : Fin (nE + 1) → K := Fin.snoc (fun k => -u k) 1
  have hlast : c (Fin.last nE) = 1 := by simp [c]
  have hrows : ∀ i : Fin nE, ∑ i', c i' * φ₀ (hh (PE.xi i.succ - PE.zeta i')) = 0 := by
    intro i
    rw [Fin.sum_univ_castSucc]
    have hz : PE.zeta (Fin.last nE) = 0 := PE.zeta_last
    simp only [c, Fin.snoc_castSucc, Fin.snoc_last, one_mul, hz, sub_zero]
    have := congrFun hAu i
    simp only [Matrix.mulVec, dotProduct, hA, properMatrix, Matrix.map_apply, jtMatrix,
      Matrix.of_apply, Function.comp, b] at this
    simp only [neg_mul, Finset.sum_neg_distrib]
    have e : ∑ k : Fin nE, φ₀ (hh (PE.xi i.succ - PE.zeta k.castSucc)) * u k =
        ∑ k : Fin nE, u k * φ₀ (hh (PE.xi i.succ - PE.zeta k.castSucc)) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [← e, this]; ring
  have hd := sectionData_of_solution hq hPE0 φ₀ c hlast hrows
  set g := coframeSeries PE c
  set l := sectionLow q (rawSeries φ₀) g
  set H := emptySectionH q hq.ne' g l Y S with hH
  have hq' : q ≠ 0 := hq.ne'
  have hlow : ∀ m : ℕ, m < q → coeff m H = φ₀ (hh m) := by
    intro m hm
    rw [hH, emptySectionH_low hq' hd.g1 hd.l1 hY hS hm, coeff_rawSeries]
  have hH0 : constantCoeff H = 1 := emptySectionH_const hq' hd.g1 hd.l1 hY hS
  have hψ : ∀ m : ℤ, m < q → evalSeries H (hh m) = φ₀ (hh m) := by
    intro m hm
    rw [evalSeries_hh hH0]
    by_cases h0 : m < 0
    · rw [if_pos h0, hh_of_neg h0, map_zero]
    · rw [if_neg h0]
      have hm' : m.toNat < q := by omega
      have : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      rw [hlow _ hm']
      conv_rhs => rw [this]
  refine ⟨evalSeries H, fun m hm => hψ m (by exact_mod_cast hm), fun {n j} P hj hs => ?_⟩
  have key := eval_schur_probe (P := P) hq' hs hd hj hY hS
  obtain ⟨hn, hdet2⟩ := det_probe_eq hq hj hPE0 hs (evalSeries H)
  have hAE : (properMatrix PE).map (evalSeries H) = (properMatrix PE).map φ₀ := by
    ext i i'
    simp only [properMatrix, Matrix.map_apply, jtMatrix, Matrix.of_apply, Function.comp]
    refine hψ _ ?_
    have h1 : PE.xi i.succ < q := by
      have := PE.xi_strictAnti (Fin.succ_pos i); rw [hPE0] at this; exact this
    have h2 := PE.zeta_nonneg i'.castSucc
    omega
  rw [key, hdet2, hAE]
  have hpow : ((-1 : K)) ^ n = ((-1) ^ nE) ^ j := by
    rw [hn, ← pow_mul, mul_comm]
  rw [hpow, mul_pow]

end Exists


section Mark

variable {η : MarkedInner}

/-- The marked inner at an empty mark: `ξ_0 = q`, and the row probe lists have the shape of
`ProbeShape`. -/
theorem probeShape_rowProbe (hη : η.IsLegal) (hemp : η.IsEmptyMark) {j : ℕ} (hj : 1 ≤ j) :
    ∃ hq : 0 < η.period.toNat,
      (cellProfile η.E).2.xi 0 = (η.period.toNat : ℤ) ∧
      ProbeShape (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2 η.period.toNat j
        (Finset.univ.image (cellProfile η.E).2.xi) (Finset.univ.image (cellProfile η.E).2.zeta) := by
  have hU := unionData_rowProbe hη hemp hj
  have hqpos := hU.period_pos
  have hqz' : ((η.period.toNat : ℕ) : ℤ) = content η.v := by
    have : η.period = content η.v := rfl
    omega
  have hE := hη.1.1
  have hPE0 : (cellProfile η.E).2.xi 0 = (η.period.toNat : ℤ) := by
    obtain ⟨v, hv⟩ := hE.exists_translate_cells
    have h1 := Profile.span_cells (cellProfile η.E).2
    have h2 : span η.E = span (cellProfile η.E).2.cells := by
      conv_lhs => rw [hv]
      exact span_translate _
    have h3 := span_eq_of_isConnectedSkew hE
    have h4 := hU.content_v
    rw [← h1, ← h2, h3, hqz']
    omega
  refine ⟨by omega, hPE0, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have h := hU.mem_betaX_union x
    rw [hqz']
    refine h.trans ⟨?_, ?_⟩
    · rintro (h | ⟨t, y, ht, hy, hyq, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, y, hy, hyq, h⟩
    · rintro (h | ⟨t, ht, y, hy, hyq, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, y, ht, hy, hyq, h⟩
  · intro y
    have h := hU.mem_betaY_union y
    rw [hqz']
    refine h.trans ⟨?_, ?_⟩
    · rintro (h | ⟨t, y, ht, hy, hyq, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, y, hy, hyq, h⟩
    · rintro (h | ⟨t, ht, y, hy, hyq, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨t, y, ht, hy, hyq, h⟩
  · intro y hy hyq
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    have hk : k ≠ 0 := fun h0 => hyq (by rw [h0, hPE0])
    have h1 := (cellProfile η.E).2.xi_pos k
    have h2 := (cellProfile η.E).2.xi_strictAnti (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hk) |>
      fun h => (Fin.pos_iff_ne_zero.2 hk))
    rw [hPE0] at h2
    exact ⟨h1, h2⟩
  · intro z hz hz0
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    have h1 := (cellProfile η.E).2.zeta_nonneg k
    have h2 := zeta_lt_q (PE := (cellProfile η.E).2) (q := η.period.toNat) hPE0 k
    exact ⟨by omega, h2⟩

end Mark


section Final

variable {η : MarkedInner}

/-- **The section calibration at an empty mark** (`prop:noncell-realization`): for every `Y`, `S`
with constant term one there is a specialization `ψ` of `Λ` keeping the low labels with
`ψ(Φ_η(h_j)) = ξ^j Y_j`, where `ξ = (-1)^{n_E} det A_E` is the signed proper determinant of the
inner at the low labels. -/
theorem empty_section_calibration (hη : η.IsLegal) (hemp : η.IsEmptyMark) (φ₀ : Lambda →+* K)
    (hdet : ((properMatrix (cellProfile η.E).2).map φ₀).det ≠ 0) (Y S : K⟦X⟧)
    (hY : constantCoeff Y = 1) (hS : constantCoeff S = 1) :
    ∃ ψ : Lambda →+* K, (∀ m : ℕ, m < η.period.toNat → ψ (hh m) = φ₀ (hh m)) ∧
      ∀ j : ℕ+, ψ (SkewMarkedFactor.compositionMap η (X j)) =
        ((-1) ^ (cellProfile η.E).1 * ((properMatrix (cellProfile η.E).2).map φ₀).det) ^ (j : ℕ) *
          coeff (j : ℕ) Y := by
  obtain ⟨hq, hPE0, -⟩ := probeShape_rowProbe hη hemp (j := 1) le_rfl
  obtain ⟨ψ, hlow, hψ⟩ := exists_empty_section hq hPE0 φ₀ hdet Y S hY hS
  refine ⟨ψ, hlow, fun j => ?_⟩
  obtain ⟨-, -, hs⟩ := probeShape_rowProbe hη hemp (j := (j : ℕ)) j.pos
  have hD : IsConnectedSkew (rowCells 0 ((j : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast j.pos)
  rw [compositionMap_X_of_empty hemp.1, cellSchur_of_isConnectedSkew (hη.isConnectedSkew_compose hD)]
  exact hψ _ j.pos hs

end Final

end SkewRibbonPeriod
