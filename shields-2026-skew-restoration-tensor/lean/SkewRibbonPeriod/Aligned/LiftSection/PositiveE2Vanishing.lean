-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveE2Vanishing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveE2Vanishing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveE2Vanishing.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveE2Lists
import SkewRibbonPeriod.Aligned.LiftSection.PositiveMuNormalization
import SkewMarkedFactor.AllTypeNormalization

/-!
# `Φ_η(e_2)` vanishes at the calibration section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:phi`): at the section with
`Y(z^q) S(z^q) = 1`, `S(z^q) = 1 - a z^q`, the Jacobi-Trudi determinant of the column probe
`Col_2 ∘_η E` vanishes, because the vector of the coefficients of `G†` at its columns is a kernel
vector with last coordinate one (`positive_col_det_zero`; `scripts/check_positive_mu_e2.py`).
Since `H† G† = L† = l`, the rows of the probe are the coefficients of `l` at the rows of
`Col_2 ∘_η E`, which vanish: the rows are the slots `i q + τ`, `i ≥ 1`, and the native rows, all
in `(0, q)` or at least `q`.  Then `Φ_η(e_2) = Φ_η(h_1)² - Φ_η(h_2)` is the normalizer times
the Schur function of `Col_2 ∘_η E`, and the claim `PositiveE2Vanishing` follows with `D = 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewMarkedFactor MvPolynomial SkewGluing.MarkedInner

variable {K : Type*} [Field K] [Algebra ℚ K]

section Det

variable {ω : MarkedInner} {g l Y S : K⟦X⟧}

omit [Algebra ℚ K] in
/-- The section numerator is `l` when `Y S = 1`. -/
theorem positiveSectionNum_eq_of_mul {q : ℕ} (hq : q ≠ 0) {τ : ℕ} (hYS : Y * S = 1) :
    positiveSectionNum q hq τ l Y S = l := by
  unfold positiveSectionNum
  rw [← map_mul, hYS, map_one, sub_self, mul_zero, add_zero]

/-- **A kernel vector of the Jacobi-Trudi matrix of a profile**: if the series `G` has last
coordinate one, its nonzero coefficients are columns of `P`, and `H G` has zero coefficient at
every row of `P`, the matrix `(h_{ξ_i - ζ_k})` evaluated at `H` is singular. -/
theorem jt_det_zero_of_kernel {n : ℕ} (P : Profile n) {G H : K⟦X⟧} (hH : constantCoeff H = 1)
    (hG : constantCoeff G = 1)
    (hcol : ∀ k : ℕ, coeff k G ≠ 0 → (k : ℤ) ∈ Finset.univ.image P.zeta)
    (hrow : ∀ i, coeff (P.xi i).toNat (H * G) = 0) :
    (((jtMatrix P.xi P.zeta).map (evalSeries H))).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun k => coeff (P.zeta k).toNat G, ?_, ?_⟩
  · intro h0
    have := congrFun h0 (Fin.last n)
    simp only [P.zeta_last, Int.toNat_zero, Pi.zero_apply] at this
    rw [coeff_zero_eq_constantCoeff_apply, hG] at this
    exact one_ne_zero this
  · funext i
    have hx0 : 0 ≤ P.xi i := (P.xi_pos i).le
    have e1 : ((jtMatrix P.xi P.zeta).map (evalSeries H)).mulVec
        (fun k => coeff (P.zeta k).toNat G) i =
        ∑ k, coeff (P.zeta k).toNat G *
          (if P.xi i - P.zeta k < 0 then 0 else coeff (P.xi i - P.zeta k).toNat H) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, jtMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, evalSeries_hh hH]
    rw [e1, sum_cols_of_support P _ _ hx0 (fun k hk _ => hcol k hk), mul_comm]
    exact hrow i

/-- **The column probe determinant vanishes at the calibration section.** -/
theorem positive_col_det_zero (h : ω.IsLegalNonempty) (hca : ω.case = .a) {q τ : ℕ}
    (hqz : (q : ℤ) = ω.period) (hph : ω.IsPhases τ τ)
    (hd : PositiveNative q τ (betaX ω.E) (betaY ω.E) g l) (hq : q ≠ 0)
    (hS : constantCoeff S = 1) (hS2 : ∀ m : ℕ, 2 ≤ m → coeff m S = 0) (hYS : Y * S = 1) :
    (((jtMatrix (cellProfile (ω.compose colTwo)).2.xi (cellProfile (ω.compose colTwo)).2.zeta).map
      (evalSeries (positiveSectionH q hq τ g l Y S)))).det = 0 := by
  have hw := h.width_pos
  have hwq := h.width_lt_period
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hτ0 : 0 < τ := by omega
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq
  have hq0' : (0 : ℤ) < q := by exact_mod_cast hq0
  have hτq : τ < q := by
    have : (τ : ℤ) < q := by omega
    exact_mod_cast this
  have hEc := h.1.1.1
  have hsA : (span colTwo : ℤ) = 2 := by rw [span_colTwo]; rfl
  have hH0 : constantCoeff (positiveSectionH q hq τ g l Y S) = 1 :=
    constantCoeff_positiveSectionH hq hd.g1 hd.l1 (Nat.pos_iff_ne_zero.1 hτ0)
  have hG0 : constantCoeff (positiveSectionG q hq τ g S) = 1 :=
    constantCoeff_positiveSectionG hq hd.g1 (Nat.pos_iff_ne_zero.1 hτ0)
  have hprod : positiveSectionH q hq τ g l Y S * positiveSectionG q hq τ g S = l := by
    rw [positiveSectionH_mul_G (hq := hq) hd.g1 τ (Nat.pos_iff_ne_zero.1 hτ0),
      positiveSectionNum_eq_of_mul hq hYS]
  refine jt_det_zero_of_kernel (cellProfile (ω.compose colTwo)).2 hH0 hG0 ?_ ?_
  · -- the columns
    intro k hk
    show (k : ℤ) ∈ betaY (ω.compose colTwo)
    rw [positive_betaY_outer h hca hph isConnectedSkew_colTwo hsA (by norm_num), ← hqz]
    rw [coeff_positiveSectionG hq hS] at hk
    by_cases hg : coeff k g = 0
    · rw [hg, zero_add] at hk
      have hkτ : τ ≤ k := by
        by_contra hlt
        exact hk (by rw [if_neg hlt])
      rw [if_pos hkτ] at hk
      have hkq : k - τ ≠ 0 := fun h0 => hk (by rw [h0]; simp)
      have hdv : q ∣ k - τ := by
        by_contra hnd
        exact hk (by rw [if_neg hkq, if_neg hnd]; simp)
      have hc := right_ne_zero_of_mul hk
      rw [if_neg hkq, if_pos hdv] at hc
      obtain ⟨c, hc'⟩ := hdv
      have hcd : (k - τ) / q = c := by
        rw [hc']; exact Nat.mul_div_cancel_left c hq0
      rw [hcd] at hc
      have hcpos : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · exfalso; apply hkq; rw [hc', h0]; simp
        · exact h0
      have hc1 : c = 1 := by
        by_contra hne
        exact hc (hS2 c (by omega))
      subst hc1
      have hkv : k = τ + q := by omega
      left
      refine ⟨1, by norm_num, by norm_num, ?_, ?_⟩
      · rw [Yw_colTwo (by norm_num) (by norm_num)]; simp
      · rw [hkv]; push_cast; ring
    · by_cases hk0 : k = 0
      · subst hk0
        have : (0 : ℤ) ∈ betaY (ω.compose colTwo) :=
          Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, (cellProfile _).2.zeta_last⟩
        rw [positive_betaY_outer h hca hph isConnectedSkew_colTwo hsA (by norm_num),
          ← hqz] at this
        simpa using this
      · have hkY : (k : ℤ) ∈ betaY ω.E := hd.gsupp k hk0 hg
        have hkq : k < q := by
          by_contra hge
          exact hg (hd.gdeg k (by omega))
        by_cases hkτ : k = τ
        · left
          refine ⟨0, le_refl _, by norm_num, ?_, ?_⟩
          · rw [Yw_colTwo (le_refl _) (by norm_num)]; simp
          · subst hkτ; simp
        · right
          refine ⟨0, k, by norm_num, hkY, ?_, Or.inr (Or.inl ⟨?_, ?_⟩), by simp⟩
          · have : (k : ℤ) % q = k := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hkq)
            rw [this]; exact_mod_cast hkτ
          · have : 1 ≤ k := Nat.pos_of_ne_zero hk0
            exact_mod_cast this
          · exact_mod_cast hkq.le
  · -- the rows
    intro i
    have hx0 : 0 ≤ (cellProfile (ω.compose colTwo)).2.xi i := ((cellProfile _).2.xi_pos i).le
    have hx : (cellProfile (ω.compose colTwo)).2.xi i ∈ betaX (ω.compose colTwo) :=
      Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    rw [hprod]
    generalize (cellProfile (ω.compose colTwo)).2.xi i = x at hx hx0 ⊢
    rw [positive_betaX_outer h hca hph isConnectedSkew_colTwo hsA (by norm_num), ← hqz] at hx
    rcases hx with ⟨i, hi0, hi2, hXi, rfl⟩ | ⟨k, y, hk, hy, -, hc, rfl⟩
    · have hi : i ≠ 0 := by
        rintro rfl
        rw [Xw_colTwo (le_refl _) (by norm_num)] at hXi
        simp at hXi
      have hi1 : 1 ≤ i := by omega
      apply hd.ldeg
      have : (q : ℤ) ≤ i * q + τ := by nlinarith
      omega
    · obtain ⟨hy1, -, -⟩ := (mem_betaX_iff_Xw hEc y).1 hy
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.cast_zero, zero_mul, add_zero] at hx0 ⊢
        by_cases hyq : y < q
        · exact hd.lrows y hy hy1 hyq
        · apply hd.ldeg
          omega
      · apply hd.ldeg
        have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have : (q : ℤ) ≤ k * q := by nlinarith
        omega

end Det

section Assemble

/-- **`Φ_η(e_2)` vanishes at the calibration section** (`PositiveE2Vanishing`). -/
theorem positiveE2Vanishing : PositiveE2Vanishing := by
  intro η hη hca τ hph
  refine ⟨1, one_ne_zero, fun K hK hCz φ₀ _ g l _ hn hq a => ?_⟩
  have hηl := hη.1
  have hper : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hηl.period_pos.le
  set Y : K⟦X⟧ := PowerSeries.mk fun n => a ^ n with hYdef
  set S : K⟦X⟧ := 1 - PowerSeries.C a * PowerSeries.X with hSdef
  have hS : constantCoeff S = 1 := by simp [hSdef]
  have hS2 : ∀ m : ℕ, 2 ≤ m → coeff m S = 0 := by
    intro m hm
    rw [hSdef, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    have h1 : m ≠ 0 := by omega
    have h2 : m ≠ 1 := by omega
    simp [h1, h2]
  have hYS : Y * S = 1 := by
    rw [hSdef, mul_sub, mul_one]
    ext m
    rw [map_sub]
    rcases m with _ | m
    · simp [hYdef]
    · rw [mul_comm Y, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [hYdef, pow_succ, mul_comm]
  have hdet := positive_col_det_zero (g := g) (l := l) (Y := Y) (S := S) hη hca hper hph hn hq
    hS hS2 hYS
  have hcol : IsConnectedSkew (η.compose colTwo) :=
    hηl.isConnectedSkew_compose isConnectedSkew_colTwo
  have hsch : cellSchur colTwo = elem 2 := by
    rw [colTwo, cellSchur_antitranspose, cellSchur_rowCells]
    simp only [hh, Nat.cast_ofNat, Nat.ofNat_nonneg, Left.neg_neg_iff, Nat.ofNat_pos,
      not_lt.2, if_false]
    exact schurInvolution_hPos 2
  have hΦ := compositionMap_cellSchur_ordinary hηl (Or.inl hca) isConnectedSkew_colTwo
  rw [hsch, elem_two, map_sub, map_pow, cellSchur_of_isConnectedSkew hcol,
    schur_eq_det_jtMatrix] at hΦ
  have hmm : ∀ {m : ℕ} (f : Lambda →+* K) (M : Matrix (Fin m) (Fin m) Lambda),
      f.mapMatrix M = M.map f := fun _ _ => rfl
  have := congrArg (evalSeries (positiveSectionH η.period.toNat hq τ g l Y S)) hΦ
  rw [map_sub, map_pow, map_mul, RingHom.map_det, hmm, hdet, mul_zero] at this
  exact sub_eq_zero.1 this

end Assemble

end SkewRibbonPeriod
