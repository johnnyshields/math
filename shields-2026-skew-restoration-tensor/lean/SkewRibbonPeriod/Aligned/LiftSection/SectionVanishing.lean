-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionVanishing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionVanishing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/SectionVanishing.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.EmptySection
import SkewRibbonPeriod.Aligned.LiftSection.SchurComplement

/-!
# The source vanishes at the empty section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:empty-section`): "Use `G†`, not the native row-probe
vector `G†/S`, as the source vector.  Its entire row residual series is
`H†G† = l - 1 + Y(z^q)S(z^q)`. ... Thus the entire source inverse is solved."

For a source profile `P_E` whose lists are the window of the lower coframe `g` of the inner `U` in
the range `(0, q)` and, on the residue class `0 mod q`, `q` times the lists of a diagram `J`, the
series `G† = g - 1 + S(z^q)` annihilates the source matrix at `H† = (l - 1 + Y(z^q)S(z^q))/G†`
whenever `S` is a coframe of `J` at the raw labels `Y` that solves its proper rows and its top
row.  `source_vanishing` is the series-level statement; `exists_coframe` produces the coframe from
a nonzero proper determinant.

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing MvPolynomial

variable {K : Type*} [Field K]

/-- **A complete coframe solving the proper rows.**  If the proper matrix of a profile has nonzero
determinant at `φ`, the proper rows `i ≥ 1` of the source matrix are solved by a vector with last
coordinate one. -/
theorem exists_coframe {n : ℕ} (P : Profile n) (φ : Lambda →+* K)
    (hdet : ((jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map φ).det ≠ 0) :
    ∃ c : Fin (n + 1) → K, c (Fin.last n) = 1 ∧
      ∀ i : Fin n, ∑ j, c j * φ (hh (P.xi i.succ - P.zeta j)) = 0 := by
  set A := (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).map φ with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  let b : Fin n → K := fun i => φ (hh (P.xi i.succ))
  let u : Fin n → K := A⁻¹.mulVec b
  have hAu : A.mulVec u = b := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  let c : Fin (n + 1) → K := Fin.snoc (fun k => -u k) 1
  have hlast : c (Fin.last n) = 1 := by simp [c]
  refine ⟨c, hlast, fun i => ?_⟩
  rw [Fin.sum_univ_castSucc]
  have hz : P.zeta (Fin.last n) = 0 := P.zeta_last
  simp only [c, Fin.snoc_castSucc, Fin.snoc_last, one_mul, hz, sub_zero]
  have := congrFun hAu i
  simp only [Matrix.mulVec, dotProduct, hA, Matrix.map_apply, jtMatrix,
    Matrix.of_apply, Function.comp, b] at this
  simp only [neg_mul, Finset.sum_neg_distrib]
  have e : ∑ k : Fin n, φ (hh (P.xi i.succ - P.zeta k.castSucc)) * u k =
      ∑ k : Fin n, u k * φ (hh (P.xi i.succ - P.zeta k.castSucc)) :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [← e, this]; ring

variable [Algebra ℚ K]

theorem evalSeries_hh_nat {H : K⟦X⟧} (hH : constantCoeff H = 1) (k : ℕ) :
    evalSeries H (hh (k : ℤ)) = coeff k H := by
  rw [evalSeries_hh hH]
  simp

/-- A row sum of a coframe against raw labels is a coefficient of the product. -/
theorem sum_hh_eq_coeff {m : ℕ} (P : Profile m) (c : Fin (m + 1) → K) (ψ : Lambda →+* K)
    (H : K⟦X⟧) (hψ : ∀ k : ℕ, ψ (hh (k : ℤ)) = coeff k H) (x : ℤ) (hx : 0 ≤ x) :
    ∑ j, c j * ψ (hh (x - P.zeta j)) = coeff x.toNat (H * coframeSeries P c) := by
  rw [coeff_mul_coframeSeries]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hz := P.zeta_nonneg i
  by_cases hle : (P.zeta i).toNat ≤ x.toNat
  · rw [if_pos hle]
    have : x - P.zeta i = ((x.toNat - (P.zeta i).toNat : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hle]; omega
    rw [this, hψ]
  · rw [if_neg hle]
    rw [hh_of_neg (by omega), map_zero]

theorem constantCoeff_coframeSeries {m : ℕ} (P : Profile m) (c : Fin (m + 1) → K)
    (hlast : c (Fin.last m) = 1) : constantCoeff (coframeSeries P c) = 1 := by
  have hz0 : ∀ i, (P.zeta i).toNat = 0 ↔ i = Fin.last m := by
    intro i
    constructor
    · intro h
      by_contra hne
      have := zeta_pos_of_ne_last (PE := P) hne
      omega
    · rintro rfl; have h := P.zeta_last; omega
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coframeSeries,
    Finset.sum_eq_single (Fin.last m)]
  · rw [if_pos ((hz0 _).2 rfl), hlast]
  · intro i _ hi
    rw [if_neg (fun h => hi ((hz0 i).1 h))]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem exists_zeta_of_coeff_coframeSeries {m : ℕ} (P : Profile m) (c : Fin (m + 1) → K) {k : ℕ}
    (h : coeff k (coframeSeries P c) ≠ 0) : (k : ℤ) ∈ Finset.univ.image P.zeta := by
  rw [coeff_coframeSeries] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hi' : (P.zeta i).toNat = k := by by_contra h; exact hi (by rw [if_neg h])
  refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
  have := P.zeta_nonneg i
  omega

/-- A series supported on the lower list is the coframe of its own coefficients. -/
theorem eq_coframeSeries_of_support {m : ℕ} (P : Profile m) (G : K⟦X⟧)
    (hsupp : ∀ k : ℕ, k ≠ 0 → coeff k G ≠ 0 → (k : ℤ) ∈ Finset.univ.image P.zeta) :
    G = coframeSeries P (fun i => coeff (P.zeta i).toNat G) := by
  ext k
  rw [coeff_coframeSeries]
  by_cases hk : (k : ℤ) ∈ Finset.univ.image P.zeta
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hk
    have hz := P.zeta_nonneg i
    have hik : (P.zeta i).toNat = k := by omega
    rw [Finset.sum_eq_single i]
    · rw [if_pos hik, hik]
    · intro i' _ hi'
      rw [if_neg]
      intro h
      have hz' := P.zeta_nonneg i'
      exact hi' (P.zeta_strictAnti.injective (by omega))
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hk0 : coeff k G = 0 := by
      by_contra h
      have hne : k ≠ 0 := by
        rintro rfl
        exact hk (Finset.mem_image.2 ⟨Fin.last m, Finset.mem_univ _, by simpa using P.zeta_last⟩)
      exact hk (hsupp k hne h)
    rw [hk0]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro h
    exact hk (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by have := P.zeta_nonneg i; omega⟩)

/-- **The source vanishes at the empty section.**  `PE` is the source profile with top row `R q`,
`PJ` that of a diagram of span `R` with a coframe `cJ` at `φ` solving all its rows including the
top, and `g`, `l` the lower coframe data of the inner `U` with lists `XU`, `YU`.  If the lists of
`PE` have the window of `U` below `q` and on the residue class `0 mod q` are `q` times those of
`PJ`, then `ψ = [z^m] H†` kills the source Schur function of `PE`. -/
theorem source_vanishing {mE nJ : ℕ} (PE : Profile mE) (PJ : Profile nJ) {q R : ℕ} (hq : 0 < q)
    (hR : 1 ≤ R) (hPE0 : PE.xi 0 = (R : ℤ) * q) (hPJ0 : PJ.xi 0 = R) (φ : Lambda →+* K)
    (cJ : Fin (nJ + 1) → K) (hlastJ : cJ (Fin.last nJ) = 1)
    (hrowsJ : ∀ i : Fin nJ, ∑ j, cJ j * φ (hh (PJ.xi i.succ - PJ.zeta j)) = 0)
    (htopJ : ∑ j, cJ j * φ (hh (PJ.xi 0 - PJ.zeta j)) = 0)
    {XU YU : Finset ℤ} {g l : K⟦X⟧} (hd : SectionData q XU YU g l)
    (hX : ∀ x ∈ Finset.univ.image PE.xi, 0 < x → x < q → x ∈ XU)
    (hY : ∀ y ∈ YU, y ∈ Finset.univ.image PE.zeta)
    (hresX : ∀ x ∈ Finset.univ.image PE.xi, (q : ℤ) ∣ x → x / q ∈ Finset.univ.image PJ.xi)
    (hresY : ∀ y ∈ Finset.univ.image PJ.zeta, (q : ℤ) * y ∈ Finset.univ.image PE.zeta) :
    evalSeries (emptySectionH q hq.ne' g l (rawSeries φ) (coframeSeries PJ cJ)) PE.schur = 0 := by
  have hq' : q ≠ 0 := hq.ne'
  set Y := rawSeries φ with hYdef
  set S := coframeSeries PJ cJ with hSdef
  have hY1 : constantCoeff Y = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [hYdef, rawSeries]
  have hS1 : constantCoeff S = 1 := constantCoeff_coframeSeries PJ cJ hlastJ
  set H := emptySectionH q hq' g l Y S with hHdef
  set G := emptySectionG q hq' g S with hGdef
  have hH0 : constantCoeff H = 1 := emptySectionH_const hq' hd.g1 hd.l1 hY1 hS1
  have hHG : H * G = emptySectionNum q hq' l Y S := emptySectionH_mul_G hd.g1 hS1
  -- the support of `G` lies on the lower list of the source
  have hGsupp : ∀ k : ℕ, k ≠ 0 → coeff k G ≠ 0 → (k : ℤ) ∈ Finset.univ.image PE.zeta := by
    intro k hk hne
    have e : coeff k G = coeff k g + coeff k (expand q hq' S) := by
      simp only [hGdef, emptySectionG, map_add, map_sub, PowerSeries.coeff_one, if_neg hk,
        sub_zero]
    by_cases hg : coeff k g ≠ 0
    · exact hY _ (hd.gsupp k hk hg)
    · rw [not_not] at hg
      rw [e, hg, zero_add] at hne
      rw [coeff_expand] at hne
      by_cases hdv : q ∣ k
      · rw [if_pos hdv] at hne
        have h1 := exists_zeta_of_coeff_coframeSeries PJ cJ hne
        have h2 := hresY _ h1
        have : (q : ℤ) * ((k / q : ℕ) : ℤ) = k := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hdv]
        rwa [this] at h2
      · rw [if_neg hdv] at hne; exact absurd rfl hne
  set c : Fin (mE + 1) → K := fun i => coeff (PE.zeta i).toNat G with hcdef
  have hGc : G = coframeSeries PE c := eq_coframeSeries_of_support PE G hGsupp
  have hG0 : constantCoeff G = 1 := by simp [hGdef, emptySectionG, hd.g1, hS1]
  have hlastE : c (Fin.last mE) = 1 := by
    simp only [hcdef, PE.zeta_last, Int.toNat_zero]
    rw [coeff_zero_eq_constantCoeff_apply, hG0]
  have hψ : ∀ k : ℕ, evalSeries H (hh (k : ℤ)) = coeff k H := evalSeries_hh_nat hH0
  have hφ : ∀ k : ℕ, φ (hh (k : ℤ)) = coeff k Y := fun k => (coeff_rawSeries φ k).symm
  -- the coefficient of the numerator
  have hnum : ∀ n : ℕ, 0 < n → coeff n (emptySectionNum q hq' l Y S) =
      coeff n l + (if q ∣ n then coeff (n / q) (Y * S) else 0) := by
    intro n hn
    simp only [emptySectionNum, ← map_mul, map_add, map_sub, PowerSeries.coeff_one,
      if_neg hn.ne', sub_zero, coeff_expand]
  have hJcoeff : ∀ m : ℕ, coeff m (Y * S) = ∑ j, cJ j * φ (hh ((m : ℤ) - PJ.zeta j)) := by
    intro m
    have := sum_hh_eq_coeff PJ cJ φ Y hφ (m : ℤ) (by positivity)
    rw [this, Int.toNat_natCast]
  have hrow : ∀ x : ℤ, x ∈ Finset.univ.image PE.xi → x < PE.xi 0 →
      ∑ j, c j * evalSeries H (hh (x - PE.zeta j)) = 0 := by
    intro x hx hlt
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.1 hx
    have hxpos := PE.xi_pos i0
    rw [sum_hh_eq_coeff PE c (evalSeries H) H hψ _ hxpos.le, ← hGc, hHG,
      hnum _ (by omega)]
    set n := (PE.xi i0).toNat with hn
    have hnx : (n : ℤ) = PE.xi i0 := by omega
    have hnpos : 0 < n := by omega
    by_cases hnq : n < q
    · have h1 : PE.xi i0 < q := by omega
      rw [hd.lrows _ (hX _ hx hxpos h1) h1.ne, if_neg (Nat.not_dvd_of_pos_of_lt hnpos hnq)]
      simp
    · rw [hd.ldeg n (by omega), zero_add]
      by_cases hdv : q ∣ n
      · rw [if_pos hdv]
        have hdvZ : (q : ℤ) ∣ PE.xi i0 := by rw [← hnx]; exact Int.natCast_dvd_natCast.2 hdv
        obtain ⟨i1, -, hi1⟩ := Finset.mem_image.1 (hresX _ hx hdvZ)
        have hdiv : ((n / q : ℕ) : ℤ) = PE.xi i0 / q := by rw [← hnx]; push_cast; rfl
        rw [hJcoeff, hdiv, ← hi1]
        obtain ⟨i2, rfl⟩ : ∃ i2 : Fin nJ, i1 = i2.succ := by
          have hne : i1 ≠ 0 := by
            intro h0
            rw [h0, hPJ0] at hi1
            have h3 := Int.ediv_mul_cancel hdvZ
            rw [← hi1, ← hPE0] at h3
            exact absurd h3.symm (by omega)
          obtain ⟨y, hy⟩ := Fin.exists_succ_eq.2 hne
          exact ⟨y, hy.symm⟩
        exact hrowsJ i2
      · rw [if_neg hdv]
  have hrowsE : ∀ i : Fin mE, ∑ j, c j * evalSeries H (hh (PE.xi i.succ - PE.zeta j)) = 0 :=
    fun i => hrow _ (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
      (PE.xi_strictAnti (Fin.succ_pos i))
  have htop : ∑ j, c j * evalSeries H (hh (PE.xi 0 - PE.zeta j)) = 0 := by
    have hxpos := PE.xi_pos 0
    rw [sum_hh_eq_coeff PE c (evalSeries H) H hψ _ hxpos.le, ← hGc, hHG]
    have hn : (PE.xi 0).toNat = R * q := by rw [hPE0]; omega
    rw [hn, hnum _ (Nat.mul_pos hR hq), hd.ldeg _ (Nat.le_mul_of_pos_left q hR), zero_add,
      if_pos (dvd_mul_left q R), Nat.mul_div_cancel _ hq, hJcoeff, ← hPJ0]
    exact htopJ
  rw [eval_schur_eq_of_coframe PE (evalSeries H) c hlastE hrowsE, htop, mul_zero]

end SkewRibbonPeriod
