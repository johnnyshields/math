-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdinaryPoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdinaryPoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdinaryPoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingSupport
import SkewRibbonRecognition.Comparison.NeutralChartSupport
import SkewRibbonRecognition.Comparison.MixedFlags

/-!
# The fixed determinants of the grade-zero ordinary chart are units

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`): "These solves prove the assertion on the
nonempty open set where the complete fixed determinants and the normalizing coefficients are
nonzero", at an ordinary (case-(a)) finer, on the grade-zero chart
`(landingNeutralP, landingBaseG)`.

The constant fixed block `D(0) = (h_{b - c})` on the native rows `B₀ = X_J ∩ (0, r)` and columns
`C₀ = (Y_J ∩ [0, r)) \ {t}`, and the low block on the rows and columns at most `v`, are interlaced
(`ordinary_counts`): on a connected `J`, `#(X_J ∩ [θ, q)) - #(Y_J ∩ [θ, q)) = h_J(θ - 1) - 1` at a
diagonal `q - 1` of height one, which is the case at `q = r` and at `q = v + 1`.  So at the letters
of `Λ` both are nonzero skew Schur functions (`det_listing_ne_zero`).  The chart has a point over
the fraction field of `Λ` whose letters below `r` are those of `Λ` (`ordinary_point`): the system
`h_{x - t} + ∑_y g_y h_{x - y} = 0` on the rows `B₀` and the unknown columns `C₀` is `D(0)` itself,
and when `t > 0` the constant term `g_0` is nonzero because the system normalized at `0` is
interlaced too.  The actual fixed matrix is block lower triangular with diagonal blocks `D(0)` and
the low block (`det_ne_zero_of_blocks`).  Specializing at the point gives both units
(`ordinary_fixed_units`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Polynomial
open scoped Matrix

/-! ### Interlaced counts at a diagonal of height one -/

theorem hwd_neg_one (J : Diagram) : hwd J (-1) = 0 := by
  unfold hwd; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- **The window counts are interlaced**: on a connected `J`, at a diagonal `q - 1` of height one
and a column `n < q` of `J`, the rows `X_J ∩ [0, q)` and the columns `(Y_J ∩ [0, q)) \ {n}` have
equal size and are interlaced. -/
theorem ordinary_counts {J : Diagram} (hJ : IsConnectedSkew J) {q n : ℤ} (hq1 : 1 ≤ q)
    (hqN : q ≤ span J) (hq : hwd J (q - 1) = 1) (hn : n ∈ betaY J) (hnq : n < q) :
    (((betaY J).filter (· < q)).erase n).card = ((betaX J).filter (· < q)).card ∧
      ∀ θ, ((((betaY J).filter (· < q)).erase n).filter (θ ≤ ·)).card ≤
        (((betaX J).filter (· < q)).filter (θ ≤ ·)).card := by
  have hX := mem_betaX_iff_Xw hJ
  have hY := mem_betaY_iff_Yw hJ
  have hn0 : 0 ≤ n := ((hY n).mp hn).1
  have hnm : n ∈ (betaY J).filter (· < q) := Finset.mem_filter.mpr ⟨hn, hnq⟩
  -- the count of the erased list
  have herase : ∀ θ, ((((betaY J).filter (· < q)).erase n).filter (θ ≤ ·)).card +
      (if θ ≤ n then 1 else 0)
      = (((betaY J).filter (· < q)).filter (θ ≤ ·)).card := by
    intro θ
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hnm, h⟩)
    · rw [Finset.erase_eq_of_notMem (fun hm => h (Finset.mem_filter.mp hm).2), add_zero]
  have hcnt : ∀ θ, 0 ≤ θ → θ ≤ q →
      ((((betaX J).filter (· < q)).filter (θ ≤ ·)).card : ℤ) -
        (((betaY J).filter (· < q)).filter (θ ≤ ·)).card = hwd J (θ - 1) - 1 := by
    intro θ h0 h1
    have := tail_count hJ h0 h1 hqN
    rwa [hq] at this
  -- below zero the counts are those at zero
  have hlow : ∀ θ, θ ≤ 0 → ∀ S : Finset ℤ, (∀ x ∈ S, 0 ≤ x) →
      (S.filter (θ ≤ ·)).card = (S.filter ((0 : ℤ) ≤ ·)).card := by
    intro θ hθ S hS
    rw [Finset.filter_true_of_mem fun x hx => by have := hS x hx; omega,
      Finset.filter_true_of_mem fun x hx => hS x hx]
  have hXnn : ∀ x ∈ (betaX J).filter (· < q), 0 ≤ x := fun x hx => by
    have := (hX x).mp (Finset.mem_filter.mp hx).1; omega
  have hYnn : ∀ x ∈ (betaY J).filter (· < q), 0 ≤ x := fun x hx =>
    ((hY x).mp (Finset.mem_filter.mp hx).1).1
  have hYnn' : ∀ x ∈ ((betaY J).filter (· < q)).erase n, 0 ≤ x := fun x hx =>
    hYnn x (Finset.mem_of_mem_erase hx)
  have hzero := hcnt 0 le_rfl (by omega)
  rw [show (0 : ℤ) - 1 = -1 by ring, hwd_neg_one] at hzero
  have hz := herase 0
  rw [ite_eq_left hn0] at hz
  constructor
  · have c1 : ((((betaY J).filter (· < q)).erase n).filter (fun x => (0 : ℤ) ≤ x)).card =
        (((betaY J).filter (· < q)).erase n).card := by rw [Finset.filter_true_of_mem hYnn']
    have c2 : (((betaX J).filter (· < q)).filter (fun x => (0 : ℤ) ≤ x)).card =
        ((betaX J).filter (· < q)).card := by rw [Finset.filter_true_of_mem hXnn]
    omega
  intro θ
  by_cases hθ0 : θ ≤ 0
  · rw [hlow θ hθ0 _ hYnn', hlow θ hθ0 _ hXnn]; omega
  by_cases hθq : q < θ
  · rw [Finset.card_eq_zero.mpr (Finset.filter_false_of_mem fun x hx => by
      have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2; omega)]
    exact Nat.zero_le _
  have h1 := hcnt θ (by omega) (by omega)
  have h2 : 1 ≤ hwd J (θ - 1) := hwd_pos hJ (by omega) (by omega)
  have h3 := herase θ
  omega

/-! ### Jacobi–Trudi determinants on listings -/

/-- **An interlaced Jacobi–Trudi determinant on any listing is nonzero.** -/
theorem det_listing_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ κ : ι → ℤ)
    (hρi : Function.Injective ρ) (hκi : Function.Injective κ) {R C : Finset ℤ}
    (hρ : ∀ y, y ∈ R ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ C ↔ ∃ j, κ j = y)
    (hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card) :
    (Matrix.of fun i j => hΛ (ρ i - κ j)).det ≠ 0 := by
  classical
  have hR : R = Finset.univ.image ρ := by ext y; rw [hρ]; simp
  have hC : C = Finset.univ.image κ := by ext y; rw [hκ]; simp
  have hRc : R.card = Fintype.card ι := by
    rw [hR, Finset.card_image_of_injective _ hρi, Finset.card_univ]
  have hCc : C.card = Fintype.card ι := by
    rw [hC, Finset.card_image_of_injective _ hκi, Finset.card_univ]
  set ξ := decEnum R hRc
  set ζ := decEnum C hCc
  have hξ : StrictAnti ξ := decEnum_strictAnti R hRc
  have hζ : StrictAnti ζ := decEnum_strictAnti C hCc
  have hle : ∀ i, ζ i ≤ ξ i := decEnum_le_of_count hRc hCc hcount
  have hdet := det_jtF_ne_zero hξ hζ hle
  obtain ⟨e, he⟩ := exists_equiv_of_values ρ ξ hρi hξ.injective fun y => by
    rw [← hρ]; exact ⟨fun h => exists_decEnum R hRc h, fun ⟨i, hi⟩ => hi ▸ decEnum_mem R hRc i⟩
  obtain ⟨f, hf⟩ := exists_equiv_of_values κ ζ hκi hζ.injective fun y => by
    rw [← hκ]; exact ⟨fun h => exists_decEnum C hCc h, fun ⟨i, hi⟩ => hi ▸ decEnum_mem C hCc i⟩
  have hA : (Matrix.of fun i j => hΛ (ρ i - κ j)) =
      ((jtF ξ ζ).submatrix id (f.symm.trans e).symm).submatrix e e := by
    ext i j
    simp [jtF, SkewGluing.jtMatrix, hΛ, ← he, ← hf]
  rw [hA, Matrix.det_submatrix_equiv_self]
  have := Matrix.det_permute' (f.symm.trans e).symm (jtF ξ ζ)
  rw [this]
  exact mul_ne_zero (by simp [Units.ne_zero]) hdet

/-! ### Block lower triangular determinants on the actual fixed index -/

/-- **A block lower triangular matrix on the actual fixed index with nonsingular diagonal blocks is
nonsingular.** -/
theorem det_ne_zero_of_blocks {K : Type*} [Field K] {M v k' : ℕ} {B₀ : Fin k' → ℕ}
    (A : Matrix (FixIdx M v B₀) (FixIdx M v B₀) K) (hlow : ∀ p q, p.1.1 < q.1.1 → A p q = 0)
    (hdiag : ∀ a : Fin (M + 1),
      (Matrix.of fun (p q : {p : FixIdx M v B₀ // p.1.1 = a}) => A p q).det ≠ 0) :
    A.det ≠ 0 := by
  classical
  rw [← Matrix.det_transpose]
  have hbt : Matrix.BlockTriangular (Matrix.transpose A) (fun p : FixIdx M v B₀ => p.1.1) :=
      fun i j hji => by
    rw [Matrix.transpose_apply]; exact hlow j i hji
  rw [hbt.det]
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  have e : Matrix.toSquareBlock (Matrix.transpose A) (fun p : FixIdx M v B₀ => p.1.1) a =
      Matrix.transpose (Matrix.of fun (p q : {p : FixIdx M v B₀ // p.1.1 = a}) => A p q) := by
    ext p q; rfl
  rw [e, Matrix.det_transpose]
  exact hdiag a

/-! ### The fixed solve at the letters of `Λ` -/

/-- **The ordinary fixed solve.**  On a connected `J` of span at least `r` with `h_J(r - 1) = 1`,
at a column `t < r`, the system `h_{x - t} + ∑_{y ∈ C} g_y h_{x - y} = 0` on the native rows
`B = X_J ∩ (0, r)` and the native columns `C = (Y_J ∩ [0, r)) \ {t}` has a solution, and when
`t ≠ 0` its constant term `g_0` is nonzero. -/
theorem ordinary_solution (μ : MarkedInner) (hJ : IsConnectedSkew μ.E) (hr1 : 1 ≤ μ.period)
    (hrN : μ.period ≤ span μ.E) (hq : hwd μ.E (μ.period - 1) = 1) {t : ℤ}
    (ht : t ∈ betaY μ.E) (htr : t < μ.period) :
    ∃ g : ℤ → FractionRing Lambda, (∀ y, y ∉ nativeCols μ t → g y = 0) ∧
      (∀ x ∈ nativeRows μ, hΛ (x - t) + ∑ y ∈ nativeCols μ t, g y * hΛ (x - y) = 0) ∧
      (t ≠ 0 → g 0 ≠ 0) := by
  classical
  have h0Y : (0 : ℤ) ∈ betaY μ.E :=
    (mem_betaY_iff_Yw hJ 0).mpr ⟨le_rfl, by have := span_pos hJ; omega, Yw_zero _⟩
  have hcard : (nativeCols μ t).card = (nativeRows μ).card :=
    (ordinary_counts hJ hr1 hrN hq ht htr).1
  have hcount : ∀ θ, ((nativeCols μ t).filter (θ ≤ ·)).card ≤
      ((nativeRows μ).filter (θ ≤ ·)).card := (ordinary_counts hJ hr1 hrN hq ht htr).2
  set ξ := decEnum (nativeRows μ) rfl with hξdef
  set ζ := decEnum (nativeCols μ t) hcard
  have hξ : StrictAnti ξ := decEnum_strictAnti (nativeRows μ) rfl
  have hζ : StrictAnti ζ := decEnum_strictAnti (nativeCols μ t) hcard
  have hle : ∀ i, ζ i ≤ ξ i := decEnum_le_of_count rfl hcard hcount
  have hdet := det_jtF_ne_zero hξ hζ hle
  have hR : ∀ y, y ∈ nativeRows μ ↔ ∃ i, ξ i = y := fun y =>
    ⟨fun h => exists_decEnum _ rfl h, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ rfl i⟩
  have hζmem : ∀ j, ζ j ∈ nativeCols μ t := fun j => decEnum_mem _ hcard j
  have hsumζ : ∀ (F : ℤ → FractionRing Lambda), ∑ j, F (ζ j) = ∑ y ∈ nativeCols μ t, F y :=
    fun F => sum_decEnum _ hcard F
  clear_value ξ ζ
  set b : Fin _ → FractionRing Lambda := fun i => hΛ (ξ i - t)
  set w := -((jtF ξ ζ)⁻¹ *ᵥ b) with hwdef
  have hsolve : jtF ξ ζ *ᵥ w = -b := by
    rw [hwdef, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  obtain ⟨g, hgζ, hg0⟩ : ∃ g : ℤ → FractionRing Lambda, (∀ j, g (ζ j) = w j) ∧
      ∀ y, y ∉ nativeCols μ t → g y = 0 := by
    refine ⟨fun y => if h : ∃ j, ζ j = y then w h.choose else 0, fun j => ?_, fun y hy => ?_⟩
    · have hex : ∃ j', ζ j' = ζ j := ⟨j, rfl⟩
      simp only [dite_eq_left hex]
      rw [hζ.injective hex.choose_spec]
    · exact dite_eq_right fun ⟨j, hj⟩ => hy (hj ▸ hζmem j)
  have hrow : ∀ x ∈ nativeRows μ, hΛ (x - t) + ∑ y ∈ nativeCols μ t, g y * hΛ (x - y) = 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hR x).mp hx
    rw [← hsumζ (fun y => g y * hΛ (ξ i - y))]
    have e := congrFun hsolve i
    simp only [Matrix.mulVec, dotProduct, jtF, Matrix.map_apply, SkewGluing.jtMatrix,
      Matrix.of_apply, Pi.neg_apply, b] at e
    simp only [hgζ]
    simp only [hΛ] at e ⊢
    rw [show ∑ j, w j * algebraMap Lambda (FractionRing Lambda) (hh (ξ i - ζ j)) =
        ∑ j, algebraMap Lambda (FractionRing Lambda) (hh (ξ i - ζ j)) * w j from
      Finset.sum_congr rfl fun j _ => mul_comm _ _]
    linear_combination e
  refine ⟨g, hg0, hrow, fun ht0 hgz => ?_⟩
  -- the system normalized at `0`
  have hcard0 : (nativeCols μ 0).card = (nativeRows μ).card :=
    (ordinary_counts hJ hr1 hrN hq h0Y (by omega)).1
  have hcount0 : ∀ θ, ((nativeCols μ 0).filter (θ ≤ ·)).card ≤
      ((nativeRows μ).filter (θ ≤ ·)).card := (ordinary_counts hJ hr1 hrN hq h0Y (by omega)).2
  have hle0 : ∀ i, decEnum (nativeCols μ 0) hcard0 i ≤ ξ i := by
    rw [hξdef]; exact decEnum_le_of_count rfl hcard0 hcount0
  set ζ0 := decEnum (nativeCols μ 0) hcard0
  have hζ0 : StrictAnti ζ0 := decEnum_strictAnti _ hcard0
  have hdet0 := det_jtF_ne_zero hξ hζ0 hle0
  have hsum0 : ∀ (F : ℤ → FractionRing Lambda), ∑ j, F (ζ0 j) = ∑ y ∈ nativeCols μ 0, F y :=
    fun F => sum_decEnum _ hcard0 F
  have htC0 : t ∈ nativeCols μ 0 :=
    Finset.mem_erase.mpr ⟨ht0, Finset.mem_filter.mpr ⟨ht, htr⟩⟩
  have h0C : (0 : ℤ) ∈ nativeCols μ t :=
    Finset.mem_erase.mpr ⟨Ne.symm ht0, Finset.mem_filter.mpr ⟨h0Y, by omega⟩⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j, ζ0 j = t := exists_decEnum _ hcard0 htC0
  clear_value ζ0
  have hcols : (nativeCols μ 0).erase t = (nativeCols μ t).erase 0 := by
    ext y
    simp only [nativeCols, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
  have htC : t ∉ nativeCols μ t := fun h => (Finset.mem_erase.mp h).1 rfl
  obtain ⟨W, hWt, hWo⟩ : ∃ W : ℤ → FractionRing Lambda, W t = 1 ∧ ∀ y, y ≠ t → W y = g y :=
    ⟨fun y => if y = t then 1 else g y, by simp, fun y hy => by simp [hy]⟩
  have hnull : jtF ξ ζ0 *ᵥ (fun j => W (ζ0 j)) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, jtF, Matrix.map_apply, SkewGluing.jtMatrix,
      Matrix.of_apply, Pi.zero_apply]
    change ∑ j, algebraMap Lambda (FractionRing Lambda) (hh (ξ i - ζ0 j)) * W (ζ0 j) = 0
    rw [hsum0 (fun y => algebraMap Lambda (FractionRing Lambda) (hh (ξ i - y)) * W y),
      ← Finset.add_sum_erase _ _ htC0, hcols]
    have hrw := hrow (ξ i) ((hR _).mpr ⟨i, rfl⟩)
    rw [← Finset.add_sum_erase _ _ h0C, hgz, zero_mul, zero_add] at hrw
    have hW : ∀ y ∈ (nativeCols μ t).erase 0,
        algebraMap Lambda (FractionRing Lambda) (hh (ξ i - y)) * W y = g y * hΛ (ξ i - y) :=
      fun y hy => by
        have hyt : y ≠ t := fun h => by subst h; exact htC (Finset.mem_of_mem_erase hy)
        rw [hWo y hyt, hΛ]; ring
    rw [Finset.sum_congr rfl hW, hWt, mul_one]
    exact hrw
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet0 hnull
  have h1 : W (ζ0 j₀) = 0 := congrFun hz j₀
  rw [hj₀, hWt] at h1
  exact one_ne_zero h1

/-! ### A point of the grade-zero chart with the letters of `Λ` below `r` -/

section Point

variable (L : LandingData)

/-- The grade-zero numerator at an assignment `c` of the coordinates. -/
noncomputable def neutralPoly {A : Type*} [CommRing A] (c : LandingCoords L → A) : A[X] :=
  ∑ k ∈ lowPPositions L, C (c (.inr (.inr (.inl (.inl k))))) * X ^ k +
    ∑ p : OutsideP L.μ.E L.μ.width, C (c (landingPC L p)) * X ^ p.val.toNat

/-- The wave-free ordinary denominator at an assignment `c` of the coordinates. -/
noncomputable def baseGPoly {A : Type*} [CommRing A] (c : LandingCoords L → A) (t : ℕ) : A[X] :=
  X ^ t + ∑ k ∈ lowGPositions L t, C (c (.inr (.inr (.inl (.inr k))))) * X ^ k +
    ∑ g : OutsideG L.μ.E L.μ.width, C (c (landingGC L g)) * X ^ g.val.toNat

theorem landingNeutralP_eq : landingNeutralP L = neutralPoly L (landingX L) := rfl

theorem landingBaseG_eq_base (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) :
    landingBaseG L s t = baseGPoly L (landingX L) t := by
  unfold landingBaseG baseGPoly
  rw [ite_eq_right_iff.mpr (fun h => absurd h hmix), sub_zero]

theorem map_neutralPoly {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (c : LandingCoords L → A) : (neutralPoly L c).map g = neutralPoly L (g ∘ c) := by
  simp [neutralPoly, Polynomial.map_sum]

theorem map_baseGPoly {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (c : LandingCoords L → A) (t : ℕ) : (baseGPoly L c t).map g = baseGPoly L (g ∘ c) t := by
  simp [baseGPoly, Polynomial.map_sum]

variable {L}

theorem coeff_neutralPoly_specC {A : Type*} [CommRing A] (Pt Gt Rt : ℕ → A) (e : ℕ) :
    (neutralPoly L (specC L Pt Gt Rt)).coeff e =
      (if e ∈ lowPPositions L then Pt e else 0) +
        (if (e : ℤ) ∈ availableRows L.μ.E L.μ.width then Pt e else 0) := by
  unfold neutralPoly
  rw [coeff_add]
  congr 1
  · exact coeff_lowSum _ _ e
  · exact coeff_outsideSum (availableRows_pos L) Pt e

theorem coeff_baseGPoly_specC {A : Type*} [CommRing A] (Pt Gt Rt : ℕ → A) (t e : ℕ) :
    (baseGPoly L (specC L Pt Gt Rt) t).coeff e =
      (if e = t then 1 else 0) + (if e ∈ lowGPositions L t then Gt e else 0) +
        (if (e : ℤ) ∈ availableCols L.μ.E L.μ.width then Gt e else 0) := by
  unfold baseGPoly
  rw [coeff_add, coeff_add, coeff_X_pow]
  congr 1
  · congr 1
    exact coeff_lowSum _ _ e
  · exact coeff_outsideSum (availableCols_pos L) Gt e

/-- **A point of the grade-zero ordinary chart with the letters of `Λ` below `r`**, at which the
constant term of the denominator is nonzero. -/
theorem ordinary_point {r : ℕ} (hr : (r : ℤ) = L.μ.period) {t : ℕ}
    (ht : (t : ℤ) ∈ betaY L.μ.E) (htv : t ≤ L.μ.width) :
    ∃ c : LandingCoords L → FractionRing Lambda,
      (baseGPoly L c t).coeff 0 ≠ 0 ∧ ∀ n : ℕ, n < r →
      PowerSeries.coeff n ((neutralPoly L c : PowerSeries (FractionRing Lambda)) *
        (baseGPoly L c t : PowerSeries (FractionRing Lambda))⁻¹) = hΛ n := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hX := mem_betaX_iff_Xw hJ
  have hY := mem_betaY_iff_Yw hJ
  obtain ⟨g, hg0, hrow, hgnz⟩ := ordinary_solution L.μ hJ hr1 (by omega) (mixed_heights hl).2.1
    ht (by omega)
  have hCnn : ∀ y ∈ nativeCols L.μ (t : ℤ), 0 ≤ y ∧ y < r := fun y hy => by
    have h := Finset.mem_erase.mp hy
    have h2 := Finset.mem_filter.mp h.2
    exact ⟨((hY y).mp h2.1).1, by omega⟩
  set Gt : ℕ → FractionRing Lambda := fun e => g e
  set Gp : PowerSeries (FractionRing Lambda) :=
    PowerSeries.X ^ t + ∑ y ∈ nativeCols L.μ (t : ℤ), PowerSeries.C (g y) * PowerSeries.X ^ y.toNat
  set Pt : ℕ → FractionRing Lambda := fun e =>
    if e < r then PowerSeries.coeff e (Gp * lambdaH) else 0
  set c := specC L Pt Gt (fun _ => 0)
  have mLG : ∀ e : ℕ, e ∈ lowGPositions L t ↔ e < L.μ.width + 1 ∧ e ≠ t ∧ (e : ℤ) ∈ betaY L.μ.E :=
    fun e => by simp only [lowGPositions, Finset.mem_filter, Finset.mem_range]
  have mAC : ∀ y : ℤ, y ∈ availableCols L.μ.E L.μ.width ↔
      ((L.μ.width : ℤ) < y ∧ y < span L.μ.E) ∧ y ∈ betaY L.μ.E :=
    fun y => by simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo]
  have mLP : ∀ e : ℕ, e ∈ lowPPositions L ↔ e < L.μ.width + 1 ∧ (e : ℤ) ∉ betaX L.μ.E :=
    fun e => by simp only [lowPPositions, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range]
  have mAR : ∀ y : ℤ, y ∈ availableRows L.μ.E L.μ.width ↔
      ((L.μ.width : ℤ) < y ∧ y < span L.μ.E) ∧ y ∉ betaX L.μ.E :=
    fun y => by simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo]
  have mNC : ∀ e : ℕ, (e : ℤ) ∈ nativeCols L.μ (t : ℤ) ↔
      e < r ∧ e ≠ t ∧ (e : ℤ) ∈ betaY L.μ.E := fun e => by
    simp only [nativeCols, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3, by omega⟩
  -- the denominator at the point
  have hGcoeff : ∀ e : ℕ, (baseGPoly L c t).coeff e = (if e = t then 1 else 0) + g e := by
    intro e
    rw [coeff_baseGPoly_specC, add_assoc]
    congr 1
    by_cases hN : (e : ℤ) ∈ nativeCols L.μ (t : ℤ)
    · obtain ⟨h1, h2, h3⟩ := (mNC e).mp hN
      by_cases hev : e ≤ L.μ.width
      · rw [ite_eq_left ((mLG e).mpr ⟨by omega, h2, h3⟩),
          ite_eq_right (fun h => by have := ((mAC _).mp h).1.1; omega), add_zero]
      · rw [ite_eq_right (fun h => hev (by have := ((mLG e).mp h).1; omega)),
          ite_eq_left ((mAC _).mpr ⟨⟨by omega, by omega⟩, h3⟩), zero_add]
    · have hz : g e = 0 := hg0 _ hN
      simp only [Gt, hz, ite_self, add_zero]
  have hGpoly : (baseGPoly L c t : PowerSeries (FractionRing Lambda)) = Gp := by
    ext e
    rw [Polynomial.coeff_coe, hGcoeff]
    simp only [Gp, map_add, PowerSeries.coeff_X_pow, map_sum, PowerSeries.coeff_C_mul_X_pow]
    congr 1
    by_cases hN : (e : ℤ) ∈ nativeCols L.μ (t : ℤ)
    · rw [Finset.sum_eq_single (e : ℤ)]
      · simp
      · intro y hy hne
        refine ite_eq_right fun h => hne ?_
        have := (hCnn y hy).1; omega
      · intro h; exact absurd hN h
    · rw [hg0 _ hN]
      refine (Finset.sum_eq_zero fun y hy => ite_eq_right fun h => ?_).symm
      exact hN (by have := (hCnn y hy).1; rwa [show (e : ℤ) = y by omega])
  have hGc : (baseGPoly L c t).coeff 0 ≠ 0 := by
    rw [hGcoeff]
    by_cases ht0 : t = 0
    · subst ht0
      have hz : g 0 = 0 := hg0 _ (fun h => (Finset.mem_erase.mp h).1 rfl)
      simp [hz]
    · rw [ite_eq_right (Ne.symm ht0), zero_add]
      exact hgnz (by exact_mod_cast ht0)
  have hG0 : PowerSeries.constantCoeff Gp ≠ 0 := by
    rw [← hGpoly, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hGc
  -- the rows of `G_p Λ`
  have hGrow : ∀ x : ℕ, (x : ℤ) ∈ nativeRows L.μ → PowerSeries.coeff x (Gp * lambdaH) = 0 := by
    intro x hx
    rw [add_mul, Finset.sum_mul, map_add, map_sum, coeff_X_pow_mul_lambdaH]
    have hc' : ∀ y ∈ nativeCols L.μ (t : ℤ), PowerSeries.coeff x
        (PowerSeries.C (g y) * PowerSeries.X ^ y.toNat * lambdaH) = g y * hΛ ((x : ℤ) - y) :=
      fun y hy => by
        rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_lambdaH,
          Int.toNat_of_nonneg (hCnn y hy).1]
    rw [Finset.sum_congr rfl hc']
    exact hrow _ hx
  -- the numerator at the point below `r`
  have hconv : ∀ e : ℕ, e < r →
      PowerSeries.coeff e (neutralPoly L c : PowerSeries (FractionRing Lambda)) =
        PowerSeries.coeff e ((baseGPoly L c t : PowerSeries _) * lambdaH) := by
    intro e he
    rw [Polynomial.coeff_coe, coeff_neutralPoly_specC, hGpoly]
    by_cases hXe : (e : ℤ) ∈ betaX L.μ.E
    · rw [ite_eq_right (fun h => ((mLP e).mp h).2 hXe),
        ite_eq_right (fun h => ((mAR _).mp h).2 hXe), add_zero,
        hGrow e (Finset.mem_filter.mpr ⟨hXe, by omega⟩)]
    · simp only [Pt, ite_eq_left he]
      by_cases hev : e ≤ L.μ.width
      · rw [ite_eq_left ((mLP e).mpr ⟨by omega, hXe⟩),
          ite_eq_right (fun h => by have := ((mAR _).mp h).1.1; omega), add_zero]
      · rw [ite_eq_right (fun h => hev (by have := ((mLP e).mp h).1; omega)),
          ite_eq_left ((mAR _).mpr ⟨⟨by omega, by omega⟩, hXe⟩), zero_add]
  refine ⟨c, hGc, fun n hn => ?_⟩
  rw [coeff_div_of_trunc (by rwa [hGpoly]) hconv hn, coeff_lambdaH]
  rfl

end Point

/-! ### Specialization of the chart letters -/

section Spec

variable {L : LandingData}

/-- **An interlaced Jacobi–Trudi determinant of the grade-zero letters is nonzero.**  The letters of
`landingNeutralP / landingBaseG`, read on any listing `ρ` of rows below `r` and `κ` of nonnegative
columns whose value sets are interlaced, have a nonzero Jacobi–Trudi determinant: specialized at
`ordinary_point` they are the letters of `Λ`, where the determinant is a nonzero skew Schur
function. -/
theorem neutral_jt_det_ne_zero {r : ℕ} (hr : (r : ℤ) = L.μ.period) {t : ℕ}
    (ht : (t : ℤ) ∈ betaY L.μ.E) (htv : t ≤ L.μ.width) (s₀ : ℕ) (hmix : ¬ L.μ.case.IsMixed)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ κ : ι → ℤ) (hρr : ∀ i, ρ i < r)
    (hκ0 : ∀ j, 0 ≤ κ j) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
    {R C : Finset ℤ} (hρ : ∀ y, y ∈ R ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ C ↔ ∃ j, κ j = y)
    (hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card) :
    (Matrix.of fun i j => alphabet ((landingNeutralP L : PowerSeries
      (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t) (ρ i - κ j)).det ≠ 0 := by
  classical
  obtain ⟨c, hc0, hcpt⟩ := ordinary_point hr ht htv
  set P := MvPolynomial (LandingCoords L) ℚ
  set GX : P[X] := baseGPoly L (fun i => MvPolynomial.X i) t
  set PX : P[X] := neutralPoly L (fun i => MvPolynomial.X i)
  set u : P := GX.coeff 0
  set ev : P →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom
  have hevX : (ev ∘ fun i => (MvPolynomial.X i : P)) = c := by
    funext i; simp only [ev, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X c i
  have hevu : ev u = (baseGPoly L c t).coeff 0 := by
    simp only [u, GX]
    rw [← Polynomial.coeff_map, map_baseGPoly, hevX]
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← hevu, h, map_zero])
  set Rr := Localization.Away u
  have hinjP : Function.Injective (algebraMap P Rr) :=
    IsLocalization.injective Rr (powers_le_nonZeroDivisors_of_noZeroDivisors hu0)
  have hiP : Function.Injective (algebraMap P (CoordField (LandingCoords L))) :=
    IsFractionRing.injective P _
  have huK : IsUnit (algebraMap P (CoordField (LandingCoords L)) u) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hiP).mpr hu0)
  have huΛ : IsUnit (ev u) := isUnit_iff_ne_zero.mpr (by rw [hevu]; exact hc0)
  set f : Rr →+* CoordField (LandingCoords L) := IsLocalization.Away.lift u huK
  set φ : Rr →+* FractionRing Lambda := IsLocalization.Away.lift u huΛ
  have hf : Function.Injective f := by
    change Function.Injective (IsLocalization.lift _)
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun h => congrArg _ (hinjP h), fun h => congrArg _ (hiP h)⟩
  have hfP : ∀ a : P, f (algebraMap P Rr a) = algebraMap P _ a := IsLocalization.Away.lift_eq u huK
  have hφP : ∀ a : P, φ (algebraMap P Rr a) = ev a := IsLocalization.Away.lift_eq u huΛ
  set U : Rrˣ := (IsLocalization.Away.algebraMap_isUnit (S := Rr) u).unit
  have hGR : (GX.map (algebraMap P Rr)).coeff 0 = (U : Rr) := by
    rw [Polynomial.coeff_map]; rfl
  set hR : ℤ → Rr := polyLetter (PX.map (algebraMap P Rr)) (GX.map (algebraMap P Rr)) U
  have hX : ((algebraMap P (CoordField (LandingCoords L))) ∘ fun i => (MvPolynomial.X i : P)) =
      landingX L := by
    funext i; rfl
  have hfR : ∀ n, f (hR n) = alphabet ((landingNeutralP L : PowerSeries
      (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t) n := by
    intro n
    rw [map_polyLetter f _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : f.comp (algebraMap P Rr) = algebraMap P (CoordField (LandingCoords L)) :=
      RingHom.ext hfP
    rw [e1, map_neutralPoly, map_baseGPoly, hX, ← landingNeutralP_eq,
      ← landingBaseG_eq_base L s₀ t hmix]
    unfold alphabet landingBaseGinv
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · rfl
    · omega
  have hφ : ∀ n : ℤ, n < r → φ (hR n) = hΛ n := by
    intro n hn
    rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : φ.comp (algebraMap P Rr) = ev := RingHom.ext hφP
    rw [e1, map_neutralPoly, map_baseGPoly, hevX]
    split_ifs with h
    · rw [hΛ_of_neg h]
    · rw [hcpt n.toNat (by omega), Int.toNat_of_nonneg (by omega)]
  set MR : Matrix ι ι Rr := Matrix.of fun i j => hR (ρ i - κ j)
  have hMK : (Matrix.of fun i j => alphabet ((landingNeutralP L : PowerSeries
      (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t) (ρ i - κ j)) = MR.map f := by
    ext i j; simp [MR, hfR]
  have hMΛ : MR.map φ = Matrix.of fun i j => hΛ (ρ i - κ j) := by
    ext i j
    simp only [MR, Matrix.map_apply, Matrix.of_apply]
    exact hφ _ (by have := hρr i; have := hκ0 j; omega)
  have hΛdet := det_listing_ne_zero ρ κ hρi hκi hρ hκ hcount
  rw [← hMΛ, show (MR.map φ).det = φ MR.det from (RingHom.map_det φ MR).symm] at hΛdet
  rw [hMK, show (MR.map f).det = f MR.det from (RingHom.map_det f MR).symm]
  intro h0
  exact hΛdet (by rw [(map_eq_zero_iff f hf).mp h0, map_zero])

end Spec

/-! ### The fixed determinants are units -/

section Units

variable {L : LandingData}

/-- **`hDu₀`, `hD₀` on the grade-zero ordinary chart.**  At a case-(a) finer with phases `(s, t)`,
on the native row list `B₀` of `X_J ∩ (0, r)` and the native column list `C₀` of
`(Y_J ∩ [0, r)) \ {t}`, indexed so that a row and a column of the same index lie on the same side
of `v`, the fixed block `D(u)` and the actual fixed matrix have unit determinants. -/
theorem ordinary_fixed_units (hc : L.μ.case = .a) {s t : ℕ} (hph : L.μ.HasPhases s t) (s₀ M r v : ℕ)
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) :
    IsUnit (fixedBlock (alphabet ((landingNeutralP L : PowerSeries
      (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det ∧
    IsUnit (actualFixed ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
      landingBaseGinv (L := L) s₀ t) M r v B₀ C₀).det := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs0, hsw, ht0, htw⟩ := hasPhases_bounds hph
  have hmix : ¬ L.μ.case.IsMixed := by
    rw [hc]; simp [AttachCase.IsMixed]
  have htY : ((t : ℕ) : ℤ) ∈ betaY L.μ.E := by
    have hp := port_zero hl hph
    rw [hc] at hp
    simp only [portDecode, Prod.mk.injEq, zero_mul, zero_add] at hp
    exact (mem_betaY_iff_Yw hJ _).mpr ⟨by omega, by omega, hp.2⟩
  have htv : t ≤ L.μ.width := by omega
  have hBr : ∀ i, B₀ i < r := fun i => by
    have := (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).2; omega
  set H := (landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
    landingBaseGinv (L := L) s₀ t
  have hcard : (nativeCols L.μ (t : ℤ)).card = (nativeRows L.μ).card :=
    (ordinary_counts hJ hr1 (by omega) (mixed_heights hl).2.1 htY (by omega)).1
  have hcount : ∀ θ, ((nativeCols L.μ (t : ℤ)).filter (θ ≤ ·)).card ≤
      ((nativeRows L.μ).filter (θ ≤ ·)).card :=
    (ordinary_counts hJ hr1 (by omega) (mixed_heights hl).2.1 htY (by omega)).2
  have hBi : Function.Injective fun b => (B₀ b : ℤ) := fun x y h => hBinj (by simpa using h)
  have hCi : Function.Injective fun c => (C₀ c : ℤ) := fun x y h => hCinj (by simpa using h)
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have e : (PowerSeries.constantCoeff (R := CoordField (LandingCoords L))).mapMatrix
        (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))) =
        Matrix.of fun i j => alphabet H ((B₀ i : ℤ) - C₀ j) := by
      ext i j
      simp [fixedBlock, respSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [e]
    exact isUnit_iff_ne_zero.mpr (neutral_jt_det_ne_zero hr htY htv s₀ hmix
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (fun i => by have := hBr i; omega)
      (fun j => by positivity) hBi hCi hρ hκ hcount)
  · refine isUnit_iff_ne_zero.mpr (det_ne_zero_of_blocks _ (fun p q hpq => ?_) fun a => ?_)
    · simp only [actualFixed, Matrix.of_apply, hEntry]
      refine ite_eq_right fun h => absurd h ?_
      have h1 : p.1.1.val * r + r ≤ q.1.1.val * r := by
        have := Nat.mul_le_mul_right r (show p.1.1.val + 1 ≤ q.1.1.val from hpq)
        rwa [add_mul, one_mul] at this
      have := hBr p.1.2
      omega
    · set S := {p : FixIdx M v B₀ // p.1.1 = a}
      have hent : (Matrix.of fun (p q : S) => actualFixed H M r v B₀ C₀ p q) =
          Matrix.of fun (p q : S) => alphabet H ((B₀ p.1.1.2 : ℤ) - C₀ q.1.1.2) := by
        ext p q
        simp only [actualFixed, Matrix.of_apply, hEntry_eq_alphabet]
        rw [p.2, q.2]
        congr 1
        push_cast; ring
      rw [hent]
      have hρS : Function.Injective fun p : S => (B₀ p.1.1.2 : ℤ) := by
        intro p p' h
        have h2 : p.1.1.2 = p'.1.1.2 := hBinj (by simpa using h)
        exact Subtype.ext (Subtype.ext (Prod.ext (p.2.trans p'.2.symm) h2))
      have hκS : Function.Injective fun p : S => (C₀ p.1.1.2 : ℤ) := by
        intro p p' h
        have h2 : p.1.1.2 = p'.1.1.2 := hCinj (by simpa using h)
        exact Subtype.ext (Subtype.ext (Prod.ext (p.2.trans p'.2.symm) h2))
      by_cases haM : a.val < M
      · have mk : ∀ i : Fin k', ∃ p : S, p.1.1.2 = i := fun i =>
          ⟨⟨⟨(a, i), Or.inl haM⟩, rfl⟩, rfl⟩
        refine neutral_jt_det_ne_zero hr htY htv s₀ hmix _ _ (fun p => by
          have := hBr p.1.1.2; omega) (fun _ => by positivity) hρS hκS (R := nativeRows L.μ)
          (C := nativeCols L.μ (t : ℤ)) (fun y => ?_) (fun y => ?_) hcount
        · rw [hρ]
          constructor
          · rintro ⟨i, rfl⟩; obtain ⟨p, hp⟩ := mk i; exact ⟨p, by rw [hp]⟩
          · rintro ⟨p, rfl⟩; exact ⟨p.1.1.2, rfl⟩
        · rw [hκ]
          constructor
          · rintro ⟨i, rfl⟩; obtain ⟨p, hp⟩ := mk i; exact ⟨p, by rw [hp]⟩
          · rintro ⟨p, rfl⟩; exact ⟨p.1.1.2, rfl⟩
      · have haM' : a.val = M := by have := a.isLt; omega
        have hret : ∀ p : S, B₀ p.1.1.2 ≤ v := fun p => by
          have h := p.1.2
          simp only [Retained, p.2, haM', lt_self_iff_false, false_or] at h
          exact h
        have mk : ∀ i : Fin k', B₀ i ≤ v → ∃ p : S, p.1.1.2 = i := fun i hi =>
          ⟨⟨⟨(a, i), Or.inr hi⟩, rfl⟩, rfl⟩
        have hq1 : (1 : ℤ) ≤ (v : ℤ) + 1 := by omega
        have hqN : (v : ℤ) + 1 ≤ span L.μ.E := by omega
        have hq : hwd L.μ.E ((v : ℤ) + 1 - 1) = 1 := by
          rw [show (v : ℤ) + 1 - 1 = L.μ.width by omega]; exact (mixed_heights hl).1
        obtain ⟨-, hcnt⟩ := ordinary_counts hJ hq1 hqN hq htY (by omega)
        refine neutral_jt_det_ne_zero hr htY htv s₀ hmix _ _ (fun p => by
          have := hBr p.1.1.2; omega) (fun _ => by positivity) hρS hκS
          (R := (betaX L.μ.E).filter (· < (v : ℤ) + 1))
          (C := ((betaY L.μ.E).filter (· < (v : ℤ) + 1)).erase (t : ℤ)) (fun y => ?_)
          (fun y => ?_) hcnt
        · constructor
          · intro hy
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
            obtain ⟨i, hi⟩ := (hρ y).mp (Finset.mem_filter.mpr ⟨h1, by omega⟩)
            obtain ⟨p, hp⟩ := mk i (by omega)
            exact ⟨p, by rw [hp, hi]⟩
          · rintro ⟨p, rfl⟩
            have h := (hρ _).mpr ⟨p.1.1.2, rfl⟩
            have := hret p
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, by omega⟩
        · constructor
          · intro hy
            obtain ⟨hyt, hy2⟩ := Finset.mem_erase.mp hy
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy2
            obtain ⟨i, hi⟩ := (hκ y).mp
              (Finset.mem_erase.mpr ⟨hyt, Finset.mem_filter.mpr ⟨h1, by omega⟩⟩)
            obtain ⟨p, hp⟩ := mk i ((hlo i).mpr (by omega))
            exact ⟨p, by rw [hp, hi]⟩
          · rintro ⟨p, rfl⟩
            have h := Finset.mem_erase.mp ((hκ _).mpr ⟨p.1.1.2, rfl⟩)
            have := (hlo _).mp (hret p)
            exact Finset.mem_erase.mpr ⟨h.1, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp h.2).1, by omega⟩⟩

end Units

end SkewRibbonRecognition.Comparison
