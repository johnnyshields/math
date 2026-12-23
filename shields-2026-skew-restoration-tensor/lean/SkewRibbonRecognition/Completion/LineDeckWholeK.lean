-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckWholeK.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckWholeK.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckWholeK.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckCurl
import SkewRibbonRecognition.Comparison.LandingWholeFirst
import SkewRibbonRecognition.Comparison.LandingStageC4Clock
import SkewRibbonRecognition.Comparison.LandingFirstRespShape
import SkewRibbonRecognition.Completion.LineDeckDichotomy

/-!
# The three-weight gradient equation from a whole cutoff equation with orders `0` and `1`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: in the negative and empty
cases the cutoff equation of one coarse orientation carries the orders `n = 0` and `n = 1`, with
the weight `K_a` at `n = 1`.  The order-zero response is outside constant, and the first response
is `F_1 = A x + b` with `b` outside constant, so the order-one term contributes `K_a A x`: the
mixed blocks `K_a C_PG`, and the diagonal blocks with the weights `K_a / R_0` and `K_a R_0`
already inside `H_a` and `J_a`.

* `wholeResp_zero_const`: the order-zero whole response is outside constant.
* `wholeResp_one_matrix`: `F_1 = ∑_j A_{ij} x_j + b_i` with `b_i` outside constant.
* `gradientEqK_of_cutoff`: from `∑_{n ∈ s} c_n F_n + ∂ S = 0`, `s ⊆ [0, M]`, the weighted
  gradient equation `∑_j (w A)_{ij} x_j + Φ_i + ∂_i S = 0` with `H = R_0 ∑_{n ≥ 1} c_n U_{n-1}`,
  `J = R_0^{-1} ∑_{n ≥ 1} c_n R_{n-1}` and `K = c_1`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData} {s t : ℕ} {δ : ℤ} {k : ℕ} {B₀ C₀ : Fin k → ℤ} {M : ℕ}

/-- **The order-zero whole response is outside constant.** -/
theorem wholeResp_zero_const (d : WholeData L s t δ B₀ C₀ M) (o j : OutIn L) :
    partialField (inCoord L j) (wholeResp L s t δ B₀ C₀ 0 o) = 0 := by
  unfold wholeResp
  rw [wholeF_eq_twist s t d.hmix d.hs d.hr δ B₀ C₀ d.lists d.hD _ _ (d.hin o) 0]
  rw [zero_add, Finset.sum_range_one, Nat.sub_self, der_coeff_wholeTwistMap]
  have h0 : partialField (inFine L j) (coeffZ 0 (kindF (inKind L o) (alphabet (fineH L t))
      L.μ.period.toNat (s : ℤ) δ B₀ C₀ ((inPos L o : ℕ) : ℤ))) = 0 := d.h0 o j
  rw [Nat.cast_zero, h0, map_zero, map_zero]

/-- **The first whole response is a linear form in the outside coordinates plus an outside
constant.** -/
theorem wholeResp_one_matrix (d : WholeData L s t δ B₀ C₀ M) (o : OutIn L) :
    wholeResp L s t δ B₀ C₀ 1 o =
      ∑ j, partialField (inCoord L j) (wholeResp L s t δ B₀ C₀ 1 o) *
        outsideCoord (landingPC L) (landingGC L) j + wholeConst L s t δ B₀ C₀ 1 o := by
  have hfirst : ∀ j, partialField (inCoord L j) (wholeResp L s t δ B₀ C₀ 1 o)
      = fineMap L (fineA t L.μ.period.toNat s δ B₀ C₀ o j) := fun j =>
    partialField_wholeResp_one d o j
  have hx : ∀ j, outsideCoord (landingPC L) (landingGC L) j
      = fineMap L (coordElt (inFine L j)) := fun j => by
    rw [fineMap_coordElt, fineEmb_inFine, ← coordElt_inCoord]
  have hF1 : fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o
      = ∑ j, fineA t L.μ.period.toNat s δ B₀ C₀ o j * coordElt (inFine L j)
        + fineB t L.μ.period.toNat s δ B₀ C₀ o := by
    rw [fineB]; ring
  have e : (Finset.range (1 + 1)).erase 1 = {0} := by decide
  have h1 := wholeResp_one_eq d o
  rw [hF1, map_add, map_sum] at h1
  rw [wholeConst, e, Finset.sum_singleton]
  simp only [hfirst, hx]
  conv_lhs => rw [h1]
  simp only [map_mul, Nat.sub_self, Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_wholeTwistMap]
  ring

theorem sum_split_range {G : Type*} [AddCommMonoid G] (sset : Finset ℕ) (f : ℕ → G) :
    ∑ n ∈ sset, f n = ∑ n ∈ sset.filter (2 ≤ ·), f n + (if 1 ∈ sset then f 1 else 0)
      + (if 0 ∈ sset then f 0 else 0) := by
  have h : ∀ n ∈ sset, f n = (if 2 ≤ n then f n else 0) + (if n = 1 then f n else 0)
      + (if n = 0 then f n else 0) := by
    intro n _
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h1 : n = 1
      · subst h1; simp
      · rw [if_pos (by omega), if_neg h1, if_neg h0]; simp
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter,
    Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- **The three-weight gradient equation from the whole cutoff equation.**  For orders
`n ∈ sset ⊆ [0, M]` with outside-constant weights `c_n` and
`∑_n c_n F_{n,i} + ∂_i S = 0`, the first matrix `A = ∂_j F_1` satisfies
`∑_j (w A)_{ij} x_j + Φ_i + ∂_i S = 0` with `H = R_0 ∑_{n ≥ 1} c_n U_{n-1}`,
`J = R_0^{-1} ∑_{n ≥ 1} c_n R_{n-1}`, `K = c_1` (zero when `1 ∉ sset`). -/
theorem gradientEqK_of_cutoff (d : WholeData L s t δ B₀ C₀ M) (sset : Finset ℕ)
    (hsset : ∀ n ∈ sset, n ≤ M) (c : ℕ → CoordField (LandingCoords L))
    (hc : ∀ j n, partialField (inCoord L j) (c n) = 0) (S : CoordField (LandingCoords L))
    (hcut : ∀ o, ∑ n ∈ sset, c n * wholeResp L s t δ B₀ C₀ n o
      + partialField (inCoord L o) S = 0) :
    ∃ (H J Km : CoordField (LandingCoords L)) (Φ : OutIn L → CoordField (LandingCoords L)),
      H = clockElt L s * ∑ n ∈ sset.filter (1 ≤ ·),
        c n * PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ∧
      J = (clockElt L s)⁻¹ * ∑ n ∈ sset.filter (1 ≤ ·),
        c n * PowerSeries.coeff (n - 1) (clockSeries L s) ∧
      Km = (if 1 ∈ sset then c 1 else 0) ∧
      (∀ j, partialField (inCoord L j) H = 0) ∧ (∀ j, partialField (inCoord L j) J = 0) ∧
      (∀ j, partialField (inCoord L j) Km = 0) ∧
      (∀ j o, partialField (inCoord L j) (Φ o) = 0) ∧
      ∀ i, ∑ j, WeightedMatrix (fun i j => partialField (inCoord L j)
          (wholeResp L s t δ B₀ C₀ 1 i)) H J Km i j * outsideCoord (landingPC L) (landingGC L) j
        + Φ i + partialField (inCoord L i) S = 0 := by
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  set U : ℕ → CoordField (LandingCoords L) := fun m => PowerSeries.coeff m (clockSeries L s)⁻¹
    with hU
  set R : ℕ → CoordField (LandingCoords L) := fun m => PowerSeries.coeff m (clockSeries L s)
    with hR
  set Cc : OutIn L → OutIn L → CoordField (LandingCoords L) := fun i j => fineMap L (d.coh.C i j)
    with hCc
  set c1 : CoordField (LandingCoords L) := if 1 ∈ sset then c 1 else 0 with hc1
  set c0 : CoordField (LandingCoords L) := if 0 ∈ sset then c 0 else 0 with hc0
  have hcl0 := clockElt_ne_zero (L := L) s
  have hR0 : R 0 = clockElt L s := by
    simp only [hR]
    rw [← wholeTwistMap_clock, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_wholeTwistMap]
    rfl
  have hU0 : U 0 = (clockElt L s)⁻¹ := by
    simp only [hU]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg _ hR0
  have hF : ∀ n ∈ sset.filter (2 ≤ ·), ∀ i, wholeResp L s t δ B₀ C₀ n i
      = ∑ j, WholeMatrix Cc U R n i j * outsideCoord (landingPC L) (landingGC L) j
        + wholeConst L s t δ B₀ C₀ n i := fun n hn i =>
    wholeResp_matrix s t d.hmix d.hs d.hr δ B₀ C₀ d.lists d.hD d.hin d.coh n
      (by rw [Finset.mem_filter] at hn; exact hn.2) i
  have hdec : ∀ i, ∑ n ∈ sset, c n * wholeResp L s t δ B₀ C₀ n i
      = ∑ n ∈ sset.filter (2 ≤ ·), c n * wholeResp L s t δ B₀ C₀ n i + c1 * wholeResp L s t δ B₀ C₀ 1 i
        + c0 * wholeResp L s t δ B₀ C₀ 0 i := by
    intro i
    rw [sum_split_range sset (fun n => c n * wholeResp L s t δ B₀ C₀ n i)]
    by_cases h1 : 1 ∈ sset <;> by_cases h0 : 0 ∈ sset <;> simp [hc1, hc0, h1, h0]
  have hg := fun i => gradient_of_cutoff Cc U R (sset.filter (2 ≤ ·)) c
    (outsideCoord (landingPC L) (landingGC L)) (fun n o => wholeConst L s t δ B₀ C₀ n o)
    (fun n o => wholeResp L s t δ B₀ C₀ n o)
    (fun o => c1 * wholeResp L s t δ B₀ C₀ 1 o + c0 * wholeResp L s t δ B₀ C₀ 0 o
      + partialField (inCoord L o) S) hF
    (fun i => by have := hcut i; rw [hdec] at this; linear_combination this) i
  have hF1 := fun i => wholeResp_one_matrix d i
  have hfirst : ∀ i j, partialField (inCoord L j) (wholeResp L s t δ B₀ C₀ 1 i)
      = fineMap L (fineA t L.μ.period.toNat s δ B₀ C₀ i j) := fun i j =>
    partialField_wholeResp_one d i j
  have hmap0 : fineMap L (coordElt (clockCoord L s)) = clockElt L s := rfl
  set Hs2 := ∑ n ∈ sset.filter (2 ≤ ·), c n * U (n - 1) with hHs2
  set Js2 := ∑ n ∈ sset.filter (2 ≤ ·), c n * R (n - 1) with hJs2
  have hfilt : ∀ f : ℕ → CoordField (LandingCoords L),
      ∑ n ∈ sset.filter (1 ≤ ·), c n * f (n - 1) = ∑ n ∈ sset.filter (2 ≤ ·), c n * f (n - 1) + c1 * f 0 := by
    intro f
    rw [Finset.sum_filter, sum_split_range sset (fun n => if 1 ≤ n then c n * f (n - 1) else 0)]
    have e2 : ∑ n ∈ sset.filter (2 ≤ ·), (if 1 ≤ n then c n * f (n - 1) else 0)
        = ∑ n ∈ sset.filter (2 ≤ ·), c n * f (n - 1) :=
      Finset.sum_congr rfl fun n hn => by
        rw [Finset.mem_filter] at hn
        rw [if_pos (by omega)]
    rw [e2]
    by_cases h1 : 1 ∈ sset <;> by_cases h0 : 0 ∈ sset <;> simp [hc1, h1, h0]
  refine ⟨Hs2 * clockElt L s + c1, Js2 * (clockElt L s)⁻¹ + c1, c1,
    fun o => ∑ n ∈ sset.filter (2 ≤ ·), c n * wholeConst L s t δ B₀ C₀ n o + c1 * wholeConst L s t δ B₀ C₀ 1 o
      + c0 * wholeResp L s t δ B₀ C₀ 0 o, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change _ = clockElt L s * ∑ n ∈ sset.filter (1 ≤ ·), c n * U (n - 1)
    rw [hfilt U, hU0]
    field_simp
    rw [hHs2]; ring
  · change _ = (clockElt L s)⁻¹ * ∑ n ∈ sset.filter (1 ≤ ·), c n * R (n - 1)
    rw [hfilt R, hR0]
    field_simp
    rw [hJs2]
  · intro j
    have hc1c : partialField (inCoord L j) c1 = 0 := by
      by_cases h : 1 ∈ sset
      · simp only [hc1, h, if_true]; exact hc j 1
      · simp only [hc1, h, if_false]; exact map_zero _
    have hDs : ∀ f : ℕ → CoordField (LandingCoords L), (∀ n, partialField (inCoord L j) (f n) = 0) →
        partialField (inCoord L j) (∑ n ∈ sset.filter (2 ≤ ·), c n * f (n - 1)) = 0 := by
      intro f hf
      rw [map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [Derivation.leibniz, hc, hf]; simp
    have h2 : partialField (inCoord L j) Hs2 = 0 := hDs U (fun n => der_coeff_clockInv L s j n)
    rw [map_add, Derivation.leibniz, h2, hc1c, der_clockElt]
    simp
  · intro j
    have hc1c : partialField (inCoord L j) c1 = 0 := by
      by_cases h : 1 ∈ sset
      · simp only [hc1, h, if_true]; exact hc j 1
      · simp only [hc1, h, if_false]; exact map_zero _
    have hDs : ∀ f : ℕ → CoordField (LandingCoords L), (∀ n, partialField (inCoord L j) (f n) = 0) →
        partialField (inCoord L j) (∑ n ∈ sset.filter (2 ≤ ·), c n * f (n - 1)) = 0 := by
      intro f hf
      rw [map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [Derivation.leibniz, hc, hf]; simp
    have h2 : partialField (inCoord L j) Js2 = 0 :=
      hDs R (fun n => der_coeff_clockSeries L s j n)
    rw [map_add, Derivation.leibniz, h2, hc1c, der_clockElt_inv]
    simp
  · intro j
    by_cases h : 1 ∈ sset
    · simp only [hc1, h, if_true]; exact hc j 1
    · simp only [hc1, h, if_false]; exact map_zero _
  · intro j o
    have hc1c : partialField (inCoord L j) c1 = 0 := by
      by_cases h : 1 ∈ sset
      · simp only [hc1, h, if_true]; exact hc j 1
      · simp only [hc1, h, if_false]; exact map_zero _
    have hc0c : partialField (inCoord L j) c0 = 0 := by
      by_cases h : 0 ∈ sset
      · simp only [hc0, h, if_true]; exact hc j 0
      · simp only [hc0, h, if_false]; exact map_zero _
    rw [map_add, map_add, map_sum]
    have e1 : ∑ n ∈ sset.filter (2 ≤ ·), partialField (inCoord L j)
        (c n * wholeConst L s t δ B₀ C₀ n o) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_filter] at hn
      rw [Derivation.leibniz, hc, wholeConst_const s t δ B₀ C₀ n M (hsset n hn.1) d.h0 d.hmid d.hb]
      simp
    have e2 : partialField (inCoord L j) (c1 * wholeConst L s t δ B₀ C₀ 1 o) = 0 := by
      by_cases h : 1 ∈ sset
      · rw [Derivation.leibniz, hc1c, wholeConst_const s t δ B₀ C₀ 1 M (hsset 1 h) d.h0 d.hmid d.hb]
        simp
      · simp [hc1, h]
    have e3 : partialField (inCoord L j) (c0 * wholeResp L s t δ B₀ C₀ 0 o) = 0 := by
      rw [Derivation.leibniz, hc0c, wholeResp_zero_const d o j]; simp
    rw [e1, e2, e3]; simp
  · intro i
    have hi := hg i
    have hone := hF1 i
    have hAPP : ∀ p p' : OutsideP L.μ.E L.μ.width, partialField (inCoord L (.inl p'))
        (wholeResp L s t δ B₀ C₀ 1 (.inl p)) = Cc (.inl p) (.inl p') * (clockElt L s)⁻¹ := by
      intro p p'
      rw [hfirst, d.coh.hPP, map_mul, map_inv₀]; rfl
    have hAGG : ∀ g g' : OutsideG L.μ.E L.μ.width, partialField (inCoord L (.inr g'))
        (wholeResp L s t δ B₀ C₀ 1 (.inr g)) = clockElt L s * Cc (.inr g) (.inr g') := by
      intro g g'
      rw [hfirst, d.coh.hGG, map_mul]; rfl
    have hAPG : ∀ (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width),
        partialField (inCoord L (.inr g)) (wholeResp L s t δ B₀ C₀ 1 (.inl p))
          = Cc (.inl p) (.inr g) := by
      intro p g; rw [hfirst, d.coh.hPG]
    have hAGP : ∀ (g : OutsideG L.μ.E L.μ.width) (p : OutsideP L.μ.E L.μ.width),
        partialField (inCoord L (.inl p)) (wholeResp L s t δ B₀ C₀ 1 (.inr g))
          = Cc (.inr g) (.inl p) := by
      intro g p; rw [hfirst, d.coh.hGP]
    have hW : ∀ j, WeightedMatrix (fun i j => partialField (inCoord L j)
          (wholeResp L s t δ B₀ C₀ 1 i)) (Hs2 * clockElt L s + c1)
          (Js2 * (clockElt L s)⁻¹ + c1) c1 i j =
        DiagMatrix Cc Hs2 Js2 i j + c1 * partialField (inCoord L j)
          (wholeResp L s t δ B₀ C₀ 1 i) := by
      intro j
      rcases i with p | g <;> rcases j with p' | g'
      · simp only [WeightedMatrix, DiagMatrix, Sum.elim_inl, hAPP]
        field_simp
      · simp only [WeightedMatrix, DiagMatrix, Sum.elim_inl, Sum.elim_inr, hAPG]
        ring
      · simp only [WeightedMatrix, DiagMatrix, Sum.elim_inl, Sum.elim_inr, hAGP]
        ring
      · simp only [WeightedMatrix, DiagMatrix, Sum.elim_inr, hAGG]
        field_simp
    simp only [hW, add_mul, Finset.sum_add_distrib]
    rw [hone] at hi
    simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib] at hi
    simp only [mul_assoc] at hi ⊢
    linear_combination hi

/-- **The curl of the three-weight gradient equation at a landing.**  The first matrix
`A = ∂_j F_1` is skew and outside constant by `FineKilling`; the weighted gradient equation
then gives `H A_PP = 0`, `J A_GG = 0`, `K A_PG = 0`. -/
theorem blocks_of_gradientEqK
    (hk : FineKilling L s t δ (fun b => B₀ b) (fun c => C₀ c))
    (d : WholeData L s t δ B₀ C₀ M) (H J Km : CoordField (LandingCoords L))
    (Φ : OutIn L → CoordField (LandingCoords L)) (S : CoordField (LandingCoords L))
    (hH : ∀ j, partialField (inCoord L j) H = 0) (hJ : ∀ j, partialField (inCoord L j) J = 0)
    (hK : ∀ j, partialField (inCoord L j) Km = 0)
    (hΦ : ∀ j o, partialField (inCoord L j) (Φ o) = 0)
    (heq : ∀ i, ∑ j, WeightedMatrix (fun i j => partialField (inCoord L j)
          (wholeResp L s t δ B₀ C₀ 1 i)) H J Km i j *
        outsideCoord (landingPC L) (landingGC L) j + Φ i + partialField (inCoord L i) S = 0) :
    (∀ p p' : OutsideP L.μ.E L.μ.width, H * partialField (inCoord L (.inl p'))
        (wholeResp L s t δ B₀ C₀ 1 (.inl p)) = 0) ∧
    (∀ g g' : OutsideG L.μ.E L.μ.width, J * partialField (inCoord L (.inr g'))
        (wholeResp L s t δ B₀ C₀ 1 (.inr g)) = 0) ∧
    (∀ (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width),
      Km * partialField (inCoord L (.inr g)) (wholeResp L s t δ B₀ C₀ 1 (.inl p)) = 0) := by
  classical
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hfirst : ∀ i j, partialField (inCoord L j) (wholeResp L s t δ B₀ C₀ 1 i)
      = fineMap L (fineA t L.μ.period.toNat s δ B₀ C₀ i j) := fun i j =>
    partialField_wholeResp_one d i j
  set A : OutIn L → OutIn L → CoordField (LandingCoords L) := fun i j =>
    partialField (inCoord L j) (wholeResp L s t δ B₀ C₀ 1 i) with hA
  have hskew : ∀ i j, A i j = -A j i := fun i j => by
    simp only [hA, hfirst, hk.skew i j, map_neg]
  have hconst : ∀ k i j, outsideDer (landingPC L) (landingGC L) k (A i j) = 0 := fun k i j => by
    simp only [hA, hfirst, outsideDer_eq, partialField_inCoord_fineMap, hk.const, map_zero]
  let w : OutIn L → OutIn L → CoordField (LandingCoords L) := fun i j =>
    Sum.elim (fun _ => Sum.elim (fun _ => H) (fun _ => Km))
      (fun _ => Sum.elim (fun _ => Km) (fun _ => J)) i j
  have hwA : ∀ i j, WeightedMatrix A H J Km i j = w i j * A i j := fun i j => by
    rcases i with p | g <;> rcases j with p' | g' <;> rfl
  have hw : ∀ i j, w i j = w j i := fun i j => by
    rcases i with p | g <;> rcases j with p' | g' <;> rfl
  have hwc : ∀ k i j, outsideDer (landingPC L) (landingGC L) k (w i j) = 0 := fun k i j => by
    rcases i with p | g <;> rcases j with p' | g' <;>
      simp [w, outsideDer_eq, hH, hJ, hK]
  have key := curl_of_weighted_gradient (outsideDer (landingPC L) (landingGC L))
    (outsideCoord (landingPC L) (landingGC L))
    (outsideDer_coord (inCoord_injective (L := L)))
    (fun i j f => outsideDer_comm i j f) w hw hwc A hskew hconst Φ S
    (fun k i => by rw [outsideDer_eq]; exact hΦ k i)
    (fun i => by
      have := heq i
      simp only [hwA, outsideDer_eq] at this ⊢
      exact this)
  exact ⟨fun p p' => key (.inl p) (.inl p'), fun g g' => key (.inr g) (.inr g'),
    fun p g => key (.inl p) (.inr g)⟩

end SkewRibbonRecognition.Comparison
