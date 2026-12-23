-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PrincipalStar.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PrincipalStar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PrincipalStar.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Principal.ResidueCore
import SkewRibbonRecognition.Completion.Principal.CommonScalar
import SkewRibbonRecognition.Completion.SelfEmptySum
import SkewRibbonRecognition.Comparison.LandingGradient2Landing
import SkewRibbonRecognition.Completion.Principal.SourceResidue
import SkewRibbonRecognition.Completion.Principal.SourceClear
import SkewRibbonRecognition.Completion.SelfInnerSplit
import SkewRibbonRecognition.Endpoints.AreaFacts
import SkewGluing.SmallOverlap.EmptyBuild

/-!
# The principal star

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
The common scalar equality gives the observed tail-product identity and hence the coarse rotation alternative.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewGluing Comparison LineTail

/-- In either source, the most negative coarse label has depth at most `M-2`. -/
theorem principal_leastLabel_bound {V : Diagram} (hV : IsConnectedSkew V) :
    2 - (span V : ℤ) ≤ leastLabel (cellProfile V).2 := by
  obtain ⟨x, hx⟩ := (portEquiv V).surjective (Fin.last _)
  obtain ⟨y, hy⟩ := (portEquiv V).surjective 0
  have hX := portXs_eq_xi hV x
  have hY := portYs_eq_zeta hV y
  change (portXs V x : ℤ) = (cellProfile V).2.xi (portEquiv V x) at hX
  change (portYs V y : ℤ) = (cellProfile V).2.zeta (portEquiv V y) at hY
  rw [hx] at hX
  rw [hy] at hY
  unfold leastLabel
  rw [← hX, ← hY]
  have hp := portXs_pos hV x
  have hlt := portYs_lt hV y
  omega

/-- At a landing, the negative least label gives a strictly interior block
for the differentiated restoration tag. -/
theorem principal_landing_depth (L : LandingData) {q : ℤ}
    (he : q = min (leastLabel (cellProfile L.V).2) (leastLabel (cellProfile L.V').2))
    (hq : q < 0) : 0 < -q ∧ 2 ≤ (L.M : ℤ) + q := by
  have h1 := principal_leastLabel_bound L.connV
  have h2 := principal_leastLabel_bound L.connV'
  rw [← L.span_eq] at h2
  constructor
  · omega
  · rw [he]
    change 2 ≤ (span L.V : ℤ) + _
    omega

/-- The cofactor product yields the principal conclusion. For the negative
branch it suffices to observe the cleared coefficients at the single least label;
no independent observation is needed in the nonnegative branch. -/
theorem principal_of_landing_residue (L : LandingData) {A : Lambda} (hA : Prime A)
    (hobs : ∀ (k : ℕ) (P P' : Profile (k+1)), cellProfile L.V = ⟨k+1,P⟩ →
      cellProfile L.V' = ⟨k+1,P'⟩ → ∀ q : ℤ,
      q = min (leastLabel P) (leastLabel P') → q < 0 →
      ∃ u : FractionRing Lambda, u ≠ 0 ∧ u⁻¹ ∈ localAtPrime A hA ∧
        ∀ ν : ℕ+ →₀ ℕ, ∃ z ∈ localAtPrime A hA,
          u * algebraMap Lambda (FractionRing Lambda)
            (MvPolynomial.C ((principalTailAt P q - principalTailAt P' q).coeff ν)) =
            algebraMap Lambda (FractionRing Lambda) A * z) :
    (∃ t, L.V' = translate t L.V) ∨ ∃ t, L.V' = translate t (rotate L.V) := by
  refine coarse_of_tailInst L.connV L.connV' L.schur_eq fun k P P' hP hP' => ?_
  have hschur := L.schur_eq
  rw [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV', hP, hP'] at hschur
  have hx := span_profile_xi L
  have hy := span_profile_xi' L
  rw [hP] at hx
  rw [hP'] at hy
  exact principal_tails_of_paired_residue hschur (hx.trans hy.symm) hA (hobs k P P' hP hP')

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open SkewGluing Comparison LineTail Finset Endpoints MvPolynomial

private theorem principal_port_area_card {V : Diagram} (hV : IsConnectedSkew V) :
    (∑ x, (portXs V x : ℤ)) - ∑ y, (portYs V y : ℤ) = (V.card : ℤ) := by
  rw [principal_port_area hV]
  simpa only [areaOf, betaWeight, Finset.sum_neg_distrib, sub_eq_add_neg] using betaWeight_profile hV

private theorem principal_normalized_cast {μ : MarkedInner} {s t : ℤ} {M N : ℕ}
    (h : M = N) (S : PrincipalChart μ s t M) (m ℓ : ℕ) (n : ℕ+) (D : ℤ) (X : Lambda) :
    S.normalized m ℓ n D X = (h ▸ S : PrincipalChart μ s t N).normalized m ℓ n D X := by
  subst N
  rfl

set_option maxHeartbeats 3600000 in
/-- The principal comparison of two actual same-mark landings. Both sources
are read in one solved chart, at the smallest of their two least labels. -/
theorem principalStar_proved : PrincipalStar := by
  intro L hw hc hwv hG
  let μ := L.μ
  let hμ := L.legal
  obtain ⟨s,t,hph⟩ := hμ.exists_hasPhases
  have hp : μ.IsPhases s t := by
    rcases hph with ⟨h0,_,_⟩ | ⟨_,h⟩
    · exact absurd h0 (Finset.nonempty_iff_ne_empty.mp hw)
    · exact h
  let A := jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))
  let f := algebraMap Lambda (FractionRing Lambda)
  have hA : Prime A := pivot_A_prime hμ hc hp hw
  refine principal_of_landing_residue L hA ?_
  intro k P P' hP hP' q hq hqneg
  have hdepth := principal_landing_depth L (q := q) (by rw [hP,hP']; exact hq) hqneg
  let ℓ : ℕ := ((L.M : ℤ) + q).toNat
  let d : ℕ := (-q).toNat
  have hℓz : (ℓ : ℤ) = (L.M : ℤ) + q := Int.toNat_of_nonneg (by omega)
  have hdz : (d : ℤ) = -q := Int.toNat_of_nonneg hdepth.1.le
  have hℓ : 0 < ℓ := by omega
  have hMd : span L.V = ℓ + d := by change L.M = ℓ + d; omega
  have hm' : span L.V' = ℓ + d := L.span_eq.symm.trans hMd
  have hlo : (ℓ : ℤ) - span L.V = q := by change (ℓ : ℤ) - L.M = q; omega
  have hlo' : (ℓ : ℤ) - span L.V' = q := by rw [← L.span_eq]; exact hlo
  have hle : (ℓ : ℤ) - span L.V ≤ leastLabel P := by rw [hlo,hq]; exact min_le_left _ _
  have hle' : (ℓ : ℤ) - span L.V' ≤ leastLabel P' := by rw [hlo',hq]; exact min_le_right _ _
  have chw0 : 0 ≤ (L.w : ℤ) := by positivity
  have chwv : (L.w : ℤ) < (μ.width : ℤ) := by exact_mod_cast hwv
  have hper : 0 < μ.period := (ord_bounds hμ hc hp hw).1
  let nz : ℤ := μ.period * ℓ + 2 * μ.width - L.w
  have hnz : 0 < nz := by
    dsimp [nz]
    have hn := mul_pos hper (show 0 < (ℓ : ℤ) by exact_mod_cast hℓ)
    omega
  let n : ℕ+ := ⟨nz.toNat, by omega⟩
  have hn : (n : ℤ) = μ.period * ℓ + 2 * μ.width - L.w := Int.toNat_of_nonneg hnz.le
  have hcSchur : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    simpa only [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] using L.schur_eq
  obtain ⟨hcard, harea⟩ := principal_coarse_invariants L.connV L.connV' hcSchur
  let D₀ : ℤ := 2 * (∑ a, 2 * (portXs L.V a : ℤ)) - 2 * (∑ b, 2 * (portYs L.V b : ℤ)) - 2 * ℓ
  have hcardM : span L.V ≤ L.V.card := SmallOverlap.card_ge_span
  have hareaCard := principal_port_area_card L.connV
  have hDnn : 0 ≤ D₀ := by
    dsimp [D₀]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h : (ℓ : ℤ) ≤ span L.V := by omega
    linarith
  let D : ℕ := D₀.toNat
  have hD : (D : ℤ) = D₀ := Int.toNat_of_nonneg hDnn
  have hD' : (D : ℤ) = 2 * (∑ a, 2 * (portXs L.V' a : ℤ)) -
      2 * (∑ b, 2 * (portYs L.V' b : ℤ)) - 2 * ℓ := by
    rw [hD]
    dsimp [D₀]
    simp_rw [← Finset.mul_sum]
    linarith
  obtain ⟨p,r,hr,ht,hUnit⟩ := principal_surviving_selectors hμ hc hp hw (span L.V) ℓ d
  let u := f (principalMainScale hμ hc hp hw (span L.V) p r) *
    PrincipalChart.extremeWeight hμ hc hp hw (span L.V) ℓ d p r
  refine ⟨u, hUnit.1, hUnit.2, ?_⟩
  obtain ⟨⟨l⟩,⟨l'⟩⟩ := And.intro (principal_left_flag hμ hc hp hw L.V r ht)
    (principal_left_flag hμ hc hp hw L.V' r ht)
  obtain ⟨⟨rr⟩,⟨rr'⟩⟩ := And.intro (principal_right_flag hμ hc hp hw L.V p hr)
    (principal_right_flag hμ hc hp hw L.V' p hr)
  obtain ⟨y,hy⟩ := exists_port_y0 L.connV
  obtain ⟨x,hx⟩ := exists_port_x0 L.connV
  obtain ⟨y',hy'⟩ := exists_port_y0 L.connV'
  obtain ⟨x',hx'⟩ := exists_port_x0 L.connV'
  let S : PrincipalChart μ s t (span L.V) := PrincipalChart.solve hμ hc hp hw (span L.V)
  let S' : PrincipalChart μ s t (span L.V') := L.span_eq ▸ S
  let Q := μ.period * (span L.V : ℤ) + μ.width - L.w
  have hQ : L.Q = Q := by
    change (span (μ.compose L.V) : ℤ) - L.w = Q
    rw [MarkedInner.span_compose L.connV hμ]
    dsimp [Q, μ]
    ring
  have hQ' : μ.period * (span L.V' : ℤ) + μ.width - L.w = Q := by rw [← L.span_eq]
  let X := principalSourceX hμ hc hp hw Q y x l rr
  let X' := principalSourceX hμ hc hp hw Q y' x' l' rr'
  have hh := principal_source_clear hμ hc hp hw L.connV Q y x hy hx l rr
  have hh' := principal_source_clear hμ hc hp hw L.connV' Q y' x' hy' hx' l' rr'
  have hG' : diagramGlobalScalar (μ.compose L.V) Q = diagramGlobalScalar (μ.compose L.V') Q := by
    change diagramGlobalScalar (μ.compose L.V) L.Q = diagramGlobalScalar (μ.compose L.V') L.Q at hG
    rwa [← hQ]
  have heq : X = X' :=
    principal_cancel_cleared hμ hc hp hw L.connV L.connV' hcSchur L.span_eq
      hG'
      _ X X' hh hh'
  let N := S.normalized (betaX L.V).card ℓ n D X
  let N' := S'.normalized (betaX L.V').card ℓ n D X'
  have heqN : N = N' := by
    dsimp only [N,N']
    rw [heq, hcard]
    exact principal_normalized_cast L.span_eq S _ _ _ _ _
  have eh := principal_source_error hμ hc hp hw L.connV S chw0 chwv ℓ d hℓ hMd n hn
    p r hr ht l rr y x hy hx D hD P hP hle
  have eh' := principal_source_error hμ hc hp hw L.connV' S' chw0 chwv ℓ d hℓ hm' n hn
    p r hr ht l' rr' y' x' hy' hx' D hD' P' hP' hle'
  change PrincipalResidue (localAtPrime A hA) (f A)
    (N - C u * principalLetters (principalTailAt P ((ℓ : ℤ) - span L.V))) at eh
  rw [hlo] at eh
  have hu' : f (principalMainScale hμ hc hp hw (span L.V') p r) *
      PrincipalChart.extremeWeight hμ hc hp hw (span L.V') ℓ d p r = u := by
    rw [← L.span_eq]
  rw [hQ', hlo', hu'] at eh'
  change PrincipalResidue (localAtPrime A hA) (f A) (N' - C u * principalLetters (principalTailAt P' q)) at eh'
  exact principal_paired_error hA heqN u _ _ eh eh'

end SkewRibbonRecognition
