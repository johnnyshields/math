-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointGcdOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointGcdOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointGcdOne.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.SpliceRotation
import SkewRibbonRecognition.BoundaryApp.EndpointPeriodic

/-!
# The gcd-one exit of the endpoint splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`, the case `d = 1`).

`rotate_of_rotN`: a connected `J` whose beta diagram is fixed by the half-turn is a translate of its
rotation.  `endpoint_gcd_one`: when the two caps of the splice coincide as beta diagrams and are
fixed by the half-turn (the paper's `B = D = Row_δ`, `B^* = B`), the supplied splice equality
`s_S = s_T` and fixed-cap rigidity give `J = J*`, and the rotation carries the full original mark.

`EndpointNonliteralExit` is reduced to `EndpointRestrictionExit`, the paper's steps from lower FULL
through the `d ≥ 2` fold, whose remaining outcome at `d = 1` is the literal row cap
(`endpointNonliteralExit_of_restriction`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison
  SkewRibbonRecognition.Endpoints BetaRotation

/-- The beta word of a half-turn-fixed diagram is reflected: columns at `x` are rows at `N - x`. -/
theorem betaWord_of_rotN {n : ℕ} (D : BetaDiagram (n + 1)) (h : rotN D = D) (x : ℤ) :
    betaWord D x = ((betaWord D (D.row 0 - x)).2, (betaWord D (D.row 0 - x)).1) := by
  classical
  have hr : ∀ i, D.row i = D.row 0 - D.col i.rev := fun i => by
    have := congrArg (fun E => E.row i) h; exact this.symm
  have hc : ∀ i, D.col i = D.row 0 - D.row i.rev := fun i => by
    have := congrArg (fun E => E.col i) h; exact this.symm
  unfold betaWord
  simp only [Prod.mk.injEq]
  constructor
  · congr 1
    apply propext
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i.rev, by rw [hr i.rev, Fin.rev_rev]; omega⟩
    · rintro ⟨i, hi⟩; refine ⟨i.rev, ?_⟩; rw [hc i.rev, Fin.rev_rev]; omega
  · congr 1
    apply propext
    constructor
    · rintro ⟨i, hi⟩; refine ⟨i.rev, ?_⟩; rw [hc i.rev, Fin.rev_rev]; omega
    · rintro ⟨i, hi⟩; exact ⟨i.rev, by rw [hr i.rev, Fin.rev_rev]; omega⟩

/-- A connected diagram whose beta diagram is fixed by the half-turn is a translate of its
rotation. -/
theorem rotate_of_rotN {J : Diagram} (hJ : IsConnectedSkew J)
    (h : rotN (betaDiagramOf (cellProfile J).2) = betaDiagramOf (cellProfile J).2) :
    ∃ t, SkewGluing.rotate J = SkewGluing.translate t J := by
  set N : ℤ := (span J : ℤ) with hN
  have hrow : (betaDiagramOf (cellProfile J).2).row 0 = N := xi_zero_cellProfile hJ
  have hJw : ∀ x : ℤ, 0 < x → x < N → wordA J x = wordB J (N - x) ∧ wordB J x = wordA J (N - x) := by
    intro x h0 h1
    have e := betaWord_of_rotN _ h x
    rw [hrow, betaWord_cellProfile hJ h0 h1, betaWord_cellProfile hJ (by omega) (by omega)] at e
    simp only [Prod.mk.injEq] at e
    exact e
  have hrc := isConnectedSkew_rotate hJ
  obtain ⟨t, ht⟩ := eq_translate_of_bits hJ hrc span_rotate.symm
    (fun k hk1 hk => by
      change wordA J k = wordA (SkewGluing.rotate J) k
      rw [wordA_rotate hJ, (hJw k (by omega) (by omega)).1])
    (fun k hk1 hk => by
      change wordB J k = wordB (SkewGluing.rotate J) k
      rw [wordB_rotate hJ, (hJw k (by omega) (by omega)).2])
  exact ⟨t, ht⟩

theorem splice_schur_heq {k b b' : ℕ} (J : BetaDiagram (k + 1)) (hJ : IsNorm J)
    (B : BetaDiagram (b + 1)) (B' : BetaDiagram (b' + 1)) (hB : IsNorm B) (hB' : IsNorm B')
    (hk : b = b') (h : HEq B B') : (splice J B hJ hB).schur = (splice J B' hJ hB').schur := by
  subst hk
  have := eq_of_heq h
  subst this
  rfl

/-- The literal cap of the gcd-one case: the two caps have one beta diagram, fixed by the
half-turn. -/
def LiteralCap (L : LandingData) : Prop :=
  (cellProfile (capB L)).1 = (cellProfile (capD L)).1 ∧
    HEq (betaDiagramOf (cellProfile (capB L)).2) (betaDiagramOf (cellProfile (capD L)).2) ∧
    rotN (betaDiagramOf (cellProfile (capD L)).2) = betaDiagramOf (cellProfile (capD L)).2

/-- **`ge:endpoint-splice`, the exit at `d = 1`.**  With the literal cap, `s_S = s_T` forces
`J = J*`, and the rotation carries the full original mark. -/
theorem endpoint_gcd_one (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hcap : LiteralCap L) : EndpointSpliceConclusion L := by
  obtain ⟨⟨-, hDc, -, -, -, -, hs, -⟩, -⟩ := hph hy
  obtain ⟨hk, hheq, hrot⟩ := hcap
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  set Dp := cellProfile (capD L) with hDp
  set Bp := cellProfile (capB L) with hBp
  set Jp := cellProfile L.μ.E with hJp
  -- `s_{D ◁ J} = s_{J ◁ B} = s_{J ◁ D}`
  have hs' : (splice (betaDiagramOf Dp.2) (betaDiagramOf Jp.2) (betaDiagramOf_isNorm _)
      (betaDiagramOf_isNorm _)).schur =
      (splice (betaDiagramOf Jp.2) (betaDiagramOf Dp.2) (betaDiagramOf_isNorm _)
      (betaDiagramOf_isNorm _)).schur := by
    have e := hs
    unfold spliceS spliceT profileSplice spliceOfProfiles at e
    rw [schurOf_lambda, schurOf_lambda] at e
    rw [e]
    exact splice_schur_heq _ _ _ _ _ _ hk hheq
  have hrJ := fixed_cap_exit (betaDiagramOf Dp.2) (betaDiagramOf_isNorm _)
    (betaDiagramOf_connected _) hrot (betaDiagramOf Jp.2) (betaDiagramOf_isNorm _)
    (betaDiagramOf_connected _) hs'
  obtain ⟨t, ht⟩ := rotate_of_rotN hJ hrJ
  have hca : L.μ.case = .a := by
    have := hy.finer_ordA
    unfold finerKind at this
    split_ifs at this
    cases hc : L.μ.case <;> simp_all
  exact Or.inl (rotate_equivTranslate_of_diagram L.legal (Or.inl hca) ht)

/-- **`ge:endpoint-splice`, from lower FULL through the `d ≥ 2` fold.**  With neither `T = S` nor
`T = S*`: lower FULL on the equal strict children, the exclusion of carried mixed roots, `g ≤ δ`,
`g ∣ δ`, the restriction `ge:eq:endpoint-restriction`, the native periodicity `ge:eq:endpoint-native`
and the `d ≥ 2` fold give the conclusion, or `d = 1`, where `K` is a row, the original mark is
`Row_v` and both caps are the literal `Row_δ`. -/
def EndpointRestrictionExit (L : LandingData) (n : ℕ) : Prop :=
  EndpointHyp L → EndpointSpliceStatement L n → SkewRibbonPeriod.JointBelow n →
    (¬ ∃ u, betaCells (spliceT L) = SkewGluing.translate u (betaCells (spliceS L))) →
    (¬ ∃ u, betaCells (spliceT L) =
      SkewGluing.translate u (SkewGluing.rotate (betaCells (spliceS L)))) →
    EndpointSpliceConclusion L ∨ LiteralCap L

/-- The remaining branch of `ge:endpoint-splice`, from `EndpointRestrictionExit` and the gcd-one
exit. -/
theorem endpointNonliteralExit_of_restriction (L : LandingData) (n : ℕ)
    (h : EndpointRestrictionExit L n) : EndpointNonliteralExit L n := by
  intro hy hph hJ h1 h2
  rcases h hy hph hJ h1 h2 with hc | hcap
  · exact hc
  · exact endpoint_gcd_one L n hy hph hcap

/-- **`ge:endpoint-splice`**, with the branch `T = S` and the gcd-one exit discharged. -/
theorem endpoint_splice_restriction (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (hres : EndpointRestrictionExit L n) : EndpointSpliceConclusion L :=
  endpoint_splice_periodic L n hy hph hJ (endpointNonliteralExit_of_restriction L n hres)

end SkewRibbonRecognition
