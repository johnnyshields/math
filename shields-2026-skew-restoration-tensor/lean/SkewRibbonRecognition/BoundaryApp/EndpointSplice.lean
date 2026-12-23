-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointSplice.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointSplice.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointSplice.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.PartA
import SkewRibbonRecognition.Children.AlignedFinish
import SkewRibbonRecognition.Endpoints.SplicePartA
import SkewRibbonRecognition.Reduction.LiteralCase

/-!
# Endpoint cap splices and the gcd-one exit

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`): the statement, the exit it delivers, and the
seam counts of the divisibility step.

* `EndpointSpliceConclusion L`: the finer `J = μ.E` is literally self-rotational with its full
  mark, or `J` has a proper legal chart whose period properly divides that of `μ`.
* `improves_of_chart`: the second alternative makes the held source chart `(V, μ)` of `E`, and
  `(V', μ)` of `U`, not source-minimal (`ge:aligned-finish`).
* `rotate_eq_translate_of_children`: if the child `T` is a translate of the rotation of `S`, the
  shared words of `ph:endpoint-splice` make the words of `J` reflections of one another, so `J` is
  a translate of its rotation.
* `words_periodic_of_children`: if `T` is a translate of `S`, the words of `J` are internally
  `δ`-periodic, the first step of the branch `T = S`.
* `rotate_equivTranslate_of_diagram`: on an ordinary legal mark, a rotation of the inner carries
  the full mark (the fixed-width atlas excludes the ordinary double).
* `endpoint_splice`: the assembly, from `ph:endpoint-splice` and the two remaining branches of the
  proof, `EndpointPeriodicExit` (`T = S`) and `EndpointNonliteralExit` (neither `T = S` nor
  `T = S*`), carried as named hypotheses.
* `seam_count_zero` and `seam_count_one`: the counts `ge:eq:seam-count-zero` and
  `ge:eq:seam-count-one` with the native-phase readings at the two seams leave only equal constant
  outer row bits, so `g ∤ δ` returns a line outer.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The conclusion of `ge:endpoint-splice`. -/
def EndpointSpliceConclusion (L : LandingData) : Prop :=
  L.μ.rotate.EquivTranslate L.μ ∨
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf L.μ.E ∧ χ.period ∣ L.μ.period ∧
      χ.period < L.μ.period

/-- The second alternative of `ge:endpoint-splice` improves the minimum held on `E` and on `U`. -/
theorem improves_of_chart (L : LandingData) {χ : Chart} (hχ : χ.IsProperLegal)
    (hof : χ.IsChartOf L.μ.E) (hdvd : χ.period ∣ L.μ.period) (hlt : χ.period < L.μ.period) :
    ¬ (Chart.mk L.V L.μ).IsSourceMinimal L.E ∧ ¬ (Chart.mk L.V' L.μ).IsSourceMinimal L.U := by
  obtain ⟨t, ht⟩ := hof
  set χ' : Chart := ⟨χ.D, χ.ω.translate t⟩ with hχ'
  have hP : χ'.IsProperLegal := by
    refine ⟨hχ.1, hχ.2.1, ?_, MarkedInner.isLegal_translate t hχ.2.2.2⟩
    change 2 ≤ (SkewGluing.translate t χ.ω.E).card
    rw [SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
    exact hχ.2.2.1
  have hE' : L.μ.E = χ'.parent := by
    rw [ht]; exact (MarkedInner.compose_translate t χ.D χ.ω).symm
  have hper : χ'.period = χ.period := MarkedInner.period_translate t χ.ω
  have key : ∀ V : Diagram, IsConnectedSkew V →
      ¬ (Chart.mk V L.μ).IsSourceMinimal (L.μ.compose V) := fun V hV =>
    aligned_finish_not_minimal hP L.legal hE' (by rw [hper]; exact hdvd)
      (by rw [hper]; exact hlt) hV
  exact ⟨key L.V L.connV, key L.V' L.connV'⟩

open SkewCofactorIndependence SkewRibbonRecognition.Endpoints in
/-- The words of a connected diagram `J` are read by the beta diagram of its profile. -/
theorem betaWord_cellProfile {J : Diagram} (hJ : IsConnectedSkew J) {x : ℤ} (h0 : 0 < x)
    (hx : x < (span J : ℤ)) :
    betaWord (betaDiagramOf (cellProfile J).2) x = (wordA J x, wordB J x) := by
  obtain ⟨v, hv⟩ := hJ.exists_translate_cells
  set P := (cellProfile J).2
  have hsp : (span P.cells : ℤ) = P.xi 0 := Profile.span_cells P
  have hspJ : span J = span P.cells := by
    have := span_translate (D := P.cells) v; rw [← hv] at this; exact this
  have hPc := P.isConnectedSkew_cells
  have hx' : x < (span P.cells : ℤ) := by rw [← hspJ]; exact hx
  have eA := wordA_translate hPc v h0 hx'
  have eB := wordB_translate hPc v h0 hx'
  rw [← hv] at eA eB
  rw [eA, eB]
  exact Prod.ext
    (wordA_betaCells (betaDiagramOf P) (betaDiagramOf_isNorm P) (betaDiagramOf_connected P) h0
      (by change x < P.xi 0; rw [← hsp]; exact hx')).symm
    (wordB_betaCells (betaDiagramOf P) (betaDiagramOf_isNorm P) (betaDiagramOf_connected P) h0
      (by change x < P.xi 0; rw [← hsp]; exact hx')).symm

open SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Endpoints in
/-- **`ge:endpoint-splice`, the branch `T = S*`.**  The last `N`-diagonal windows give `J = J*`. -/
theorem rotate_eq_translate_of_children (L : LandingData) (hJ : IsConnectedSkew L.μ.E)
    (hB : IsConnectedSkew (capB L)) (hBs : (span (capB L) : ℤ) = L.δ)
    (hDs : (cellProfile (capD L)).2.xi 0 = L.δ) (hδ : 0 < L.δ)
    (hT : ∃ u, betaCells (spliceT L) =
      SkewGluing.translate u (SkewGluing.rotate (betaCells (spliceS L)))) :
    ∃ t, SkewGluing.rotate L.μ.E = SkewGluing.translate t L.μ.E := by
  obtain ⟨u, hu⟩ := hT
  obtain ⟨hw, -, -⟩ := endpointSplice_words L hJ hB hBs
  set N : ℤ := (span L.μ.E : ℤ) with hN
  have hJrow : (betaDiagramOf (cellProfile L.μ.E).2).row 0 = N := xi_zero_cellProfile hJ
  have hBrow : (betaDiagramOf (cellProfile (capB L)).2).row 0 = L.δ := by
    rw [← hBs]; exact xi_zero_cellProfile hB
  have hDrow : (betaDiagramOf (cellProfile (capD L)).2).row 0 = L.δ := hDs
  have hnS : IsNorm (spliceS L) := by
    unfold spliceS profileSplice spliceOfProfiles; exact splice_norm _ _ _ _
  have hnT : IsNorm (spliceT L) := by
    unfold spliceT profileSplice spliceOfProfiles; exact splice_norm _ _ _ _
  have hcS := spliceS_connected L
  have hcT := spliceT_connected L
  have hrowS : (spliceS L).row 0 = L.δ + N := by
    unfold spliceS profileSplice spliceOfProfiles
    rw [splice_row_zero, hDrow, hJrow]
  have hrowT : (spliceT L).row 0 = N + L.δ := by
    unfold spliceT profileSplice spliceOfProfiles
    rw [splice_row_zero, hBrow, hJrow]
  have hCS := betaCells_connected (spliceS L) hnS hcS
  have hspS : (span (betaCells (spliceS L)) : ℤ) = L.δ + N := by
    rw [span_betaCells _ hnS hcS, hrowS]
  -- the words of `T` at `y` are the reflected words of `S` at `δ + N - y`
  have hTA : ∀ y : ℤ, 0 < y → y < N + L.δ →
      (betaWord (spliceT L) y).1 = (betaWord (spliceS L) (L.δ + N - y)).2 := by
    intro y h0 h1
    rw [← wordA_betaCells _ hnT hcT h0 (by rw [hrowT]; exact h1), hu,
      wordA_translate (isConnectedSkew_rotate hCS) u h0 (by rw [span_rotate, hspS]; omega),
      wordA_rotate hCS, hspS,
      wordB_betaCells _ hnS hcS (by omega) (by rw [hrowS]; omega)]
  have hTB : ∀ y : ℤ, 0 < y → y < N + L.δ →
      (betaWord (spliceT L) y).2 = (betaWord (spliceS L) (L.δ + N - y)).1 := by
    intro y h0 h1
    rw [← wordB_betaCells _ hnT hcT h0 (by rw [hrowT]; exact h1), hu,
      wordB_translate (isConnectedSkew_rotate hCS) u h0 (by rw [span_rotate, hspS]; omega),
      wordB_rotate hCS, hspS,
      wordA_betaCells _ hnS hcS (by omega) (by rw [hrowS]; omega)]
  -- hence `A_J(x) = B_J(N - x)` and `B_J(x) = A_J(N - x)`
  have hJw : ∀ x : ℤ, 0 < x → x < N →
      wordA L.μ.E x = wordB L.μ.E (N - x) ∧ wordB L.μ.E x = wordA L.μ.E (N - x) := by
    intro x h0 h1
    have e1 := (hw x h0 h1).2
    have e2 := ((hw (N - x) (by omega) (by omega)).1).trans (hw (N - x) (by omega) (by omega)).2
    rw [betaWord_cellProfile hJ h0 h1] at e1
    rw [betaWord_cellProfile hJ (by omega) (by omega)] at e2
    have a1 := congrArg Prod.fst e1
    have b1 := congrArg Prod.snd e1
    have a2 := congrArg Prod.fst e2
    have b2 := congrArg Prod.snd e2
    simp only at a1 b1 a2 b2
    rw [hTA _ (by omega) (by omega), show L.δ + N - (x + L.δ) = N - x by ring] at a1
    rw [hTB _ (by omega) (by omega), show L.δ + N - (x + L.δ) = N - x by ring] at b1
    rw [← a1, ← b1, ← a2, ← b2]
    exact ⟨rfl, rfl⟩
  have hrc := isConnectedSkew_rotate hJ
  obtain ⟨t, ht⟩ := eq_translate_of_bits hJ hrc span_rotate.symm
    (fun k hk1 hk => by
      change wordA L.μ.E k = wordA (SkewGluing.rotate L.μ.E) k
      rw [wordA_rotate hJ, (hJw k (by omega) (by omega)).1])
    (fun k hk1 hk => by
      change wordB L.μ.E k = wordB (SkewGluing.rotate L.μ.E) k
      rw [wordB_rotate hJ, (hJw k (by omega) (by omega)).2])
  exact ⟨t, ht⟩

open SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Endpoints in
/-- **`ge:endpoint-splice`, the branch `T = S`, first step.**  The two words of `J` are internally
`δ`-periodic: `A_J(x + δ) = A_J(x)` and `B_J(x + δ) = B_J(x)` for `0 < x`, `x + δ < N`. -/
theorem words_periodic_of_children (L : LandingData) (hJ : IsConnectedSkew L.μ.E)
    (hB : IsConnectedSkew (capB L)) (hBs : (span (capB L) : ℤ) = L.δ)
    (hDs : (cellProfile (capD L)).2.xi 0 = L.δ) (hδ : 0 < L.δ)
    (hT : ∃ u, betaCells (spliceT L) = SkewGluing.translate u (betaCells (spliceS L))) :
    ∀ x : ℤ, 0 < x → x + L.δ < (span L.μ.E : ℤ) →
      wordA L.μ.E (x + L.δ) = wordA L.μ.E x ∧ wordB L.μ.E (x + L.δ) = wordB L.μ.E x := by
  obtain ⟨u, hu⟩ := hT
  obtain ⟨hw, -, -⟩ := endpointSplice_words L hJ hB hBs
  set N : ℤ := (span L.μ.E : ℤ) with hN
  have hJrow : (betaDiagramOf (cellProfile L.μ.E).2).row 0 = N := xi_zero_cellProfile hJ
  have hBrow : (betaDiagramOf (cellProfile (capB L)).2).row 0 = L.δ := by
    rw [← hBs]; exact xi_zero_cellProfile hB
  have hnS : IsNorm (spliceS L) := by
    unfold spliceS profileSplice spliceOfProfiles; exact splice_norm _ _ _ _
  have hnT : IsNorm (spliceT L) := by
    unfold spliceT profileSplice spliceOfProfiles; exact splice_norm _ _ _ _
  have hcS := spliceS_connected L
  have hcT := spliceT_connected L
  have hrowS : (spliceS L).row 0 = L.δ + N := by
    unfold spliceS profileSplice spliceOfProfiles
    rw [splice_row_zero, hJrow]; change (cellProfile (capD L)).2.xi 0 + N = _; rw [hDs]
  have hrowT : (spliceT L).row 0 = N + L.δ := by
    unfold spliceT profileSplice spliceOfProfiles
    rw [splice_row_zero, hBrow, hJrow]
  have hCS := betaCells_connected (spliceS L) hnS hcS
  have hspS : (span (betaCells (spliceS L)) : ℤ) = L.δ + N := by
    rw [span_betaCells _ hnS hcS, hrowS]
  have hTS : ∀ y : ℤ, 0 < y → y < N + L.δ → betaWord (spliceT L) y = betaWord (spliceS L) y := by
    intro y h0 h1
    refine Prod.ext ?_ ?_
    · rw [← wordA_betaCells _ hnT hcT h0 (by rw [hrowT]; exact h1), hu,
        wordA_translate hCS u h0 (by rw [hspS]; omega),
        wordA_betaCells _ hnS hcS h0 (by rw [hrowS]; omega)]
    · rw [← wordB_betaCells _ hnT hcT h0 (by rw [hrowT]; exact h1), hu,
        wordB_translate hCS u h0 (by rw [hspS]; omega),
        wordB_betaCells _ hnS hcS h0 (by rw [hrowS]; omega)]
  intro x h0 h1
  have e1 := (hw x h0 (by omega)).2
  have e2 := (hw (x + L.δ) (by omega) h1)
  have e3 := hTS (x + L.δ) (by omega) (by omega)
  have key : betaWord (betaDiagramOf (cellProfile L.μ.E).2) (x + L.δ) =
      betaWord (betaDiagramOf (cellProfile L.μ.E).2) x := by
    rw [← e2.2, ← e2.1, ← e3, e1]
  rw [betaWord_cellProfile hJ (by omega) h1, betaWord_cellProfile hJ h0 (by omega)] at key
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

/-- On an ordinary legal mark, a rotation of the inner carries the full mark. -/
theorem rotate_equivTranslate_of_diagram {μ : MarkedInner} (hμ : μ.IsLegal)
    (hord : μ.case = .a ∨ μ.case = .b) {t : ℤ × ℤ}
    (ht : SkewGluing.rotate μ.E = SkewGluing.translate t μ.E) : μ.rotate.EquivTranslate μ := by
  have key := marks_same_inner (MarkedInner.isLegal_translate t hμ) (MarkedInner.isLegal_rotate hμ)
    (by rw [MarkedInner.rotate_E, ht]; rfl)
    (by rw [MarkedInner.width_rotate, MarkedInner.width_translate])
  have hr : μ.rotate = μ.translate t := by
    rcases key with h | ⟨-, h | h⟩
    · exact h
    · exfalso; obtain ⟨h1, h2, -⟩ := h
      simp only [MarkedInner.rotate_case, MarkedInner.translate_case] at h1 h2
      rcases hord with h0 | h0 <;> rw [h0] at h1 h2 <;> simp_all [AttachCase.rotate]
    · exfalso; obtain ⟨h1, h2, -⟩ := h
      simp only [MarkedInner.rotate_case, MarkedInner.translate_case] at h1 h2
      rcases hord with h0 | h0 <;> rw [h0] at h1 h2 <;> simp_all [AttachCase.rotate]
  refine ⟨-t, ?_⟩
  rw [hr, ← MarkedInner.translate_eq_translateBy, MarkedInner.translate_neg_translate]

/-- The branch `T = S` of `ge:endpoint-splice`: δ-periodicity of the two words of `J`, the
native-set closures, then the ordinary residue fold with `ge:aligned-finish` (`d ≥ 2`) or
`ge:primitive-cycle` (`d = 1`). -/
def EndpointPeriodicExit (L : LandingData) : Prop :=
  (∃ u, betaCells (spliceT L) = SkewGluing.translate u (betaCells (spliceS L))) →
    EndpointSpliceConclusion L

/-- The remaining branch of `ge:endpoint-splice`: the lower-FULL chart of the equal strict children,
the exclusion of carried mixed roots, `g ≤ δ`, `g ∣ δ`, the restriction chart
`ge:eq:endpoint-restriction`, the native periodicity `ge:eq:endpoint-native`, and the `d ≥ 2` fold or
the `d = 1` fixed-cap exit. -/
def EndpointNonliteralExit (L : LandingData) (n : ℕ) : Prop :=
  EndpointHyp L → EndpointSpliceStatement L n → SkewRibbonPeriod.JointBelow n →
  (¬ ∃ u, betaCells (spliceT L) = SkewGluing.translate u (betaCells (spliceS L))) →
    (¬ ∃ u, betaCells (spliceT L) =
      SkewGluing.translate u (SkewGluing.rotate (betaCells (spliceS L)))) →
    EndpointSpliceConclusion L

/-- **`ge:endpoint-splice`**, assembled from `ph:endpoint-splice` (`EndpointSpliceStatement`) and
the two branches `EndpointPeriodicExit`, `EndpointNonliteralExit`; the branch `T = S*` is
`rotate_eq_translate_of_children` with `rotate_equivTranslate_of_diagram`. -/
theorem endpoint_splice (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (hper : EndpointPeriodicExit L) (hnon : EndpointNonliteralExit L n) :
    EndpointSpliceConclusion L := by
  obtain ⟨⟨hBc, hDc, hBs, hDs, -⟩, -⟩ := hph hy
  by_cases h1 : ∃ u, betaCells (spliceT L) = SkewGluing.translate u (betaCells (spliceS L))
  · exact hper h1
  by_cases h2 : ∃ u, betaCells (spliceT L) =
      SkewGluing.translate u (SkewGluing.rotate (betaCells (spliceS L)))
  · left
    have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
    have hδ : 0 < L.δ := by have := hy.w_lt; unfold LandingData.δ; omega
    have hD' : (cellProfile (capD L)).2.xi 0 = L.δ := by
      rw [← hDs]; exact Endpoints.xi_zero_cellProfile hDc
    obtain ⟨t, ht⟩ := rotate_eq_translate_of_children L hJ hBc hBs hD' hδ h2
    have hca : L.μ.case = .a := by
      have := hy.finer_ordA
      unfold finerKind at this
      split_ifs at this
      cases hc : L.μ.case <;> simp_all
    exact rotate_equivTranslate_of_diagram L.legal (Or.inl hca) ht
  · exact hnon hy hph hJ h1 h2

/-- **`ge:eq:seam-count-zero`**, ordinary type (a) or horizontal EMPTY.  With `c₀ > 0` returns
between the seams, constant source and target row bits `b`, `c`, and seam indicators `I_δ`, `I_N`:
a row port at `δ` reads the absent native phase zero (`c = 0`), a row port at `N` alone reads the
present native phase `a` (`b = 1`), and both together are contradictory.  Then `b = c`. -/
theorem seam_count_zero {c₀ b c Iδ IN : ℤ} (hc₀ : 0 < c₀) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hIδ : Iδ = 0 ∨ Iδ = 1) (hIN : IN = 0 ∨ IN = 1)
    (hcount : c₀ * (b - c) + Iδ * b - IN * c = 0) (hδ : Iδ = 1 → c = 0)
    (hN : IN = 1 → Iδ = 0 → b = 1) (hboth : ¬ (Iδ = 1 ∧ IN = 1)) : b = c := by
  rcases hIδ with h1 | h1 <;> rcases hIN with h2 | h2
  · subst h1 h2
    have : c₀ * (b - c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · omega
    · linarith
  · subst h1 h2
    have hb1 := hN rfl rfl
    subst hb1
    rcases hc with rfl | rfl <;> nlinarith
  · subst h1 h2
    have hc0 := hδ rfl
    subst hc0
    rcases hb with rfl | rfl
    · rfl
    · nlinarith
  · exact absurd ⟨h1, h2⟩ hboth

/-- **`ge:eq:seam-count-one`**, ordinary type (b) after antitransposition: both seam values are one.
A row port at `δ` alone reads the absent native phase (`c = 0`), a row port at `N` alone reads
`b = 1`, and both together are contradictory.  Then `b = c`. -/
theorem seam_count_one {c₀ b c Iδ IN : ℤ} (hc₀ : 0 < c₀) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hIδ : Iδ = 0 ∨ Iδ = 1) (hIN : IN = 0 ∨ IN = 1)
    (hcount : c₀ * (b - c) + Iδ * (b - 1) + IN * (1 - c) = 0) (hδ : Iδ = 1 → IN = 0 → c = 0)
    (hN : IN = 1 → Iδ = 0 → b = 1) (hboth : ¬ (Iδ = 1 ∧ IN = 1)) : b = c := by
  rcases hIδ with h1 | h1 <;> rcases hIN with h2 | h2
  · subst h1 h2
    have : c₀ * (b - c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · omega
    · linarith
  · subst h1 h2
    have hb1 := hN rfl rfl
    subst hb1
    rcases hc with rfl | rfl
    · nlinarith
    · rfl
  · subst h1 h2
    have hc0 := hδ rfl rfl
    subst hc0
    rcases hb with rfl | rfl <;> nlinarith
  · exact absurd ⟨h1, h2⟩ hboth

end SkewRibbonRecognition
