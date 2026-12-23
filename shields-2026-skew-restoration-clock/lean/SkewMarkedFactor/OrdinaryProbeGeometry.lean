-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/OrdinaryProbeGeometry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/OrdinaryProbeGeometry.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.OrdinaryProbe
import SkewMarkedFactor.MarkTransport

/-!
# Geometry of the ordinary probes

«Discrete interiors at a common period» (`sec:discrete`, `prop:ordinary-probe`) of
`shields-2026-skew-marked-factor.tex`.
-/

namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

/-- The connected two-cell horizontal probe. -/
def probeRow : Diagram := rowCells 0 2

/-- The connected two-cell vertical probe, with southwest coordinates from antitransposition. -/
def probeColumn : Diagram := antitranspose probeRow

/-- The self-transpose three-cell probe. -/
def probeHook : Diagram := skewOf [2, 1] []

theorem probeRow_connected : IsConnectedSkew probeRow := isConnectedSkew_rowCells (by decide)

theorem probeColumn_connected : IsConnectedSkew probeColumn :=
  isConnectedSkew_antitranspose probeRow_connected

theorem probeHook_connected : IsConnectedSkew probeHook := by decide +kernel

theorem probeRow_dimensions : probeRow.card = 2 ∧ numRows probeRow = 1 ∧
    numCols probeRow = 2 ∧ span probeRow = 2 := by decide

theorem probeColumn_dimensions : probeColumn.card = 2 ∧ numRows probeColumn = 2 ∧
    numCols probeColumn = 1 ∧ span probeColumn = 2 := by decide

theorem probeHook_dimensions : probeHook.card = 3 ∧ numRows probeHook = 2 ∧
    numCols probeHook = 2 ∧ span probeHook = 3 := by decide

private theorem cellSchur_probeHook : cellSchur probeHook = hPos 1 * hPos 2 - hPos 3 := by
  rw [probeHook, cellSchur_hook]
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (hPos_pnat 1).symm (hPos_pnat 2).symm)
    (hPos_pnat 3).symm

private theorem readoutMap_probeHook {η : MarkedInner} (hl : η.IsLegal) (ho : η.IsOrdinary) :
    readoutMap η (hPos 1 * hPos 2 - hPos 3) =
      normalizerRow η * normalizerColumn η * cellSchur (η.compose probeHook) := by
  have ht : transpose probeHook = probeHook := by decide
  have hi : schurInvolution (cellSchur probeHook) = cellSchur probeHook := by
    rw [← cellSchur_transpose probeHook, ht]
  rw [← cellSchur_probeHook]
  have hm : readoutMap η (cellSchur probeHook) = compositionMap η (cellSchur probeHook) := by
    by_cases hb : η.case = .b <;> simp [readoutMap, hb, hi]
  rw [hm, compositionMap_cellSchur hl probeHook_connected, fullNormalizer,
    signExponent_ordinary ho, normalizationFactor]
  obtain ⟨hcard, hr, hc, hs⟩ := probeHook_dimensions
  simp [hcard, hr, hc, hs]

private theorem column_normalizer {η : MarkedInner} (ho : η.IsOrdinary) :
    fullNormalizer η probeColumn = normalizerColumn η := by
  obtain ⟨hcard, hr, hc, hs⟩ := probeColumn_dimensions
  simp [fullNormalizer, signExponent_ordinary ho, normalizationFactor, hcard, hr, hc, hs]

private theorem horizontal_gauge_proper {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (hDc : 2 ≤ D.card) (hEc : 2 ≤ E.card) :
    (⟨antitranspose D, emptyMarkH E⟩ : Chart).IsProperOrdinary :=
  empty_horizontal_proper (isConnectedSkew_antitranspose hD) hE (by simpa [card_antitranspose]) hEc

private theorem horizontal_gauge_parent {D E : Diagram} (hD : D.Nonempty)
    (hE : IsConnectedSkew E) :
    (emptyMarkH E).compose (antitranspose D) = (emptyMarkV E).compose D := by
  have hne : (antitranspose D).Nonempty := hD.image _
  have he := ordinary_mark_gauge (MarkedInner.emptyMarkH_readoutLegal hE)
    (MarkedInner.emptyMarkV_readoutLegal hE) rfl (MarkAtlas.empty_period_eq E) rfl rfl hne
  simpa only [antitranspose_antitranspose] using he

/-- At a given residual weight, there is a nonzero extended character exactly when the Hall
mode does not annihilate the actual outer. -/
theorem probe_mode_active_iff {χ : Chart} (hχ : χ.IsProperOrdinary) {k : ℕ+}
    (hk : (k : ℕ) ≤ χ.D.card) :
    (∃ d : powerExponent, Finsupp.weight degWeight d + (k : ℕ) = χ.D.card ∧
      qScalar χ (Finsupp.single k 1 + d) ≠ 0) ↔ pDeriv k (cellSchur χ.D) ≠ 0 := by
  have he (d : powerExponent) :
      characterCoefficient (pDeriv k (adjustedOuter χ)) d =
        characterCoefficient (adjustedOuter χ) (Finsupp.single k 1 + d) := by
    have e := probe_characterCoefficient_pDerivWord (adjustedOuter χ) (Finsupp.single k 1) d
    rw [probe_exponentWord_single, pDerivWord_cons] at e
    simpa only [pDerivWord, LinearMap.id_apply, add_comm] using e
  have hne (d : powerExponent) : qScalar χ (Finsupp.single k 1 + d) ≠ 0 ↔
      (powerSumEquiv.symm (pDeriv k (adjustedOuter χ))).coeff d ≠ 0 := by
    unfold qScalar
    rw [← he, characterCoefficient]
    simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, powerZ_nonzero, false_or,
      tableau_scalar_ne_zero, or_false]
  have hmode : pDeriv k (adjustedOuter χ) = 0 ↔ pDeriv k (cellSchur χ.D) = 0 := by
    unfold adjustedOuter
    split_ifs
    · rw [pDeriv_schurInvolution k.pos]
      have hn : (-1 : Lambda) ^ ((k : ℕ) - 1) ≠ 0 := pow_ne_zero _ (by simp)
      simp only [mul_eq_zero, hn, false_or]
      exact map_eq_zero_iff _ schurInvolution_involutive.injective
    · rfl
  change _ ↔ ¬ pDeriv k (cellSchur χ.D) = 0
  rw [← not_congr hmode]
  constructor
  · rintro ⟨d, -, hd⟩ hz
    exact (hne d).mp hd (by simp [hz])
  · intro hn
    have hn' : powerSumEquiv.symm (pDeriv k (adjustedOuter χ)) ≠ 0 := by
      simpa using hn
    obtain ⟨d, hd⟩ := exists_coeff_ne_zero hn'
    have hw := homogeneous_powerSumEquiv_symm
      (homogeneous_pDeriv (adjustedOuter_homogeneous hχ) k.pos) hd
    exact ⟨d, by omega, (hne d).mpr hd⟩

/-- The mode-two outer is a row for horizontal attachment and a column for vertical attachment. -/
def ordinaryProbeTwo (η : MarkedInner) : Diagram :=
  if η.case = .b then probeColumn else probeRow

/-- The normalizing factor of the mode-two probe. -/
noncomputable def ordinaryProbeTwoFactor (η : MarkedInner) : Lambda :=
  if η.case = .b then normalizerColumn η else normalizerRow η

set_option backward.isDefEq.respectTransparency false in
private theorem horizontal_gauge_data {χ : Chart} (hχ : χ.IsProperOrdinary)
    (hE : IsConnectedSkew χ.ω.E) (he : χ.ω = emptyMarkV χ.ω.E) :
    let χ' : Chart := ⟨antitranspose χ.D, emptyMarkH χ.ω.E⟩
    χ'.IsProperOrdinary ∧ cellSchur χ.parent = cellSchur χ'.parent ∧
      χ.period.toNat = χ'.period.toNat := by
  dsimp only
  refine ⟨horizontal_gauge_proper hχ.1.1 hE hχ.1.2.1 hχ.1.2.2.1, ?_, ?_⟩
  · change cellSchur (χ.ω.compose χ.D) =
      cellSchur ((emptyMarkH χ.ω.E).compose (antitranspose χ.D))
    rw [horizontal_gauge_parent hχ.1.1.2.1 hE]
    have he' : χ.ω.compose χ.D = (emptyMarkV χ.ω.E).compose χ.D :=
      congrArg (fun η : MarkedInner => η.compose χ.D) he
    exact congrArg cellSchur he'
  · change χ.ω.period.toNat = (emptyMarkH χ.ω.E).period.toNat
    exact congrArg Int.toNat ((congrArg MarkedInner.period he).trans (MarkAtlas.empty_period_eq _))

private theorem empty_normalizer_column_one {η : MarkedInner} (he : η.W = ∅) :
    normalizerColumn η = 1 := by
  rw [normalizerColumn, EsDiff.hatMarkFin_empty he, cellSchur_empty]

/-- Mode-two decoding is valid on the full ordinary domain, including both empty edges. -/
theorem ordinary_probe_two {χ : Chart} (hχ : χ.IsProperOrdinary) {d : powerExponent}
    (hw : Finsupp.weight degWeight d + 2 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (2 : ℕ+) 1 + d) ≠ 0) :
    probeJ2 (cellSchur χ.parent) χ.period.toNat d =
      algebraMap Lambda ReadoutField
        (ordinaryProbeTwoFactor χ.ω * cellSchur (χ.ω.compose (ordinaryProbeTwo χ.ω))) := by
  rcases hχ.1.2.2.2 with hl | ⟨hE, he⟩
  · have ho : χ.ω.IsOrdinary := hχ.2
    rcases ho.cases with ha | hb
    · rw [probe_J2_geometric_a hχ hl ha hw hq]
      simp [ordinaryProbeTwo, ordinaryProbeTwoFactor, ha, probeRow]
    · rw [probe_J2_geometric_b hχ hl hb hw hq]
      change algebraMap Lambda ReadoutField
        (fullNormalizer χ.ω probeColumn * cellSchur (χ.ω.compose probeColumn)) = _
      rw [column_normalizer hχ.2]
      simp [ordinaryProbeTwo, ordinaryProbeTwoFactor, hb]
  · obtain ⟨hχ', hP, hp⟩ := horizontal_gauge_data hχ hE he
    have hd : Finsupp.weight degWeight (Finsupp.single (2 : ℕ+) 1 + d) = χ.D.card := by
      rw [probe_weight_single_add, probe_pnat_val_two]; omega
    obtain ⟨hd', hq'⟩ := probe_q_share hχ hχ' hP hp hd
    rw [probe_weight_single_add, probe_pnat_val_two] at hd'
    rw [hP, hp, probe_J2_geometric_a hχ' (emptyMarkH_isLegal hE) rfl (by omega) (hq' ▸ hq)]
    have hpr : probeRow = antitranspose probeColumn := antitranspose_antitranspose.symm
    change algebraMap Lambda ReadoutField
      (normalizerRow (emptyMarkH χ.ω.E) *
        cellSchur ((emptyMarkH χ.ω.E).compose probeRow)) = _
    rw [hpr, horizontal_gauge_parent probeColumn_connected.2.1 hE]
    conv_rhs => rw [he]
    have hB : normalizerColumn (emptyMarkV χ.ω.E) = 1 := empty_normalizer_column_one rfl
    have hA : normalizerRow (emptyMarkH χ.ω.E) = 1 := cellSchur_empty
    have hc : (emptyMarkV χ.ω.E).case = .b := rfl
    simp only [ordinaryProbeTwo, ordinaryProbeTwoFactor, hc, ite_true, hB, hA, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- With mode two inactive, mode three decodes the normalized hook on the full ordinary domain. -/
theorem ordinary_probe_three {χ : Chart} (hχ : χ.IsProperOrdinary) {d : powerExponent}
    (hw : Finsupp.weight degWeight d + 3 = χ.D.card)
    (hq : qScalar χ (Finsupp.single (3 : ℕ+) 1 + d) ≠ 0)
    (h₂ : ¬ ModeTwoActive χ) :
    probeJ3 (cellSchur χ.parent) χ.period.toNat d =
      algebraMap Lambda ReadoutField (normalizerRow χ.ω * normalizerColumn χ.ω *
        cellSchur (χ.ω.compose probeHook)) := by
  have h21 := probe_q21_eq_zero h₂ hw
  rcases hχ.1.2.2.2 with hl | ⟨hE, he⟩
  · rw [probe_J3_eq hχ hl hw hq h21, readoutMap_probeHook hl hχ.2]
  · obtain ⟨hχ', hP, hp⟩ := horizontal_gauge_data hχ hE he
    have hd : Finsupp.weight degWeight (Finsupp.single (3 : ℕ+) 1 + d) = χ.D.card := by
      rw [probe_weight_single_add, probe_pnat_val_three]; omega
    have hd21 : Finsupp.weight degWeight
        (Finsupp.single (1 : ℕ+) 1 + Finsupp.single (2 : ℕ+) 1 + d) = χ.D.card := by
      rw [add_assoc, probe_weight_single_add, probe_weight_single_add, probe_pnat_val_one,
        probe_pnat_val_two]
      omega
    obtain ⟨hd', hq'⟩ := probe_q_share hχ hχ' hP hp hd
    obtain ⟨-, h21'⟩ := probe_q_share hχ hχ' hP hp hd21
    rw [probe_weight_single_add, probe_pnat_val_three] at hd'
    rw [hP, hp, probe_J3_eq hχ' (emptyMarkH_isLegal hE) (by omega) (hq' ▸ hq) (h21' ▸ h21),
      readoutMap_probeHook (emptyMarkH_isLegal hE) hχ'.2]
    conv_rhs => rw [he]
    have heV : normalizerColumn (emptyMarkV χ.ω.E) = 1 := empty_normalizer_column_one rfl
    have heH : normalizerColumn (emptyMarkH χ.ω.E) = 1 := empty_normalizer_column_one rfl
    have haV : normalizerRow (emptyMarkV χ.ω.E) = 1 := cellSchur_empty
    have haH : normalizerRow (emptyMarkH χ.ω.E) = 1 := cellSchur_empty
    change algebraMap Lambda ReadoutField
      (normalizerRow (emptyMarkH χ.ω.E) * normalizerColumn (emptyMarkH χ.ω.E) *
        cellSchur ((emptyMarkH χ.ω.E).compose probeHook)) = _
    simp only [heV, heH, haV, haH, one_mul]
    apply congrArg (algebraMap Lambda ReadoutField)
    rw [← horizontal_gauge_parent probeHook_connected.2.1 hE]
    let η := emptyMarkH χ.ω.E
    have ho : η.IsOrdinary := hχ'.2
    have hnorm : fullNormalizer η (antitranspose probeHook) = fullNormalizer η probeHook := by
      have hrow : numRows (antitranspose probeHook) = numRows probeHook := by decide
      have hcol : numCols (antitranspose probeHook) = numCols probeHook := by decide
      simp only [fullNormalizer, normalizationFactor, card_antitranspose, hrow, hcol,
        span_antitranspose, signExponent_ordinary ho]
    have hs : cellSchur (antitranspose probeHook) = cellSchur probeHook := by
      have hr : antitranspose probeHook = rotate probeHook := by decide
      rw [hr, cellSchur_rotate]
    have eq := compositionMap_cellSchur (emptyMarkH_isLegal hE)
      (isConnectedSkew_antitranspose probeHook_connected)
    rw [hs, compositionMap_cellSchur (emptyMarkH_isLegal hE) probeHook_connected] at eq
    change _ = fullNormalizer η (antitranspose probeHook) * _ at eq
    rw [hnorm] at eq
    exact mul_left_cancel₀ (fullNormalizer_ne_zero (emptyMarkH_isLegal hE) probeHook) eq

end SkewMarkedFactor
