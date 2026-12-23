/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadDevFree.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadLineChart
import SkewRestorationClock.Grid.HeadDevRows
import SkewRestorationClock.Compensation.Comp2InclDiff

/-!
# The row-deleted deviation of a free head and the nativity of the head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `lem:native-pair`, `lem:last-column`): a free head has the exact projection
`A + X_i` with the row-deleted deviation `X_i`; the head is native when `X_i = 0` and its action on
`R_0` is the native one ("a free head with native positive output rows and native action on `R_0` is
native by `eq:flags`").

* `headDev_zero_of_rows`: the converse of `Grid.hrows_of_headDev`.  For a native padded inverse `L₀`
  of the first neutral list, the rows `1, …, w` of the head block of the projection equal those of
  `P_{L₀}` (initial gauge) exactly when `headDev = 0`.
* `FreeHeadDevFree`, `FreeHeadCutsAction`: `FreeHeadActionRows` split into the vanishing of the
  deviation and the remaining cuts and action.  `freeHeadActionRows_of_dev_action`: the two give
  `FreeHeadActionRows`, so `FreeHeadIsNative` rests on the cuts, the action on `R_0` and `headDev = 0`.
* `freeHeadIsNative_of_dev_action`: `FreeHeadIsNative` from `PropAdmission`, `FreeHeadCutsAction` and
  `FreeHeadDevFree`.
* `headDev_zero_of_native_lists`: conversely a head whose lists are a neutral choice has `headDev = 0`
  (from `Incl`, `headDev_zero_of_incl`), given the cuts of the free square and the end cut.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  PowerSeries Matrix

/-- **The initial block's rows equal those of a native padded inverse of the first neutral list**
(initial gauge). -/
theorem initial_rows_eq_native {r p w : ℕ} (P : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hlt : w < Prof.span P)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat w jtSeries) L₀
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1)) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ k,
      projOpOf (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k =
      projOpOf L₀ jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  have hA := isPaddedInverse_blk (Prof.isPaddedInverse_properPaddedInverse P) hw0 (Cell.isCut_zero _)
    (by simpa using hcut1)
  have hz := headLists_zero_flags P (p := p) hw0 hlt
  rw [hI] at hz
  obtain ⟨hb0, -⟩ := neutral_between hbase
  obtain ⟨n1, n2⟩ := initial_nesting_of_between hz hb0
  have hcap := initialCap_of_include hA h₀ n1 n2 (zero_notMem_winSel_cols P hw0)
  intro i hi k
  exact (hcap i k hi).symm

/-- **The converse of `hrows_of_headDev`**: the rows `1, …, w` of the head block of the projection
(initial gauge) equal those of a native `L₀` only if the row-deleted deviation vanishes. -/
theorem headDev_zero_of_rows {r p w j : ℕ} (P : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hlt : w < Prof.span P) (hwj : j * p + (w + 1) ≤ Prof.span P + 1)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (c1 : IsCut (Prof.properPaddedInverse P) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse P) (j * p + (w + 1)))
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat w jtSeries) L₀
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1))
    (hrows : ∀ i : Fin (w + 1), i ≠ 0 → ∀ k,
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k =
      projOpOf L₀ jtSeries
        (unitU w (Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)) jtSeries) i k) :
    Cell.headDev (Prof.properPaddedInverse P) p w j = 0 := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  set L := Prof.properPaddedInverse P with hL
  have hU0 : constantCoeff (unitU (Prof.span P) L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU L jtSeries
      ((Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0 (Prof.properPadded_zero_notMem P))]
    exact one_ne_zero
  have hag := unitU_blk_agree (H := jtSeries) L (w := w) (by omega) (by simpa using hcut1)
  have e1 := blk_projOpOf_local L jtSeries (unitU (Prof.span P) L jtSeries) hwj c1 c2 _ hag hU0
  have e0 := blk_projOpOf_local L jtSeries (unitU (Prof.span P) L jtSeries) hw0 (Cell.isCut_zero _)
    (by simpa using hcut1) _ hag hU0
  have hini := initial_rows_eq_native (p := p) P hbase hlt hcut1 hI L₀ h₀
  rw [Cell.headDev_eq_zero_iff]
  ext i k
  simp only [projOp, Matrix.sub_apply, Matrix.vecMulVec_apply]
  rw [e1, e0]
  by_cases hi : i = 0
  · subst hi
    simp [coeffVec, coeff_one]
  · have he : (coeffVec w (1 : LambdaField⟦X⟧)) i = 0 := by
      simp [coeffVec, coeff_one, Fin.val_eq_zero_iff, hi]
    rw [he, zero_mul, hrows i hi k, hini i hi k, sub_self]

/-- **The part of `FreeHeadActionRows` that is the vanishing of the row-deleted deviation**: at a
free head of a mate of a chart source, `headDev = 0` (`lem:native-pair`, `lem:last-column`). -/
def FreeHeadDevFree : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          Prof.span PH = span χ.D * p + χ.ω.width →
          ∀ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) =
              slotHead cs s t R C 1 0 →
            IsCut (Prof.properPaddedInverse PH) (j * p) →
            IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) →
            Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

/-- **The remaining part of `FreeHeadActionRows`**: the two cuts of the free square and the action of
the head on `R_0` (`lem:free-action`). -/
def FreeHeadCutsAction : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          Prof.span PH = span χ.D * p + χ.ω.width →
          ∀ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) =
              slotHead cs s t R C 1 0 →
            (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
              IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1))) ∧
            ∀ L₀ : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField,
              IsPaddedInverse (mulMat χ.ω.width jtSeries) L₀
                (Finset.univ.filter fun c : Fin (χ.ω.width + 1) =>
                  (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
                (Finset.univ.filter fun r : Fin (χ.ω.width + 1) =>
                  (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
              ∀ x, rhoRow χ.ω.width (jtSeries *
                  unitU χ.ω.width (Operators.blk (Prof.properPaddedInverse PH) 0 0 (χ.ω.width + 1))
                    jtSeries *
                  unitU χ.ω.width (antiT (Operators.blk (Prof.properPaddedInverse PH)
                    (span χ.D * p) (span χ.D * p) (χ.ω.width + 1))) jtSeries) ⬝ᵥ x = 0 →
                projOpOf (Operators.blk (Prof.properPaddedInverse PH) (j * p) (j * p)
                    (χ.ω.width + 1)) jtSeries
                  (unitU χ.ω.width (Operators.blk (Prof.properPaddedInverse PH) 0 0
                    (χ.ω.width + 1)) jtSeries) *ᵥ x =
                projOpOf L₀ jtSeries
                  (unitU χ.ω.width (Operators.blk (Prof.properPaddedInverse PH) 0 0
                    (χ.ω.width + 1)) jtSeries) *ᵥ x

/-- **The end cut at `w + 1` of the mate board of a chart source.** -/
theorem freeHead_endCut {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D) {H : Diagram} (hS : cellSchur H = cellSchur F)
    {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ) (hHv : H = translate v PH.cells)
    (hspP : Prof.span PH = span χ.D * p + χ.ω.width) :
    IsCut (Prof.properPaddedInverse PH) (χ.ω.width + 1) := by
  obtain ⟨m, P₁, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : P₁.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq P₁ PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t', ht⟩ := hF
    refine ⟨-u + t', ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hspP₁ : Prof.span P₁ = span χ.D * p + χ.ω.width := by
    have : span P₁.cells = span F := by rw [hu, SkewGluing.span_translate]
    exact (Prof.span_cells (P := P₁)).symm.trans (this.trans hspF)
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  obtain ⟨⟨e1, -⟩, -, -, -⟩ := chart_source_end_cuts_of_lt (M' := M') (P₁ := P₁) (P₂ := PH) hS'
    hχ.1 hch hχ.2 rfl hp2 (by omega) hwp
    (by rw [← hM']; exact (Prof.span_cells (P := P₁)).trans hspP₁)
  exact e1

/-- **`FreeHeadActionRows` from the vanishing deviation and the remaining cuts and action.** -/
theorem freeHeadActionRows_of_dev_action (hC : FreeHeadCutsAction) (hD : FreeHeadDevFree) :
    FreeHeadActionRows := by
  intro n ih F χ p hχ hF hn hD' H hH hS j hj1 hjM hfree r PH v hHv hspP cs s t R C hb hI hT
  obtain ⟨hcuts, hact⟩ := hC n ih F χ p hχ hF hn hD' H hH hS j hj1 hjM hfree PH v hHv hspP cs s t
    R C hb hI hT
  have hdev := hD n ih F χ p hχ hF hn hD' H hH hS j hj1 hjM hfree PH v hHv hspP cs s t R C hb hI hT
    hcuts.1 hcuts.2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hcut1 := freeHead_endCut hχ hF hD' hS PH v hHv hspP
  have hlt : χ.ω.width < Prof.span PH := by
    have h3 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM2
    omega
  have hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have h3 : (j + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
    have h4 : (j + 1) * p = j * p + p := by ring
    omega
  exact ⟨hcuts, fun L₀ h₀ => ⟨hact L₀ h₀, hrows_of_headDev PH hb hlt hwj hcut1 hcuts.1 hcuts.2 hI
    hdev L₀ h₀⟩⟩

/-- **`FreeHeadIsNative` from `prop:admission`, the cuts and the action on `R_0`, and the vanishing
of the row-deleted deviation.** -/
theorem freeHeadIsNative_of_dev_action (hadm : PropAdmission) (hC : FreeHeadCutsAction)
    (hD : FreeHeadDevFree) : FreeHeadIsNative :=
  freeHeadIsNative_of_action_rows hadm (freeHeadActionRows_of_dev_action hC hD)

/-- **A native head has zero row-deleted deviation.**  If the head lists of the closed words at the
head `j` are one of the two neutral lists of the cap table, `Incl` holds
(`firstHeadBetween_of_native`) and `headDev = 0` follows from the cuts of the free square and the
end cut. -/
theorem headDev_zero_of_native_lists {r p w M j : ℕ} (PH : Profile (r + 1)) (hp : 0 < p)
    (hj1 : 1 ≤ j) (hjM : j < M) (hbm : M * p + w = Prof.span PH) {cs : AttachCase} {s t : ℕ}
    {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    (hX : headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 0 0 ∨
      headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 1 1)
    (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1) (hws : j * p + (w + 1) ≤ Prof.span PH + 1)
    (hcut1 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1))) :
    Cell.headDev (Prof.properPaddedInverse PH) p w j = 0 := by
  have hB := firstHeadBetween_of_native PH hp hj1 hjM hbm hbase hI hT hX hw0 hws
  exact headDev_zero_of_incl (Prof.isPaddedInverse_properPaddedInverse PH)
    (Prof.properPadded_zero_notMem PH) hw0 hws hcut1 c1 c2 hB.1

end SkewRestorationClock.Grid
