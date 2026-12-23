-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/CounterpartSplitExit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/CounterpartSplitExit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/CounterpartSplitExit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.TwoSeamStepDistinct
import SkewRibbonPeriod.Reduction.NonlineExitCaseA
import SkewRibbonPeriod.Reduction.CoincidentExits
import SkewRibbonPeriod.Reduction.CounterpartCorner

/-!
# The line split of a two-coincident outer is excluded on either side

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, "For `μ ≥ 2` ... Regroup through the original mark as in `lem:regroup`, and apply
aligned reconstruction at the new period `B₀ p = A₀ q` before its minimum corollary.  The real
inner `V_{B₀} ∘ E` retains its old minimal period `p` and has area below `n`; the constructed
original-`U` reference is proper, has old minimal period `q`, and has the same whole function.
Lower key invariance gives a contradiction").

`nonline_outer_exit` excludes a line split `χ.D = D₁ ∘_∅ V_B` of the larger-period outer.
`nonline_outer_exit_swap` is the same argument for the smaller-period chart: the regrouped chart
of `H` has period `B q = A p` and aligned reconstruction is applied with the roles of the two
parents exchanged; the closing key comparison again gives equal periods.
`counterpartRibbonLineTwo_of` closes `CounterpartRibbonLineTwo` from the cited ribbon
classification, aligned reconstruction and the seam line split of the two-coincident outers.

Conditional on the cited ribbon classification and `AlignedReconstruction`.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **`cor:nonline-outer-exit` for the smaller-period chart.**  A line split
`χ'.D = D₁ ∘_∅ V_B` with `B q = A p`, `A ≥ 2`, cannot occur. -/
theorem nonline_outer_exit_swap (hAR : AlignedReconstruction) (hOIM : OuterIndependentMinimality)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {D₁ V : Diagram} {B A : ℕ}
    (hfac : ∃ v : ℤ × ℤ, χ'.D = translate v ((emptyMarkH V).compose D₁))
    (hD₁ : IsConnectedSkew D₁) (hD₁2 : 2 ≤ D₁.card)
    (hD₁r : interior D₁ = ∅) (hV : IsConnectedSkew V) (_hVl : IsLine V) (hVB : V.card = B)
    (hB : 2 ≤ B) (hA : 2 ≤ A) (hper : (B : ℤ) * χ'.period = A * χ.period)
    (hReg : RegroupInst χ'.ω D₁ V B) : False := by
  have hχ := c.minF
  have hχ' := c.minH
  have hFc := connected_of_isChartOf hχ.1 hχ.2.1
  have hHc := connected_of_isChartOf hχ'.1 hχ'.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  have hclF : connectedClass (cellSchur F) F := ⟨hFc, rfl⟩
  have hclH : connectedClass (cellSchur F) H := ⟨hHc, c.schur.symm⟩
  have nl : ∀ {F' : Diagram} {ψ : Chart}, ψ.IsProperLegal → ψ.IsChartOf F' →
      connectedClass (cellSchur F) F' → ¬ IsRowDiagram ψ.ω.E ∧ ¬ IsColumnDiagram ψ.ω.E :=
    fun hp hc hcl => ⟨fun h => c.noLine _ hcl ⟨_, hp, hc, Or.inl h⟩,
      fun h => c.noLine _ hcl ⟨_, hp, hc, Or.inr h⟩⟩
  obtain ⟨hnl1, hnl2⟩ := nl hχ.1 hχ.2.1 hclF
  obtain ⟨hnu1, hnu2⟩ := nl hχ'.1 hχ'.2.1 hclH
  have hωl := hχ'.1.2.2.2
  obtain ⟨ωB, hωBl, hωBE, hωBp, hωBw, hωBc⟩ := hReg
  have hVc2 : 2 ≤ V.card := by omega
  set G := χ'.ω.compose V with hG
  have hGc : IsConnectedSkew G := hωl.isConnectedSkew_compose hV
  have hEG : χ'.ω.E.card ≤ G.card := card_le_compose hV.2.1
  let χB : Chart := ⟨D₁, ωB⟩
  have hBp : χB.IsProperLegal := ⟨hD₁, hD₁2, by
    change 2 ≤ ωB.E.card; rw [hωBE]; exact le_trans hχ'.1.2.2.1 hEG, hωBl⟩
  have hBch : χB.IsChartOf H := by
    obtain ⟨s, hs⟩ := hχ'.2.1
    obtain ⟨v, hv⟩ := hfac
    have hXne : ((emptyMarkH V).compose D₁).Nonempty :=
      (emptyMarkH_isLegal hV |>.isConnectedSkew_compose hD₁).2.1
    refine ⟨s + χ'.ω.outerShift v, ?_⟩
    rw [hs]
    change SkewGluing.translate s (χ'.ω.compose χ'.D) =
      SkewGluing.translate (s + χ'.ω.outerShift v) (ωB.compose D₁)
    rw [hv, compose_translate_outer v hXne, hωBc, ← SkewGluing.translate_translate]
  have hGn : G.card < n := by
    have := hBp.inner_card_lt_of_chartOf hBch
    change ωB.E.card < H.card at this
    rw [hωBE, hHn] at this; exact this
  have hrib : (D₁.filter fun x => x + eCell ∈ D₁) = ∅ := hD₁r
  have hperB : χB.period = ((A : ℕ) : ℤ) * χ.period := by
    change ωB.period = _
    have h1 : ωB.period = (B : ℤ) * χ'.ω.period := by exact_mod_cast hωBp
    rw [h1]; exact hper
  obtain ⟨J₀, hJc, hJspan, hsE⟩ := hAR n c.jlower H F χB χ
    (fun G hG => c.noLine G (by rw [c.schur]; exact hG)) c.schur.symm hHn hBp hBch hrib hχ A hA
    hperB
  have hJ2 : 2 ≤ J₀.card := by
    have : 2 ≤ span J₀ := by rw [hJspan]; exact hA.trans (Nat.le_add_right _ _)
    exact this.trans Finset.card_image_le
  have hmin1 : Chart.IsSourceMinimal ⟨V, χ'.ω⟩ G := hOIM χ' H hχ' hnu1 hnu2 V hV hVc2
  have hmin2 := hOIM χ F hχ hnl1 hnl2 J₀ hJc hJ2
  set G₂ := χ.ω.compose J₀ with hG₂
  have hG₂c : IsConnectedSkew G₂ := hχ.1.2.2.2.isConnectedSkew_compose hJc
  have hsG : cellSchur G = cellSchur G₂ := by
    have : cellSchur ωB.E = cellSchur G₂ := hsE
    rwa [hωBE] at this
  have hcl : connectedClass (cellSchur G) G := ⟨hGc, rfl⟩
  have hcl2 : connectedClass (cellSchur G) G₂ := ⟨hG₂c, hsG.symm⟩
  have hroot1 : HasProperChart G := ⟨⟨V, χ'.ω⟩, hmin1.1, 0, translate_zero.symm⟩
  have hroot2 : HasProperChart G₂ := ⟨⟨J₀, χ.ω⟩, hmin2.1, 0, translate_zero.symm⟩
  obtain ⟨-, -, hRI⟩ := c.jlower _ G hcl hGn
  have hkey := hRI G G₂ hcl hcl2 hroot1 hroot2 _ _ hmin1 hmin2
  have := key_period_eq hkey
  have h3 : χ'.ω.period = χ.ω.period := this
  have h4 := c.larger
  change χ'.ω.period < χ.ω.period at h4
  omega

/-- The multipliers of two nondividing periods `A g`, `B g` are at least two. -/
theorem two_le_mult {a b g A B : ℕ} (hA : a = A * g) (hB : b = B * g) (ha : 0 < a) (hb : 0 < b)
    (h1 : ¬ a ∣ b) (h2 : ¬ b ∣ a) : 2 ≤ A ∧ 2 ≤ B := by
  constructor
  · by_contra h
    have : A = 0 ∨ A = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · exact h1 ⟨B, by rw [hA, hB]; ring⟩
  · by_contra h
    have : B = 0 ∨ B = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · exact h2 ⟨A, by rw [hA, hB]; ring⟩

/-- **`CounterpartRibbonLineTwo`**: with two coincident marks, an ordinary counterpart whose outer
is a ribbon has a line outer.  The line split `D₁ ∘_∅ V_B` that the mark-pair argument leaves is
excluded by regrouping through the mark, aligned reconstruction and lower key invariance. -/
theorem counterpartRibbonLineTwo_of (hRC : RibbonClassification) (hAR : AlignedReconstruction) :
    CounterpartRibbonLineTwo := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hk hk' _
  obtain ⟨h1, h2⟩ := c.not_dvd_both hnd
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  have hS : TwoSeamStepClass := twoSeamStepClass_of twoSeamStepDistinct
  have hp0 : 0 < χ.period := c.minF.1.2.2.2.period_pos
  have hq0 : 0 < χ'.period := c.minH.1.2.2.2.period_pos
  have hlt := c.larger
  refine ⟨fun _ _ _ hI => ?_, fun _ _ _ hI => ?_⟩
  · obtain ⟨A', B', g', hA, hB, hcop, hg, hl⟩ := twoSide_split hRC topSeamForm hS c
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) c.minH c.minF hHn c.schur.symm hk' hk hI h2 h1
    rcases hl with hl | hsplit
    · exact hl
    · exfalso
      have hAn : χ'.period.toNat = A' * g' := by
        have : (χ'.period.toNat : ℤ) = ((A' * g' : ℕ) : ℤ) := by
          rw [← hA]; exact Int.toNat_of_nonneg hq0.le
        exact_mod_cast this
      have hBn : χ.period.toNat = B' * g' := by
        have : (χ.period.toNat : ℤ) = ((B' * g' : ℕ) : ℤ) := by
          rw [← hB]; exact Int.toNat_of_nonneg hp0.le
        exact_mod_cast this
      obtain ⟨hA2, hB2⟩ := two_le_mult hAn hBn (by omega) (by omega)
        (fun h => h2 (by rw [← Int.natCast_dvd_natCast] at h
                         rwa [Int.toNat_of_nonneg hq0.le, Int.toNat_of_nonneg hp0.le] at h))
        (fun h => h1 (by rw [← Int.natCast_dvd_natCast] at h
                         rwa [Int.toNat_of_nonneg hq0.le, Int.toNat_of_nonneg hp0.le] at h))
      have hper : (B' : ℤ) * χ'.period = A' * χ.period := by
        rw [hA, hB]; push_cast; ring
      have hord : ¬ χ'.ω.case.IsMixed := not_mixed_of_coincident c.minH.1 hk'
      have hReg := regroupAt_of_ord regroupOrd c.minH.1.2.2.2 (W_nonempty_of_coincident hk') hord
      rcases lineSplit_normal hsplit with ⟨D₁, v, hD₁, hI₁, hc₁, hv⟩ | ⟨D₁, v, hD₁, hI₁, hc₁, hv⟩
      · have hV : IsConnectedSkew (rowCells 0 (B' : ℤ)) := isConnectedSkew_rowCells (by omega)
        have hVl : IsLine (rowCells 0 (B' : ℤ)) := Or.inl ⟨0, fun x hx => (mem_rowCells.mp
          (show (x.1, x.2) ∈ rowCells 0 (B' : ℤ) from hx)).1⟩
        have hVB : (rowCells 0 (B' : ℤ)).card = B' := by
          have := card_rowCells B'; simpa using this
        exact nonline_outer_exit_swap hAR outerIndependentMinimality c ⟨v, hv⟩ hD₁ hc₁ hI₁ hV hVl
          hVB hB2 hA2 hper (hReg D₁ _ B' hD₁ hV hVl hVB hB2)
      · have hV0 : IsConnectedSkew (rowCells 0 (B' : ℤ)) := isConnectedSkew_rowCells (by omega)
        have hV : IsConnectedSkew (antitranspose (rowCells 0 (B' : ℤ))) :=
          isConnectedSkew_antitranspose hV0
        have hVl : IsLine (antitranspose (rowCells 0 (B' : ℤ))) :=
          isLine_antitranspose (Or.inl ⟨0, fun x hx => (mem_rowCells.mp
            (show (x.1, x.2) ∈ rowCells 0 (B' : ℤ) from hx)).1⟩)
        have hVB : (antitranspose (rowCells 0 (B' : ℤ))).card = B' := by
          rw [card_antitranspose]; have := card_rowCells B'; simpa using this
        exact nonline_outer_exit_swap hAR outerIndependentMinimality c ⟨v, hv⟩ hD₁ hc₁ hI₁ hV hVl
          hVB hB2 hA2 hper (hReg D₁ _ B' hD₁ hV hVl hVB hB2)
  · obtain ⟨A', B', g', hA, hB, hcop, hg, hl⟩ := twoSide_split hRC topSeamForm hS c
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) c.minF c.minH c.area c.schur hk hk' hI h1 h2
    rcases hl with hl | hsplit
    · exact hl
    · exfalso
      have hAn : χ.period.toNat = A' * g' := by
        have : (χ.period.toNat : ℤ) = ((A' * g' : ℕ) : ℤ) := by
          rw [← hA]; exact Int.toNat_of_nonneg hp0.le
        exact_mod_cast this
      have hBn : χ'.period.toNat = B' * g' := by
        have : (χ'.period.toNat : ℤ) = ((B' * g' : ℕ) : ℤ) := by
          rw [← hB]; exact Int.toNat_of_nonneg hq0.le
        exact_mod_cast this
      obtain ⟨hA2, hB2⟩ := two_le_mult hAn hBn (by omega) (by omega)
        (fun h => h1 (by rw [← Int.natCast_dvd_natCast] at h
                         rwa [Int.toNat_of_nonneg hp0.le, Int.toNat_of_nonneg hq0.le] at h))
        (fun h => h2 (by rw [← Int.natCast_dvd_natCast] at h
                         rwa [Int.toNat_of_nonneg hp0.le, Int.toNat_of_nonneg hq0.le] at h))
      have hper : (B' : ℤ) * χ.period = A' * χ'.period := by
        rw [hA, hB]; push_cast; ring
      have hord : ¬ χ.ω.case.IsMixed := not_mixed_of_coincident c.minF.1 hk
      have hReg := regroupAt_of_ord regroupOrd c.minF.1.2.2.2 (W_nonempty_of_coincident hk) hord
      exact exit_of_decomp hAR outerIndependentMinimality c hReg hB2 hA2 hper
        (lineSplit_normal hsplit)

end SkewRibbonPeriod
