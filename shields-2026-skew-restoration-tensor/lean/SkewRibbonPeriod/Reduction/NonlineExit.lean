-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/NonlineExit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/NonlineExit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/NonlineExit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Defs

/-!
# Regrouping and the nonline outer exit

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`, `cor:nonline-outer-exit`).

`RegroupStatement` is `lem:regroup`: for a legal mark `ω`, a connected `D₁` and a `B`-cell line
`V_B`, the composite `ω ∘ (D₁ ∘_∅ V_B)` equals `D₁ ∘_{ω_B} (V_B ∘_ω E)` for a legal mark `ω_B` on
`G = V_B ∘_ω E` of period `B p` and the width of `ω`.  `key_period_eq` says equal keys have equal
periods.  `nonline_outer_exit` is `cor:nonline-outer-exit` from `lem:regroup`,
`prop:aligned-reconstruction` applied to the regrouped chart (which need not be source-minimal),
`lem:oim` and the lower rooted-key invariance; the factorization `D = D₁ ∘_∅ V_B` of
`prop:line-entry`(iii) is a hypothesis of the theorem.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The period of a key. -/
noncomputable def keyPeriod : Key → ℤ :=
  Quot.lift (fun a : MarkedInner × Lambda => a.1.period) (by
    intro a b h
    cases h with
    | translate t ω Q => exact (period_translate t ω).symm
    | rotate ω Q => rfl
    | gauge Q hE ha hb hv hla hlb =>
      change content _ = content _
      rw [hv, content_add]
      have : content eCell = 0 := by simp [content, eCell]
      rw [this]; ring)

theorem key_period_eq {χ χ' : Chart} (h : χ.key = χ'.key) : χ.period = χ'.period := by
  have := congrArg keyPeriod h
  exact this

/-- The conclusion of `lem:regroup` for one mark, one pair `(D₁, V)`. -/
def RegroupInst (ω : MarkedInner) (D₁ V : Diagram) (B : ℕ) : Prop :=
  ∃ ωB : MarkedInner, ωB.IsLegal ∧ ωB.E = ω.compose V ∧ ωB.period = B * ω.period ∧
    ωB.width = ω.width ∧ ω.compose ((emptyMarkH V).compose D₁) = ωB.compose D₁

/-- **`lem:regroup`** (statement).  For a legal mark `ω`, a connected outer `D₁` and a connected
`V` with `|V| = B ≥ 2` that is a row or a column, there is a legal mark `ω_B` with inner
`ω ∘ V`, period `B · period ω` and the width of `ω`, such that
`ω ∘ (D₁ ∘_∅ V) = ω_B ∘ D₁`. -/
def RegroupStatement : Prop :=
  ∀ (ω : MarkedInner) (D₁ V : Diagram) (B : ℕ), ω.IsLegal → IsConnectedSkew D₁ →
    IsConnectedSkew V → IsLine V → V.card = B → 2 ≤ B → RegroupInst ω D₁ V B

theorem connected_of_isChartOf {χ : Chart} {F : Diagram} (h : χ.IsProperLegal)
    (hF : χ.IsChartOf F) : IsConnectedSkew F := by
  obtain ⟨t, rfl⟩ := hF
  exact isConnectedSkew_translate _ (h.2.2.2.isConnectedSkew_compose h.1)

/-- **`cor:nonline-outer-exit`.**  Let the original source-minimal comparison have the outer
`D = D₁ ∘_∅ V_B` of `prop:line-entry`(iii) (`D₁` a proper ribbon, `V_B` a `B`-cell line) and
periods with `B p = A q`, `A ≥ 2`.  Then it cannot occur. -/
theorem nonline_outer_exit (hAR : AlignedReconstruction) (hOIM : OuterIndependentMinimality)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {D₁ V : Diagram} {B A : ℕ}
    (hfac : ∃ v : ℤ × ℤ, χ.D = translate v ((emptyMarkH V).compose D₁)) (hD₁ : IsConnectedSkew D₁) (hD₁2 : 2 ≤ D₁.card)
    (hD₁r : interior D₁ = ∅) (hV : IsConnectedSkew V) (hVl : IsLine V) (hVB : V.card = B)
    (hB : 2 ≤ B) (hA : 2 ≤ A) (hper : (B : ℤ) * χ.period = A * χ'.period)
    (hReg : RegroupInst χ.ω D₁ V B) : False := by
  have hχ := c.minF
  have hχ' := c.minH
  have hFc := connected_of_isChartOf hχ.1 hχ.2.1
  have hHc := connected_of_isChartOf hχ'.1 hχ'.2.1
  have hclF : connectedClass (cellSchur F) F := ⟨hFc, rfl⟩
  have hclH : connectedClass (cellSchur F) H := ⟨hHc, c.schur.symm⟩
  have nl : ∀ {F' : Diagram} {ψ : Chart}, ψ.IsProperLegal → ψ.IsChartOf F' →
      connectedClass (cellSchur F) F' → ¬ IsRowDiagram ψ.ω.E ∧ ¬ IsColumnDiagram ψ.ω.E :=
    fun hp hc hcl => ⟨fun h => c.noLine _ hcl ⟨_, hp, hc, Or.inl h⟩,
      fun h => c.noLine _ hcl ⟨_, hp, hc, Or.inr h⟩⟩
  obtain ⟨hnl1, hnl2⟩ := nl hχ.1 hχ.2.1 hclF
  obtain ⟨hnu1, hnu2⟩ := nl hχ'.1 hχ'.2.1 hclH
  have hωl := hχ.1.2.2.2
  obtain ⟨ωB, hωBl, hωBE, hωBp, hωBw, hωBc⟩ := hReg
  have hVc2 : 2 ≤ V.card := by omega
  set G := χ.ω.compose V with hG
  have hGc : IsConnectedSkew G := hωl.isConnectedSkew_compose hV
  have hEG : χ.ω.E.card ≤ G.card := card_le_compose hV.2.1
  let χB : Chart := ⟨D₁, ωB⟩
  have hBp : χB.IsProperLegal := ⟨hD₁, hD₁2, by
    change 2 ≤ ωB.E.card; rw [hωBE]; exact le_trans hχ.1.2.2.1 hEG, hωBl⟩
  have hBch : χB.IsChartOf F := by
    obtain ⟨s, hs⟩ := hχ.2.1
    obtain ⟨v, hv⟩ := hfac
    have hXne : ((emptyMarkH V).compose D₁).Nonempty :=
      (emptyMarkH_isLegal hV |>.isConnectedSkew_compose hD₁).2.1
    refine ⟨s + χ.ω.outerShift v, ?_⟩
    rw [hs]
    change SkewGluing.translate s (χ.ω.compose χ.D) =
      SkewGluing.translate (s + χ.ω.outerShift v) (ωB.compose D₁)
    rw [hv, compose_translate_outer v hXne, hωBc, ← SkewGluing.translate_translate]
  have hGn : G.card < n := by
    have := hBp.inner_card_lt_of_chartOf hBch
    change ωB.E.card < F.card at this
    rw [hωBE, c.area] at this; exact this
  have hrib : (D₁.filter fun x => x + eCell ∈ D₁) = ∅ := hD₁r
  have hperB : χB.period = ((A : ℕ) : ℤ) * χ'.period := by
    change ωB.period = _
    have h1 : ωB.period = (B : ℤ) * χ.ω.period := by exact_mod_cast hωBp
    rw [h1]; exact hper
  obtain ⟨J₀, hJc, hJspan, hsE⟩ := hAR n c.jlower F H χB χ' c.noLine c.schur c.area hBp hBch
    hrib hχ' A hA hperB
  have hJ2 : 2 ≤ J₀.card := by
    have : 2 ≤ span J₀ := by rw [hJspan]; exact hA.trans (Nat.le_add_right _ _)
    exact this.trans Finset.card_image_le
  have hmin1 : Chart.IsSourceMinimal ⟨V, χ.ω⟩ G := hOIM χ F hχ hnl1 hnl2 V hV hVc2
  have hmin2 := hOIM χ' H hχ' hnu1 hnu2 J₀ hJc hJ2
  set G₂ := χ'.ω.compose J₀ with hG₂
  have hG₂c : IsConnectedSkew G₂ := hχ'.1.2.2.2.isConnectedSkew_compose hJc
  have hsG : cellSchur G = cellSchur G₂ := by
    have : cellSchur ωB.E = cellSchur G₂ := hsE
    rwa [hωBE] at this
  have hcl : connectedClass (cellSchur G) G := ⟨hGc, rfl⟩
  have hcl2 : connectedClass (cellSchur G) G₂ := ⟨hG₂c, hsG.symm⟩
  have hroot1 : HasProperChart G := ⟨⟨V, χ.ω⟩, hmin1.1, 0, translate_zero.symm⟩
  have hroot2 : HasProperChart G₂ := ⟨⟨J₀, χ'.ω⟩, hmin2.1, 0, translate_zero.symm⟩
  obtain ⟨-, -, hRI⟩ := c.jlower _ G hcl hGn
  have hkey := hRI G G₂ hcl hcl2 hroot1 hroot2 _ _ hmin1 hmin2
  have := key_period_eq hkey
  have h3 : χ.ω.period = χ'.ω.period := this
  have h4 := c.larger
  change χ'.ω.period < χ.ω.period at h4
  omega

end SkewRibbonPeriod
