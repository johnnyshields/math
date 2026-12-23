-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointFrame.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointFrame.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointFrame.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointProducer
import SkewRibbonRecognition.Boundary.ZeroPortMixed
import SkewRibbonRecognition.Boundary.ZeroPort
import SkewRibbonRecognition.Boundary.SignedCap

/-!
# The original `00`-seam frame of the lower-FULL chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`): "Return to the original `00`-seam frame.  At
positive width, type (b) would have its native row value one at the seam phase `a`, contrary to
`X_S(N) = 0`.  In type (a), the seam at `δ` forces `τ = 0`, and the seam at `N` forces `σ = a`."

Let `χ` be the lower-FULL chart of `S`, of period `g ∣ δ`, width `a` and outer span `m`, so
`N_S = H = m g + a` and `N ≡ a (mod g)`.  The closed row word of `S` is `g`-periodic away from its
row phase and is one at `H`; the seam `X_S(N) = 0` puts the row phase at `a`.  This excludes
type (b), whose row phase is `t < a`, and gives `σ = a` in type (a) (`endpointFrameOf`).

The seam at `δ` is a seam of `T`, read through the chart of `T` in the fiber of `χ`.  When that
chart carries the same mark, the closed column word of `T` is periodic at residue zero away from
`τ`, so `Y_T(δ) = Y_T(0) = 1` unless `τ = 0`.  When it carries the rotated mark, `T*` is a chart
through the same mark, and at `τ ≠ 0` its column word makes `X_T(a + δ) = X_T(H) = 1`; the shared
comparison `X_S(a) = X_T(a + δ)` contradicts the low cap `X_S(a) = 0` of the row phase `a`.

**Differs from the paper's route.**  The paper first makes the mark of `T` carried; here the rotated
mark is excluded at `τ ≠ 0` directly by the shared comparison.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints

/-- The words of the strict child `T` agree with those of `J` shifted by `δ`, and both vanish at the
seam `δ`; `T` is connected of span `N + δ`. -/
theorem childT_words (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) :
    IsConnectedSkew (childT L) ∧ (span (childT L) : ℤ) = L.δ + span L.μ.E ∧
      (∀ x : ℤ, 0 < x → x < (span L.μ.E : ℤ) →
        wordA (childT L) (x + L.δ) = wordA L.μ.E x ∧ wordB (childT L) (x + L.δ) = wordB L.μ.E x) ∧
      wordA (childT L) L.δ = 0 ∧ wordB (childT L) L.δ = 0 := by
  obtain ⟨⟨hBc, -, hBs, -, -, hTc, -⟩, -⟩ := hph hy
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hw, -, hseam⟩ := endpointSplice_words L hJ hBc hBs
  set N : ℤ := (span L.μ.E : ℤ) with hN
  have hJrow : (betaDiagramOf (cellProfile L.μ.E).2).row 0 = N := xi_zero_cellProfile hJ
  have hBrow : (betaDiagramOf (cellProfile (capB L)).2).row 0 = L.δ := by
    rw [← hBs]; exact xi_zero_cellProfile hBc
  have hrowT : (spliceT L).row 0 = N + L.δ := by
    unfold spliceT profileSplice spliceOfProfiles
    rw [splice_row_zero, hJrow, hBrow]
  obtain ⟨-, hδ0, -, -⟩ := hy.shiftNat_eq
  have hN0 : 0 < N := by have := hJ.2.1; have := span_pos hJ; omega
  refine ⟨betaCells_connected _ (spliceT_norm L) hTc, ?_, fun x h0 h1 => ?_, ?_, ?_⟩
  · unfold childT; rw [span_betaCells _ (spliceT_norm L) hTc, hrowT]; ring
  · have e := (hw x h0 h1).2
    rw [betaWord_cellProfile hJ h0 h1] at e
    unfold childT
    rw [wordA_betaCells _ (spliceT_norm L) hTc (by omega) (by rw [hrowT]; omega),
      wordB_betaCells _ (spliceT_norm L) hTc (by omega) (by rw [hrowT]; omega), e]
    exact ⟨rfl, rfl⟩
  · unfold childT
    rw [wordA_betaCells _ (spliceT_norm L) hTc (by omega) (by rw [hrowT]; omega), hseam]
  · unfold childT
    rw [wordB_betaCells _ (spliceT_norm L) hTc (by omega) (by rw [hrowT]; omega), hseam]

/-- **`ge:endpoint-splice`, the original `00`-seam frame.** -/
theorem endpointFrameOf (L : LandingData) (n : ℕ) : EndpointFrameOf L n := by
  intro χ ctx _ hmix hdvd
  obtain ⟨hy, hph, -, -, hχ, hT⟩ := ctx
  obtain ⟨hSc, hspS, hSJ, -, hB_N⟩ := childS_words L n hy hph
  obtain ⟨hTc, hspT, hTJ, hA_δ, -⟩ := childT_words L n hy hph
  obtain ⟨-, hδ0, -, -⟩ := hy.shiftNat_eq
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  set N : ℕ := span L.μ.E with hNdef
  have hN0 : 0 < N := by have := span_pos hJ; omega
  have hδN : L.δ < (N : ℤ) := by
    obtain ⟨-, -, hδv, hvr⟩ := hy.shiftNat_eq
    have := span_E_nat (⟨L.legal, hy.nonempty⟩ : L.μ.IsLegalNonempty)
    have := L.legal.period_toNat_cast
    omega
  set δN : ℕ := L.δ.toNat with hδN
  have hδc : (δN : ℤ) = L.δ := Int.toNat_of_nonneg hδ0.le
  have hδpos : 0 < δN := by omega
  set g : ℕ := χ.ω.period.toNat with hgdef
  have hgc : ((g : ℕ) : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
  have hgδ : g ∣ δN := by
    have : ((g : ℕ) : ℤ) ∣ ((δN : ℕ) : ℤ) := by rw [hgc, hδc]; exact hdvd
    exact_mod_cast this
  obtain ⟨hspanS, pX, pY, hrel, hX, hY⟩ := chart_bridge_ordinary hχ.1 hmix hχ.2.1
  set m : ℕ := span χ.D with hm
  set a : ℕ := χ.ω.width with ha
  set H : ℕ := span (childS L) with hH
  have hHN : H = δN + N := by have := hspS; omega
  have hHT : span (childT L) = H := by have := hspT; omega
  have hg0 : 0 < g := by have := hχ.1.2.2.2.period_pos; omega
  have hag : a < g := by
    by_cases hW : χ.ω.W = ∅
    · rw [ha, MarkedInner.width_eq_zero_of_eq_empty hW]; exact hg0
    · have := (show χ.ω.IsLegalNonempty from
        ⟨hχ.1.2.2.2, Finset.nonempty_iff_ne_empty.mpr hW⟩).width_lt_period
      have h2 : ((a : ℕ) : ℤ) < (g : ℤ) := by rw [hgc]; exact this
      omega
  have hgδle : g ≤ δN := Nat.le_of_dvd hδpos hgδ
  have hδmod : δN % g = 0 := Nat.mod_eq_zero_of_dvd hgδ
  have hHmod : H % g = a := by rw [hspanS, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hag]
  have hNmod : N % g = a := by
    rw [← hHmod, hHN, Nat.add_mod, hδmod, zero_add, Nat.mod_mod]
  have hNH : N < H := by omega
  -- the row phase is `a`
  have hpX : pX = a := by
    by_contra hne
    have e := hX.word.native_eq (x := N) (y := H) (by omega) (by omega) (by rw [hNmod, hHmod])
      (by rw [hNmod]; exact fun h => hne h.symm)
    rw [closedX_interior hN0 hNH, closedX_span (by omega)] at e
    have hb : wordB (childS L) (N : ℤ) = 0 := hB_N
    rw [hb] at e; exact absurd e (by norm_num)
  by_cases hW : χ.ω.W = ∅
  · exact Or.inr hW
  left
  have hWn : χ.ω.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
  rcases hrel with ⟨hW', -, -⟩ | ⟨s, t, hpst, hca, hcb⟩
  · exact absurd hW' hW
  obtain ⟨hs1, hs2, ht0, ht2, -, -⟩ := id hpst
  have hwz : χ.ω.widthZ = (a : ℤ) := rfl
  have hcase : χ.ω.case = .a := by
    cases hc : χ.ω.case with
    | a => rfl
    | b => have := (hcb hc).1; omega
    | c => exact absurd (by rw [hc]; exact Or.inl rfl) hmix
    | d => exact absurd (by rw [hc]; exact Or.inr rfl) hmix
  obtain ⟨hsX, -⟩ := hca hcase
  have hsa : s = a := by omega
  subst hsa
  refine ⟨hcase, hWn, ?_⟩
  suffices ht : t = 0 by rw [← ht]; exact hpst
  by_contra htne
  obtain ⟨F', ⟨A', hA', hA'2, -, hF'⟩, u, hu⟩ := hT
  have hKl : χ.ω.IsLegal := hχ.1.2.2.2
  rcases hF' with rfl | rfl
  · -- the same mark: the seam `Y_T(δ) = 0`
    have hχT : (Chart.mk A' χ.ω).IsProperLegal := ⟨hA', hA'2, hχ.1.2.2.1, hKl⟩
    obtain ⟨hspT', pX', pY', hrel', -, hY'⟩ :=
      chart_bridge_ordinary hχT hmix (F := childT L) ⟨u, hu⟩
    have hpY' : (pY' : ℤ) = t := by
      rcases hrel' with ⟨hW', -, -⟩ | ⟨s', t', hpst', hca', -⟩
      · exact absurd hW' hW
      obtain ⟨-, rfl⟩ := isPhases_unique hpst hpst'
      exact (hca' hcase).2
    have e := hY'.word.native_eq (x := δN) (y := 0) (by rw [← hspT']; omega) (by omega)
      (by rw [hδmod, Nat.zero_mod]) (by rw [hδmod]; omega)
    rw [closedY_interior hδpos (by omega), closedY_zero] at e
    have hA : wordA (childT L) (δN : ℤ) = 0 := by rw [hδc]; exact hA_δ
    rw [hA] at e; exact absurd e (by norm_num)
  · -- the rotated mark: the shared comparison at the row phase `a`
    have hχT : (Chart.mk A' χ.ω.rotate).IsProperLegal :=
      ⟨hA', hA'2, (by change 2 ≤ (SkewGluing.rotate χ.ω.E).card; rw [Chart.card_rotate]
                      exact hχ.1.2.2.1), MarkedInner.isLegal_rotate hKl⟩
    have hχR : (Chart.mk A' χ.ω.rotate).rotate.IsProperLegal := hχT.rotate
    have hRchart : (Chart.mk A' χ.ω.rotate).rotate.IsChartOf (SkewGluing.rotate (childT L)) := by
      refine ⟨-u, ?_⟩
      rw [hu, rotate_translate_eq, SkewGluing.Chart.parent_rotate hχT]; rfl
    have hRω : (Chart.mk A' χ.ω.rotate).rotate.ω = χ.ω := MarkedInner.rotate_rotate χ.ω
    have hmixR : ¬ (Chart.mk A' χ.ω.rotate).rotate.ω.case.IsMixed := by rw [hRω]; exact hmix
    obtain ⟨hspR, pX', pY', hrel', -, hY'⟩ := chart_bridge_ordinary hχR hmixR hRchart
    rw [hRω] at hrel' hY' hspR
    have hpY' : (pY' : ℤ) = t := by
      rcases hrel' with ⟨hW', -, -⟩ | ⟨s', t', hpst', hca', -⟩
      · exact absurd hW' hW
      obtain ⟨-, rfl⟩ := isPhases_unique hpst hpst'
      exact (hca' hcase).2
    have hRsp : span (SkewGluing.rotate (childT L)) = H := by rw [span_rotate, hHT]
    rw [hRsp] at hspR
    have hpos : 0 < span (childT L) := by omega
    -- `X_T(a + δ) = Y_{T*}(H - a - δ) = Y_{T*}(0) = 1`
    have hres : (N - a) % g = 0 := Nat.sub_mod_eq_zero_of_mod_eq (by rw [hNmod, Nat.mod_eq_of_lt hag])
    have e := hY'.word.native_eq (x := N - a) (y := 0) (by omega) (by omega)
      (by rw [hres, Nat.zero_mod]) (by rw [hres]; omega)
    simp only [closedY_zero] at e
    have hcx : closedX (childT L) (a + δN) = 1 := by
      have h1 := closedX_rotate (P := SkewGluing.rotate (childT L))
        (isConnectedSkew_rotate hTc) (by rw [span_rotate]; exact hpos) (y := a + δN)
        (by rw [span_rotate]; omega)
      rw [SkewGluing.rotate_rotate, span_rotate, hHT, show H - (a + δN) = N - a by omega] at h1
      rw [h1]; linarith
    have hs1' : 0 < a := by omega
    have haN : a < N := by omega
    have hshared := (hTJ (a : ℤ) (by omega) (by omega)).2
    have hSa := (hSJ (a : ℤ) (by omega) (by omega)).2
    rw [closedX_interior (by omega) (by omega), show ((a + δN : ℕ) : ℤ) = (a : ℤ) + L.δ by
      push_cast; rw [hδc]] at hcx
    have hlow := hX.low
    rw [hpX, closedX_interior hs1' (by omega)] at hlow
    linarith

end SkewRibbonRecognition
