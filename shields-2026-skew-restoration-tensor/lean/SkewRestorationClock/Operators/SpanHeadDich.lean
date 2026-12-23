/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadDich.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHeadSource
import SkewRestorationClock.Operators.PoleForeignRegular

/-!
# `lem:span-head` when the two mate heads have different colors

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the two readings of a spanning mate head either carry associate
Schur functions (the same monic `χ_C`, two occurrences) or not.  Associate Schur functions have the
same terminal Schur complement (`chi_eq_of_associated`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem schur_div_pderiv_of_associated (k : ℕ+) {s s' : Lambda} (hass : Associated s s') :
    algebraMap Lambda LambdaField s / algebraMap Lambda LambdaField (MvPolynomial.pderiv k s) =
      algebraMap Lambda LambdaField s' / algebraMap Lambda LambdaField (MvPolynomial.pderiv k s') := by
  obtain ⟨u, hu⟩ := hass
  obtain ⟨r, hr, hur⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp u.isUnit
  have hr0 : r ≠ 0 := hr.ne_zero
  have key : ∀ q : Lambda, MvPolynomial.pderiv k (MvPolynomial.C r * q) =
      MvPolynomial.C r * MvPolynomial.pderiv k q := fun q => by
    rw [Derivation.leibniz, MvPolynomial.pderiv_C]
    simp [smul_eq_mul]
  have hu' : s' = MvPolynomial.C r * s := by rw [← hu, hur, mul_comm]
  rw [hu', key]
  simp only [map_mul]
  have hC : (algebraMap Lambda LambdaField) (MvPolynomial.C r) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)]
    intro h
    exact hr0 (by simpa using (MvPolynomial.C_injective _ _ (by simpa using h : MvPolynomial.C r =
      (MvPolynomial.C 0 : Lambda))))
  rw [mul_div_mul_left _ _ hC]

/-- Associate Schur functions of span `w` have the same terminal Schur complement `s / ∂_{h_w} s`. -/
theorem chi_eq_of_associated {n n' : ℕ} (P : Profile n) (P' : Profile n') {w : ℕ}
    (hs : Prof.span P = w) (hs' : Prof.span P' = w) (hw0 : 0 < w)
    (hass : Associated P.schur P'.schur) :
    coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
      coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries) := by
  rw [chi_value_window P hs hw0, chi_value_window P' hs' hw0]
  exact schur_div_pderiv_of_associated ⟨w, hw0⟩ hass

/-- The corner pair at the pole of `χ_P`: one corner is `χ_P⁻¹`, the other the inverse of a
terminal Schur complement that is regular at the pole. -/
theorem pole_corner_pair {x y a b : LambdaField} (ι : LambdaField →+* LaurentSeries KK)
    (hx : ι x = HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK))
    (hy : Regular ((ι y)⁻¹)) (h : (a = x⁻¹ ∧ b = y⁻¹) ∨ (a = y⁻¹ ∧ b = x⁻¹)) :
    ∃ φ : PowerSeries KK, ι (a + b) = ofPowerSeries ℤ KK φ +
      HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C (1 : KK)) := by
  have h1 : ofPowerSeries ℤ KK (1 : PowerSeries KK) = 1 := map_one _
  have h2 : (HahnSeries.single (1 : ℤ) (1 : KK))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : KK) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single]
    simp
  have hx' : ι x⁻¹ = HahnSeries.single (-1 : ℤ) (1 : KK) *
      ofPowerSeries ℤ KK (PowerSeries.C (1 : KK)) := by
    rw [map_inv₀, hx, h1, mul_one, h2]
    simp
  obtain ⟨φ, hφ⟩ := hy
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨φ, by rw [map_add, hx', map_inv₀, hφ]; ring⟩
  · exact ⟨φ, by rw [map_add, hx', map_inv₀, hφ]⟩

/-- `source_residue` with a regular part allowed in the corner. -/
theorem source_residue_reg {r : ℕ} (PF : Profile (r + 1)) {a a' w : ℕ} (hw0 : 0 < w)
    (ha : a + (w + 1) + a' = Prof.span PF + 1) {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF) (hlF : Fin.last (Prof.span PF) ∉ IF)
    (cF : IsCut (Prof.properPaddedInverse PF) a)
    (cF' : IsCut (Prof.properPaddedInverse PF) (a + (w + 1)))
    (c0 : IsCut (Prof.properPaddedInverse PF) (w + 1))
    (cFa : IsCut (antiT (Prof.properPaddedInverse PF)) a)
    (cFa' : IsCut (antiT (Prof.properPaddedInverse PF)) (a + (w + 1)))
    (c0a : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1))
    (hIp : Incl w a (by omega) (by omega) CF IF) (hIp' : Incl w a' (by omega) (by omega) CF IF)
    (hIm : Incl w a (by omega) (by omega) (IF.map Fin.revPerm.toEmbedding)
      (CF.map Fin.revPerm.toEmbedding))
    (hIm' : Incl w a' (by omega) (by omega) (IF.map Fin.revPerm.toEmbedding)
      (CF.map Fin.revPerm.toEmbedding))
    (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) (k : KK)
    (hcorner : ∃ φ : PowerSeries KK,
      ι (blk (Prof.properPaddedInverse PF) a a (w + 1) 0 (Fin.last w) +
        blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1) 0 (Fin.last w)) =
      ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) *
        ofPowerSeries ℤ KK (PowerSeries.C k)) :
    SourceResidue PF a w k ι := by
  obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlF
  exact source_residue_of_corner hw0 ha hF hF' h0F h0F' cF cF' c0 cFa cFa' c0a ι c hι
    hIp.1 hIp.2 hIp'.1 hIp'.2 hIm.1 hIm.2 hIm'.1 hIm'.2 k hcorner

/-- **`lem:span-head`** on a chart with the plus head of the mate spanning: the dichotomy of the two
colors.  When the other reading omits column `0`, or spans in an associate color, this is
`lem_span_head_main_src`; when it spans in a color that is not associate, the minus head is regular
at the pole of the plus head and conversely, and both support inclusions hold.  The named inputs
are the source inclusions `hsrcIncl`. -/
theorem lem_span_head_main_src_dich {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH ∧ Fin.last w ∈ winSel (t * p) w hw IH ∧
        NoStart (winSel (t * p) w hw CH) (winSel (t * p) w hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' →
      Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH →
        ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ CH) ∧
      ((0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS ht
  have e : t * p + χ.ω.width + 1 = t * p + (w + 1) := by omega
  rw [e] at cH' cHa'
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hp0, hpl, hpstart⟩ := hspanp CH IH hH
  obtain ⟨n, P, hs, hhead, hCs, hIs⟩ := window_profile hw0 hw hH cH cH' hp0 hpl hpstart
  by_cases h0m : (0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding)
  swap
  · refine lem_span_head_main_src hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw hspanp hspanm
      hsrcIncl ?_
    intro n₁ n₂ P₁ P₂ hs₁ hs₂ h₁ h₂
    exfalso
    have hz := corner_zero_of_omit hw hH' h0m (Fin.last w)
    have := (corner_of_spanning h₂).symm.trans hz
    exact inv_ne_zero (chi_ne_zero P₂ hw0 hs₂) this
  obtain ⟨hml, hmstart⟩ := hspanm _ _ hH' h0m
  obtain ⟨n', P', hs', hheadm, hCms, hIms⟩ := window_profile hw0 hw hH' cHa cHa' h0m hml hmstart
  by_cases hass : Associated P.schur P'.schur
  · refine lem_span_head_main_src hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw hspanp hspanm
      hsrcIncl ?_
    intro n₁ n₂ P₁ P₂ hs₁ hs₂ h₁ h₂
    have e1 : coeff w (valueV w (hs₁ ▸ Prof.properPaddedInverse P₁) jtSeries) =
        coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) :=
      inv_injective ((corner_of_spanning h₁).symm.trans (corner_of_spanning hhead))
    have e2 : coeff w (valueV w (hs₂ ▸ Prof.properPaddedInverse P₂) jtSeries) =
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries) :=
      inv_injective ((corner_of_spanning h₂).symm.trans (corner_of_spanning hheadm))
    rw [e1, e2]
    exact chi_eq_of_associated P P' hs hs' hw0 hass
  obtain ⟨_, ⟨f0, f0', f0a, f0a'⟩, ⟨c0, c0', c0a, c0a'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS (show 0 < span χ.D by omega)
  have e0 : 0 * p + χ.ω.width + 1 = w + 1 := by omega
  rw [e0] at f0' f0a' c0' c0a'
  rw [e] at cF' cFa'
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  have hIn := hsrcIncl CF IF hF
  have ha : t * p + (w + 1) + (Prof.span PF + 1 - (t * p + (w + 1))) = Prof.span PF + 1 := by
    omega
  obtain ⟨m₁, m₂, S₁, S₂, h₁, h₂, e₁, e₂, hcases⟩ :=
    source_corners_both_span hchart hF' hD PF PH v hFeq hS ht hm hwid hw0 hw P P' hs hs' hhead
      hheadm
  -- the plus head: the pole of `χ_P`
  have plusPart : ∃ CH₂ IH₂ : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH₂ IH₂ ∧
      ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH₂ →
        ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ CH₂ := by
    subst hs
    obtain ⟨c, ι, hι, hχ, hfor⟩ := exists_pole_expansion_foreign_any P
    have hnz := hfor P'.schur (irreducible_schur _ P') hass
    have hι' : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) =
        expandHom ⟨Prof.span P, hw0⟩ c q := hι
    have hBreg : ∀ i j : Fin (Prof.span P + 1), Regular (ι (blk (antiT (hm ▸
        Prof.properPaddedInverse PH)) (t * p) (t * p) (Prof.span P + 1) i j)) := fun i j => by
      rw [hheadm]
      exact fullPadded_regular_foreign P' hw0 hs' ι c hι' hnz i j
    have hx : ι (coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P)
        jtSeries)) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
      rw [← borderChi_eq_coeff]; exact hχ
    have hy := chi_inv_regular_foreign P' hw0 hs' ι c hι' hnz
    have hpair : ((blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P + 1) 0
          (Fin.last (Prof.span P))) = (coeff (Prof.span P) (valueV (Prof.span P)
            (Prof.properPaddedInverse P) jtSeries))⁻¹ ∧
        (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P + 1) 0
          (Fin.last (Prof.span P))) = (coeff (Prof.span P) (valueV (Prof.span P)
            (hs' ▸ Prof.properPaddedInverse P') jtSeries))⁻¹) ∨
        ((blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P + 1) 0
          (Fin.last (Prof.span P))) = (coeff (Prof.span P) (valueV (Prof.span P)
            (hs' ▸ Prof.properPaddedInverse P') jtSeries))⁻¹ ∧
        (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P + 1) 0
          (Fin.last (Prof.span P))) = (coeff (Prof.span P) (valueV (Prof.span P)
            (Prof.properPaddedInverse P) jtSeries))⁻¹) := by
      rcases hcases with ⟨x₁, x₂⟩ | ⟨x₁, x₂⟩
      · exact Or.inl ⟨(corner_of_spanning e₁).trans (by rw [x₁]),
          (corner_of_spanning e₂).trans (by rw [x₂])⟩
      · exact Or.inr ⟨(corner_of_spanning e₁).trans (by rw [x₁]),
          (corner_of_spanning e₂).trans (by rw [x₂])⟩
    have hcorner := pole_corner_pair ι hx hy hpair
    have hZ0 := source_residue_reg PF hw0 ha hF h0F hlF cF cF' f0' cFa cFa' f0a' hIn.1 hIn.2.1
      hIn.2.2.1 hIn.2.2.2 ι c hι' 1 hcorner
    obtain ⟨CH₂, IH₂, hH₂, hp⟩ := lem_span_head_abs_reg (m := Prof.span PF) (a := t * p)
      (LF := Prof.properPaddedInverse PF) (LH := hm ▸ Prof.properPaddedInverse PH)
      hF hH h0F h0H hlF hlH hK P ι c hι hw cF cF' cFa cFa' cH cH' cHa cHa' c0' c0a' hhead
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).1, ← Prof.selC_self P]; exact hCs)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).2, ← Prof.selI_self P]; exact hIs)
      1 hχ (by simp) hBreg
      (by
        intro i j
        obtain ⟨φ, hφ⟩ := hZ0 i j
        exact ⟨φ, by rw [hφ, one_mul]⟩)
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
    refine ⟨CH₂, IH₂, hH₂, ?_⟩
    intro x hx0 hx'
    have hx'' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P)) := by
      rw [← Prof.selC_self P, ← hCs]; exact hx'
    rcases Finset.mem_insert.mp hx'' with h | h
    · exact absurd h hx0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      exact hp j
  -- the minus head: the pole of `χ_{P'}`
  have minusPart : ∀ x : Fin (w + 1), x ≠ 0 →
      x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
      ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding := by
    subst hs'
    obtain ⟨c, ι, hι, hχ, hfor⟩ := exists_pole_expansion_foreign_any P'
    have hnz := hfor P.schur (irreducible_schur _ P) (fun h => hass h.symm)
    have hι' : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) =
        expandHom ⟨Prof.span P', hw0⟩ c q := hι
    have hBreg : ∀ i j : Fin (Prof.span P' + 1), Regular (ι (blk (antiT (antiT (hm ▸
        Prof.properPaddedInverse PH))) (t * p) (t * p) (Prof.span P' + 1) i j)) := fun i j => by
      rw [antiT_antiT, hhead]
      exact fullPadded_regular_foreign P hw0 hs ι c hι' hnz i j
    have hx : ι (coeff (Prof.span P') (valueV (Prof.span P') (Prof.properPaddedInverse P')
        jtSeries)) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
      rw [← borderChi_eq_coeff]; exact hχ
    have hy := chi_inv_regular_foreign P hw0 hs ι c hι' hnz
    have hpair : ((blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P' + 1) 0
          (Fin.last (Prof.span P'))) = (coeff (Prof.span P') (valueV (Prof.span P')
            (Prof.properPaddedInverse P') jtSeries))⁻¹ ∧
        (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P' + 1) 0
          (Fin.last (Prof.span P'))) = (coeff (Prof.span P') (valueV (Prof.span P')
            (hs ▸ Prof.properPaddedInverse P) jtSeries))⁻¹) ∨
        ((blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P' + 1) 0
          (Fin.last (Prof.span P'))) = (coeff (Prof.span P') (valueV (Prof.span P')
            (hs ▸ Prof.properPaddedInverse P) jtSeries))⁻¹ ∧
        (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P' + 1) 0
          (Fin.last (Prof.span P'))) = (coeff (Prof.span P') (valueV (Prof.span P')
            (Prof.properPaddedInverse P') jtSeries))⁻¹) := by
      rcases hcases with ⟨x₁, x₂⟩ | ⟨x₁, x₂⟩
      · exact Or.inr ⟨(corner_of_spanning e₁).trans (by rw [x₁]),
          (corner_of_spanning e₂).trans (by rw [x₂])⟩
      · exact Or.inl ⟨(corner_of_spanning e₁).trans (by rw [x₁]),
          (corner_of_spanning e₂).trans (by rw [x₂])⟩
    have hcorner := pole_corner_pair ι hx hy hpair
    have hZ0 := source_residue_reg PF hw0 ha hF h0F hlF cF cF' f0' cFa cFa' f0a' hIn.1 hIn.2.1
      hIn.2.2.1 hIn.2.2.2 ι c hι' 1 hcorner
    obtain ⟨CH₂, IH₂, hH₂, hp⟩ := lem_span_head_abs_reg (m := Prof.span PF) (a := t * p)
      (LF := antiT (Prof.properPaddedInverse PF))
      (LH := antiT (hm ▸ Prof.properPaddedInverse PH)) hF2 hH' h0F2 h0H' hlF2 hlH'
      (by
        simp only [antiT_antiT]
        exact (add_comm _ _).trans (hK.trans (add_comm _ _)))
      P' ι c hι hw cFa cFa' (by rw [antiT_antiT]; exact cF) (by rw [antiT_antiT]; exact cF')
      cHa cHa' (by rw [antiT_antiT]; exact cH) (by rw [antiT_antiT]; exact cH') c0a'
      (by rw [antiT_antiT]; exact c0') hheadm
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH').1, ← Prof.selC_self P']; exact hCms)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH').2, ← Prof.selI_self P']; exact hIms)
      1 hχ (by simp) hBreg
      (by
        intro i j
        obtain ⟨φ, hφ⟩ := hZ0 i j
        refine ⟨φ, ?_⟩
        simp only [antiT_antiT]
        rw [add_comm, hφ, one_mul])
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH'
    intro x hx0 hx'
    have hx'' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P')) := by
      rw [← Prof.selC_self P', ← hCms]; exact hx'
    rcases Finset.mem_insert.mp hx'' with h | h
    · exact absurd h hx0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      exact hp j
  obtain ⟨CH₂, IH₂, hH₂, hplus⟩ := plusPart
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
  exact ⟨CH₂, IH₂, hH₂, hplus, fun _ => minusPart⟩

end SkewRestorationClock.Operators
