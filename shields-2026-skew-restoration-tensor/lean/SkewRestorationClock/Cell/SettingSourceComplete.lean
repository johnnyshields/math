/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SettingSourceComplete.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Domino.ChartLargeHeights

/-!
# The `Setting` of a mate component with the occurrences of the source complete

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, `eq:borders`).  `Grid.setting_of_component` builds the `Setting` of the prime of a
positive component of the mate from the occurrences of that prime in the mate and in the source
(`profileOcc_of_flags`); its statement records that the occurrences of the mate contain every
positive component with the function `f`.  `setting_of_component_src`,
`setting_of_component_of_largeHeights_src` and `setting_of_component_of_chart_src` add the same
completeness for the occurrences of the source (`S.O₁`): every positive component `[A', A' + s]` of
the source with the function `f` is an occurrence.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Domino MvPolynomial

/-- **A `Setting` for the prime of a positive component of the mate, with the occurrences of the source complete.** -/
theorem setting_of_component_src {n₁ n₂ p w : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} (hp : 0 < p)
    (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hb : 2 ≤ B - A)
    (hsw : (p : ℤ) ∣ ((B - A : ℕ) : ℤ) - w)
    (hsrc : ∀ O : ProfileOcc P₁ (compProfile h0).schur (B - A), ∀ j, j ≤ O.r →
      (p : ℤ) ∣ ((O.e j : ℤ) - O.a j - w)) :
    ∃ S : Windows.Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A) ∧
      (∀ A', IsPosComp (profRows P₂, profCols P₂) A' (A' + (B - A)) →
        bd toep (window (profRows P₂) A' (A' + (B - A) + 1))
          (window (profCols P₂) A' (A' + (B - A) + 1)) = (compProfile h0).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A') ∧
      ∀ A', IsPosComp (profRows P₁, profCols P₁) A' (A' + (B - A)) →
        bd toep (window (profRows P₁) A' (A' + (B - A) + 1))
          (window (profCols P₁) A' (A' + (B - A) + 1)) = (compProfile h0).schur →
        ∃ i, i < S.O₁.r ∧ S.O₁.a (i + 1) = A' := by
  set f := (compProfile h0).schur with hfdef
  have hfir := compSchur_irreducible h0
  have hf : Prime f := hfir.prime
  have hsp : SkewCornerDescent.Matrix.polynomialSpan f = B - A := compSchur_span h0
  obtain ⟨hTop, hd⟩ := compSchur_topLetter h0 hb
  obtain ⟨O₂, ⟨i0, hi0, hAi⟩, hmax⟩ := profileOcc_of_flags P₂ h0
  -- the source occurrences
  have hdvd2 : f ∣ bd toep (profRows P₂) (profCols P₂) := compProfile_schur_dvd P₂ h0
  have hdvd1 : f ∣ bd toep (profRows P₁) (profCols P₁) := by
    rw [bd_profile_proper, hP, ← bd_profile_proper]; exact hdvd2
  obtain ⟨A₁, B₁, h1, hd1⟩ := exists_comp_of_dvd hf _ _ _ rfl (validFlags_profile P₁) hdvd1
  rw [← compProfile_schur h1] at hd1
  have hass := hfir.associated_of_dvd (compSchur_irreducible h1) hd1
  have heq : f = (compProfile h1).schur := compSchur_eq_of_associated h0 h1 hass
  have hs1 : B₁ - A₁ = B - A := by
    have := compSchur_span h1
    rw [← heq, hsp] at this; omega
  have key : ∀ (f' : Lambda) (s' : ℕ), (compProfile h1).schur = f' → B₁ - A₁ = s' →
      ∃ O : ProfileOcc P₁ f' s', ∀ A', IsPosComp (profRows P₁, profCols P₁) A' (A' + s') →
        bd toep (window (profRows P₁) A' (A' + s' + 1))
          (window (profCols P₁) A' (A' + s' + 1)) = f' → ∃ i, i < O.r ∧ O.a (i + 1) = A' := by
    intro f' s' hf' hs'
    subst hf' hs'
    obtain ⟨O, -, hm⟩ := profileOcc_of_flags P₁ h1
    exact ⟨O, hm⟩
  obtain ⟨O₁, hO₁⟩ := key f (B - A) heq.symm hs1
  -- the nondivisibility of the full function
  have hAc : 0 < A := cols_pos P₂ (posComp_a h0).1
  have hB : B < Prof.span P₂ := rows_lt_span P₂ (posComp_b h0).1
  have hMne : P₁.schur ∉ Ideal.span {f} := by
    intro hmem
    rw [Ideal.mem_span_singleton, hM] at hmem
    have hQc : CornerGluing.IsConnectedSkew (toCornerProfile P₂).cells :=
      isConnectedSkew_iff.mpr P₂.isConnectedSkew_cells
    have hirP : Irreducible P₂.schur := by
      have := CornerGluing.irreducible_cellSchur hQc
      rwa [CornerGluing.cellSchur_cells (toCornerProfile P₂)] at this
    have hass2 := hfir.associated_of_dvd hirP hmem
    have h2 := SkewCornerDescent.Matrix.polynomialSpan_le_of_dvd hfir.ne_zero hass2.symm.dvd
    have h3 : SkewCornerDescent.Matrix.polynomialSpan P₂.schur = Prof.span P₂ := by
      have e1 := (toCornerProfile P₂).polynomialSpan_schur
      have e2 := CornerGluing.Profile.span_cells_eq_topVar (toCornerProfile P₂)
      have e3 : SkewGluing.span P₂.cells = (P₂.xi 0).toNat := Prof.span_cells (P := P₂)
      have e4 : CornerGluing.span (toCornerProfile P₂).cells = SkewGluing.span P₂.cells := rfl
      have : SkewCornerDescent.Matrix.polynomialSpan P₂.schur = SkewGluing.span P₂.cells := by
        rw [show P₂.schur = (toCornerProfile P₂).schur from rfl, e1, ← e2, e4]
      rw [this, e3]; rfl
    rw [h3, hsp] at h2
    omega
  have hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ B - A := fun u hu => by
    rw [← hsp]
    exact Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hu
  refine ⟨⟨hf, hfs, (by omega), hp, hTop, hd, O₁, O₂, hM, hMne, hP, hsrc O₁, hsw⟩, ?_⟩
  exact ⟨⟨i0, hi0, hAi⟩, hmax, hO₁⟩

/-- **`Grid.setting_of_component` with `LargeHeights` of the composite source in place of `hsw` and
`hsrc`.** -/
theorem setting_of_component_of_largeHeights_src {n₁ n₂ p w M : ℕ} {P₁ : Profile n₁}
    {P₂ : Profile n₂} {ω : MarkedInner} {A₀ : Diagram} (hω : ω.IsLegal) (hper : ω.period = p)
    (hwid : ω.width = w) (hf : 2 ≤ p) (hA : IsConnectedSkew A₀) (hspA : span A₀ = M)
    (hPF : ∃ v, ω.compose A₀ = translate v P₁.cells)
    (hLH : LargeHeights (ω.compose A₀) p w (Prof.span P₁)) (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A) :
    ∃ S : Windows.Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A) ∧
      (∀ A', IsPosComp (profRows P₂, profCols P₂) A' (A' + (B - A)) →
        bd toep (window (profRows P₂) A' (A' + (B - A) + 1))
          (window (profCols P₂) A' (A' + (B - A) + 1)) = (compProfile h0).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A') ∧
      ∀ A', IsPosComp (profRows P₁, profCols P₁) A' (A' + (B - A)) →
        bd toep (window (profRows P₁) A' (A' + (B - A) + 1))
          (window (profCols P₁) A' (A' + (B - A) + 1)) = (compProfile h0).schur →
        ∃ i, i < S.O₁.r ∧ S.O₁.a (i + 1) = A' := by
  have hw : w < p := by
    have := Strip.width_lt_of_legal hω hper
    rwa [hwid] at this
  have hsw := hsw_of_largeHeights hPF hLH hP h0 hlarge
  have hs : p + w ≤ B - A := by
    obtain ⟨c, hc⟩ := hsw
    have h1 : (p : ℤ) ≤ ((B - A : ℕ) : ℤ) := by exact_mod_cast hlarge
    have hc1 : 1 ≤ c := by
      by_contra hlt
      have : c ≤ 0 := by omega
      have h2 : (0 : ℤ) ≤ p := by positivity
      nlinarith
    have : (p : ℤ) + w ≤ ((B - A : ℕ) : ℤ) := by nlinarith
    exact_mod_cast this
  exact setting_of_component_src (by omega) hM hP h0 (by omega) hsw
    (fun O => hsrc_of_largeHeights hω hper hwid hf hA hspA hPF hLH hsw hs O)

/-- **A `Setting` for a large positive component of a mate of a chart source.** -/
theorem setting_of_component_of_chart_src {χ : Chart} {p w : ℕ} (hχ : IsProperLegalOfPitch χ p)
    {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {v : ℤ × ℤ}
    (hF : P₁.cells = translate v χ.parent) (hwid : χ.ω.width = w)
    (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A) :
    ∃ S : Windows.Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A) ∧
      (∀ A', IsPosComp (profRows P₂, profCols P₂) A' (A' + (B - A)) →
        bd toep (window (profRows P₂) A' (A' + (B - A) + 1))
          (window (profCols P₂) A' (A' + (B - A) + 1)) = (compProfile h0).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A') ∧
      ∀ A', IsPosComp (profRows P₁, profCols P₁) A' (A' + (B - A)) →
        bd toep (window (profRows P₁) A' (A' + (B - A) + 1))
          (window (profCols P₁) A' (A' + (B - A) + 1)) = (compProfile h0).schur →
        ∃ i, i < S.O₁.r ∧ S.O₁.a (i + 1) = A' := by
  have hch : χ.IsChartOf χ.parent := ⟨0, (SkewGluing.translate_zero).symm⟩
  obtain ⟨-, -, -, hf, -⟩ := hχ.span_data hch
  obtain ⟨hχ', hper⟩ := hχ
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  subst hwid
  exact setting_of_component_of_largeHeights_src hχ'.2.2.2 hωp rfl hf hχ'.1 rfl
    (chart_cells_symm hF) (chart_largeHeights ⟨hχ', hper⟩ hF) hM hP h0 hlarge

end SkewRestorationClock.Cell
