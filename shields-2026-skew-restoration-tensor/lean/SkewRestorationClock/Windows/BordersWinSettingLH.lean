/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSettingLH.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.SettingOfComponent
import SkewRestorationClock.Strip.WordsLargeSource

/-!
# The congruence `p ∣ s - w` of a `Setting` from `LargeHeights` of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, setup, and the remark at the definition of a large component): the span of a
large component is `l p + w`.

For a Schur mate of a source `P₁` and a positive component `[A, B]` of the proper flags of the mate
with `p ≤ B - A`, the source has a positive component of the same span and Schur function
(`source_comp_same_span`).  `LargeHeights` of the source (large stretches of height at least `2`
start on the grid and end at phase `w`) puts the end of that component at phase `w` and its start
on the grid, so `p ∣ (B - A) - w` (`hsw_of_largeHeights`): `hsw` is not an independent input of
`Grid.setting_of_component`.  `setting_of_component_of_largeHeights` is that theorem with `hsw` and
`hsrc` replaced by `LargeHeights` and the composite source.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Strip MvPolynomial

/-- **A source component with the span and the Schur function of a mate component.** -/
theorem source_comp_same_span {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) :
    ∃ A₁ B₁, ∃ _h1 : IsPosComp (profRows P₁, profCols P₁) A₁ B₁, B₁ - A₁ = B - A := by
  set f := (compProfile h0).schur with hfdef
  have hfir := compSchur_irreducible h0
  have hf : Prime f := hfir.prime
  have hsp : SkewCornerDescent.Matrix.polynomialSpan f = B - A := compSchur_span h0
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
  exact ⟨A₁, B₁, h1, hs1⟩

/-- **`hsw` from `LargeHeights` of the source.** -/
theorem hsw_of_largeHeights {n₁ n₂ p w : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {B₀ : Diagram}
    (hv : ∃ v, B₀ = translate v P₁.cells) (hLH : LargeHeights B₀ p w (Prof.span P₁))
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hb : p ≤ B - A) :
    (p : ℤ) ∣ ((B - A : ℕ) : ℤ) - w := by
  obtain ⟨A₁, B₁, h1, hs1⟩ := source_comp_same_span hP h0
  obtain ⟨-, -, hA, hB⟩ := posComp_grid_of_largeHeights hv hLH h1 (by omega)
  have hAB : A₁ < B₁ := h1.1
  have h2 := Nat.div_add_mod B₁ p
  have h3 := Nat.div_add_mod A₁ p
  have hBe : (B₁ : ℤ) = p * ((B₁ / p : ℕ) : ℤ) + w := by
    have : B₁ = p * (B₁ / p) + w := by omega
    exact_mod_cast this
  have hAe : (A₁ : ℤ) = p * ((A₁ / p : ℕ) : ℤ) := by
    have : A₁ = p * (A₁ / p) := by omega
    exact_mod_cast this
  have h6 : ((B - A : ℕ) : ℤ) = (B₁ : ℤ) - A₁ := by
    have h5 : B - A = B₁ - A₁ := hs1.symm
    rw [h5]; omega
  refine ⟨((B₁ / p : ℕ) : ℤ) - ((A₁ / p : ℕ) : ℤ), ?_⟩
  rw [h6, hBe, hAe]; ring

/-- **`Grid.setting_of_component` with `LargeHeights` of the composite source in place of `hsw` and
`hsrc`.** -/
theorem setting_of_component_of_largeHeights {n₁ n₂ p w M : ℕ} {P₁ : Profile n₁}
    {P₂ : Profile n₂} {ω : MarkedInner} {A₀ : Diagram} (hω : ω.IsLegal) (hper : ω.period = p)
    (hwid : ω.width = w) (hf : 2 ≤ p) (hA : IsConnectedSkew A₀) (hspA : span A₀ = M)
    (hPF : ∃ v, ω.compose A₀ = translate v P₁.cells)
    (hLH : LargeHeights (ω.compose A₀) p w (Prof.span P₁)) (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A) :
    ∃ S : Windows.Setting p w (B - A) (compProfile h0).schur P₁ P₂,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A) ∧
      ∀ A', IsPosComp (profRows P₂, profCols P₂) A' (A' + (B - A)) →
        bd toep (window (profRows P₂) A' (A' + (B - A) + 1))
          (window (profCols P₂) A' (A' + (B - A) + 1)) = (compProfile h0).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' := by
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
  exact setting_of_component (by omega) hM hP h0 (by omega) hsw
    (fun O => hsrc_of_largeHeights hω hper hwid hf hA hspA hPF hLH hsw hs O)

/-- **`LargeOnGrid` of the mate from `LargeHeights` of the composite source.** -/
theorem largeOnGrid_of_largeHeights_source {n₁ n₂ p w M : ℕ} {P₁ : Profile n₁}
    {P₂ : Profile n₂} {ω : MarkedInner} {A₀ : Diagram} (hω : ω.IsLegal) (hper : ω.period = p)
    (hwid : ω.width = w) (hf : 2 ≤ p) (hA : IsConnectedSkew A₀) (hspA : span A₀ = M)
    (hPF : ∃ v, ω.compose A₀ = translate v P₁.cells)
    (hLH : LargeHeights (ω.compose A₀) p w (Prof.span P₁)) (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det) :
    LargeOnGrid P₂ p w := by
  have hw : w < p := by
    have := Strip.width_lt_of_legal hω hper
    rwa [hwid] at this
  have hsw : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A →
      (p : ℤ) ∣ ((B - A : ℕ) : ℤ) - w := fun A B h0 hl => hsw_of_largeHeights hPF hLH hP h0 hl
  refine largeOnGrid_of_sources hf hw hM hP hsw (fun A B h0 hl O => ?_)
  have hs : p + w ≤ B - A := by
    obtain ⟨c, hc⟩ := hsw A B h0 hl
    have h1 : (p : ℤ) ≤ ((B - A : ℕ) : ℤ) := by exact_mod_cast hl
    have hc1 : 1 ≤ c := by
      by_contra hlt
      have : c ≤ 0 := by omega
      have h2 : (0 : ℤ) ≤ p := by positivity
      nlinarith
    have : (p : ℤ) + w ≤ ((B - A : ℕ) : ℤ) := by nlinarith
    exact_mod_cast this
  exact hsrc_of_largeHeights hω hper hwid hf hA hspA hPF hLH (hsw A B h0 hl) hs O

end SkewRestorationClock.Windows
