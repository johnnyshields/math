/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LargeOnGridComposite.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsGridLen
import SkewRestorationClock.Grid.SettingOfComponent

/-!
# `LargeOnGrid` of the mate of a composite source from `GridBase`

`hsrc_of_gridBase`: the source grid facts `hsrc` of every `ProfileOcc` of a profile with the cells
of `ω ∘ A`, from the grid starts of the occurrences `Strip.occOnGrid_of_gridBase_len` (occurrences
of span `t p + w`, `t ≥ 1`, under `GridBase`) and `hsrc_of_grid`.  `largeOnGrid_of_gridBase`:
`LargeOnGrid P₂ p w` for the mate `P₂` of a composite source `P₁` with `P₁.cells = ω ∘ D`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows

/-- **`hsrc` for a composite source from `GridBase`.**  For every `ProfileOcc` of a profile with the
cells of `ω ∘ A` whose span `s` is `≡ w (mod p)` with `p + w ≤ s`. -/
theorem hsrc_of_gridBase {n p w M : ℕ} {PF : Profile n} {A : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hwid : ω.width = w) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hspA : span A = M) (hPF : ∃ v, ω.compose A = translate v PF.cells)
    (hNB : Strip.GridBase (ω.compose A) p ω.width M) {f : Lambda} {s : ℕ}
    (hsw : (p : ℤ) ∣ (s : ℤ) - w) (hs : p + w ≤ s) (O : ProfileOcc PF f s) :
    ∀ j, j ≤ O.r → (p : ℤ) ∣ ((O.e j : ℤ) - O.a j - w) := by
  obtain ⟨c, hc⟩ := hsw
  have hc1 : 1 ≤ c := by
    by_contra hlt
    have : c ≤ 0 := by omega
    have h1 : (p : ℤ) + w ≤ s := by exact_mod_cast hs
    nlinarith
  have hct : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hs' : s = c.toNat * p + ω.width := by
    rw [hwid]
    have : (s : ℤ) = ((c.toNat * p + w : ℕ) : ℤ) := by
      push_cast; rw [hct]; linarith
    exact_mod_cast this
  have hocc := Strip.occOnGrid_of_gridBase_len (t := c.toNat) hω hp hf hA hspA hPF hNB
    (by omega) hs' O
  have hspan : Prof.span PF = M * p + w := by
    rw [← Strip.span_cells_of_translate hPF, Strip.span_compose_nat hω hp hA, hspA, hwid]
  exact hsrc_of_grid O (fun j h1 h2 => by
    obtain ⟨c', hc', -, -⟩ := hocc j h1 h2; exact ⟨c', hc'⟩) ⟨c, hc⟩ hspan

/-- **`LargeOnGrid` of the mate of a composite source from `GridBase`.**  The source profile has
the cells `ω ∘ D`; the mate and the source have the same Schur function and proper minor;
`GridBase (ω ∘ D)` is the only grid input. -/
theorem largeOnGrid_of_gridBase {n₂ p w m : ℕ} {P₁ : Profile (m + 1)} {P₂ : Profile n₂}
    {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = w)
    {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card)
    (hcells : P₁.cells = ω.compose D) (hp2 : 2 ≤ p) (hw : w < p) (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {M : ℕ} (hspD : span D = M) (hNB : Strip.GridBase (ω.compose D) p ω.width M) :
    LargeOnGrid P₂ p w := by
  refine largeOnGrid_of_composite hω hper hwid hD hcard hcells hp2 hw hM hP
    (fun A B h0 hs O j hj => ?_)
  have hph := composite_phase hω hper hwid hD hcard hcells hP h0 hs
  have hs2 : p + w ≤ B - A := by
    obtain ⟨c, hc⟩ := hph
    have h1 : (p : ℤ) ≤ ((B - A : ℕ) : ℤ) := by exact_mod_cast hs
    have hc1 : 1 ≤ c := by
      by_contra hlt
      have hc0 : c ≤ 0 := by omega
      nlinarith
    nlinarith
  exact hsrc_of_gridBase hω hper hwid hp2 hD hspD ⟨0, by rw [← hcells]; simp [SkewGluing.translate_zero]⟩
    hNB hph hs2 O j hj

end SkewRestorationClock.Grid
