/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsLargeSource.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsLargeBridge

/-!
# `hsrc`, `OccOnGrid` and `LargeOnGrid` of the mate from `LargeHeights`

The statements of `hsrc_of_gridBase` and `largeOnGrid_of_gridBase` with `GridBase (ω ∘ A)` replaced
by `LargeHeights (ω ∘ A) p w (Prof.span PF)`: the occurrence starts of a prime of span `t p + w`,
`t ≥ 1`, are grid positions by `occOnGrid_of_largeHeights_len`, and the phase facts are those of
`hsrc_of_grid` and `largeOnGrid_of_composite`.

`*_occOnGrid` states `OccOnGrid` of every `ProfileOcc` of span `p + w` of the seven composites of
`WordsPairsNew` and of the pair of `Cell.PairP4W1`; the occurrence is the only hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

/-- **`hsrc` for a composite source from `LargeHeights`.** -/
theorem hsrc_of_largeHeights {n p w M : ℕ} {PF : Profile n} {A : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hwid : ω.width = w) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hspA : span A = M) (hPF : ∃ v, ω.compose A = translate v PF.cells)
    (hLH : LargeHeights (ω.compose A) p w (Prof.span PF)) {f : Lambda} {s : ℕ}
    (hsw : (p : ℤ) ∣ (s : ℤ) - w) (hs : p + w ≤ s) (O : ProfileOcc PF f s) :
    ∀ j, j ≤ O.r → (p : ℤ) ∣ ((O.e j : ℤ) - O.a j - w) := by
  obtain ⟨c, hc⟩ := hsw
  have hc1 : 1 ≤ c := by
    by_contra hlt
    have : c ≤ 0 := by omega
    have h1 : (p : ℤ) + w ≤ s := by exact_mod_cast hs
    have : (2 : ℤ) ≤ p := by exact_mod_cast hf
    nlinarith
  have hct : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hs' : s = c.toNat * p + w := by
    have : (s : ℤ) = ((c.toNat * p + w : ℕ) : ℤ) := by
      push_cast; rw [hct]; linarith
    exact_mod_cast this
  have hspan : Prof.span PF = M * p + w := by
    rw [← span_cells_of_translate hPF, span_compose_nat hω hp hA, hspA, hwid]
  have hocc := occOnGrid_of_largeHeights_len (t := c.toNat) hPF hspan hLH (by omega) hs' O
  exact hsrc_of_grid O (fun j h1 h2 => by
    obtain ⟨c', hc', -, -⟩ := hocc j h1 h2; exact ⟨c', hc'⟩) ⟨c, hc⟩ hspan

/-- **`LargeOnGrid` of the mate of a composite source from `LargeHeights`.**  The source profile
has the cells `ω ∘ D`; the mate and the source have the same Schur function and proper minor;
`LargeHeights (ω ∘ D)` is the only grid input. -/
theorem largeOnGrid_of_largeHeights_source {n₂ p w m : ℕ} {P₁ : Profile (m + 1)}
    {P₂ : Profile n₂} {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p)
    (hwid : ω.width = w) {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D)
    (hcard : 2 ≤ D.card) (hcells : P₁.cells = ω.compose D) (hp2 : 2 ≤ p) (hw : w < p)
    (hM : P₁.schur = P₂.schur)
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    {M : ℕ} (hspD : span D = M) (hLH : LargeHeights (ω.compose D) p w (Prof.span P₁)) :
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
  exact hsrc_of_largeHeights hω hper hwid hp2 hD hspD
    ⟨0, by rw [← hcells]; simp [SkewGluing.translate_zero]⟩ hLH hph hs2 O j hj

/-- **`OccOnGrid` for the cell profile of a connected diagram** from `LargeHeights`, for primes of
span `p + w`. -/
theorem occOnGrid_cell_of_largeHeights {B : Diagram} {p w M : ℕ} (hB : IsConnectedSkew B)
    (hsp : span B = M * p + w) (hLH : LargeHeights B p w (span B)) {f : Lambda} {s : ℕ}
    (hs : s = p + w) (O : ProfileOcc (cellProfile B).2 f s) : OccOnGrid O p M := by
  have hv := hB.exists_translate_cells
  have hsp' := span_cells_of_translate hv
  exact occOnGrid_of_largeHeights hv (by rw [← hsp']; exact hsp)
    (by rw [← hsp']; exact hLH) hs O

/-- Every `ProfileOcc` of span `5` of the profile of `p4w1_src` starts on the grid. -/
theorem p4w1_src_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 4 + 1)
    (O : ProfileOcc (cellProfile (markP4W1.compose srcP4)).2 f s) : OccOnGrid O 4 4 :=
  occOnGrid_cell_of_largeHeights
    (markP4W1_legal.isConnectedSkew_compose (D := srcP4) outers_connected.1)
    (by rw [p4w1_src_words.1]) (by rw [p4w1_src_words.1]; exact p4w1_src_largeHeights) hs O

/-- Every `ProfileOcc` of span `5` of the profile of `p4w1_mat` starts on the grid. -/
theorem p4w1_mat_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 4 + 1)
    (O : ProfileOcc (cellProfile (markP4W1.compose matP4)).2 f s) : OccOnGrid O 4 4 :=
  occOnGrid_cell_of_largeHeights
    (markP4W1_legal.isConnectedSkew_compose (D := matP4) outers_connected.2.1)
    (by rw [p4w1_mat_words.1]) (by rw [p4w1_mat_words.1]; exact p4w1_mat_largeHeights) hs O

/-- Every `ProfileOcc` of span `6` of the profile of `p4w2_src` starts on the grid. -/
theorem p4w2_src_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 4 + 2)
    (O : ProfileOcc (cellProfile (markP4W2.compose srcP4)).2 f s) : OccOnGrid O 4 4 :=
  occOnGrid_cell_of_largeHeights
    (markP4W2_legal.isConnectedSkew_compose (D := srcP4) outers_connected.1)
    (by rw [p4w2_src_words.1]) (by rw [p4w2_src_words.1]; exact p4w2_src_largeHeights) hs O

/-- Every `ProfileOcc` of span `6` of the profile of `p4w2_mat` starts on the grid. -/
theorem p4w2_mat_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 4 + 2)
    (O : ProfileOcc (cellProfile (markP4W2.compose matP4)).2 f s) : OccOnGrid O 4 4 :=
  occOnGrid_cell_of_largeHeights
    (markP4W2_legal.isConnectedSkew_compose (D := matP4) outers_connected.2.1)
    (by rw [p4w2_mat_words.1]) (by rw [p4w2_mat_words.1]; exact p4w2_mat_largeHeights) hs O

/-- Every `ProfileOcc` of span `4` of the profile of `p3w1_src` starts on the grid. -/
theorem p3w1_src_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 3 + 1)
    (O : ProfileOcc (cellProfile (markP3W1.compose srcP3)).2 f s) : OccOnGrid O 3 7 :=
  occOnGrid_cell_of_largeHeights
    (markP3W1_legal.isConnectedSkew_compose (D := srcP3) outers_connected.2.2.1)
    (by rw [p3w1_src_words.1]) (by rw [p3w1_src_words.1]; exact p3w1_src_largeHeights) hs O

/-- Every `ProfileOcc` of span `4` of the profile of `p3w1_matA` starts on the grid. -/
theorem p3w1_matA_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 3 + 1)
    (O : ProfileOcc (cellProfile (markP3W1.compose matP3A)).2 f s) : OccOnGrid O 3 7 :=
  occOnGrid_cell_of_largeHeights
    (markP3W1_legal.isConnectedSkew_compose (D := matP3A) outers_connected.2.2.2.1)
    (by rw [p3w1_matA_words.1]) (by rw [p3w1_matA_words.1]; exact p3w1_matA_largeHeights) hs O

/-- Every `ProfileOcc` of span `4` of the profile of `p3w1_matB` starts on the grid. -/
theorem p3w1_matB_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 3 + 1)
    (O : ProfileOcc (cellProfile (markP3W1.compose matP3B)).2 f s) : OccOnGrid O 3 7 :=
  occOnGrid_cell_of_largeHeights
    (markP3W1_legal.isConnectedSkew_compose (D := matP3B) outers_connected.2.2.2.2)
    (by rw [p3w1_matB_words.1]) (by rw [p3w1_matB_words.1]; exact p3w1_matB_largeHeights) hs O

/-- Every `ProfileOcc` of span `5` of the source profile of `Cell.PairP4W1` starts on the grid. -/
theorem p4Src_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 4 + 1) (O : ProfileOcc p4Src f s) :
    OccOnGrid O 4 4 :=
  occOnGrid_of_largeHeights (B := p4Mark'.compose p4OuterS)
    ⟨0, by rw [translate_zero]; exact p4Src_cells.symm⟩ (by rw [p4Src_span])
    (by rw [p4Src_span]; exact p4Src_largeHeights) hs O

/-- Every `ProfileOcc` of span `5` of the mate profile of `Cell.PairP4W1` starts on the grid. -/
theorem p4Mate_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 4 + 1) (O : ProfileOcc p4Mate f s) :
    OccOnGrid O 4 4 :=
  occOnGrid_of_largeHeights (B := p4Mark'.compose p4OuterM)
    ⟨0, by rw [translate_zero]; exact p4Mate_cells.symm⟩ (by rw [p4Mate_span])
    (by rw [p4Mate_span]; exact p4Mate_largeHeights) hs O

end SkewRestorationClock.Strip
