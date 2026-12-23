/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/P4Final.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.P4Mate
import SkewRestorationClock.Cell.P4SrcW
import SkewRestorationClock.Cell.PairedW1
import SkewRestorationClock.Cell.CopyPrime

/-!
# The border data of the positive read at the `p = 4`, `w = 1` pair, from the cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `lem:paired`, `eq:free-first`).

The source is `p4Mate`, the mate `p4Src` (`p = 4`, `w = 1`, span `17`, prime `p4F` of span `5`).
`p4W` is the series of the proper board of the mate.  `p4E K` builds the end heads from the cell
board `K` (`A_+ = N_0`, `T_+ = N_p`, `A_- = N_p^*`, `T_- = N_0^*`); the paired end equality is
`paired_w1` (width one).  `p4_freeFirst_all` is `FreeFirstBorderDataAt` at the pair with no supplied
input other than `S ≥ 4`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- The multiplier `W = H U^+ U^-` of the proper board of the mate. -/
noncomputable abbrev p4W : LambdaField⟦X⟧ :=
  boardW (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries

theorem p4W_const : constantCoeff p4W ≠ 0 := by
  have hY := Prof.isPaddedInverse_properPaddedInverse p4Src
  have h0 := Prof.properPadded_zero_notMem p4Src
  have hY' := isPaddedInverse_antiT hY
  unfold p4W boardW
  refine constantCoeff_wOf (by rw [constantCoeff_jtSeries]; exact one_ne_zero) ?_ ?_
  · rw [Domino.constantCoeff_unitU hY h0]; exact one_ne_zero
  · rw [Domino.constantCoeff_unitU hY' (by
      intro h
      rw [mem_map_rev, Fin.rev_zero] at h
      exact Prof.properPadded_last_notMem p4Src h)]
    exact one_ne_zero

/-- The child boards of the source and of the mate are equal. -/
theorem p4_child_eq (O₁ : ProfileOcc p4Mate p4F 5) (O₂ : ProfileOcc p4Src p4F 5)
    {k k' : ℕ} (hk : k < O₁.r) (hk' : k' < O₂.r)
    {LY LY' : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY CY' IY' : Finset (Fin (5 + 1))}
    (h : IsChildBoard O₁.mate k LY CY IY) (h' : IsChildBoard O₂.mate k' LY' CY' IY') :
    LY = LY' := by
  obtain ⟨e1, e2⟩ := p4M_childSel O₁ hk h
  obtain ⟨e1', e2'⟩ := p4G_childSel O₂ hk' h'
  have h2 : IsPaddedInverse (mulMat 5 jtSeries) LY' CY IY := by
    have := h'.1
    rw [e1', e2'] at this
    rw [e1, e2]; exact this
  exact h.1.unique h2

/-- The initial head of the cell board `K`. -/
noncomputable abbrev p4N0 (K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) :
    Matrix (Fin (1 + 1)) (Fin (1 + 1)) LambdaField :=
  Operators.blk (projOp 5 K jtSeries) 0 0 (1 + 1)

/-- The terminal head of the cell board `K`. -/
noncomputable abbrev p4Np (K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) :
    Matrix (Fin (1 + 1)) (Fin (1 + 1)) LambdaField :=
  Operators.blk (projOp 5 K jtSeries) 4 4 (1 + 1)

/-- **The end heads of the mate from the heads of the cell board `K`.** -/
noncomputable def p4E (K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
    (hpaired : ∀ x, rhoRow 1 p4W ⬝ᵥ x = 0 →
      InKe 1 (((p4N0 K - p4Np K) - adj (gram 1 p4W) (p4N0 K - p4Np K)) *ᵥ x)) :
    EndHeads LambdaField 1 p4W where
  A σ := if σ = 1 then p4N0 K else adj (gram 1 p4W) (p4Np K)
  T σ := if σ = 1 then p4Np K else adj (gram 1 p4W) (p4N0 K)
  turn := by
    have hG := isUnit_det_gram (w := 1) p4W_const
    have hs := gram_symm (w := 1) (K := LambdaField) p4W
    intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · have : (-1 : ℤˣ) ≠ 1 := by decide
      simp [this, adj_adj hG hs]
    · have : (-1 : ℤˣ) ≠ 1 := by decide
      simp [this]
  paired := by
    intro x hx
    have : (-1 : ℤˣ) ≠ 1 := by decide
    have h := hpaired x hx
    simp only [ite_true, this, ite_false]
    rw [adj_sub] at h
    convert h using 2
    abel

/-- **The paired end equality of the first child board of the mate** (width one). -/
theorem p4_hpaired {O₂ : ProfileOcc p4Src p4F 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY) :
    ∀ x, rhoRow 1 p4W ⬝ᵥ x = 0 →
      InKe 1 (((p4N0 K - p4Np K) - adj (gram 1 p4W) (p4N0 K - p4Np K)) *ᵥ x) := by
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  obtain ⟨hg0, hgW, -⟩ := p4G_terminal O₂ O₂.r_pos hK
  have hrow : ∀ j, K 0 j = 0 := fun j => hK.1.row_eq_zero 0 h0Y j
  have hcol : ∀ c, K c (Fin.last 5) = 0 := fun c => hK.1.col_eq_zero c _ hlY
  exact paired_w1 (p := 4) (by norm_num) hrow hcol (p4G_childCut2 O₂ O₂.r_pos hK)
    (p4G_childCut4 O₂ O₂.r_pos hK) hgW

/-- **The terminal heads of `p4E K` are the blocks of `K` and of its turn at `p`.** -/
theorem p4E_T {O₂ : ProfileOcc p4Src p4F 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 1 p4W ⬝ᵥ x = 0 →
      InKe 1 (((p4N0 K - p4Np K) - adj (gram 1 p4W) (p4N0 K - p4Np K)) *ᵥ x)) :
    (p4E K hpaired).T 1 = Operators.blk (projOp 5 K jtSeries) 4 4 (1 + 1) ∧
      (p4E K hpaired).T (-1) = Operators.blk (projOp 5 (antiT K) jtSeries) 4 4 (1 + 1) := by
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  obtain ⟨-, hgW, -⟩ := p4G_terminal O₂ O₂.r_pos hK
  have hturn := child_turn_head (w := 1) (p := 4) (s := 5) rfl hK.1 h0Y hlY
    (p4G_childCut2 O₂ O₂.r_pos hK) (p4G_childCut4 O₂ O₂.r_pos hK)
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨by simp [p4E], ?_⟩
  simp only [p4E, hne, ite_false]
  rw [hturn, gram_congr (fun n hn => hgW n hn)]

/-- **The border data of the positive read at the `p = 4` pair, from the cell** (`S ≥ 4`). -/
theorem p4_freeFirst_E {S : ℕ+} (hS : 4 ≤ (S : ℕ))
    (O₁ : ProfileOcc p4Mate p4F 5) (O₂ : ProfileOcc p4Src p4F 5)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY) :
    FreeFirstBorderDataAt p4F S (O₂.mate.e 0) 4 (p4E K (p4_hpaired hK))
      (fun _ => Operators.blk
        (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) 4 4 (1 + 1))
      1 := by
  obtain ⟨hf, -, hd, -, -⟩ := p4_basic
  obtain ⟨hT1, hT2⟩ := p4E_T hK (p4_hpaired hK)
  obtain ⟨hg0, hgW, -⟩ := p4G_terminal O₂ O₂.r_pos hK
  obtain ⟨e1, e2⟩ := p4G_childSel O₂ O₂.r_pos hK
  obtain ⟨LY0, CY0, IY0, h0⟩ := p4M_childBoard_exists hd O₁ O₁.r_pos
  have hL : LY0 = K := p4_child_eq O₁ O₂ O₁.r_pos O₂.r_pos h0 hK
  refine p4_freeFirst (S := S) O₁ O₂ p4W_const (p4E K (p4_hpaired hK))
    (fun _ => Operators.blk
      (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) 4 4 (1 + 1)) 1
    (fun i k => p4G_hB S hS i k)
    (fun τ i k => p4G_hT S hS hK.1 (by rw [e1]; rfl) (by rw [e2]; rfl)
      (p4G_childCut2 O₂ O₂.r_pos hK) (p4G_childCut4 O₂ O₂.r_pos hK) (p4E K (p4_hpaired hK))
      hT1 hT2 τ i k)
    (fun j => p4G_hρ S hS j) (fun i hi => p4G_hWag i hi)
    (p4_hmate_one O₂ (p4E K (p4_hpaired hK))
      (fun _ => Operators.blk
        (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) 4 4 (1 + 1))
      (by simp [p4E]; exact hg0.symm) rfl
      (fun LY CY' IY' h i hi => (p4G_terminal O₂ O₂.r_pos h).2.1 i hi))
    ?_ ?_
  · intro LY CY' IY' h
    have hLK : LY = K := p4_child_eq O₁ O₂ O₁.r_pos O₂.r_pos h hK
    subst hLK
    exact ⟨hT1, hT2, fun i hi => hgW i hi⟩
  · intro i hi
    have := (p4M_window_heads O₁ O₁.r_pos h0).2 i hi
    rw [← this, hL]
    exact hgW i hi

/-- **The border data of the positive read at the `p = 4`, `w = 1` pair, `σ = 1`, with no supplied
input.**  For every `S ≥ 4` there are an occurrence `O₂` of the mate `p4Src`, end heads `E` (from
the first child board of the mate) and `B_1^+` with `FreeFirstBorderDataAt` for the first border of
the mate; the source is `p4Mate`, the prime `p4F`, `p = 4`, `w = 1`. -/
theorem p4_freeFirst_all {S : ℕ+} (hS : 4 ≤ (S : ℕ)) :
    ∃ (O₂ : ProfileOcc p4Src p4F 5) (E : EndHeads LambdaField 1 p4W)
      (B1 : ℤˣ → Matrix (Fin (1 + 1)) (Fin (1 + 1)) LambdaField),
      FreeFirstBorderDataAt p4F S (O₂.mate.e 0) 4 E B1 1 := by
  obtain ⟨O₁, -⟩ := p4Mate_profileOcc
  obtain ⟨O₂, -⟩ := p4Src_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := p4G_childBoard_exists O₂ O₂.r_pos
  exact ⟨O₂, p4E K (p4_hpaired hK), _, p4_freeFirst_E hS O₁ O₂ hK⟩

/-- **`hfree` at the `p = 4` pair.**  On `ker ρ_W` the principal blocks of the projection of the
proper board of the mate at the first internal head `4` and at the terminal window `16` act
alike. -/
theorem p4_hfree : ∀ x, rhoRow 1 p4W ⬝ᵥ x = 0 →
    Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
        4 4 (1 + 1) *ᵥ x =
      Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
        (Prof.span p4Src - 1) (Prof.span p4Src - 1) (1 + 1) *ᵥ x := by
  obtain ⟨hf, -, hd, -, -⟩ := p4_basic
  obtain ⟨O₁, -⟩ := p4Mate_profileOcc
  obtain ⟨O₂, -⟩ := p4Src_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := p4G_childBoard_exists O₂ O₂.r_pos
  have hS : 4 ≤ (((5 : ℕ).toPNat' : ℕ+) : ℕ) := by decide
  have hdata := p4_freeFirst_E hS O₁ O₂ hK
  have hlift := hlift_of_profileOcc hf O₂ (by norm_num) hd
  have hfree := freeFirst_at_of_border_data hf p4W_const hlift (p4E K (p4_hpaired hK)) _ 1 hdata
  obtain ⟨hT1, -⟩ := p4E_T hK (p4_hpaired hK)
  have hT := (p4G_terminal O₂ O₂.r_pos hK).2.2.2.1
  intro x hx
  have := hfree x hx
  rw [hT1, ← hT] at this
  exact this

end SkewRestorationClock.Cell
