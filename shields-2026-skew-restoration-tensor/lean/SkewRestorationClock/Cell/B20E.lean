/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20E.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.B20Mate
import SkewRestorationClock.Cell.Pair20Paired
import SkewRestorationClock.Cell.CopyPrime

/-!
# The end heads, the paired equality and `hfree` at the `N = 20` pair with a nonspanning first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`, `lem:paired`).

The first child board `K` of the mate `b20Mate` is the cell board of the mark `pairMark`
(selection `{1, 3}`, `{2, 3}`, the cut at `3`), so `cell_paired` gives its paired end equality
(`b20_hpaired`).  `b20E K` are the end heads of the mate from the heads of `K`;
`b20_freeFirst_all`: for every `S ≥ 3` the border data `FreeFirstBorderDataAt pairF S` of the first
border of the mate `b20Mate` (source `b20Partner`, `p = 3`, `w = 2`), with no supplied input.
`b20_hfree`: on `ker ρ_W` the principal blocks of the projection of the proper board of the mate
at the first internal head `3` and at the terminal window `18` act alike (`eq:free-first`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- **The end heads of the mate from the heads of the cell board `K`.** -/
noncomputable def b20E (K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
    (hpaired : ∀ x, rhoRow 2 b20W ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20W) (cellN0 K - cellNp K)) *ᵥ x)) :
    EndHeads LambdaField 2 b20W where
  A σ := if σ = 1 then cellN0 K else adj (gram 2 b20W) (cellNp K)
  T σ := if σ = 1 then cellNp K else adj (gram 2 b20W) (cellN0 K)
  turn := by
    have hG := isUnit_det_gram (w := 2) b20W_const
    have hs := gram_symm (w := 2) (K := LambdaField) b20W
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


/-- **The border data of the positive read at the pair, from the cell.**  `K` is the first child
board of the mate; the end heads are those of `b20E K`.  Supplied: the paired end equality of the
cell and the letter-freeness of the head matrices. -/
theorem b20_freeFirst_E {S : ℕ+}
    (O₁ : ProfileOcc b20Partner pairF 5) (O₂ : ProfileOcc b20Mate pairF 5)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 b20W ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20W) (cellN0 K - cellNp K)) *ᵥ x))
    (hB : ∀ i k, LetterFree S (Operators.blk
      (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) 3 3 (2 + 1) i k))
    (hT : ∀ τ i k, LetterFree S ((b20E K hpaired).T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 b20W j / rhoRow 2 b20W (Fin.last 2))) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 (b20E K hpaired)
      (fun _ => Operators.blk
        (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) 3 3 (2 + 1))
      1 := by
  obtain ⟨hhead, hgram⟩ := b20G_window_heads O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  have hcut := b20G_childCuts O₂ O₂.r_pos hK
  obtain ⟨e1, e2⟩ := b20G_childSel O₂ O₂.r_pos hK
  refine b20_freeFirst_final O₁ O₂ (b20E K hpaired) _ hB hT hρ ?_ rfl ?_
  · simp only [b20E, ite_true]
    exact hhead.symm
  · intro LY hLY
    have hKU : LY = K := by
      have h2 : IsPaddedInverse (mulMat 5 jtSeries) K
          ({⟨1, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (5 + 1)))
          ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (5 + 1))) := by
        rw [← e1, ← e2]; exact hK.1
      exact hLY.unique h2
    subst hKU
    have hturn := child_turn_head (w := 2) (p := 3) (s := 5) rfl hK.1 h0Y hlY hcut hcut
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    refine ⟨by simp [b20E], ?_⟩
    simp only [b20E, hne, ite_false]
    rw [hturn, gram_congr (fun n hn => hgram n hn)]


/-- The terminal heads of `b20E K` are the blocks of `K` and of its turn at `p`. -/
theorem b20E_T {O₂ : ProfileOcc b20Mate pairF 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 b20W ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20W) (cellN0 K - cellNp K)) *ᵥ x)) :
    (b20E K hpaired).T 1 = Operators.blk (projOp 5 K jtSeries) 3 3 (2 + 1) ∧
      (b20E K hpaired).T (-1) = Operators.blk (projOp 5 (antiT K) jtSeries) 3 3 (2 + 1) := by
  obtain ⟨-, hgram⟩ := b20G_window_heads O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  have hcut := b20G_childCuts O₂ O₂.r_pos hK
  have hturn := child_turn_head (w := 2) (p := 3) (s := 5) rfl hK.1 h0Y hlY hcut hcut
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨by simp [b20E], ?_⟩
  simp only [b20E, hne, ite_false]
  rw [hturn, gram_congr (fun n hn => hgram n hn)]

/-- **The border data of the positive read at the pair, from the cell, with the letter-freeness
proved** (`S ≥ 3`).  The only supplied input is the paired end equality of the cell. -/
theorem b20_freeFirst_E' {S : ℕ+} (hS : 3 ≤ (S : ℕ))
    (O₁ : ProfileOcc b20Partner pairF 5) (O₂ : ProfileOcc b20Mate pairF 5)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 b20W ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20W) (cellN0 K - cellNp K)) *ᵥ x)) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 (b20E K hpaired)
      (fun _ => Operators.blk
        (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) 3 3 (2 + 1))
      1 := by
  obtain ⟨hT1, hT2⟩ := b20E_T hK hpaired
  obtain ⟨e1, e2⟩ := b20G_childSel O₂ O₂.r_pos hK
  have hcut := b20G_childCuts O₂ O₂.r_pos hK
  exact b20_freeFirst_E O₁ O₂ hK hpaired (fun i k => b20G_hB S hS i k)
    (fun τ i k => b20G_hT S hS hK.1 (by rw [e1]; rfl) (by rw [e2]; rfl) hcut (b20E K hpaired)
      hT1 hT2 τ i k)
    (fun j => b20G_hρ S hS j)


/-- **The paired end equality of the first child board of the mate.** -/
theorem b20_hpaired {O₂ : ProfileOcc b20Mate pairF 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY) :
    ∀ x, rhoRow 2 b20W ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20W) (cellN0 K - cellNp K)) *ᵥ x) := by
  obtain ⟨e1, e2⟩ := b20G_childSel O₂ O₂.r_pos hK
  have hY : IsPaddedInverse (mulMat 5 jtSeries) K pairC13 pairI23 := by
    have := hK.1
    rw [e1, e2] at this
    exact this
  exact cell_paired hY (b20G_childCuts O₂ O₂.r_pos hK)
    (fun i hi => (b20G_window_heads O₂ O₂.r_pos hK).2 i hi)


/-- **The border data of the positive read at the `N = 20` pair, `σ = 1`, with no supplied
input.**  For every `S ≥ 3` there are an occurrence `O₂` of the mate at `9`, end heads `E` (from the
first child board of the mate) and `B_1^+` such that `FreeFirstBorderDataAt` holds for the first
border of the mate: the source and the mate are `b20Partner`, `b20Mate`; the prime is `pairF`;
`p = 3`, `w = 2`. -/
theorem b20_freeFirst_all {S : ℕ+} (hS : 3 ≤ (S : ℕ)) :
    ∃ (O₂ : ProfileOcc b20Mate pairF 5) (E : EndHeads LambdaField 2 b20W)
      (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField),
      FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 1 := by
  obtain ⟨O₁, -⟩ := b20Partner_profileOcc
  obtain ⟨O₂, -⟩ := b20Mate_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := b20G_childBoard_exists O₂ O₂.r_pos
  exact ⟨O₂, b20E K (b20_hpaired hK), _,
    b20_freeFirst_E' hS O₁ O₂ hK (b20_hpaired hK)⟩

/-- **`hfree` at the pair.** -/
theorem b20_hfree : ∀ x, rhoRow 2 b20W ⬝ᵥ x = 0 →
    Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        3 3 (2 + 1) *ᵥ x =
      Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        18 18 (2 + 1) *ᵥ x := by
  obtain ⟨hf, -, hd, -, -⟩ := b20_basic
  obtain ⟨O₁, -⟩ := b20Partner_profileOcc
  obtain ⟨O₂, -⟩ := b20Mate_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := b20G_childBoard_exists O₂ O₂.r_pos
  have hS : 3 ≤ (((5 : ℕ).toPNat' : ℕ+) : ℕ) := by decide
  have hdata := b20_freeFirst_E' hS O₁ O₂ hK (b20_hpaired hK)
  have hlift := hlift_of_profileOcc hf O₂ (by norm_num) hd
  have hfree := freeFirst_at_of_border_data hf b20W_const hlift (b20E K (b20_hpaired hK)) _ 1
    hdata
  obtain ⟨hT1, -⟩ := b20E_T hK (b20_hpaired hK)
  intro x hx
  have := hfree x hx
  rw [hT1, ← b20G_T_plus O₂ O₂.r_pos hK] at this
  exact this


end SkewRestorationClock.Cell
