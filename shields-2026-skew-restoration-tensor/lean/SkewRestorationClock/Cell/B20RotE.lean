/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20RotE.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.B20RotMate
import SkewRestorationClock.Cell.B20E

/-!
# The end heads, the paired equality and `hfree` at the half-turn of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`, `lem:paired`; the read `σ = -1` of `(b20Partner, b20Mate)`).

The first child board `K` of the rotated mate `b20MateR` has selection `{2, 3}`, `{2, 4}`; its turn
`antiT K` is a board with the selection `{1, 3}`, `{2, 3}` of the cell of `pairMark`, so
`cell_paired` gives its paired end equality, and the turn relations of the heads give that of `K`
(`b20R_hpaired`).  `b20RE K` are the end heads of the rotated mate from the heads of `K`;
`b20R_freeFirst_all`: for every `S ≥ 3` the border data of the first border of the rotated mate;
`b20R_hfree`: on `ker ρ_W` the principal blocks of the projection of the proper board of the
rotated mate at `3` and at `18` act alike.  `b20RW_eq`: the series `W` of the rotated board is that
of the mate.


It witnesses the paired end equality and `eq:free-first` for the half-turn pair (`b20R_hfree`). The
conclusion of the first-head argument at `b20Mate` is `b20Mate_firstHeadBetween_direct`
(`N20bFirstDirect`), by computation; the hypotheses of the consumers are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

theorem b20MateR_profileOcc :
    ∃ O : ProfileOcc b20MateR pairF 5, ∃ i, i < O.r ∧ O.a (i + 1) = 6 := by
  obtain ⟨O, h1, -⟩ := Grid.profileOcc_of_flags b20MateR b20MateR_comp
  rw [← b20R_f_mate]
  exact ⟨O, h1⟩

theorem b20PartnerR_profileOcc :
    ∃ O : ProfileOcc b20PartnerR pairF 5, ∃ i, i < O.r ∧ O.a (i + 1) = 9 := by
  obtain ⟨O, h1, -⟩ := Grid.profileOcc_of_flags b20PartnerR b20PartnerR_comp
  rw [← b20R_f_partner]
  exact ⟨O, h1⟩

/-- **The paired end equality of the first child board of the rotated mate.** -/
theorem b20R_hpaired {O₂ : ProfileOcc b20MateR pairF 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY) :
    ∀ x, rhoRow 2 b20RW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20RW) (cellN0 K - cellNp K)) *ᵥ x) := by
  obtain ⟨e1, e2⟩ := b20RG_childSel O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  obtain ⟨hhead, hgram⟩ := b20RG_window_heads O₂ O₂.r_pos hK
  have hcut := b20RG_childCuts O₂ O₂.r_pos hK
  have hcutT : IsCut (antiT K) 3 := isCut_antiT_of K (by simpa using hcut)
  have hG := isUnit_det_gram (w := 2) b20RW_const
  have hs := gram_symm (w := 2) (K := LambdaField) b20RW
  have hY0 : IsPaddedInverse (mulMat 5 jtSeries) (antiT K) pairC13 pairI23 := by
    have h := isPaddedInverse_antiT hK.1
    rw [e1, e2] at h
    have m1 : Finset.map Fin.revPerm.toEmbedding
        ({⟨2, by omega⟩, ⟨4, by omega⟩} : Finset (Fin (5 + 1))) = pairC13 := by
      unfold pairC13; decide
    have m2 : Finset.map Fin.revPerm.toEmbedding
        ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (5 + 1))) = pairI23 := by
      unfold pairI23; decide
    rw [m1, m2] at h
    exact h
  have hb : boardW 5 (antiT K) jtSeries = boardW 5 K jtSeries := by
    unfold boardW wOf; rw [Operators.antiT_antiT]; ring
  have hW0 : ∀ i, i ≤ 2 → coeff i (boardW 5 (antiT K) jtSeries) = coeff i b20RW := by
    intro i hi; rw [hb]; exact hgram i hi
  have hp0 := cell_paired hY0 hcutT hW0
  have hgK : gram 2 (boardW 5 K jtSeries) = gram 2 b20RW := gram_congr hgram
  have hgK0 : gram 2 (boardW 5 (antiT K) jtSeries) = gram 2 b20RW := by rw [hb, hgK]
  -- the turn relations of the heads of `K` and of `antiT K`
  have ta := child_turn_head (w := 2) (p := 3) (s := 5) rfl hK.1 h0Y hlY hcut hcut
  have h0' : (0 : Fin (5 + 1)) ∉ IY.map Fin.revPerm.toEmbedding := by
    intro hm; rw [mem_map_rev, Fin.rev_zero] at hm; exact hlY hm
  have hl' : Fin.last 5 ∉ CY.map Fin.revPerm.toEmbedding := by
    intro hm; rw [mem_map_rev, Fin.rev_last] at hm; exact h0Y hm
  have tb := child_turn_head (w := 2) (p := 3) (s := 5) rfl (isPaddedInverse_antiT hK.1) h0' hl'
    hcutT hcutT
  rw [Operators.antiT_antiT] at tb
  rw [hgK] at ta
  rw [hgK0] at tb
  -- `ta : Np (antiT K) = adj G (N0 K)`, `tb : Np K = adj G (N0 (antiT K))`
  have e0 : cellN0 (antiT K) = adj (gram 2 b20RW) (cellNp K) := by
    have : adj (gram 2 b20RW) (cellNp K) = cellN0 (antiT K) := by
      change adj (gram 2 b20RW) (Operators.blk (projOp 5 K jtSeries) 3 3 (2 + 1)) = _
      rw [tb, adj_adj hG hs]
    exact this.symm
  have key : (cellN0 (antiT K) - cellNp (antiT K)) -
      adj (gram 2 b20RW) (cellN0 (antiT K) - cellNp (antiT K)) =
      (cellN0 K - cellNp K) - adj (gram 2 b20RW) (cellN0 K - cellNp K) := by
    have hNp : cellNp (antiT K) = adj (gram 2 b20RW) (cellN0 K) := ta
    rw [e0, hNp, adj_sub, adj_sub, adj_adj hG hs, adj_adj hG hs]
    abel
  intro x hx
  have := hp0 x hx
  rwa [key] at this

/-- **The end heads of the mate from the heads of the cell board `K`.** -/
noncomputable def b20RE (K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
    (hpaired : ∀ x, rhoRow 2 b20RW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20RW) (cellN0 K - cellNp K)) *ᵥ x)) :
    EndHeads LambdaField 2 b20RW where
  A σ := if σ = 1 then cellN0 K else adj (gram 2 b20RW) (cellNp K)
  T σ := if σ = 1 then cellNp K else adj (gram 2 b20RW) (cellN0 K)
  turn := by
    have hG := isUnit_det_gram (w := 2) b20RW_const
    have hs := gram_symm (w := 2) (K := LambdaField) b20RW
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
board of the mate; the end heads are those of `b20RE K`.  Supplied: the paired end equality of the
cell and the letter-freeness of the head matrices. -/
theorem b20R_freeFirst_E {S : ℕ+}
    (O₁ : ProfileOcc b20PartnerR pairF 5) (O₂ : ProfileOcc b20MateR pairF 5)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 b20RW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20RW) (cellN0 K - cellNp K)) *ᵥ x))
    (hB : ∀ i k, LetterFree S (Operators.blk
      (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 3 3 (2 + 1) i k))
    (hT : ∀ τ i k, LetterFree S ((b20RE K hpaired).T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 b20RW j / rhoRow 2 b20RW (Fin.last 2))) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 (b20RE K hpaired)
      (fun _ => Operators.blk
        (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 3 3 (2 + 1))
      1 := by
  obtain ⟨hhead, hgram⟩ := b20RG_window_heads O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  have hcut := b20RG_childCuts O₂ O₂.r_pos hK
  obtain ⟨e1, e2⟩ := b20RG_childSel O₂ O₂.r_pos hK
  refine b20R_freeFirst_final O₁ O₂ (b20RE K hpaired) _ hB hT hρ ?_ rfl ?_
  · simp only [b20RE, ite_true]
    exact hhead.symm
  · intro LY hLY
    have hKU : LY = K := by
      have h2 : IsPaddedInverse (mulMat 5 jtSeries) K
          ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (5 + 1)))
          ({⟨2, by omega⟩, ⟨4, by omega⟩} : Finset (Fin (5 + 1))) := by
        rw [← e1, ← e2]; exact hK.1
      exact hLY.unique h2
    subst hKU
    have hturn := child_turn_head (w := 2) (p := 3) (s := 5) rfl hK.1 h0Y hlY hcut hcut
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    refine ⟨by simp [b20RE], ?_⟩
    simp only [b20RE, hne, ite_false]
    rw [hturn, gram_congr (fun n hn => hgram n hn)]


/-- The terminal heads of `b20RE K` are the blocks of `K` and of its turn at `p`. -/
theorem b20RE_T {O₂ : ProfileOcc b20MateR pairF 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 b20RW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20RW) (cellN0 K - cellNp K)) *ᵥ x)) :
    (b20RE K hpaired).T 1 = Operators.blk (projOp 5 K jtSeries) 3 3 (2 + 1) ∧
      (b20RE K hpaired).T (-1) = Operators.blk (projOp 5 (antiT K) jtSeries) 3 3 (2 + 1) := by
  obtain ⟨-, hgram⟩ := b20RG_window_heads O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  have hcut := b20RG_childCuts O₂ O₂.r_pos hK
  have hturn := child_turn_head (w := 2) (p := 3) (s := 5) rfl hK.1 h0Y hlY hcut hcut
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨by simp [b20RE], ?_⟩
  simp only [b20RE, hne, ite_false]
  rw [hturn, gram_congr (fun n hn => hgram n hn)]

/-- **The border data of the positive read at the pair, from the cell, with the letter-freeness
proved** (`S ≥ 3`).  The only supplied input is the paired end equality of the cell. -/
theorem b20R_freeFirst_E' {S : ℕ+} (hS : 3 ≤ (S : ℕ))
    (O₁ : ProfileOcc b20PartnerR pairF 5) (O₂ : ProfileOcc b20MateR pairF 5)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 b20RW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 b20RW) (cellN0 K - cellNp K)) *ᵥ x)) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 (b20RE K hpaired)
      (fun _ => Operators.blk
        (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 3 3 (2 + 1))
      1 := by
  obtain ⟨hT1, hT2⟩ := b20RE_T hK hpaired
  obtain ⟨e1, e2⟩ := b20RG_childSel O₂ O₂.r_pos hK
  have hcut := b20RG_childCuts O₂ O₂.r_pos hK
  exact b20R_freeFirst_E O₁ O₂ hK hpaired (fun i k => b20RG_hB S hS i k)
    (fun τ i k => b20RG_hT S hS hK.1 (by rw [e1]; rfl) (by rw [e2]; rfl) hcut (b20RE K hpaired)
      hT1 hT2 τ i k)
    (fun j => b20RG_hρ S hS j)


/-- **The border data of the positive read of the half-turn pair, with no supplied input.**  For
every `S ≥ 3` there are an occurrence `O₂` of the rotated mate at `6`, end heads `E` (from the first
child board of the mate) and `B_1^+` such that `FreeFirstBorderDataAt` holds for the first border of
the rotated mate: the source and the mate are `b20PartnerR`, `b20MateR`; the prime is `pairF`;
`p = 3`, `w = 2`. -/
theorem b20R_freeFirst_all {S : ℕ+} (hS : 3 ≤ (S : ℕ)) :
    ∃ (O₂ : ProfileOcc b20MateR pairF 5) (E : EndHeads LambdaField 2 b20RW)
      (B1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField),
      FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 E B1 1 := by
  obtain ⟨O₁, -⟩ := b20PartnerR_profileOcc
  obtain ⟨O₂, -⟩ := b20MateR_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := b20RG_childBoard_exists rfl O₂ O₂.r_pos
  exact ⟨O₂, b20RE K (b20R_hpaired hK), _,
    b20R_freeFirst_E' hS O₁ O₂ hK (b20R_hpaired hK)⟩

/-- **`hfree` at the pair.** -/
theorem b20R_hfree : ∀ x, rhoRow 2 b20RW ⬝ᵥ x = 0 →
    Operators.blk (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries)
        3 3 (2 + 1) *ᵥ x =
      Operators.blk (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries)
        18 18 (2 + 1) *ᵥ x := by
  obtain ⟨hf, -, hd, -, -⟩ := b20R_basic
  obtain ⟨O₁, -⟩ := b20PartnerR_profileOcc
  obtain ⟨O₂, -⟩ := b20MateR_profileOcc
  obtain ⟨K, CY, IY, hK⟩ := b20RG_childBoard_exists rfl O₂ O₂.r_pos
  have hS : 3 ≤ (((5 : ℕ).toPNat' : ℕ+) : ℕ) := by decide
  have hdata := b20R_freeFirst_E' hS O₁ O₂ hK (b20R_hpaired hK)
  have hlift := hlift_of_profileOcc hf O₂ (by norm_num) hd
  have hfree := freeFirst_at_of_border_data hf b20RW_const hlift (b20RE K (b20R_hpaired hK)) _ 1
    hdata
  obtain ⟨hT1, -⟩ := b20RE_T hK (b20R_hpaired hK)
  intro x hx
  have := hfree x hx
  rw [hT1, ← b20RG_T_plus O₂ O₂.r_pos hK] at this
  exact this


end SkewRestorationClock.Cell
