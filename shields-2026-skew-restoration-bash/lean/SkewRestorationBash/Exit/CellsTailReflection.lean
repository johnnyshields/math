import SkewRestorationBash.Exit.CellsTailBlock
import SkewRestorationBash.Exit.CellsHeadBoard
import SkewRestorationBash.Exit.CellsTerminalHead
import SkewRestorationBash.Exit.CellsBoardTurn
import SkewRestorationBash.Exit.CellsInitialEq
import SkewRestorationBash.Exit.CellsHeadBlock
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary

/-
# Reflection of the child's proper inverse between the two directions

The terminal proper block of the child of a receipt read from the top, and the initial proper block
of the child of a receipt read from the bottom, are half-turns of each other when the words of the
components are reversals.  `tail_block_board` is the terminal analog of `head_block_board`;
`words_reversal_of_rotate` states the reversal of the words; `receipt_initial_turn_eq_terminal`
and `receipt_initial_turn_eq_terminal_of_words` assemble the block equality.
-/

open scoped Matrix
namespace SkewRestorationBash
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

/-- The terminal `w + 1` block of a negative inverse restricted to the positions `p..N`, behind a
square cut at `p`, is the physical inverse of a weak board whose flags are the retained positions. -/
theorem tail_block_board {m N w p : ℕ} (rows cols : Fin m ↪ Fin (N + 1))
    (B : Matrix (Fin m) (Fin m) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) p)
    (hN : p + w = N) :
    ∃ Ib : OrdinaryGapBoard (physicalRawMatrix (w + 1)),
      Ib.physicalInverse = (embeddedNegativeInverse rows cols B).submatrix
        (strideWindow (a := p) (by omega : p + (w + 1) ≤ N + 1))
        (strideWindow (a := p) (by omega : p + (w + 1) ≤ N + 1)) ∧
      (∀ x : Fin (w + 1), x ∈ Ib.rows ↔ ∃ i, (rows i).val = p + x.val) ∧
      (∀ x : Fin (w + 1), x ∈ Ib.cols ↔ ∃ j, (cols j).val = p + x.val) := by
  classical
  obtain ⟨s₁, e₁, f₁⟩ := tail_block_props rows cols B hAB hBA hcut hN
  set Q := (embeddedNegativeInverse rows cols B).submatrix
    (strideWindow (a := p) (by omega : p + (w + 1) ≤ N + 1))
    (strideWindow (a := p) (by omega : p + (w + 1) ≤ N + 1)) with hQ
  let R : Finset (Fin (w + 1)) := Finset.univ.filter fun x => ∃ i, (rows i).val = p + x.val
  let C : Finset (Fin (w + 1)) := Finset.univ.filter fun x => ∃ j, (cols j).val = p + x.val
  have hRm : ∀ x, x ∈ R ↔ ∃ i, (rows i).val = p + x.val := by simp [R]
  have hCm : ∀ x, x ∈ C ↔ ∃ j, (cols j).val = p + x.val := by simp [C]
  have hsC : ∀ c r, c ∉ C → Q c r = 0 := fun c r hc => by
    by_contra h; exact hc ((hCm c).mpr (s₁ c r h).1)
  have hsR : ∀ c r, r ∉ R → Q c r = 0 := fun c r hr => by
    by_contra h; exact hr ((hRm r).mpr (s₁ c r h).2)
  let inv : Matrix C R CohField := Matrix.of fun c r => -Q c r
  have hraw : (physicalRawMatrix (w + 1)).submatrix (Function.Embedding.subtype (· ∈ R))
      (Function.Embedding.subtype (· ∈ C)) * inv = 1 := by
    ext x x'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Function.Embedding.coe_subtype, inv,
      Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
    have h := e₁ x x' ((hRm x).mp x.2) ((hRm x').mp x'.2)
    have hs : ∑ c : C, physicalRawMatrix (w + 1) (x : Fin (w + 1)) c * Q c x' =
        ∑ c, physicalRawMatrix (w + 1) (x : Fin (w + 1)) c * Q c x' := by
      rw [Finset.sum_coe_sort C (fun c => physicalRawMatrix (w + 1) (x : Fin (w + 1)) c * Q c x')]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      rw [hsC c x' hc, mul_zero]
    rw [hs, h, neg_neg]
    by_cases hxx : x = x'
    · subst hxx; simp
    · have : (x : Fin (w + 1)) ≠ x' := fun h' => hxx (Subtype.ext h')
      simp [Matrix.one_apply, hxx, this]
  have hinvraw : inv * (physicalRawMatrix (w + 1)).submatrix
      (Function.Embedding.subtype (· ∈ R)) (Function.Embedding.subtype (· ∈ C)) = 1 := by
    ext c c'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Function.Embedding.coe_subtype, inv,
      Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    have h := f₁ c c' ((hCm c).mp c.2) ((hCm c').mp c'.2)
    have hs : ∑ r : R, Q c r * physicalRawMatrix (w + 1) (r : Fin (w + 1)) c' =
        ∑ r, Q c r * physicalRawMatrix (w + 1) r c' := by
      rw [Finset.sum_coe_sort R (fun r => Q c r * physicalRawMatrix (w + 1) r c')]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      rw [hsR c r hr, zero_mul]
    rw [hs, h, neg_neg]
    by_cases hcc : c = c'
    · subst hcc; simp
    · have : (c : Fin (w + 1)) ≠ c' := fun h' => hcc (Subtype.ext h')
      simp [Matrix.one_apply, hcc, this]
  refine ⟨⟨R, C, inv, hraw, hinvraw⟩, ?_, hRm, hCm⟩
  apply Matrix.ext
  intro x y
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ R
    · change embeddedNegativeInverse (Function.Embedding.subtype (· ∈ R))
        (Function.Embedding.subtype (· ∈ C)) inv x y = Q x y
      have := embedded_entry_at_flags (Function.Embedding.subtype (· ∈ R))
        (Function.Embedding.subtype (· ∈ C)) inv ⟨x, hx⟩ ⟨y, hy⟩
      change embeddedNegativeInverse _ _ inv x y = _ at this
      rw [this]; simp [inv]
    · rw [OrdinaryGapBoard.input_absent _ hy, hsR x y hy]
  · rw [OrdinaryGapBoard.output_absent _ hx, hsC x y hx]



/-- **Reversal of the children's words.**  If the terminal words of `Y` at `p ≤ x < p + w` are those
of a connected `E` of span `p + w`, and the initial words of `Y'` at `1 ≤ x ≤ w` are those of the
half-turn of `E`, then the initial words of `Y'` are the reversals of the terminal words of `Y`:
`Xw Y' i = Yw Y (p + w - i)` and `Yw Y' i = Xw Y (p + w - i)` for `1 ≤ i ≤ w`. -/
theorem words_reversal_of_rotate {E Y Y' : Diagram} (hE : IsConnectedSkew E) {p w : ℕ}
    (hS : span E = p + w)
    (hY : ∀ x : ℕ, p ≤ x → x < p + w →
      Xw Y (x : ℤ) = Xw E (x : ℤ) ∧ Yw Y (x : ℤ) = Yw E (x : ℤ))
    (hY' : ∀ x : ℕ, 1 ≤ x → x ≤ w →
      Xw Y' (x : ℤ) = Xw (rotate E) (x : ℤ) ∧ Yw Y' (x : ℤ) = Yw (rotate E) (x : ℤ)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ w →
      Xw Y' (i : ℤ) = Yw Y ((p + w - i : ℕ) : ℤ) ∧ Yw Y' (i : ℤ) = Xw Y ((p + w - i : ℕ) : ℤ) := by
  intro i hi1 hiw
  have hk : ((p + w - i : ℕ) : ℤ) = (span E : ℤ) - (i : ℤ) := by
    rw [hS]; push_cast [Nat.cast_sub (by omega : i ≤ p + w)]; ring
  have hlt : p + w - i < p + w := by omega
  have hge : p ≤ p + w - i := by omega
  obtain ⟨h1, h2⟩ := hY' i hi1 hiw
  obtain ⟨g1, g2⟩ := hY (p + w - i) hge hlt
  refine ⟨?_, ?_⟩
  · rw [h1, Xw_rotate_eq hE (by omega) (by rw [hS]; omega), g2, hk]
  · rw [h2, Yw_rotate_eq hE (by omega) (by rw [hS]; omega), g1, hk]

/-- **The reflection of the proper inverse of a child between the two directions.**  The terminal
proper block of the child of `AE` is the half-turn of the initial proper block of the child of `AR`,
when the words of the second at `1..w` are the reversals of those of the first at `p..p+w-1`
(`Xw Y' i = Yw Y (S - i)`, `Yw Y' i = Xw Y (S - i)`).  Both blocks are physical inverses of weak
boards (`tail_block_board`, `head_block_board`) whose flags are those words, and boards with
reversed flags are half-turns of each other (`physical_board_turn_of_flags`). -/
theorem receipt_initial_turn_eq_terminal {η : MarkedInner} {D D' : Diagram} {n n' c c' l l' : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hTop' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    {hw' : c' + ((η.period.toNat + η.width) + 1) ≤ n' + 1}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hp : 0 < η.period.toNat)
    (AE : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw)
    (AR : CentralOccupiedGridReceipt η (c := c') (l := l') hTop' hw')
    (hlow : HasSquareCutBefore (fun i => (AR.border.rows (Sum.inl i)).val)
      (fun i => (AR.border.cols (Sum.inl i)).val) (η.width + 1))
    (hup : HasSquareCutBefore (fun i => (AE.border.rows (Sum.inl i)).val)
      (fun i => (AE.border.cols (Sum.inl i)).val) η.period.toNat)
    (hrev : ∀ YE ∈ edgeComponents (SkewRibbonPeriod.interior D),
      ∀ YR ∈ edgeComponents (SkewRibbonPeriod.interior D'),
      span YE = η.period.toNat + η.width → span YR = η.period.toNat + η.width →
      ∀ i : ℕ, 1 ≤ i → i ≤ η.width →
        Xw YR (i : ℤ) = Yw YE ((η.period.toNat + η.width - i : ℕ) : ℤ) ∧
        Yw YR (i : ℤ) = Xw YE ((η.period.toNat + η.width - i : ℕ) : ℤ)) :
    ordinaryCapTurn (AR.cell.window.proper.submatrix
        (strideWindow (a := 0) (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (a := 0) (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))) =
      AE.cell.window.proper.submatrix
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1)) := by
  classical
  have p1 : AE.cell.window.proper = _ := AE.readout.2.2.2
  have p2 : AR.cell.window.proper = _ := AR.readout.2.2.2
  rw [p1, p2]
  obtain ⟨Tb, hTb, hTr, hTc⟩ := tail_block_board (N := η.period.toNat + η.width) (w := η.width)
    (p := η.period.toNat) (Function.Embedding.inl.trans AE.border.rows)
    (Function.Embedding.inl.trans AE.border.cols) AE.border.inverse AE.border.raw_mul
    AE.border.mul_raw hup rfl
  obtain ⟨Ib, hIb, hIr, hIc⟩ := head_block_board (N := η.period.toNat + η.width) (w := η.width)
    (Function.Embedding.inl.trans AR.border.rows) (Function.Embedding.inl.trans AR.border.cols)
    AR.border.inverse AR.border.raw_mul AR.border.mul_raw hlow (by omega)
  obtain ⟨YE, hYE, hYEc, hsE, hflE⟩ := receipt_all_flags hD AE
  obtain ⟨YR, hYR, hYRc, hsR, hflR⟩ := receipt_all_flags hD' AR
  obtain ⟨t1, t2⟩ := receipt_no_flag_top AE
  have hrv := hrev YE hYE YR hYR hsE hsR
  have hb := physical_board_turn_of_flags Tb Ib (fun i => ?_) (fun i => ?_)
  · rw [← hTb, ← hIb]; exact hb
  · -- rows of the initial board are the reversed columns of the tail board
    rw [hIr i, hTc i.rev]
    change (∃ j, (AR.border.rows (Sum.inl j)).val = i.val) ↔
      ∃ j, (AE.border.cols (Sum.inl j)).val = η.period.toNat + i.rev.val
    by_cases h0 : i.val = 0
    · constructor
      · rintro ⟨j, hj⟩
        exact absurd ⟨j, by simpa [h0] using hj⟩ (receipt_no_row_zero AR)
      · rintro ⟨j, hj⟩
        exfalso
        apply t2
        refine ⟨j, ?_⟩
        have : (AE.border.cols (Sum.inl j)).val = η.period.toNat + (η.width - i.val) := by
          simpa [Fin.val_rev] using hj
        rw [this, h0]; omega
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero h0
      have hiw : i.val ≤ η.width := Nat.le_of_lt_succ i.isLt
      have hxR := (hflR i.val hi1 (by omega)).1
      have hxE := (hflE (η.period.toNat + (η.width - i.val)) (by omega) (by omega)).2
      have hrw := (hrv i.val hi1 hiw).1
      have e : η.period.toNat + η.width - i.val = η.period.toNat + (η.width - i.val) := by omega
      rw [e] at hrw
      have hrr : (∃ j, (AE.border.cols (Sum.inl j)).val = η.period.toNat + (Fin.rev i).val) ↔
          (∃ j, (AE.border.cols (Sum.inl j)).val = η.period.toNat + (η.width - i.val)) := by
        simp [Fin.val_rev]
      rw [hrr, hxR, hxE, hrw]
  · rw [hIc i, hTr i.rev]
    change (∃ j, (AR.border.cols (Sum.inl j)).val = i.val) ↔
      ∃ j, (AE.border.rows (Sum.inl j)).val = η.period.toNat + i.rev.val
    by_cases h0 : i.val = 0
    · constructor
      · rintro ⟨j, hj⟩
        exact absurd ⟨j, by simpa [h0] using hj⟩ (receipt_no_col_zero AR)
      · rintro ⟨j, hj⟩
        exfalso
        apply t1
        refine ⟨j, ?_⟩
        have : (AE.border.rows (Sum.inl j)).val = η.period.toNat + (η.width - i.val) := by
          simpa [Fin.val_rev] using hj
        rw [this, h0]; omega
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero h0
      have hiw : i.val ≤ η.width := Nat.le_of_lt_succ i.isLt
      have hxR := (hflR i.val hi1 (by omega)).2
      have hxE := (hflE (η.period.toNat + (η.width - i.val)) (by omega) (by omega)).1
      have hrw := (hrv i.val hi1 hiw).2
      have e : η.period.toNat + η.width - i.val = η.period.toNat + (η.width - i.val) := by omega
      rw [e] at hrw
      have hrr : (∃ j, (AE.border.rows (Sum.inl j)).val = η.period.toNat + (Fin.rev i).val) ↔
          (∃ j, (AE.border.rows (Sum.inl j)).val = η.period.toNat + (η.width - i.val)) := by
        simp [Fin.val_rev]
      rw [hrr, hxR, hxE, hrw]


/-- The reflection of the child's proper inverse, from the words of the two receipts' components. -/
theorem receipt_initial_turn_eq_terminal_of_words {η : MarkedInner} {D D' E : Diagram}
    {n n' c c' l l' : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hTop' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    {hw' : c' + ((η.period.toNat + η.width) + 1) ≤ n' + 1}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hE : IsConnectedSkew E)
    (hp : 0 < η.period.toNat) (hEs : span E = η.period.toNat + η.width)
    (AE : CentralOccupiedGridReceipt η (c := c) (l := l) hTop hw)
    (AR : CentralOccupiedGridReceipt η (c := c') (l := l') hTop' hw')
    (hlow : HasSquareCutBefore (fun i => (AR.border.rows (Sum.inl i)).val)
      (fun i => (AR.border.cols (Sum.inl i)).val) (η.width + 1))
    (hup : HasSquareCutBefore (fun i => (AE.border.rows (Sum.inl i)).val)
      (fun i => (AE.border.cols (Sum.inl i)).val) η.period.toNat)
    (hwE : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D),
      span Y = η.period.toNat + η.width →
      ∀ x : ℕ, η.period.toNat ≤ x → x < η.period.toNat + η.width →
        Xw Y (x : ℤ) = Xw E (x : ℤ) ∧ Yw Y (x : ℤ) = Yw E (x : ℤ))
    (hwR : ∀ Y' ∈ edgeComponents (SkewRibbonPeriod.interior D'),
      span Y' = η.period.toNat + η.width →
      ∀ x : ℕ, 1 ≤ x → x ≤ η.width →
        Xw Y' (x : ℤ) = Xw (rotate E) (x : ℤ) ∧ Yw Y' (x : ℤ) = Yw (rotate E) (x : ℤ)) :
    ordinaryCapTurn (AR.cell.window.proper.submatrix
        (strideWindow (a := 0) (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (a := 0) (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))) =
      AE.cell.window.proper.submatrix
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))
        (strideWindow (a := η.period.toNat) (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1)) :=
  receipt_initial_turn_eq_terminal hD hD' hp AE AR hlow hup
    (fun YE hYE YR hYR hsE hsR i hi1 hiw =>
      words_reversal_of_rotate hE hEs (hwE YE hYE hsE) (hwR YR hYR hsR) i hi1 hiw)

end SkewRestorationBash
