/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitFlagsEqual
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedWide
import SkewRestorationBash.Exit.TwoTailSplitPinCut
import SkewRestorationBash.Exit.CellsBoardCut
import SkewRestorationBash.Exit.RibbonLiveWindowNative
import SkewRestorationBash.MaximalPacketProjection
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCapWords

/-!
# The middle block of the pin window against the cap, from the middle band

Two boards of the physical raw matrix, normalized in a common lower triangular gauge, with square
cuts of their inverses at `l` and at `u`, have the same row and column flags on `l ≤ x < u` as
soon as their normalized inverses agree on the upper triangle `{l ≤ x ≤ y < u}` of the middle
block.  The normalized inverse of a window is the conjugate of the physical inverse by the
gauge, which is lower triangular, so on the middle block the conjugate sees only the middle block
of the physical inverse once the two cuts isolate it: no entry of the leading block and no entry
of the trailing block enters, and nothing is assumed of the gauge beyond triangularity.  The
cap and the first pin of a read are normalized in the same cap gauge of the whole, so there is
no gauge-block hypothesis to carry.

Both cuts are needed.  With only one of them the middle band does not determine the flags: a
finite-field enumeration of small boards finds pairs with equal middle bands and different middle
flags.

The cuts of a window board are the cuts of the whole normalized inverse at the absolute positions,
which are the square cuts of the diagram (`emptyRibbonPhysicalQ_cut`).  From the middle band of the
wide mark (`TtsSplitZeroMarkEqualWide`) and the square cuts of the mate before the two end
components, at the cap and at the first interior pin, `TtsEqMiddleFlags` follows
(`tts_EqMiddleFlags_of_wide`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section CutConj

variable {n : ℕ} {K : Type*} [Ring K]

/-- A matrix with a square cut at `L` keeps it under conjugation by lower triangular matrices. -/
theorem cut_conj_lower {A B D : Matrix (Fin n) (Fin n) K}
    (hA : ∀ i j : Fin n, i < j → A i j = 0) (hB : ∀ i j : Fin n, i < j → B i j = 0) {L : ℕ}
    (hD : ∀ i j : Fin n, i.val < L → L ≤ j.val → D i j = 0) :
    ∀ i j : Fin n, i.val < L → L ≤ j.val → (A * D * B) i j = 0 := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hbj : b < j
  · rw [hB b j hbj, mul_zero]
  · have hLb : L ≤ b.val := le_trans hj (not_lt.mp hbj)
    have : (A * D) i b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hia : i < a
      · rw [hA i a hia, zero_mul]
      · have : a.val < L := lt_of_le_of_lt (not_lt.mp hia) hi
        rw [hD a b this hLb, mul_zero]
    rw [this, zero_mul]

/-- **Vanishing on the middle upper triangle of a conjugate gives vanishing of the matrix.**
For lower triangular `Gm`, `Gi` with `Gm * Gi = 1`, a matrix `D` with square cuts at `l` and `u`
whose conjugate `Gi * D * Gm` vanishes on `{l ≤ x ≤ y < u}` vanishes there itself. -/
theorem middle_upper_zero {Gm Gi D : Matrix (Fin n) (Fin n) K}
    (hGG : Gm * Gi = 1)
    (hGl : ∀ i j : Fin n, i < j → Gm i j = 0) (hGil : ∀ i j : Fin n, i < j → Gi i j = 0)
    {l u : ℕ}
    (hcl : ∀ i j : Fin n, i.val < l → l ≤ j.val → D i j = 0)
    (hcu : ∀ i j : Fin n, i.val < u → u ≤ j.val → D i j = 0)
    (hX : ∀ x y : Fin n, l ≤ x.val → x ≤ y → y.val < u → (Gi * D * Gm) x y = 0) :
    ∀ x y : Fin n, l ≤ x.val → x ≤ y → y.val < u → D x y = 0 := by
  intro x y hlx hxy hyu
  have hDX : D = Gm * (Gi * D * Gm) * Gi := by
    calc D = (Gm * Gi) * D * (Gm * Gi) := by rw [hGG, Matrix.one_mul, Matrix.mul_one]
      _ = Gm * (Gi * D * Gm) * Gi := by simp only [Matrix.mul_assoc]
  have hXl := cut_conj_lower hGil hGl hcl
  have hXu := cut_conj_lower hGil hGl hcu
  rw [hDX, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hyb : b < y
  · rw [hGil b y hyb, mul_zero]
  · have hlb : l ≤ b.val := le_trans (le_trans hlx (Fin.le_def.mp hxy)) (not_lt.mp hyb)
    have : (Gm * (Gi * D * Gm)) x b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hxa : x < a
      · rw [hGl x a hxa, zero_mul]
      · by_cases hal : a.val < l
        · rw [hXl a b hal hlb, mul_zero]
        · by_cases hbu : u ≤ b.val
          · have hau : a.val < u := lt_of_le_of_lt (le_trans (not_lt.mp hxa) hxy) hyu
            rw [hXu a b hau hbu, mul_zero]
          · have hbu' : b.val < u := not_le.mp hbu
            rw [hX a b (not_lt.mp hal)
              (le_trans (not_lt.mp hxa) (le_trans hxy (not_lt.mp hyb))) hbu', mul_zero]
    rw [this, zero_mul]

end CutConj

section BoardFlags

variable {w : ℕ}

/-- **The flags of a board on a middle block, read off the upper triangle of its inverse.**
Two boards of the physical raw matrix whose inverses have square cuts at `l` (for the input
flags) and `u` (for the output flags) and agree on `{l ≤ x ≤ y < u}` have the same row and
column flags on `l ≤ x < u`. -/
theorem board_middle_flags_of_inverse (T₁ T₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    {l u : ℕ}
    (hl₁ : ∀ i j : Fin (w + 1), i.val < l → l ≤ j.val → T₁.physicalInverse i j = 0)
    (hl₂ : ∀ i j : Fin (w + 1), i.val < l → l ≤ j.val → T₂.physicalInverse i j = 0)
    (hu₁ : ∀ i j : Fin (w + 1), i.val < u → u ≤ j.val → T₁.physicalInverse i j = 0)
    (hu₂ : ∀ i j : Fin (w + 1), i.val < u → u ≤ j.val → T₂.physicalInverse i j = 0)
    (hD : ∀ x y : Fin (w + 1), l ≤ x.val → x ≤ y → y.val < u →
      T₁.physicalInverse x y = T₂.physicalInverse x y) :
    ∀ x : Fin (w + 1), l ≤ x.val → x.val < u →
      (x ∈ T₁.rows ↔ x ∈ T₂.rows) ∧ (x ∈ T₁.cols ↔ x ∈ T₂.cols) := by
  intro x hlx hxu
  have hneg : (-1 : CohField) ≠ 0 := by simp
  constructor
  · have h1 := ordinary_board_row_indicator T₁ x
    have h2 := ordinary_board_row_indicator T₂ x
    have heq : (physicalRawMatrix (w + 1) * T₁.physicalInverse) x x =
        (physicalRawMatrix (w + 1) * T₂.physicalInverse) x x := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hxk : x < k
      · rw [physical_raw_lower w hxk, zero_mul, zero_mul]
      · by_cases hkl : k.val < l
        · rw [hl₁ k x hkl hlx, hl₂ k x hkl hlx]
        · rw [hD k x (not_lt.mp hkl) (not_lt.mp hxk) hxu]
    rw [h1, h2] at heq
    by_cases ha : x ∈ T₁.rows <;> by_cases hb : x ∈ T₂.rows <;> simp_all
  · have h1 := ordinary_board_col_indicator T₁ x
    have h2 := ordinary_board_col_indicator T₂ x
    have heq : (T₁.physicalInverse * physicalRawMatrix (w + 1)) x x =
        (T₂.physicalInverse * physicalRawMatrix (w + 1)) x x := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hxk : x ≤ k
      · by_cases hku : u ≤ k.val
        · rw [hu₁ x k hxu hku, hu₂ x k hxu hku]
        · rw [hD x k hlx hxk (not_le.mp hku)]
      · rw [physical_raw_lower w (not_le.mp hxk), mul_zero, mul_zero]
    rw [h1, h2] at heq
    by_cases ha : x ∈ T₁.cols <;> by_cases hb : x ∈ T₂.cols <;> simp_all

/-- **The block-localized band-to-flag lemma.**  Two boards of the physical raw matrix normalized
in a common lower triangular gauge, with square cuts of their inverses at `l` and at `u`, whose
normalized inverses agree on `{l ≤ x ≤ y < u}` (the upper triangle of the middle block), have the
same row and column flags on `l ≤ x < u`.  Neither the leading block nor the trailing block of
the normalized inverse enters, and no hypothesis on the gauge beyond triangularity is used. -/
theorem board_middle_flags_of_band
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (hGl : ∀ i j : Fin (w + 1), i < j →
      (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j = 0)
    (hGil : ∀ i j : Fin (w + 1), i < j →
      (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j = 0)
    (T₁ T₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1))) {l u : ℕ}
    (hl₁ : ∀ i j : Fin (w + 1), i.val < l → l ≤ j.val → T₁.physicalInverse i j = 0)
    (hl₂ : ∀ i j : Fin (w + 1), i.val < l → l ≤ j.val → T₂.physicalInverse i j = 0)
    (hu₁ : ∀ i j : Fin (w + 1), i.val < u → u ≤ j.val → T₁.physicalInverse i j = 0)
    (hu₂ : ∀ i j : Fin (w + 1), i.val < u → u ≤ j.val → T₂.physicalInverse i j = 0)
    (hband : ∀ x y : Fin (w + 1), l ≤ x.val → x ≤ y → y.val < u →
      normalizedInverse G T₁.physicalInverse x y = normalizedInverse G T₂.physicalInverse x y) :
    ∀ x : Fin (w + 1), l ≤ x.val → x.val < u →
      (x ∈ T₁.rows ↔ x ∈ T₂.rows) ∧ (x ∈ T₁.cols ↔ x ∈ T₂.cols) := by
  have hD : ∀ x y : Fin (w + 1), l ≤ x.val → x ≤ y → y.val < u →
      (T₂.physicalInverse - T₁.physicalInverse) x y = 0 := by
    refine middle_upper_zero (Gm := (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField))
      (Gi := (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) (Units.mul_inv G) hGl hGil
      (fun i j hi hj => ?_) (fun i j hi hj => ?_) (fun x y hx hxy hy => ?_)
    · simp only [Matrix.sub_apply, hl₁ i j hi hj, hl₂ i j hi hj, sub_self]
    · simp only [Matrix.sub_apply, hu₁ i j hi hj, hu₂ i j hi hj, sub_self]
    · have h := hband x y hx hxy hy
      simp only [normalizedInverse] at h
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, ← sub_eq_zero.mpr h.symm]
  refine board_middle_flags_of_inverse T₁ T₂ hl₁ hl₂ hu₁ hu₂ (fun x y hx hxy hy => ?_)
  have := hD x y hx hxy hy
  rw [Matrix.sub_apply, sub_eq_zero] at this
  exact this.symm

/-- Equal prefix counts of a board give the square cut of its physical inverse. -/
theorem board_inverse_cut_of_prefix_counts (T : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    {L : ℕ} (hp : (T.rows.filter (fun i => i.val < L)).card =
      (T.cols.filter (fun i => i.val < L)).card) :
    ∀ i j : Fin (w + 1), i.val < L → L ≤ j.val → T.physicalInverse i j = 0 := by
  obtain ⟨e, he⟩ := gapBoard_cut_of_prefix_counts T (gapBoard_card_eq T) hp
  exact fun i j hi hj => gapBoard_cut_inverse_zero T e he i j hi hj

/-- A square cut of the normalized inverse of a board in a lower triangular gauge is a square cut
of its physical inverse. -/
theorem board_inverse_cut_of_band
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (hGl : ∀ i j : Fin (w + 1), i < j →
      (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j = 0)
    (hGil : ∀ i j : Fin (w + 1), i < j →
      (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j = 0)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) {L : ℕ}
    (hband : ∀ i j : Fin (w + 1), i.val < L → L ≤ j.val → normalizedInverse G P i j = 0) :
    ∀ i j : Fin (w + 1), i.val < L → L ≤ j.val → P i j = 0 := by
  have hP : P = (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) * normalizedInverse G P *
      (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
    have h1 : (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *
        (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) = 1 := Units.mul_inv G
    simp only [normalizedInverse]
    calc P = (↑G * ↑G⁻¹) * P * (↑G * ↑G⁻¹) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  intro i j hi hj
  rw [hP]
  exact cut_conj_lower hGl hGil hband i j hi hj

/-- A square cut of the whole inverse at the absolute position `a + l`, seen through the window of
size `d` at offset `a`, is a square cut of the window at the relative position `l`. -/
theorem window_cut_of_whole {n a d l : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)
    (h : a + d ≤ n + 1)
    (hQ : ∀ i j : Fin (n + 1), i.val < a + l → a + l ≤ j.val → Q i j = 0) :
    ∀ i j : Fin d, i.val < l → l ≤ j.val →
      (Q.submatrix (strideWindow h) (strideWindow h)) i j = 0 := by
  intro i j hi hj
  exact hQ _ _ (by change a + i.val < a + l; omega) (by change a + l ≤ a + j.val; omega)

end BoardFlags

section WholeCut

open scoped Matrix

variable {n : ℕ}

private theorem lower_toeplitz_zero (a : ℕ → CohField) (m : ℕ) (i j : Fin m) (h : i < j) :
    Shields.toeplitzLower a m i j = 0 := by
  rw [Shields.toeplitzLower_apply, Fin.lt_def] at *
  simp only [show ¬ j.val ≤ i.val by omega, ↓reduceIte]

private theorem normalizedInverse_toeplitz_cut {m : ℕ} (a : ℕ → CohField) (ha : a 0 = 1)
    (W : Matrix (Fin m) (Fin m) CohField) {L : ℕ}
    (hW : ∀ i j : Fin m, i.val < L → L ≤ j.val → W i j = 0) :
    ∀ i j : Fin m, i.val < L → L ≤ j.val → normalizedInverse (toeplitzGaugeUnit m ha) W i j = 0 :=
  cut_conj_lower (fun i j hij => lower_toeplitz_zero _ _ i j hij)
    (fun i j hij => lower_toeplitz_zero _ _ i j hij) hW

/-- **The whole normalized inverse inherits every square cut of the diagram.** -/
theorem emptyRibbonPhysicalQ_cut (S : Diagram)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {L : ℕ}
    (hc : HasPhysicalSquareCutBefore S L) :
    ∀ i j : Fin (n + 1), i.val < L → L ≤ j.val → emptyRibbonPhysicalQ S hN i j = 0 := by
  have hcut : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile S).2 hN i).val)
      (fun i => (wholeProperCols (cellProfile S).2 hN i).val) L := by
    intro i
    obtain ⟨hr, hc'⟩ := link'_embedding_positions S hN i
    change (wholeProperRows (cellProfile S).2 hN i).val < L ↔
      (wholeProperCols (cellProfile S).2 hN i).val < L
    rw [hr, hc']
    exact hc i
  have hW := physical_embedded_inverse_has_cut (wholeProperRows (cellProfile S).2 hN)
    (wholeProperCols (cellProfile S).2 hN) (wholeProperInverse (cellProfile S).2) L hcut
    (whole_proper_inverse_laws (cellProfile S).2 hN).1
    (whole_proper_inverse_laws (cellProfile S).2 hN).2
  exact normalizedInverse_toeplitz_cut _ _ _ hW

/-- The Toeplitz gauge of a unit-constant coefficient sequence and its inverse are lower
triangular. -/
theorem toeplitz_gauge_lower {a : ℕ → CohField} (ha : a 0 = 1) (m : ℕ) :
    (∀ i j : Fin m, i < j → (↑(toeplitzGaugeUnit m ha : (Matrix (Fin m) (Fin m) CohField)ˣ) :
      Matrix (Fin m) (Fin m) CohField) i j = 0) ∧
    (∀ i j : Fin m, i < j → (↑((toeplitzGaugeUnit m ha : (Matrix (Fin m) (Fin m) CohField)ˣ)⁻¹) :
      Matrix (Fin m) (Fin m) CohField) i j = 0) :=
  ⟨fun i j hij => lower_toeplitz_zero a m i j hij,
    fun i j hij => lower_toeplitz_zero (Shields.recipCoeff a) m i j hij⟩

end WholeCut

section ReadFlags

/-- **The middle flags of a read, from the middle band of the cap and of the first pin.**
For a read of an `N + 1`-grid with window width `w + 1`, the cap (pin `0`) and the first interior
pin agree in the flags of every position `b < x < c`, rows and columns alike, as soon as the two
windows have the same band on `{b < x ≤ y < c}` and the read has square cuts before `b + 1` and
before `c`, at the cap and at the pin.  The gauge of the two windows is the one cap gauge of the
whole, and no agreement of the leading or trailing blocks is used. -/
theorem tts_middle_flags_of_read {N M p w b c : ℕ} (R : NoTailRead N)
    (hR : IsConnectedSkew R.diagram) (hN : N + 1 = M * p + w) (hw : w < p) (hM : 1 < M)
    (cD : OrdinaryRibbonGridCuts R.diagram M p w)
    (hc1 : HasPhysicalSquareCutBefore R.diagram (b + 1))
    (hc2 : HasPhysicalSquareCutBefore R.diagram c)
    (hc3 : HasPhysicalSquareCutBefore R.diagram (p + (b + 1)))
    (hc4 : HasPhysicalSquareCutBefore R.diagram (p + c))
    (hband : ∀ x y : Fin (w + 1), b < x.val → x ≤ y → y.val < c →
      oneTailBand R p w 0 x y = oneTailBand R p w 1 x y) :
    ∀ x : ℕ, b < x → x < c → x ≤ w →
      (Xw R.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔ Xw R.diagram (x : ℤ) = 1) ∧
      (Yw R.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔ Yw R.diagram (x : ℤ) = 1) := by
  classical
  obtain ⟨hg₁, B, hB, hband1⟩ :=
    tts_read_band_board (D := R.diagram) hR R.top hN hw cD (j := 1) one_pos hM
  obtain ⟨hg₀, C, hC, ⟨h0, hQ0⟩, -⟩ :=
    tts_cap_board_words (H := R.diagram) hR R.top hN hw (by omega) cD
  have hp0 : 0 < p := by omega
  have ht : 1 * p + (w + 1) ≤ N + 1 := by
    have : (1 + 1) * p ≤ M * p := Nat.mul_le_mul_right p hM
    nlinarith
  have hband0 : oneTailBand R p w 0 =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg₁) C.physicalInverse := by
    rw [oneTailBand, noTailWindow, Nat.zero_mul, dite_eq_left (by omega)]
    exact hQ0
  have hband1' : oneTailBand R p w 1 =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg₁) B.physicalInverse := hband1
  have hQ1 : oneTailBand R p w 1 = R.Q.submatrix (strideWindow ht) (strideWindow ht) := by
    rw [oneTailBand, noTailWindow, dite_eq_left ht]
  obtain ⟨hGl, hGil⟩ := toeplitz_gauge_lower hg₁ (w + 1)
  have capcut : ∀ l : ℕ, HasPhysicalSquareCutBefore R.diagram (0 + l) →
      ∀ i j : Fin (w + 1), i.val < l → l ≤ j.val → C.physicalInverse i j = 0 := by
    intro l hl
    refine board_inverse_cut_of_band _ hGl hGil _ (fun i j hi hj => ?_)
    have h := window_cut_of_whole (a := 0) R.Q h0
      (emptyRibbonPhysicalQ_cut R.diagram R.top hl) i j hi hj
    exact (congrFun (congrFun hQ0 i) j).symm.trans h
  have pincut : ∀ l : ℕ, HasPhysicalSquareCutBefore R.diagram (1 * p + l) →
      ∀ i j : Fin (w + 1), i.val < l → l ≤ j.val → B.physicalInverse i j = 0 := by
    intro l hl
    refine board_inverse_cut_of_band _ hGl hGil _ (fun i j hi hj => ?_)
    rw [← hband1', hQ1]
    exact window_cut_of_whole (a := 1 * p) R.Q ht (emptyRibbonPhysicalQ_cut R.diagram R.top hl)
      i j hi hj
  have hfl := board_middle_flags_of_band (toeplitzGaugeUnit (w + 1) hg₁) hGl hGil C B (l := b + 1)
    (u := c) (capcut _ (by simpa using hc1)) (pincut _ (by simpa using hc3))
    (capcut _ (by simpa using hc2)) (pincut _ (by simpa using hc4))
    (fun x y hx hxy hy => by
      have := hband x y (by omega) hxy hy
      rw [hband0, hband1'] at this
      exact this)
  intro x hbx hxc hxw
  have hxF : x < w + 1 := by omega
  obtain ⟨hr, hcl⟩ := hfl ⟨x, hxF⟩ (by simp only; omega) (by simp only; exact hxc)
  have hx1 : 1 ≤ x := by omega
  constructor
  · have h1 := (hB ⟨x, hxF⟩).1
    have h2 := (hC ⟨x, hxF⟩).1
    rw [← h1, ← hr, h2]
    exact ⟨fun h => h.2, fun h => ⟨hx1, h⟩⟩
  · have h1 := (hB ⟨x, hxF⟩).2
    have h2 := (hC ⟨x, hxF⟩).2
    rw [← h1, ← hcl, h2]
    exact ⟨fun h => h.2, fun h => ⟨hx1, h⟩⟩

end ReadFlags

set_option maxHeartbeats 3200000 in
-- The proof opens the end components, the reader starts and the cuts in one context.
/-- **The middle flags of the pin window against the cap, from the wide mark.**  The wide mark
supplies the middle band; the square cuts of the mate before the end components, at the cap and
at the first pin, come from the source and the end components, and the gauge is the cap gauge of
the whole, shared by the cap and the pin.  No agreement of the leading or the trailing block of
the bands is used. -/
theorem tts_EqMiddleFlags_of_wide (h : TtsSplitZeroMarkEqualWide) : TtsEqMiddleFlags := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hcc
    hcuts hnd σ x hx hxc
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hs0, ht0, hnon⟩ := hTT
  have hmark := h H χ N s t hχ hW hHH hI hH hs hph ⟨hs0, ht0, hnon⟩ hNF hNH hz0 hz1 hcut hcutr cf
    ct hcf hct htf hst hcc hcuts σ
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, DL, DR, hDL, hDR, hspL, hspR, hXL, hYL, hXR, hYR,
      hfwd, htrn⟩ := tts_end_beta_flags hχ hW hHH hph ht0 hs0 hnon
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut
  let Bc := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr
  obtain ⟨b1, a1, hf1, hl1, -, -, -, c1, hc1, hR1⟩ :=
    tts_split_readerStart hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  obtain ⟨b2, a2, hf2, hl2, -, -, -, -, c2, hc2, hR2⟩ :=
    tts_split_readerStart_turned hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  have ec1 : c1 = cf := readerStart_unique hR1 hcf
  have ec2 : c2 = ct := readerStart_unique hR2 hct
  have ea : a1 = a := placedWeak_first_unique hl1 hl
  have eb : b2 = b := placedWeak_last_unique hf2 hf
  have hcfa : (cf.val : ℤ) = a := by rw [← ec1, hc1, ea]
  have hctb : (ct.val : ℤ) = (span χ.ω.W : ℤ) - b := by rw [← ec2, hc2, eb]; rfl
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hab : a = (χ.ω.width : ℤ) - b := by omega
  have hb0 : 0 ≤ b := hf.ordered
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨b', a', hf', hl', -, -, -, hmc⟩ :=
    tts_split_mate_cuts hχ hW hHH hph ht0 hs0 hnon hNF hF hH hs hcut hcutr
  have e1 : b' = b := placedWeak_last_unique hf' hf
  have e2 : a' = a := placedWeak_first_unique hl' hl
  rw [e1, e2] at hmc
  obtain ⟨hd₀, hd₁⟩ := hmc hab
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  have haN : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hbN : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
  have hcfN : cf.val = a.toNat := by omega
  have hBcf : χ.ω.width - cf.val = b.toNat := by omega
  have hNsp : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hSF
  -- the cuts before the start of the last end component, at the cap and at the first pin
  have cutAF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) a.toNat := by
    rw [← hcfN]
    exact physical_cut_of_bal A hcut (by omega) hcf.bal0
  have cutAT : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) a.toNat := by
    have hctN : ct.val = a.toNat := by omega
    rw [← hctN]
    exact physical_cut_of_bal Bc hcutr (by omega) hct.bal0
  obtain ⟨b3, a3, hf3, hl3, -, -, -, hpa⟩ :=
    tts_split_trail_cuts hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hSF
  have e3 : b3 = b := placedWeak_last_unique hf3 hf
  have e4 : a3 = a := placedWeak_first_unique hl3 hl
  rw [e3, e4] at hpa
  obtain ⟨cutPAF, cutPAT⟩ := hpa hab
  obtain ⟨b4, a4, hf4, hl4, -, -, -, hpb⟩ :=
    tts_split_pin_cuts hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hSF
  have e5 : b4 = b := placedWeak_last_unique hf4 hf
  have e6 : a4 = a := placedWeak_first_unique hl4 hl
  rw [e5, e6] at hpb
  obtain ⟨cutPBF, cutPBT⟩ := hpb hab
  have hLa : a.toNat ≤ span (χ.ω.compose χ.D) := by omega
  have hLpa : χ.ω.period.toNat + a.toNat ≤ span (χ.ω.compose χ.D) := by omega
  have hLpb : χ.ω.period.toNat + b.toNat + 1 ≤ span (χ.ω.compose χ.D) := by omega
  obtain ⟨cutAH, cutAHr⟩ := paired_physical_square_cut_of_whole hF hH hs hLa cutAF cutAT
  obtain ⟨cutPAH, cutPAHr⟩ := paired_physical_square_cut_of_whole hF hH hs hLpa cutPAF cutPAT
  obtain ⟨cutPBH, cutPBHr⟩ := paired_physical_square_cut_of_whole hF hH hs hLpb cutPBF cutPBT
  have hN1 : 1 < span χ.D := by omega
  have hbx : b.toNat < x := by omega
  have hxcN : x < a.toNat := by omega
  have hxw : x ≤ χ.ω.width := by omega
  have hband : ∀ x y : Fin (χ.ω.width + 1), b.toNat < x.val → x ≤ y → y.val < a.toNat →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0 x y =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 x y :=
    fun x y hxx hxy hyy => hmark 0 1 (by omega) (by omega) x y (by omega) hxy (by omega)
  cases σ
  · exact tts_middle_flags_of_read (oneTailOriginalRead H hH hNH false) hH hNsp hpw hN1 cH hd₀
      cutAH cutPBH cutPAH hband x hbx hxcN hxw
  · exact tts_middle_flags_of_read (oneTailOriginalRead H hH hNH true)
      (isConnectedSkew_rotate hH) hNsp hpw hN1 cHr hd₁ cutAHr cutPBHr cutPAHr hband x hbx hxcN hxw

end SkewRestorationBash
