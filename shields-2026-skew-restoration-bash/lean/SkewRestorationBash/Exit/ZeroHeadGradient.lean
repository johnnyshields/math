/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.GapBoardBias
import SkewRestorationBash.OrdinaryBoardFlags
import SkewRestorationBash.OrdinaryBalancedPrivate

/-!
# The zero references of a turned pair read the cap log-gradient

For two balanced readings over the physical raw matrix whose zero physical inverses are turns of
one another, the first rows of the normalized zero references differ by the logarithmic gradient
of the ratio of the two true cap determinants.  The two zero-head determinants cancel because the
turn reflects their flags, and the inclusions of a literal cap in its zero board are the
inclusions the native head gradient needs.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}

section Sorted

/-- A strictly increasing map into the row flags of a board is the sorted row embedding. -/
theorem OrdinaryGapBoard.rowEmb_eq_of_strictMono (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (f : Fin B.rank → Fin (w + 1)) (hf : StrictMono f) (hmem : ∀ a, f a ∈ B.rows)
    (a : Fin B.rank) : B.rowEmb a = f a := by
  have h1 := Finset.orderEmbOfFin_unique (s := B.rows) (k := B.rank) rfl hmem hf
  have h2 : B.rowEmb a = B.rows.orderEmbOfFin rfl a := by
    change ((B.rows.orderIsoOfFin rfl a : B.rows) : Fin (w + 1)) = _
    exact Finset.coe_orderIsoOfFin_apply _ _ _
  exact h2.trans (congrFun h1 a).symm

/-- A strictly increasing map into the column flags of a board is the sorted column embedding. -/
theorem OrdinaryGapBoard.colEmb_eq_of_strictMono (B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (f : Fin B.rank → Fin (w + 1)) (hf : StrictMono f) (hmem : ∀ a, f a ∈ B.cols)
    (a : Fin B.rank) : B.colEmb a = f a := by
  have h1 := Finset.orderEmbOfFin_unique (s := B.cols) (k := B.rank)
    B.card_rows_eq_card_cols.symm hmem hf
  have h2 : B.colEmb a = B.cols.orderEmbOfFin B.card_rows_eq_card_cols.symm a := by
    change ((B.cols.orderIsoOfFin B.card_rows_eq_card_cols.symm a : B.cols) : Fin (w + 1)) = _
    exact Finset.coe_orderIsoOfFin_apply _ _ _
  exact h2.trans (congrFun h1 a).symm

theorem OrdinaryGapBoard.range_toBias_rows (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    Set.range B.toBias.rows = ↑B.rows := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨a, rfl⟩
    exact (B.rowIso a).property
  · intro hx
    exact ⟨B.rowIso.symm ⟨x, hx⟩, by simp [OrdinaryGapBoard.toBias, OrdinaryGapBoard.rowEmb]⟩

theorem OrdinaryGapBoard.range_toBias_cols (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))) :
    Set.range B.toBias.cols = ↑B.cols := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨a, rfl⟩
    exact (B.colIso a).property
  · intro hx
    exact ⟨B.colIso.symm ⟨x, hx⟩, by simp [OrdinaryGapBoard.toBias, OrdinaryGapBoard.colEmb]⟩

end Sorted

section Reflection

/-- The flags of a board turned by `ordinaryCapTurn` are reflected: rows of one are the reversed
columns of the other.  The flags are read off the physical inverse, which is nonzero exactly on its
retained output rows and input columns. -/
theorem gapBoard_reflect_of_turn (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (h : ordinaryCapTurn B.physicalInverse = A.physicalInverse) :
    (∀ i, i ∈ B.rows ↔ i.rev ∈ A.cols) ∧ (∀ i, i ∈ B.cols ↔ i.rev ∈ A.rows) := by
  have hent : ∀ i j, A.physicalInverse i j = B.physicalInverse j.rev i.rev := fun i j => by
    rw [← h]
    simp [ordinaryCapTurn, Matrix.transpose_apply, Matrix.submatrix_apply]
  refine ⟨fun i => ⟨fun hi => ?_, fun hi => ?_⟩, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra hn
    obtain ⟨i', hi'⟩ := gapBoard_rows_nonzero B hi
    apply hi'
    have := hent i.rev i'.rev
    rw [A.output_absent hn] at this
    simpa using this.symm
  · by_contra hn
    obtain ⟨j, hj⟩ := gapBoard_cols_nonzero A hi
    apply hj
    rw [hent i.rev j]
    simpa using B.input_absent (i := j.rev) hn
  · by_contra hn
    obtain ⟨j, hj⟩ := gapBoard_cols_nonzero B hi
    apply hj
    have := hent j.rev i.rev
    rw [A.input_absent hn] at this
    simpa using this.symm
  · by_contra hn
    obtain ⟨i', hi'⟩ := gapBoard_rows_nonzero A hi
    apply hi'
    rw [hent i' i.rev]
    simpa using B.output_absent (i := i) (j := i'.rev) hn

/-- Reflected flags force equal ranks. -/
theorem gapBoard_rank_eq_of_reflect (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hr : ∀ i, i ∈ B.rows ↔ i.rev ∈ A.cols) : B.rank = A.rank := by
  have h1 : B.rows.card = A.cols.card :=
    Finset.card_bij (fun i _ => i.rev) (fun i hi => (hr i).1 hi)
      (fun a _ b _ hab => Fin.rev_injective hab)
      (fun j hj => ⟨j.rev, (hr j.rev).2 (by simpa using hj), by simp⟩)
  exact h1.trans A.card_rows_eq_card_cols.symm

/-- The sorted rows of the reflected board are the reversed sorted columns of the other. -/
theorem OrdinaryGapBoard.rowEmb_reflect (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrk : B.rank = A.rank) (hr : ∀ i, i ∈ B.rows ↔ i.rev ∈ A.cols) (a : Fin B.rank) :
    B.rowEmb a = (A.colEmb (Fin.cast hrk a).rev).rev := by
  apply B.rowEmb_eq_of_strictMono (fun a => (A.colEmb (Fin.cast hrk a).rev).rev)
  · intro a b hab
    have h1 : (Fin.cast hrk b).rev < (Fin.cast hrk a).rev :=
      Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (Fin.lt_def.mp hab))
    exact Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (A.colEmb_strictMono h1))
  · intro a
    refine (hr _).mpr ?_
    have hm : A.colEmb (Fin.cast hrk a).rev ∈ A.cols := (A.colIso (Fin.cast hrk a).rev).property
    simpa using hm

/-- The sorted columns of the reflected board are the reversed sorted rows of the other. -/
theorem OrdinaryGapBoard.colEmb_reflect (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrk : B.rank = A.rank) (hc : ∀ i, i ∈ B.cols ↔ i.rev ∈ A.rows) (a : Fin B.rank) :
    B.colEmb a = (A.rowEmb (Fin.cast hrk a).rev).rev := by
  apply B.colEmb_eq_of_strictMono (fun a => (A.rowEmb (Fin.cast hrk a).rev).rev)
  · intro a b hab
    have h1 : (Fin.cast hrk b).rev < (Fin.cast hrk a).rev :=
      Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (Fin.lt_def.mp hab))
    exact Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (A.rowEmb_strictMono h1))
  · intro a
    refine (hc _).mpr ?_
    have hm : A.rowEmb (Fin.cast hrk a).rev ∈ A.rows := (A.rowIso (Fin.cast hrk a).rev).property
    simpa using hm

/-- The coherent determinants of two bias boards with reflected flags agree, ranks given by an
equation. -/
theorem coherentDet_eq_of_reflected {k k' : ℕ} (A : BiasBoard w k) (B : BiasBoard w k')
    (h : k' = k)
    (hr : ∀ i : Fin k', B.rows i = (A.cols (Fin.cast h i).rev).rev)
    (hc : ∀ i : Fin k', B.cols i = (A.rows (Fin.cast h i).rev).rev) :
    B.coherentDet = A.coherentDet := by
  subst h
  exact ordinary_native_head_det_of_reflected_flags A B (by simpa using hr) (by simpa using hc)

end Reflection

section Gradient

/-- **The zero references of a turned pair read the cap log-gradient.**  Two balanced readings over
the physical raw matrix whose zero physical inverses are turns of one another have normalized zero
references whose first rows differ by the logarithmic gradient of the ratio of the true cap
determinants, taken before the unit is specialized.  The zero-head determinants cancel by the turn;
the inclusions of the cap in the zero board come from the literal omissions. -/
theorem reading_pair_zero_gradient {χ₁ χ₂ : CohField}
    (R₁ : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) χ₁)
    (R₂ : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) χ₂)
    (h : ordinaryCapTurn R₂.zero.physicalInverse = R₁.zero.physicalInverse)
    (q : Fin (w + 1)) :
    R₁.normalized R₁.zero.physicalInverse 0 q - R₂.normalized R₂.zero.physicalInverse 0 q =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
        R₁.cap.toBias.coherentDet R₂.cap.toBias.coherentDet q := by
  have h0 (R : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) χ₁) :
      (0 : Fin (w + 1)) ∉ R.cap.cols := by
    rw [R.omissions.cap_cols]
    exact Finset.notMem_erase _ _
  have h0' (R : OrdinaryBalancedReading (physicalRawMatrix (w + 1)) χ₂) :
      (0 : Fin (w + 1)) ∉ R.cap.cols := by
    rw [R.omissions.cap_cols]
    exact Finset.notMem_erase _ _
  obtain ⟨hrow, hcol⟩ := gapBoard_reflect_of_turn R₁.zero R₂.zero h
  have hrk := gapBoard_rank_eq_of_reflect R₁.zero R₂.zero hrow
  rw [reading_zero_eq_normalizedHead R₁ (h0 R₁), reading_zero_eq_normalizedHead R₂ (h0' R₂)]
  have hincl₁ : Set.range R₁.cap.toBias.rows ⊆ Set.range R₁.zero.toBias.rows := by
    rw [R₁.cap.range_toBias_rows, R₁.zero.range_toBias_rows, R₁.omissions.cap_rows,
      R₁.omissions.zero_rows]
  have hincl₂ : Set.range R₂.cap.toBias.rows ⊆ Set.range R₂.zero.toBias.rows := by
    rw [R₂.cap.range_toBias_rows, R₂.zero.range_toBias_rows, R₂.omissions.cap_rows,
      R₂.omissions.zero_rows]
  have hcols₁ : ∀ i ∈ Set.range R₁.zero.toBias.cols, i ≠ 0 → i ∈ Set.range R₁.cap.toBias.cols := by
    intro i hi hne
    rw [R₁.zero.range_toBias_cols, Finset.mem_coe, R₁.omissions.zero_cols] at hi
    rw [R₁.cap.range_toBias_cols, Finset.mem_coe, R₁.omissions.cap_cols]
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_erase.mp hi).2⟩
  have hcols₂ : ∀ i ∈ Set.range R₂.zero.toBias.cols, i ≠ 0 → i ∈ Set.range R₂.cap.toBias.cols := by
    intro i hi hne
    rw [R₂.zero.range_toBias_cols, Finset.mem_coe, R₂.omissions.zero_cols] at hi
    rw [R₂.cap.range_toBias_cols, Finset.mem_coe, R₂.omissions.cap_cols]
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_erase.mp hi).2⟩
  rw [BiasLocalRead.normalizedHead_logGradient_of_inclusions _ ordinaryPhysicalBiasEval
      ordinary_physical_bias_eval_injective hincl₁ hcols₁ q,
    BiasLocalRead.normalizedHead_logGradient_of_inclusions _ ordinaryPhysicalBiasEval
      ordinary_physical_bias_eval_injective hincl₂ hcols₂ q]
  have hdet : R₂.zero.toBias.coherentDet = R₁.zero.toBias.coherentDet :=
    coherentDet_eq_of_reflected R₁.zero.toBias R₂.zero.toBias hrk
      (fun i => OrdinaryGapBoard.rowEmb_reflect R₁.zero R₂.zero hrk hrow i)
      (fun i => OrdinaryGapBoard.colEmb_reflect R₁.zero R₂.zero hrk hcol i)
  change biasLogGradient _ R₁.cap.toBias.coherentDet R₁.zero.toBias.coherentDet q -
      biasLogGradient _ R₂.cap.toBias.coherentDet R₂.zero.toBias.coherentDet q = _
  rw [hdet]
  unfold biasLogGradient
  ring

end Gradient

end SkewRestorationBash
