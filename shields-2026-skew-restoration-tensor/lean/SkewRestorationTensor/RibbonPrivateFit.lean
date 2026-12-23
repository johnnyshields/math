/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.RibbonPrivateCount

/-!
# Extreme private bands of a ribbon mate

At arbitrary overlap, a source whose two initial actual private blocks have rank zero
forces both mate blocks to vanish in every copy. The conclusion is individual, not
an inference of two arbitrary ranks from their sum.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
open scoped Matrix

private theorem matrix_eq_zero_of_rank_zero {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) LambdaField)
    (h : Module.finrank LambdaField (LinearMap.range (Matrix.toLin' A)) = 0) : A = 0 := by
  have hz : Matrix.toLin' A = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
  apply Matrix.toLin'.injective
  simpa using hz

private theorem interval_block_cast {n a b t : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (e : b - a = t) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) :
    e ▸ intervalBoard hab hb A = blk A a a (t + 1) := by
  subst t
  ext i j
  change A (intervalSeat hab hb i) (intervalSeat hab hb j) = ext A (a + i.val) (a + j.val)
  exact (ext_fin A (intervalSeat hab hb i) (intervalSeat hab hb j)).symm

private theorem rank_cast {a b : ℕ} (e : a = b)
    (A : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField) :
    Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (e ▸ A))) =
      Module.finrank LambdaField (LinearMap.range (Matrix.toLin' A)) := by
  cases e
  rfl

/-- A private cut block has rank zero when none of its actual column seats is selected. -/
theorem proper_cut_block_rank_zero_of_no_columns {n a ℓ : ℕ} (P : Profile n)
    (ha : 0 < a) (hfit : a + ℓ ≤ Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells (a + ℓ - 1) = 1)
    (words : ∀ t < ℓ, wordY P.cells (a + t) ≠ 1) :
    Module.finrank LambdaField (LinearMap.range (Matrix.toLin'
      (blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a ℓ))) = 0 := by
  cases ℓ with
  | zero =>
    have hz : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 0 = 0 := by
      ext i
      exact Fin.elim0 i
    rw [hz]
    simp
  | succ t =>
    let b := a + t
    have hab : a ≤ b := by dsimp [b]; omega
    have hb : b < Prof.span P := by dsimp [b]; omega
    have hr : heightB P.cells b = 1 := by simpa [b] using hright
    have e : b - a = t := by simp [b]
    have hc : intervalSelection hab hb.le (Finset.univ.image (Prof.properCol P)) = ∅ := by
      ext i
      simp only [intervalSelection, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hi
      rw [SkewRestorationClock.Domino.mem_properCol_iff] at hi
      have h := words i.val (by have := i.isLt; omega)
      apply h
      have hw := hi.1
      change wordY P.cells (a + i.val) = 1 at hw
      exact hw
    have rank := proper_cut_interval_rank P ha hab hb hleft hr
    rw [hc, Finset.card_empty] at rank
    rw [← interval_block_cast hab hb.le e, rank_cast]
    exact rank

/-- A zero-rank private cut block has no selected column seats. -/
theorem proper_cut_no_columns_of_block_rank_zero {n a ℓ : ℕ} (P : Profile n)
    (ha : 0 < a) (hfit : a + ℓ ≤ Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1)
    (hright : heightB P.cells (a + ℓ - 1) = 1)
    (rank : Module.finrank LambdaField (LinearMap.range (Matrix.toLin'
      (blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a ℓ))) = 0) :
    ∀ t < ℓ, wordY P.cells (a + t) ≠ 1 := by
  cases ℓ with
  | zero => simp
  | succ s =>
    let b := a + s
    have hab : a ≤ b := by dsimp [b]; omega
    have hb : b < Prof.span P := by dsimp [b]; omega
    have hr : heightB P.cells b = 1 := by simpa [b] using hright
    have e : b - a = s := by simp [b]
    rw [← interval_block_cast hab hb.le e, rank_cast] at rank
    have hrank := proper_cut_interval_rank P ha hab hb hleft hr
    dsimp only at hrank
    rw [rank] at hrank
    have hempty : intervalSelection hab hb.le (Finset.univ.image (Prof.properCol P)) = ∅ :=
      Finset.card_eq_zero.mp hrank.symm
    intro t ht hy
    let i : Fin (b - a + 1) := ⟨t, by dsimp [b]; omega⟩
    have hin : intervalSeat hab hb.le i ∈ Finset.univ.image (Prof.properCol P) := by
      rw [SkewRestorationClock.Domino.mem_properCol_iff]
      constructor
      · change wordY P.cells (a + t) = 1
        exact hy
      · intro he
        have hv := congrArg Fin.val he
        change a + t = 0 at hv
        omega
    have : i ∈ intervalSelection hab hb.le (Finset.univ.image (Prof.properCol P)) := by
      simp only [intervalSelection, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hin
    rw [hempty] at this
    exact Finset.notMem_empty i this

private theorem idempotents_eq_zero_of_sum_eq_zero {ℓ : ℕ}
    (A B : Matrix (Fin ℓ) (Fin ℓ) LambdaField)
    (hA : A * A = A) (hB : B * B = B) (hs : A + B = 0) : A = 0 ∧ B = 0 := by
  have hb : B = -A := by
    calc
      B = (A + B) - A := by abel
      _ = -A := by rw [hs]; simp
  rw [hb] at hB
  simp only [neg_mul_neg] at hB
  have he : A = -A := hA.symm.trans hB
  have hz : A = 0 := by
    ext i j
    have h := congrFun (congrFun he i) j
    change A i j = -A i j at h
    change A i j = 0
    linear_combination (1 / 2 : LambdaField) * h
  exact ⟨hz, by rw [hb, hz, neg_zero]⟩

/-- If the two source private ranks vanish in the initial band, the actual private
blocks of both mate readings vanish in every copy, at arbitrary overlap. -/
theorem ribbon_mate_private_blocks_zero_of_source_ranks_zero
    {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (sourceZero : let P := (cellProfile F).2
      let read := fun {n : ℕ} (R : Profile n) =>
        blk (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)
          (χ.ω.width + 1) (χ.ω.width + 1) (p - χ.ω.width - 1)
      Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read P))) = 0 ∧
        Module.finrank LambdaField (LinearMap.range (Matrix.toLin' (read P.rotate))) = 0) :
    let Q := (cellProfile H).2
    let read := fun {n : ℕ} (R : Profile n) (i : ℕ) =>
      blk (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)
        (i * p + χ.ω.width + 1) (i * p + χ.ω.width + 1) (p - χ.ω.width - 1)
    ∀ i < span χ.D, read Q i = 0 ∧ read Q.rotate i = 0 := by
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  let w := χ.ω.width
  let ℓ := p - w - 1
  let read := fun {n : ℕ} (R : Profile n) (i : ℕ) =>
    blk (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)
      (i * p + w + 1) (i * p + w + 1) ℓ
  have hn := chart_numerics hp.symm hχ
  have hw : w < p := hn.2.2.2.1
  have hM := hn.2.2.1
  have hspan : Prof.span Q = span χ.D * p + w := by
    rw [diagram_profile_operator_span H hH, ← span_eq_of_cellSchur_eq hF hH hS,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1]
  have hs : P.schur = Q.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have sz : read P 0 = 0 ∧ read P.rotate 0 = 0 := by
    constructor <;> apply matrix_eq_zero_of_rank_zero
    · simpa [read, w, ℓ, P] using sourceZero.1
    · simpa [read, w, ℓ, P] using sourceZero.2
  have hpair0 : read Q 0 + read Q.rotate 0 = 0 := by
    have h := paired_proper_blocks_eq P Q hs (w + 1) (w + 1) ℓ
    have h' : read P 0 + read P.rotate 0 = read Q 0 + read Q.rotate 0 := by
      simpa only [read, zero_mul, zero_add] using h
    rw [sz.1, sz.2, add_zero] at h'
    exact h'.symm
  change ∀ i < span χ.D, read Q i = 0 ∧ read Q.rotate i = 0
  intro i hi
  have cuts := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  have hle := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
  rw [Nat.add_mul, one_mul] at hle
  have fit : i * p + w + 1 + ℓ ≤ Prof.span Q := by dsimp [ℓ]; omega
  have finish : i * p + w + 1 + ℓ - 1 = (i + 1) * p - 1 := by
    dsimp [ℓ]
    rw [Nat.add_mul, one_mul]
    omega
  have q1 : heightB Q.cells (i * p + w + 1 - 1) = 1 := by
    simpa [Q, w] using (diagram_profile_height H hH (i * p + χ.ω.width)).trans cuts.1.1
  have q2 : heightB Q.cells (i * p + w + 1 + ℓ - 1) = 1 := by
    rw [finish]
    exact (diagram_profile_height H hH _).trans cuts.2.1
  have r1 : heightB Q.rotate.cells (i * p + w + 1 - 1) = 1 := by
    have h := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH)
      (i * p + χ.ω.width)).trans cuts.1.2
    rw [cellProfile_rotate hH] at h
    simpa [Q, w] using h
  have r2 : heightB Q.rotate.cells (i * p + w + 1 + ℓ - 1) = 1 := by
    rw [finish]
    have h := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) _).trans cuts.2.2
    rw [cellProfile_rotate hH] at h
    exact h
  have hpair := ribbon_mate_paired_private_blocks_any_width hF hH hS hχ hch hp ribbon i hi
  change read Q i + read Q.rotate i = read Q 0 + read Q.rotate 0 at hpair
  exact idempotents_eq_zero_of_sum_eq_zero _ _
    (private_cut_block_idempotent Q (by omega) fit q1 q2)
    (private_cut_block_idempotent Q.rotate (by omega) (by rwa [operator_span_rotate]) r1 r2)
    (hpair.trans hpair0)

/-- Empty source column lists on the initial private band force both actual mate
private blocks to vanish in every copy. The band may have any length. -/
theorem ribbon_mate_private_blocks_zero_of_source_words
    {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (words : ∀ t < p - χ.ω.width - 1,
      wordY F (χ.ω.width + 1 + t) ≠ 1 ∧
      wordY (rotate F) (χ.ω.width + 1 + t) ≠ 1) :
    let Q := (cellProfile H).2
    let read := fun {n : ℕ} (R : Profile n) (i : ℕ) =>
      blk (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)
        (i * p + χ.ω.width + 1) (i * p + χ.ω.width + 1) (p - χ.ω.width - 1)
    ∀ i < span χ.D, read Q i = 0 ∧ read Q.rotate i = 0 := by
  let P := (cellProfile F).2
  let w := χ.ω.width
  let ℓ := p - w - 1
  have hn := chart_numerics hp.symm hχ
  have hw : w < p := hn.2.2.2.1
  have hM := hn.2.2.1
  have hspan : Prof.span P = span χ.D * p + w := by
    rw [diagram_profile_operator_span F hF, (chart_numerics_of_isChartOf hp.symm hχ hch).1]
  have hm := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega)
  have fit : w + 1 + ℓ ≤ Prof.span P := by dsimp [ℓ]; omega
  have finish : w + 1 + ℓ - 1 = p - 1 := by dsimp [ℓ]; omega
  have cuts := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon 0 (by omega)
  simp only [zero_mul, zero_add, one_mul] at cuts
  have pL : heightB P.cells (w + 1 - 1) = 1 := by
    simpa [P, w] using (diagram_profile_height F hF χ.ω.width).trans cuts.1.1
  have pR : heightB P.cells (w + 1 + ℓ - 1) = 1 := by
    rw [finish]
    exact (diagram_profile_height F hF _).trans cuts.2.1
  have rL : heightB P.rotate.cells (w + 1 - 1) = 1 := by
    have h := (diagram_profile_height (rotate F) (isConnectedSkew_rotate hF)
      χ.ω.width).trans cuts.1.2
    rw [cellProfile_rotate hF] at h
    simpa [P, w] using h
  have rR : heightB P.rotate.cells (w + 1 + ℓ - 1) = 1 := by
    rw [finish]
    have h := (diagram_profile_height (rotate F) (isConnectedSkew_rotate hF) _).trans cuts.2.2
    rw [cellProfile_rotate hF] at h
    exact h
  apply ribbon_mate_private_blocks_zero_of_source_ranks_zero hF hH hS hχ hch hp ribbon
  constructor
  · apply proper_cut_block_rank_zero_of_no_columns P (by omega) fit pL pR
    intro t ht
    have he := (diagram_profile_words F hF (w + 1 + t)).2
    exact fun h => (words t ht).1 (he.symm.trans h)
  · apply proper_cut_block_rank_zero_of_no_columns P.rotate (by omega)
      (by rwa [operator_span_rotate]) rL rR
    intro t ht
    have he := (diagram_profile_words (rotate F) (isConnectedSkew_rotate hF) (w + 1 + t)).2
    rw [cellProfile_rotate hF] at he
    exact fun h => (words t ht).2 (he.symm.trans h)

/-- Empty source private column lists force empty private column lists in both
mate readings, in every copy. -/
theorem ribbon_mate_private_words_zero_of_source_words
    {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (words : ∀ t < p - χ.ω.width - 1,
      wordY F (χ.ω.width + 1 + t) ≠ 1 ∧
      wordY (rotate F) (χ.ω.width + 1 + t) ≠ 1) :
    ∀ i < span χ.D, ∀ t < p - χ.ω.width - 1,
      wordY H (i * p + χ.ω.width + 1 + t) ≠ 1 ∧
      wordY (rotate H) (i * p + χ.ω.width + 1 + t) ≠ 1 := by
  let Q := (cellProfile H).2
  let w := χ.ω.width
  let ℓ := p - w - 1
  have hn := chart_numerics hp.symm hχ
  have hw : w < p := hn.2.2.2.1
  have hspan : Prof.span Q = span χ.D * p + w := by
    rw [diagram_profile_operator_span H hH, ← span_eq_of_cellSchur_eq hF hH hS,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1]
  have zeros := ribbon_mate_private_blocks_zero_of_source_words hF hH hS hχ hch hp ribbon words
  intro i hi t ht
  let a := i * p + w + 1
  have hle := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
  rw [Nat.add_mul, one_mul] at hle
  have fit : a + ℓ ≤ Prof.span Q := by dsimp [a, ℓ]; omega
  have finish : a + ℓ - 1 = (i + 1) * p - 1 := by
    dsimp [a, ℓ]
    rw [Nat.add_mul, one_mul]
    omega
  have cuts := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  have qL : heightB Q.cells (a - 1) = 1 := by
    simpa [Q, a, w] using (diagram_profile_height H hH (i * p + χ.ω.width)).trans cuts.1.1
  have qR : heightB Q.cells (a + ℓ - 1) = 1 := by
    rw [finish]
    exact (diagram_profile_height H hH _).trans cuts.2.1
  have rL : heightB Q.rotate.cells (a - 1) = 1 := by
    have h := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH)
      (i * p + χ.ω.width)).trans cuts.1.2
    rw [cellProfile_rotate hH] at h
    simpa [Q, a, w] using h
  have rR : heightB Q.rotate.cells (a + ℓ - 1) = 1 := by
    rw [finish]
    have h := (diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) _).trans cuts.2.2
    rw [cellProfile_rotate hH] at h
    exact h
  have hz := zeros i hi
  change blk (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) a a ℓ = 0 ∧
    blk (projOp (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries) a a ℓ = 0 at hz
  have hq : Module.finrank LambdaField (LinearMap.range (Matrix.toLin'
      (blk (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) a a ℓ))) = 0 := by
    rw [hz.1]
    simp
  have hr : Module.finrank LambdaField (LinearMap.range (Matrix.toLin'
      (blk (projOp (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries) a a ℓ))) =
        0 := by
    rw [hz.2]
    simp
  have y := proper_cut_no_columns_of_block_rank_zero Q (by dsimp [a]; omega) fit qL qR hq t ht
  have yr := proper_cut_no_columns_of_block_rank_zero Q.rotate (by dsimp [a]; omega)
    (by rwa [operator_span_rotate]) rL rR hr t ht
  have he := (diagram_profile_words H hH (a + t)).2
  have her := (diagram_profile_words (rotate H) (isConnectedSkew_rotate hH) (a + t)).2
  rw [cellProfile_rotate hH] at her
  exact ⟨fun h => y (he.trans h), fun h => yr (her.trans h)⟩

end SkewRestorationTensor
