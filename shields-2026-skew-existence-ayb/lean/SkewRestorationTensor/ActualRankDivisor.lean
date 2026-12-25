/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ActualRankDivisor.lean (cited tensor)
import SkewRestorationTensor.RankDivisor
import SkewRestorationTensor.PrefixProjection
import SkewRestorationTensor.PrefixSeatDimensions

/-!
# Rank readings of actual proper-square prefixes

The padded inverse and its unit-series gauges furnish the rank data used in the matrix
sufficiency clause of `lem:divisor-test`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words PowerSeries
open scoped Matrix

variable {K : Type*} [Field K]

/-- The genuine padded projection and its complement satisfy the row-flag gauge hypotheses. -/
theorem padded_rank_gauges {m : ℕ} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C)
    (hH : constantCoeff H = 1) :
    let U := unitU m L H
    let V := valueV m L H
    let Q := projOp m L H
    RowFlagGauge Q (mulMat m U⁻¹) (mulMat m U) C ∧
      RowFlagGauge (1 - Q) (mulMat m V⁻¹) (mulMat m V) (I : Set _)ᶜ := by
  let U := unitU m L H
  let V := valueV m L H
  let A := mulMat m U⁻¹
  let B := mulMat m V
  let Q := projOp m L H
  have hQ : Q = A * L * B := rfl
  have hU : constantCoeff U = 1 := constantCoeff_unitU L H (hL.row_eq_zero 0 h0)
  have hV : constantCoeff V = 1 := by
    change constantCoeff (H * U) = 1
    simp [hH, hU]
  have hVA : B * A = mulMat m H := mulMat_mul_inv_mul H U (hU ▸ one_ne_zero)
  have hUA : mulMat m U * A = 1 := mulMat_mul_inv (hU ▸ one_ne_zero)
  have hBV : B * mulMat m V⁻¹ = 1 := mulMat_mul_inv (hV ▸ one_ne_zero)
  have lower (f : K⟦X⟧) {i j : Fin (m + 1)} (h : i < j) : mulMat m f i j = 0 := by
    simp [mulMat_apply, not_le.mpr h]
  change RowFlagGauge Q A (mulMat m U) C ∧
    RowFlagGauge (1 - Q) (mulMat m V⁻¹) B (I : Set _)ᶜ
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j _ hij
      exact lower U hij
    · intro i _
      simp [mulMat_apply, hU]
    · intro i j _ hji
      exact lower U⁻¹ hji
    · intro i _ _
      change mulMat m U⁻¹ i i ≠ 0
      simp [mulMat_apply, hU]
    · intro i _ hi c
      have he : mulMat m U * Q = L * B := by
        rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUA, one_mul]
      rw [he, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hL.row_eq_zero i hi k, zero_mul]
    · intro i _ hi j
      have he : Q * A = A * (L * mulMat m H) := by
        rw [hQ, Matrix.mul_assoc (A * L), hVA, Matrix.mul_assoc]
      rw [he, Matrix.mul_apply]
      simp only [padded_selected_column hL hi, Matrix.one_apply]
      simp
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j _ hij
      exact lower V hij
    · intro i _
      change mulMat m V i i ≠ 0
      simp [mulMat_apply, hV]
    · intro i j _ hji
      exact lower V⁻¹ hji
    · intro i _ _
      simp [mulMat_apply, hV]
    · intro i _ hi c
      have hi' : i ∈ I := by simpa using hi
      have he : B * (1 - Q) = (1 - mulMat m H * L) * B := by
        rw [hQ, ← hVA]
        noncomm_ring
      rw [he, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [Matrix.sub_apply, padded_selected_row hL hi', sub_self, zero_mul]
    · intro i _ hi j
      have hi' : i ∉ I := hi
      have he : (1 - Q) * mulMat m V⁻¹ = mulMat m V⁻¹ - A * L := by
        rw [hQ, sub_mul, one_mul, Matrix.mul_assoc (A * L), hBV, mul_one]
      rw [he, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero, sub_zero]
      intro k _
      rw [hL.col_eq_zero k i hi', mul_zero]

/-- A padded proper projection has zero first row. -/
theorem padded_projection_first_row {m : ℕ} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C)
    (hH : constantCoeff H = 1) (j : Fin (m + 1)) :
    projOp m L H 0 j = 0 := by
  let Q := projOp m L H
  have hprior : priorRows Q 0 = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i.val < 0 := hi
    omega
  have hflag := (padded_projection_flag_tests hL h0 hH 0).1
  have hdep : rowSuffix 0 (Q 0) ∈ priorRows Q 0 := by
    by_contra h
    exact h0 (hflag.mp h)
  rw [hprior] at hdep
  have hz : rowSuffix 0 (Q 0) = 0 := hdep
  have hj := congrFun hz j
  simpa [rowSuffix] using hj

/-- The printed block conditions, without an extra hypothesis on row zero. -/
structure PositiveBlockRows {n : ℕ} (P : Matrix (Fin n) (Fin n) K) (g : ℕ) : Prop where
  /-- Upper entries repeat inside each ordered block. -/
  copy : ∀ a : ℕ, (ha : a % g = 0) → (hab : a + g ≤ n) →
    ∀ r : Fin n, (hr0 : 0 < r.val) → (hrg : r.val < g) →
      ∀ c : Fin n, (hc0 : a ≤ c.val) → c.val < a + g → r.val ≤ c.val - a →
        P ⟨a + r.val, by omega⟩ c = P r ⟨c.val - a, by omega⟩
  /-- Positive rows vanish beyond their own block. -/
  tail : ∀ a : ℕ, (ha : a % g = 0) → (hab : a + g ≤ n) →
    ∀ r : Fin n, (hr0 : 0 < r.val) → (hrg : r.val < g) →
      ∀ c : Fin n, a + g ≤ c.val → P ⟨a + r.val, by omega⟩ c = 0

/-- The padded projection and its complement have no positive entries in row zero. -/
theorem padded_complementary_row_zero {m : ℕ} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C)
    (hH : constantCoeff H = 1) (l : Label) (r c : Fin (m + 1))
    (hr : r.val = 0) (hc : 0 < c.val) :
    complementaryRows (1 - projOp m L H) l r c = 0 := by
  have hr0 : r = 0 := Fin.ext hr
  subst r
  have hc0 : (0 : Fin (m + 1)) ≠ c := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero] at this
    omega
  have hz := padded_projection_first_row hL h0 hH c
  cases l
  · simp [complementaryRows, Matrix.sub_apply, hc0, hz]
  · simp [complementaryRows, Matrix.sub_apply, hc0, hz]

/-- A smaller prefix counts the same seats before and after cropping the board. -/
theorem card_prefixSelection_filter {m k g : ℕ} (hk : k ≤ m) (hg : g ≤ k + 1)
    (S : Finset (Fin (m + 1))) :
    ((prefixSelection hk S).filter fun i => i.val < g).card =
      (S.filter fun i => i.val < g).card := by
  apply Finset.card_bij (fun i _ => prefixSeat hk i)
  · intro i hi
    obtain ⟨hiS, hig⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiS).2, hig⟩
  · intro i _ j _ hij
    exact (prefixSeat hk).injective hij
  · intro j hj
    obtain ⟨hjS, hjg⟩ := Finset.mem_filter.mp hj
    let i : Fin (k + 1) := ⟨j.val, by omega⟩
    have hi : prefixSeat hk i = j := Fin.ext rfl
    refine ⟨i, Finset.mem_filter.mpr ⟨?_, hjg⟩, hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hjS⟩

/-- The complement of a selected prefix is the prefix of the complement. -/
theorem prefixSelection_complement {m k : ℕ} (hk : k ≤ m)
    (S : Finset (Fin (m + 1))) :
    (Finset.univ : Finset (Fin (k + 1))) \ prefixSelection hk S =
      prefixSelection hk (Finset.univ \ S) := by
  ext i
  simp [prefixSelection]

/-- The actual cropped projection has the correct prefix-seat dimension count. -/
theorem actual_cropped_prefixSeatDimensions {n k g : ℕ} (P : Profile n)
    (hk : k < Prof.span P) (hcut : heightB P.cells k = 1)
    (hg0 : 0 < g) (hg : g ≤ k + 1) :
    let L := prefixBoard (Nat.le_of_lt hk) (Prof.properPaddedInverse P)
    let Q := projOp k L jtSeries
    (firstSeats P.cells g).card =
      Module.finrank LambdaField ((LinearMap.range (Matrix.toLin' (1 - Q))).map
        (coordinatePrefix hg)) +
      Module.finrank LambdaField
        ((LinearMap.range (LinearMap.id - Matrix.toLin' (1 - Q))).map
          (coordinatePrefix hg)) + 1 := by
  let hk' := Nat.le_of_lt hk
  let L := prefixBoard hk' (Prof.properPaddedInverse P)
  let C := prefixSelection hk' (Finset.univ.image (Prof.properCol P))
  let I := prefixSelection hk' (Finset.univ.image (Prof.properRow P))
  let Q := projOp k L jtSeries
  have hL : IsPaddedInverse (mulMat k jtSeries) L C I := proper_inverse_prefix P hk hcut
  have h0 : (0 : Fin (k + 1)) ∉ C := by
    intro h
    have hz : prefixSeat hk' (0 : Fin (k + 1)) = 0 := Fin.ext rfl
    have hs : prefixSeat hk' 0 ∈ Finset.univ.image (Prof.properCol P) :=
      (Finset.mem_filter.mp h).2
    rw [hz] at hs
    exact Prof.properPadded_zero_notMem P hs
  have hd := padded_projection_prefix_dimensions hg hL h0 constantCoeff_jtSeries
  change Module.finrank LambdaField ((LinearMap.range (Matrix.toLin' Q)).map (restrictPrefix hg)) =
      (C.filter fun i => i.val < g).card ∧
    Module.finrank LambdaField ((LinearMap.range (Matrix.toLin' (1 - Q))).map (restrictPrefix hg)) =
      (((Finset.univ : Finset (Fin (k + 1))) \ I).filter fun i => i.val < g).card at hd
  have hc : (C.filter fun i => i.val < g).card =
      ((Finset.univ.image (Prof.properCol P)).filter fun i => i.val < g).card :=
    card_prefixSelection_filter hk' hg _
  have hi : (((Finset.univ : Finset (Fin (k + 1))) \ I).filter fun i => i.val < g).card =
      (((Finset.univ : Finset (Fin (Prof.span P + 1))) \
        Finset.univ.image (Prof.properRow P)).filter fun i => i.val < g).card := by
    rw [show (Finset.univ : Finset (Fin (k + 1))) \ I =
      prefixSelection hk' (Finset.univ \ Finset.univ.image (Prof.properRow P)) from
      prefixSelection_complement hk' _]
    exact card_prefixSelection_filter hk' hg _
  have hrows := card_complement_properRow_prefix P (b := g) (by omega)
  have hcols := card_properCol_prefix_add_one P hg0 (by omega)
  have hsplit := firstSeats_card_split P.cells g
  rw [hc, hi, hrows] at hd
  have hlin : Matrix.toLin' (1 - Q) = LinearMap.id - Matrix.toLin' Q := by
    rw [map_sub, Matrix.toLin'_one]
  have hcomp : (LinearMap.id - Matrix.toLin' (1 - Q)) = Matrix.toLin' Q := by
    rw [hlin]
    abel
  change (firstSeats P.cells g).card =
    Module.finrank LambdaField ((LinearMap.range (Matrix.toLin' (1 - Q))).map
      (coordinatePrefix hg)) +
    Module.finrank LambdaField ((LinearMap.range (LinearMap.id - Matrix.toLin' (1 - Q))).map
      (coordinatePrefix hg)) + 1
  change (firstSeats P.cells g).card =
    Module.finrank LambdaField ((LinearMap.range (Matrix.toLin' (1 - Q))).map
      (restrictPrefix hg)) +
    Module.finrank LambdaField ((LinearMap.range (LinearMap.id - Matrix.toLin' (1 - Q))).map
      (restrictPrefix hg)) + 1
  rw [hcomp, hlin]
  rw [hlin] at hd
  obtain ⟨hd1, hd2⟩ := hd
  rw [← hd1] at hcols
  rw [← hd2] at hsplit
  rw [hsplit, ← hcols]
  exact (add_assoc _ _ _).symm

/-- The cropped inverse's two flag sets are the actual positive closed-word support seats. -/
theorem actual_cropped_seatCorrespondence {n k : ℕ} (P : Profile n)
    (hk : k < Prof.span P) (i : Fin (k + 1)) (hi : 0 < i.val) :
    (i ∉ prefixSelection (Nat.le_of_lt hk) (Finset.univ.image (Prof.properRow P)) ↔
      support (wordX P.cells) (wordY P.cells) .X i.val = 1) ∧
    (i ∈ prefixSelection (Nat.le_of_lt hk) (Finset.univ.image (Prof.properCol P)) ↔
      support (wordX P.cells) (wordY P.cells) .Y i.val = 1) := by
  let q := prefixSeat (Nat.le_of_lt hk) i
  have hq : q.val = i.val := rfl
  have hlast : q ≠ Fin.last (Prof.span P) := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_last, hq] at he
    have := i.isLt
    omega
  have hzero : q ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_zero, hq] at he
    omega
  have hspan : span P.cells = Prof.span P := by
    simpa [Prof.span] using (Prof.span_cells (P := P))
  have hbinary := (closedWord_wordX_wordY P.isConnectedSkew_cells).binary_le
    (k := i.val) (by have := i.isLt; omega : i.val ≤ span P.cells)
  constructor
  · simp only [prefixSelection, Finset.mem_filter, Finset.mem_univ, true_and, support]
    change (¬ q ∈ Finset.univ.image (Prof.properRow P)) ↔
      1 - wordX P.cells i.val = 1
    rw [mem_properRow_iff, and_iff_left hlast, hq]
    rcases hbinary.1 with hx | hx <;> simp [hx]
  · simp only [prefixSelection, Finset.mem_filter, Finset.mem_univ, true_and, support]
    change (q ∈ Finset.univ.image (Prof.properCol P)) ↔ wordY P.cells i.val = 1
    rw [mem_properCol_iff, and_iff_left hzero, hq]

/-- The actual cut-prefix projection supplies all rank-reading fields from the printed block
conditions.  The projection is complemented so its labels agree with `(1 - X, Y)`. -/
noncomputable def actualCroppedRankReading {n k g : ℕ} (P : Profile n)
    (hk : k < Prof.span P) (hcut : heightB P.cells k = 1)
    (hg0 : 0 < g) (hg : g ≤ k + 1)
    (hblocks : ∀ l, PositiveBlockRows
      (complementaryRows
        (1 - projOp k (prefixBoard (Nat.le_of_lt hk) (Prof.properPaddedInverse P)) jtSeries) l)
      g) : RankReading LambdaField P.cells (k + 1) g hg := by
  let hk' := Nat.le_of_lt hk
  let L := prefixBoard hk' (Prof.properPaddedInverse P)
  let C := prefixSelection hk' (Finset.univ.image (Prof.properCol P))
  let I := prefixSelection hk' (Finset.univ.image (Prof.properRow P))
  let U := unitU k L jtSeries
  let V := valueV k L jtSeries
  let Q := projOp k L jtSeries
  let G : Label → Matrix (Fin (k + 1)) (Fin (k + 1)) LambdaField
    | .X => mulMat k V⁻¹
    | .Y => mulMat k U⁻¹
  let F : Label → Matrix (Fin (k + 1)) (Fin (k + 1)) LambdaField
    | .X => mulMat k V
    | .Y => mulMat k U
  let S : Label → Set (Fin (k + 1))
    | .X => (I : Set _)ᶜ
    | .Y => C
  have hL : IsPaddedInverse (mulMat k jtSeries) L C I := proper_inverse_prefix P hk hcut
  have h0 : (0 : Fin (k + 1)) ∉ C := by
    intro h
    have hz : prefixSeat hk' (0 : Fin (k + 1)) = 0 := Fin.ext rfl
    have hs : prefixSeat hk' 0 ∈ Finset.univ.image (Prof.properCol P) :=
      (Finset.mem_filter.mp h).2
    rw [hz] at hs
    exact Prof.properPadded_zero_notMem P hs
  have hflags := padded_rank_gauges hL h0 constantCoeff_jtSeries
  have hQid : Q * Q = Q := projOp_idem hL h0
  have hcomp : (1 - Q) * (1 - Q) = 1 - Q := by
    calc
      _ = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = 1 - Q := by rw [hQid]; noncomm_ring
  refine
    { projection := 1 - Q
      gauges := G
      ungauges := F
      seats := S
      blocks := ?_
      flags := ?_
      seatCorrespondence := ?_
      idempotent := ?_
      prefixSeatDimensions := ?_ }
  · intro l
    refine ⟨?_, (hblocks l).copy, (hblocks l).tail⟩
    exact padded_complementary_row_zero hL h0 constantCoeff_jtSeries l
  · intro l
    cases l
    · exact hflags.2
    · simpa [complementaryRows, G, F, S] using hflags.1
  · intro l i hi
    have hs := actual_cropped_seatCorrespondence P hk i hi
    cases l
    · exact hs.1
    · exact hs.2
  · intro x
    change Matrix.toLin' (1 - Q) (Matrix.toLin' (1 - Q) x) = Matrix.toLin' (1 - Q) x
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hcomp]
  · exact actual_cropped_prefixSeatDimensions P hk hcut hg0 hg

/-- Rank data read the same closed words after a translation of the diagram. -/
def RankReading.translateDiagram {A : Diagram} {p g : ℕ} {hgp : g ≤ p}
    (hA : IsConnectedSkew A) (hp : p ≤ span A) (v : ℤ × ℤ)
    (R : RankReading K A p g hgp) : RankReading K (translate v A) p g hgp := by
  have hword (k : ℕ) (hk : k ≤ span A) :
      wordX (translate v A) k = wordX A k ∧ wordY (translate v A) k = wordY A k :=
    ⟨wordX_translate hA v hk, wordY_translate hA v hk⟩
  have hseats : firstSeats (translate v A) g = firstSeats A g := by
    ext ⟨l, k⟩
    simp only [firstSeats, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_range, true_and]
    by_cases hk : k < g
    · have hw := hword k (by omega)
      cases l <;> simp [hk, support, hw.1, hw.2]
    · simp [hk]
  refine { R with seatCorrespondence := ?_, prefixSeatDimensions := ?_ }
  · intro l i hi
    have hw := hword i.val (by have := i.isLt; omega)
    have hsup : support (wordX (translate v A)) (wordY (translate v A)) l i.val =
        support (wordX A) (wordY A) l i.val := support_eq_of_words hw l
    rw [hsup]
    exact R.seatCorrespondence l i hi
  · rw [hseats]
    exact R.prefixSeatDimensions

/-- A proper pitch-`k + 1` chart gives the height-one cut of the parent's profile. -/
theorem profile_chart_cut {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) :
    k < Prof.span (cellProfile B).2 ∧
      heightB (cellProfile B).2.cells k = 1 ∧ k + 1 ≤ span (cellProfile B).2.cells := by
  let P := (cellProfile B).2
  obtain ⟨v, hv⟩ := hB.exists_translate_cells
  have hspan : span B = span P.cells := by
    calc
      span B = span (translate v P.cells) := congrArg span hv
      _ = span P.cells := SkewGluing.span_translate v
  have hprofspan : span P.cells = Prof.span P := by
    simpa [Prof.span] using (Prof.span_cells (P := P))
  obtain ⟨_, hp, hM, hw, _, _, _, _⟩ := chart_numerics hper.symm hχ
  have hN : span B = span χ.D * (k + 1) + χ.ω.width :=
    (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hpB : k + 1 ≤ span B := by
    have hm : k + 1 ≤ span χ.D * (k + 1) :=
      Nat.le_mul_of_pos_left (k + 1) (by omega)
    omega
  have hfacts := chart_facts hB hχ hch hper rfl hp hM hw hN
  have hzero : heightB χ.D 0 = 1 := by
    simp [heightB, wordHeight_zero, wordY_zero, wordX_zero]
  have hs := hfacts.2.2.2.2 0 (by omega)
  have hcutB : heightB B k = 1 := by
    have he := (hs.1.trans hs.2.1).symm
    simpa only [zero_mul, zero_add, one_mul, Nat.add_sub_cancel, hzero] using he
  have htrans := heightB_translate P.isConnectedSkew_cells v (k := k) (by omega : k ≤ span P.cells)
  have hcutP : heightB P.cells k = 1 := by
    calc
      heightB P.cells k = heightB (translate v P.cells) k := htrans.symm
      _ = heightB B k := congrArg (fun D => heightB D k) hv.symm
      _ = 1 := hcutB
  have hpP : k + 1 ≤ span P.cells := hspan ▸ hpB
  have hkP : k < Prof.span P := by
    rw [← hprofspan]
    exact (Nat.lt_succ_self k).trans_le hpP
  exact ⟨hkP, hcutP, hpP⟩

/-- The actual proper projection on the first `k + 1` sites, complemented for support labels. -/
noncomputable def chartRankMatrix {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) : Matrix (Fin (k + 1)) (Fin (k + 1)) LambdaField :=
  1 - projOp k
    (prefixBoard (Nat.le_of_lt (profile_chart_cut hB hχ hch hper).1)
      (Prof.properPaddedInverse (cellProfile B).2)) jtSeries

/-- The matrix used in the rank test is the complement of the actual full-projection prefix. -/
theorem chartRankMatrix_eq_actual_prefix {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) :
    chartRankMatrix hB hχ hch hper =
      1 - prefixBoard (Nat.le_of_lt (profile_chart_cut hB hχ hch hper).1)
        (projOp (Prof.span (cellProfile B).2)
          (Prof.properPaddedInverse (cellProfile B).2) jtSeries) := by
  unfold chartRankMatrix
  rw [proper_projection_prefix (cellProfile B).2
    (profile_chart_cut hB hχ hch hper).1 (profile_chart_cut hB hχ hch hper).2.1]

/-- The genuine cropped proper-square matrix gives rank data from its positive block conditions. -/
noncomputable def chartRankReading {B : Diagram} {χ : Chart} {k g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hg0 : 0 < g) (hg : g ≤ k + 1)
    (hblocks : ∀ l, PositiveBlockRows
      (complementaryRows (chartRankMatrix hB hχ hch hper) l) g) :
    RankReading LambdaField B (k + 1) g hg := by
  let P := (cellProfile B).2
  have hcut := profile_chart_cut hB hχ hch hper
  let R := actualCroppedRankReading P hcut.1 hcut.2.1 hg0 hg hblocks
  let v := Classical.choose hB.exists_translate_cells
  have hv := Classical.choose_spec hB.exists_translate_cells
  have Rt := R.translateDiagram P.isConnectedSkew_cells hcut.2.2 v
  exact hv.symm ▸ Rt

/-- The actual proper-square block test gives divisor charts in both the parent and its inner. -/
theorem divisor_charts_of_actual_block_test {B : Diagram} {χ : Chart} {k g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (hg : 2 ≤ g) (hgp : g < k + 1) (hdiv : g ∣ k + 1)
    (hblocks : ∀ l, PositiveBlockRows
      (complementaryRows (chartRankMatrix hB hχ hch hper) l) g)
    (hblocksR : ∀ l, PositiveBlockRows
      (complementaryRows
        (chartRankMatrix (isConnectedSkew_rotate hB) hχ.rotate
          (TwoRoots.chart_rotate hχ hch)
          (by change χ.ω.rotate.period = k + 1; rw [MarkedInner.period_rotate]; exact hper)) l) g) :
    HasProperPitch B g ∧ HasProperPitch χ.ω.E g ∧
      (∀ ψ ξ : Chart, ψ.IsProperLegal → ψ.IsChartOf B → ψ.period = g →
        ξ.IsProperLegal → ξ.IsChartOf χ.ω.E → ξ.period = g →
        ∃ v, ξ.ω.E = translate v ψ.ω.E) := by
  have hperR : χ.rotate.period = k + 1 := by
    change χ.ω.rotate.period = k + 1
    rw [MarkedInner.period_rotate]
    exact hper
  let R := chartRankReading hB hχ hch hper (by omega) (by omega) hblocks
  let RR := chartRankReading (isConnectedSkew_rotate hB) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) hperR (by omega) (by omega) hblocksR
  exact divisor_charts_of_rankReadings hB hχ hch hper hg hgp hdiv R RR

end SkewRestorationTensor
