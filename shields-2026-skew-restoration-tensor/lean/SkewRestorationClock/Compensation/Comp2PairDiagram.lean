/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairDiagram.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairNative
import SkewRestorationClock.Compensation.Comp2SpanningCorner
import SkewRestorationClock.OrdinaryAnchorCoframes
import SkewRestorationClock.LiveCapFlags
import SkewCoframeRigidity.Unshifted.Exclusion.Disconnected.Congr
import SkewCoframeRigidity.Stationary.UnitCase.Embed

/-!
# `lem:native-pair`: the connected diagram of the flags of a spanning head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "the evaluated coframe puts the spanning head inside the initial
support" uses the coframe coordinates of the head's flags; these are those of a connected diagram.

For a padded inverse `L` of `mulMat w jtSeries` with flags `C`, `I` and a nonzero upper corner
`L 0 w`:

* `inv_eq_zero_of_zero_block`: if the square matrix `N` is zero on the rows after `k` and the
  columns up to `k`, then the right inverse vanishes at the opposite block.
* `flag_connected`: in the decreasing enumerations of the row and column flags, the column flag
  `γ k` lies at or below the next row flag `ρ (k + 1)`: a violation would put the corner in
  that block.
* `exists_flagDiagram`: the enumerations are the row and column beta lists of a connected
  `BetaDiagram` of span `w`; `flagRows`, `flagCols` are the sorted embeddings with the anchors last.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators PowerSeries
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe

section BlockZero

/-- **A zero block of a matrix gives the opposite zero block of its right inverse.** -/
theorem inv_eq_zero_of_zero_block {K : Type*} [Field K] {n : ℕ} {N L : Matrix (Fin n) (Fin n) K}
    (hNL : N * L = 1) {k : ℕ} (hz : ∀ i j : Fin n, k < i.val → j.val ≤ k → N i j = 0)
    {c ρ : Fin n} (hc : k < c.val) (hρ : ρ.val ≤ k) : L c ρ = 0 := by
  have : Invertible N := invertibleOfRightInverse N L hNL
  have hL : N⁻¹ = L := Matrix.inv_eq_right_inv hNL
  have hbt : N.BlockTriangular (fun i : Fin n => if i.val ≤ k then (0 : ℕ) else 1) := by
    intro i j hij
    simp only at hij
    by_cases hi : i.val ≤ k
    · rw [ite_eq_left hi] at hij
      omega
    · by_cases hj : j.val ≤ k
      · exact hz i j (by omega) hj
      · rw [ite_eq_right hi, ite_eq_right hj] at hij
        omega
  have := Matrix.blockTriangular_inv_of_blockTriangular hbt
  rw [← hL]
  apply this
  simp only [ite_eq_left hρ, ite_eq_right (not_le.mpr hc)]
  omega

end BlockZero

section Sorted

variable {w : ℕ}

/-- The decreasing enumeration of a finset of seats. -/
noncomputable def decEnum {n : ℕ} (S : Finset (Fin (w + 1))) (h : S.card = n) :
    Fin n → Fin (w + 1) :=
  fun i => S.orderEmbOfFin h i.rev

theorem decEnum_strictAnti {n : ℕ} (S : Finset (Fin (w + 1))) (h : S.card = n) :
    StrictAnti (decEnum S h) := by
  intro i j hij
  exact (S.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.mpr hij)

theorem decEnum_mem {n : ℕ} (S : Finset (Fin (w + 1))) (h : S.card = n) (i : Fin n) :
    decEnum S h i ∈ S :=
  Finset.orderEmbOfFin_mem S h _

theorem decEnum_image {n : ℕ} (S : Finset (Fin (w + 1))) (h : S.card = n) :
    S = Finset.univ.image (decEnum S h) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hx
    have : x ∈ Set.range (S.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := this
    exact ⟨i.rev, by simp [decEnum, hi]⟩
  · rintro ⟨i, rfl⟩
    exact decEnum_mem S h i

end Sorted

section Connected

variable {w : ℕ}

/-- **The flags of a head with a nonzero corner form a connected diagram.**  In the decreasing
enumerations `ρ` of the row flags and `γ` of the column flags, `γ k ≤ ρ (k + 1)`. -/
theorem flag_connected {n : ℕ} (ρ γ : Fin (n + 1) → Fin (w + 1)) (hρ : StrictAnti ρ)
    (hγ : StrictAnti γ)
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (hrows : I = Finset.univ.image ρ)
    (hcols : C = Finset.univ.image γ) (hcorner : L 0 (Fin.last w) ≠ 0)
    (h0 : γ (Fin.last n) = 0) (hl : ρ 0 = Fin.last w) (k : Fin n) :
    γ k.castSucc ≤ ρ k.succ := by
  classical
  by_contra hlt
  push Not at hlt
  have hNL : (mulMat w jtSeries).submatrix ρ γ * L.submatrix γ ρ = 1 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have h1 := hL.right (ρ i) (by rw [hrows]; simp) (ρ i') (by rw [hrows]; simp)
    rw [hcols, Finset.sum_image (fun a _ b _ h => hγ.injective h)] at h1
    rw [h1]
    exact if_congr hρ.injective.eq_iff rfl rfl
  have hz : ∀ i j : Fin (n + 1), k.val < i.val → j.val ≤ k.val →
      (mulMat w jtSeries).submatrix ρ γ i j = 0 := by
    intro i j hi hj
    simp only [Matrix.submatrix_apply, mulMat_apply]
    have h1 : ρ i ≤ ρ k.succ := hρ.antitone (by rw [Fin.le_def]; simp; omega)
    have h2 : γ k.castSucc ≤ γ j := hγ.antitone (by rw [Fin.le_def]; simp; omega)
    rw [ite_eq_right (Nat.not_le.mpr (show (ρ i : ℕ) < γ j from
      lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)))]
  have := inv_eq_zero_of_zero_block hNL hz (c := Fin.last n) (ρ := 0) (by simp)
    (by simp)
  apply hcorner
  simpa [h0, hl] using this

end Connected

section Diagram

variable {w : ℕ}

/-- **The sorted row embedding of a head**, the anchor row `w` last. -/
def flagRows {n : ℕ} (ρ : Fin (n + 1) → Fin (w + 1)) (hρ : StrictAnti ρ) (hl : ρ 0 = Fin.last w) :
    (Fin n ⊕ Unit) ↪ Fin (w + 1) where
  toFun := Sum.elim (fun j => ρ j.succ) (fun _ => Fin.last w)
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Fin.succ_injective _ (hρ.injective h))
    · exfalso
      have : ρ a.succ = ρ 0 := by rw [hl]; exact h
      exact Fin.succ_ne_zero _ (hρ.injective this)
    · exfalso
      have : ρ b.succ = ρ 0 := by rw [hl]; exact h.symm
      exact Fin.succ_ne_zero _ (hρ.injective this)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)

/-- **The sorted column embedding of a head**, the anchor column `0` last. -/
def flagCols {n : ℕ} (γ : Fin (n + 1) → Fin (w + 1)) (hγ : StrictAnti γ)
    (h0 : γ (Fin.last n) = 0) : (Fin n ⊕ Unit) ↪ Fin (w + 1) where
  toFun := Sum.elim (fun j => γ j.castSucc) (fun _ => 0)
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Fin.castSucc_injective _ (hγ.injective h))
    · exfalso
      have : γ a.castSucc = γ (Fin.last n) := by rw [h0]; exact h
      exact (Fin.castSucc_lt_last a).ne (hγ.injective this)
    · exfalso
      have : γ b.castSucc = γ (Fin.last n) := by rw [h0]; exact h.symm
      exact (Fin.castSucc_lt_last b).ne (hγ.injective this)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)

theorem flagRows_map {n : ℕ} (ρ : Fin (n + 1) → Fin (w + 1)) (hρ : StrictAnti ρ)
    (hl : ρ 0 = Fin.last w) :
    Finset.univ.map (flagRows ρ hρ hl) = Finset.univ.image ρ := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨z | z, rfl⟩
    · exact ⟨z.succ, rfl⟩
    · exact ⟨0, hl⟩
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · exact ⟨Sum.inr (), hl.symm⟩
    · exact ⟨Sum.inl k, rfl⟩

theorem flagCols_map {n : ℕ} (γ : Fin (n + 1) → Fin (w + 1)) (hγ : StrictAnti γ)
    (h0 : γ (Fin.last n) = 0) :
    Finset.univ.map (flagCols γ hγ h0) = Finset.univ.image γ := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨z | z, rfl⟩
    · exact ⟨z.castSucc, rfl⟩
    · exact ⟨Fin.last n, h0⟩
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact ⟨Sum.inr (), h0.symm⟩
    · exact ⟨Sum.inl k, rfl⟩

/-- **The enumerations of a connected pair of flags are the beta lists of a connected diagram.** -/
theorem exists_flagDiagram (hw : 0 < w) {n : ℕ} (ρ γ : Fin (n + 1) → Fin (w + 1))
    (hρ : StrictAnti ρ) (hγ : StrictAnti γ) (h0 : γ (Fin.last n) = 0) (hl : ρ 0 = Fin.last w)
    (hconn : ∀ k : Fin n, γ k.castSucc ≤ ρ k.succ) :
    ∃ D : BetaDiagram (n + 1), D.Connected ∧ span D = w ∧
      (∀ i : Fin n, rowPos D i = ρ i.succ) ∧ (∀ j : Fin n, colPos D j = γ j.castSucc) := by
  have hne : ∀ i : Fin (n + 1), (γ i : ℕ) < ρ i := by
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : ρ 0 = Fin.last w := hl
        simp only [Fin.last_zero] at *
        rw [h0, this]
        simp only [Fin.val_zero, Fin.val_last]
        exact hw
      · let m : Fin n := ⟨n - 1, by omega⟩
        have h1 := hconn m
        have hm : m.succ = Fin.last n := Fin.ext (by simp [m]; omega)
        have h2 : γ (Fin.last n) < γ m.castSucc :=
          hγ (Fin.lt_def.mpr (by simp [m]; omega))
        rw [hm] at h1
        rw [h0] at h2 ⊢
        have h3 : (0 : ℕ) < (γ m.castSucc : ℕ) := by
          have := Fin.lt_def.mp h2
          simpa using this
        have h4 := Fin.le_def.mp h1
        omega
    · have h1 := hconn k
      have h2 : ρ k.succ < ρ k.castSucc := hρ Fin.castSucc_lt_succ
      have := Fin.le_def.mp h1
      have := Fin.lt_def.mp h2
      omega
  let D : BetaDiagram (n + 1) :=
    { row := fun i => ((ρ i : ℕ) : ℤ)
      col := fun i => ((γ i : ℕ) : ℤ)
      row_strictAnti := fun i j hij => by
        have := Fin.lt_def.mp (hρ hij)
        show ((ρ j : ℕ) : ℤ) < ((ρ i : ℕ) : ℤ)
        exact_mod_cast this
      col_strictAnti := fun i j hij => by
        have := Fin.lt_def.mp (hγ hij)
        show ((γ j : ℕ) : ℤ) < ((γ i : ℕ) : ℤ)
        exact_mod_cast this
      row_nonempty := fun i => by exact_mod_cast hne i }
  have hspan : span D = w := by
    simp only [span, BetaDiagram.largestLabel, D, hl, h0, Fin.val_last, Fin.val_zero]
    simp
  refine ⟨D, ⟨Nat.succ_pos n, fun i hi => ?_⟩, hspan, fun i => ?_, fun j => ?_⟩
  · let k : Fin n := ⟨i.val, by omega⟩
    have h1 := Fin.le_def.mp (hconn k)
    have e1 : i = k.castSucc := Fin.ext rfl
    have e2 : (⟨i.val + 1, hi⟩ : Fin (n + 1)) = k.succ := Fin.ext rfl
    rw [e2]
    change ((γ i : ℕ) : ℤ) ≤ ((ρ k.succ : ℕ) : ℤ)
    rw [e1]
    exact_mod_cast h1
  · simp only [rowPos, D, h0, Fin.val_zero, Nat.cast_zero, sub_zero]
    simp
  · simp only [colPos, D, h0, Fin.val_zero, Nat.cast_zero, sub_zero]
    simp

end Diagram

section Placed

variable {L : Type*} [Field L] {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- **The evaluated creation column at any seat**: the placed anchor output of the proper
inverse. -/
theorem eval_coeff_headCreation_seat (α : L) (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (k : Fin (w + 1)) :
    Polynomial.eval α (PowerSeries.coeff (k : ℕ) (headCreation a rows cols B)) =
      placedAnchorOutput cols B (fun j => a (rows (Sum.inl j) : ℕ)) k := by
  have hb : ∀ j, (affineHeadRaw w a) (rows (Sum.inl j)) (cols (Sum.inr ())) =
      Polynomial.C (a (rows (Sum.inl j) : ℕ)) := by
    intro j
    rw [hc]
    apply affineHeadRaw_col_zero
    intro h
    have : rows (Sum.inl j) = rows (Sum.inr ()) := by rw [hr]; exact Fin.ext (by simpa using h)
    exact Sum.inl_ne_inr (rows.injective this)
  unfold headCreation
  change Polynomial.eval α (coframeColumn w _ k) = _
  rw [coframe_column_window_series]
  rw [placedAnchorOutput_apply, placedAnchorOutput_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : cols j = k
  · simp only [hj, ite_true]
    rcases j with i | u
    · simp [anchorOutput, hb, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Polynomial.eval_finsetSum]
    · simp [anchorOutput]
  · simp [hj]

/-- **The evaluated terminal row at any seat**: the placed anchor input of the proper inverse,
read at the reversed seat. -/
theorem eval_coeff_headTerminal_seat (α : L) (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (k : Fin (w + 1)) :
    Polynomial.eval α (PowerSeries.coeff (k : ℕ) (headTerminal a rows cols B)) =
      placedAnchorInput rows B (fun i => a (w - (cols (Sum.inl i) : ℕ))) k.rev := by
  have hv : ∀ i, (affineHeadRaw w a) (rows (Sum.inr ())) (cols (Sum.inl i)) =
      Polynomial.C (a (w - (cols (Sum.inl i) : ℕ))) := by
    intro i
    rw [hr]
    apply affineHeadRaw_row_last
    intro h
    have : cols (Sum.inl i) = cols (Sum.inr ()) := by rw [hc]; exact Fin.ext h
    exact Sum.inl_ne_inr (cols.injective this)
  unfold headTerminal
  change Polynomial.eval α (coframeColumn w _ k) = _
  rw [coframe_column_window_series]
  rw [placedAnchorInput_apply, placedAnchorInput_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : rows j = k.rev
  · simp only [hj, ite_true]
    rcases j with i | u
    · simp [anchorInput, hv, Matrix.vecMul, dotProduct, Matrix.map_apply,
        Polynomial.eval_finsetSum]
    · simp [anchorInput]
  · simp [hj]

end Placed

section Transport

open Polynomial in
theorem algebraMap_lowerLetters {w j : ℕ} (hj : j < w) :
    algebraMap (markedCapLowerField w) PhysicalCoframeField (lowerLetters w j) =
      physicalCoframeLetters j := by
  simp [lowerLetters, hj]

/-- The coframe over the lower field maps onto the physical coframe. -/
theorem coframe_lower_map {w r : ℕ} (D : BetaDiagram (r + 1)) (hW : span D = w) :
    (coframeOf (lowerLetters w) D).map
        (algebraMap (markedCapLowerField w) PhysicalCoframeField) = physicalCoframe D := by
  rw [← SkewCoframeRigidity.UnitCase.coframeOf_map]
  exact SkewCoframeRigidity.Unshifted.coframeOf_congr D
    (fun k hk => algebraMap_lowerLetters (by omega))

theorem phys_coframe_coeff_ne_zero_iff {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) {i : ℕ} (hi : 0 < i) :
    (physicalCoframe D).coeff i ≠ 0 ↔ i ∈ colSet D := by
  rw [← coframe_coeff_ne_zero_iff hD hi, ← physicalCoframe_map D, Polynomial.coeff_map]
  exact (map_ne_zero_iff physicalEmbed physicalEmbed.injective).symm

theorem phys_numerator_coeff_eq_zero_iff {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) {i : ℕ} (hi : 0 < i) (hw : i < span D) :
    (numeratorOf physicalCoframeLetters D).coeff i = 0 ↔ i ∈ rowSet D := by
  have hseries : PowerSeries.map physicalEmbed (seriesOf physicalCoframeLetters) =
      PowerSeries.C (cohLetters 0)⁻¹ * seriesOf cohLetters := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul]
    simp only [seriesOf, PowerSeries.coeff_mk, physicalEmbed_letter,
      SkewCoframeRigidity.UnitCase.normLetters_eq]
  have hscale : physicalEmbed ((numeratorOf physicalCoframeLetters D).coeff i) =
      (cohLetters 0)⁻¹ * (numerator D).coeff i := by
    rw [numeratorOf_coeff, ite_eq_left hw, ← PowerSeries.coeff_map, map_mul]
    change PowerSeries.coeff i (PowerSeries.map physicalEmbed (seriesOf physicalCoframeLetters) *
      PowerSeries.map physicalEmbed (physicalCoframe D : PowerSeries PhysicalCoframeField)) = _
    rw [← Polynomial.polynomial_map_coe, physicalCoframe_map, hseries, mul_assoc,
      PowerSeries.coeff_C_mul]
    have hn := numeratorOf_coeff cohLetters D i
    rw [ite_eq_left hw] at hn
    change (cohLetters 0)⁻¹ *
      PowerSeries.coeff i (seriesOf cohLetters * (coframe D : PowerSeries CohField)) =
      (cohLetters 0)⁻¹ * (numerator D).coeff i
    exact congrArg (fun x : CohField => (cohLetters 0)⁻¹ * x) hn.symm
  calc
    _ ↔ physicalEmbed ((numeratorOf physicalCoframeLetters D).coeff i) = 0 :=
      (map_eq_zero_iff physicalEmbed physicalEmbed.injective).symm
    _ ↔ (numerator D).coeff i = 0 := by
      rw [hscale, mul_eq_zero]
      exact ⟨fun h => h.resolve_left (inv_ne_zero
        SkewCoframeRigidity.UnitCase.cohLetters_zero_ne_zero), Or.inr⟩
    _ ↔ _ := numerator_coeff_eq_zero_iff hD hi hw

/-- Coframe coefficients over the lower field are nonzero exactly at the column seats. -/
theorem lower_coeff_ne_zero_iff {w r : ℕ} {D : BetaDiagram (r + 1)} (hD : D.Connected)
    (hW : span D = w) {s : ℕ} (hs : 0 < s) :
    (coframeOf (lowerLetters w) D).coeff s ≠ 0 ↔ s ∈ colSet D := by
  rw [← phys_coframe_coeff_ne_zero_iff hD hs, ← coframe_lower_map D hW, Polynomial.coeff_map]
  exact (map_ne_zero_iff _ (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective).symm

/-- The numerator coefficient of the lower-field coframe vanishes exactly at the row seats. -/
theorem lower_numerator_ne_zero_iff {w r : ℕ} {D : BetaDiagram (r + 1)} (hD : D.Connected)
    (hW : span D = w) {k : ℕ} (hk : 0 < k) (hkw : k < w) :
    PowerSeries.coeff k (seriesOf (lowerLetters w) * (coframeOf (lowerLetters w) D : PowerSeries _))
      ≠ 0 ↔ k ∉ rowSet D := by
  have hmap : algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff k (seriesOf (lowerLetters w) *
        (coframeOf (lowerLetters w) D : PowerSeries _))) =
      (numeratorOf physicalCoframeLetters D).coeff k := by
    rw [numeratorOf_coeff, ite_eq_left (by omega : k < span D)]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [map_mul]
    congr 1
    · simp only [seriesOf, PowerSeries.coeff_mk]
      exact algebraMap_lowerLetters (by omega)
    · simp only [Polynomial.coeff_coe]
      have h := coframe_lower_map D hW
      unfold physicalCoframe at h
      rw [← h, Polynomial.coeff_map]
  rw [← (map_ne_zero_iff _ (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective),
    hmap, Ne, phys_numerator_coeff_eq_zero_iff hD hk (by omega)]

theorem mem_rowSet_rotation' {r : ℕ} (D : BetaDiagram (r + 1)) (k : ℕ) :
    k ∈ rowSet D.rotation ↔ 0 < k ∧ k < span D ∧ span D - k ∈ colSet D := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    have he := rowPos_rotation_add D i
    refine ⟨rowPos_pos _ _, by rw [← span_rotation D]; exact rowPos_lt_span _ _, ?_⟩
    rw [show span D - rowPos D.rotation i = colPos D i.rev by omega]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rintro ⟨_, _, h⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have he := rowPos_rotation_add D j.rev
    rw [Fin.rev_rev] at he
    exact Finset.mem_image.mpr ⟨j.rev, Finset.mem_univ _, by omega⟩

end Transport

section FlagData

/-- **A connected diagram with its sorted anchored embeddings.**  The rows of the head are the
row beta positions below the top one and the top row `w`; the columns are the column beta
positions above the last one and the anchor `0`. -/
structure FlagData (w r : ℕ) where
  D : BetaDiagram (r + 1)
  rows : (Fin r ⊕ Unit) ↪ Fin (w + 1)
  cols : (Fin r ⊕ Unit) ↪ Fin (w + 1)
  connected : D.Connected
  span_eq : span D = w
  hr : rows (Sum.inr ()) = Fin.last w
  hc : cols (Sum.inr ()) = 0
  hrows : ∀ i, (rows (Sum.inl i) : ℕ) = rowPos D i
  hcols : ∀ j, (cols (Sum.inl j) : ℕ) = colPos D j

variable {w r : ℕ}

/-- **Both anchored coframes, at every seat, over the lower field.** -/
theorem FlagData.anchor_coframes (F : FlagData w r)
    (B : Matrix (Fin r) (Fin r) (markedCapLowerField w))
    (hAB : (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (F.rows ∘ Sum.inl)
      (F.cols ∘ Sum.inl) * B = 1) (s : Fin (w + 1)) :
    placedAnchorOutput F.cols B (fun j => lowerLetters w (F.rows (Sum.inl j) : ℕ)) s =
        (coframeOf (lowerLetters w) F.D).coeff s ∧
      placedAnchorInput F.rows B (fun i => lowerLetters w (w - (F.cols (Sum.inl i) : ℕ))) s.rev =
        (coframeOf (lowerLetters w) F.D.rotation).coeff s := by
  have key := ordinary_anchor_coframes F.D F.span_eq (lowerLetters w) F.rows F.cols F.hr F.hc
    F.hrows F.hcols B hAB s
  have hb : (fun i => (Shields.toeplitzLower (lowerLetters w) (w + 1)) (F.rows (Sum.inl i))
      (F.cols (Sum.inr ()))) = fun j => lowerLetters w (F.rows (Sum.inl j) : ℕ) := by
    funext j
    rw [F.hc, Shields.toeplitzLower_apply]
    simp
  have hv : (fun j => (Shields.toeplitzLower (lowerLetters w) (w + 1)) (F.rows (Sum.inr ()))
      (F.cols (Sum.inl j))) = fun i => lowerLetters w (w - (F.cols (Sum.inl i) : ℕ)) := by
    funext j
    rw [F.hr, Shields.toeplitzLower_apply]
    have := (F.cols (Sum.inl j)).isLt
    simp only [Fin.val_last]
    rw [ite_eq_left (by omega)]
  rw [hb, hv] at key
  exact key

/-- **The creation coefficients at the column seats are nonzero.** -/
theorem FlagData.creationCoeff_ne_zero (F : FlagData w r)
    (B : Matrix (Fin r) (Fin r) (markedCapLowerField w))
    (hAB : (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (F.rows ∘ Sum.inl)
      (F.cols ∘ Sum.inl) * B = 1) (i : Fin r) :
    creationCoeff (lowerLetters w) F.rows B i ≠ 0 := by
  have h := (F.anchor_coframes B hAB (F.cols (Sum.inl i))).1
  rw [placedAnchorOutput_inl] at h
  change -(B *ᵥ fun j => lowerLetters w (F.rows (Sum.inl j) : ℕ)) i ≠ 0
  rw [h, F.hcols]
  exact (lower_coeff_ne_zero_iff F.connected F.span_eq (colPos_pos _ _)).mpr
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- **The terminal coefficients at the row seats are nonzero.** -/
theorem FlagData.terminalCoeff_ne_zero (F : FlagData w r)
    (B : Matrix (Fin r) (Fin r) (markedCapLowerField w))
    (hAB : (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (F.rows ∘ Sum.inl)
      (F.cols ∘ Sum.inl) * B = 1) (j : Fin r) :
    terminalCoeff (lowerLetters w) F.cols B j ≠ 0 := by
  have h := (F.anchor_coframes B hAB ((F.rows (Sum.inl j)).rev)).2
  rw [Fin.rev_rev, placedAnchorInput_inl] at h
  change -((fun i => lowerLetters w (w - (F.cols (Sum.inl i) : ℕ))) ᵥ* B) j ≠ 0
  rw [h]
  have he := colPos_rotation_add F.D j.rev
  rw [Fin.rev_rev] at he
  have hv : (((F.rows (Sum.inl j)).rev : Fin (w + 1)) : ℕ) = colPos F.D.rotation j.rev := by
    have := (F.rows (Sum.inl j)).isLt
    rw [Fin.val_rev, F.hrows]
    have := F.span_eq
    omega
  rw [hv]
  exact (lower_coeff_ne_zero_iff F.connected.rotation (by rw [span_rotation]; exact F.span_eq)
    (colPos_pos _ _)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem hpole_coeff_mul_eq {w : ℕ} (α : markedCapLowerField w)
    (G G' : PowerSeries (markedCapLowerField w)) {k : ℕ} (hk : k < w)
    (hG : ∀ q ≤ k, PowerSeries.coeff q G = PowerSeries.coeff q G') :
    PowerSeries.coeff k (Hpole w α * G) =
      PowerSeries.coeff k (seriesOf (lowerLetters w) * G') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hG p.2 (by omega)]
  congr 1
  simp only [Hpole, seriesOf, PowerSeries.coeff_mk]
  rw [ite_eq_right (by omega)]

/-- **The product with the heat series at the pole, creation side, is the numerator.** -/
theorem FlagData.creation_numerator_ne_zero (F : FlagData w r)
    (B : Matrix (Fin r) (Fin r) (markedCapLowerField w))
    (hAB : (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (F.rows ∘ Sum.inl)
      (F.cols ∘ Sum.inl) * B = 1) (α : markedCapLowerField w) (k : Fin (w + 1))
    (hk0 : 0 < (k : ℕ)) (hkw : (k : ℕ) < w) (hk : k ∉ Set.range F.rows) :
    PowerSeries.coeff (k : ℕ) (Hpole w α * PowerSeries.map (Polynomial.evalRingHom α)
      (headCreation (lowerLetters w) F.rows F.cols B)) ≠ 0 := by
  rw [hpole_coeff_mul_eq α _ (((coframeOf (lowerLetters w) F.D : Polynomial _)) :
    PowerSeries (markedCapLowerField w)) hkw ?_]
  · rw [lower_numerator_ne_zero_iff F.connected F.span_eq hk0 hkw]
    rintro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    apply hk
    refine ⟨Sum.inl i, Fin.ext ?_⟩
    rw [F.hrows, hi]
  · intro q hq
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe]
    have h1 := eval_coeff_headCreation_seat α (lowerLetters w) F.rows F.cols F.hr F.hc B
      ⟨q, by omega⟩
    have h2 := (F.anchor_coframes B hAB ⟨q, by omega⟩).1
    exact h1.trans h2

/-- **The product with the heat series at the pole, terminal side, is the rotated numerator.** -/
theorem FlagData.terminal_numerator_ne_zero (F : FlagData w r)
    (B : Matrix (Fin r) (Fin r) (markedCapLowerField w))
    (hAB : (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (F.rows ∘ Sum.inl)
      (F.cols ∘ Sum.inl) * B = 1) (α : markedCapLowerField w) (d : ℕ)
    (hd0 : 0 < d) (hdw : d < w) (hd : (⟨w - d, by omega⟩ : Fin (w + 1)) ∉ Set.range F.cols) :
    PowerSeries.coeff d (Hpole w α * PowerSeries.map (Polynomial.evalRingHom α)
      (headTerminal (lowerLetters w) F.rows F.cols B)) ≠ 0 := by
  have hspan : span F.D.rotation = w := by rw [span_rotation]; exact F.span_eq
  rw [hpole_coeff_mul_eq α _ (((coframeOf (lowerLetters w) F.D.rotation : Polynomial _)) :
    PowerSeries (markedCapLowerField w)) hdw ?_]
  · rw [lower_numerator_ne_zero_iff F.connected.rotation hspan hd0 hdw]
    intro hmem
    rw [mem_rowSet_rotation', F.span_eq] at hmem
    obtain ⟨-, -, hcol⟩ := hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hcol
    apply hd
    refine ⟨Sum.inl j, Fin.ext ?_⟩
    rw [F.hcols, hj]
  · intro q hq
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe]
    have h1 := eval_coeff_headTerminal_seat α (lowerLetters w) F.rows F.cols F.hr F.hc B
      ⟨q, by omega⟩
    have h2 := (F.anchor_coframes B hAB ⟨q, by omega⟩).2
    exact h1.trans h2

end FlagData

section FromCorner

variable {w : ℕ}

/-- **The four coframe nonvanishing statements of a head's flags**, in the form `pair_head_native`
consumes them: the creation and terminal coefficients are nonzero at the column and row seats,
and the numerators of the evaluated creation and terminal series are nonzero off the row and
column seats. -/
def CoframeNonvanishing (w : ℕ) {J : Type*} [Fintype J] [DecidableEq J]
    (rows cols : (J ⊕ Unit) ↪ Fin (w + 1)) : Prop :=
  (∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 → ∀ i, creationCoeff (lowerLetters w) rows B i ≠ 0) ∧
    (∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 → ∀ j, terminalCoeff (lowerLetters w) cols B j ≠ 0) ∧
    (∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 →
      ∀ k : Fin (w + 1), 0 < (k : ℕ) → (k : ℕ) < w → k ∉ Set.range rows →
        PowerSeries.coeff (k : ℕ) (Hpole w (liveSchurRoot (lowerLetters w) rows cols B) *
          PowerSeries.map (Polynomial.evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
            (headCreation (lowerLetters w) rows cols B)) ≠ 0) ∧
    (∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 →
      ∀ d : ℕ, 0 < d → d < w → (⟨w - d, by omega⟩ : Fin (w + 1)) ∉ Set.range cols →
        PowerSeries.coeff d (Hpole w (liveSchurRoot (lowerLetters w) rows cols B) *
          PowerSeries.map (Polynomial.evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
            (headTerminal (lowerLetters w) rows cols B)) ≠ 0)

theorem FlagData.coframeNonvanishing {r : ℕ} (F : FlagData w r) :
    CoframeNonvanishing w F.rows F.cols :=
  ⟨fun B hAB i => F.creationCoeff_ne_zero B hAB i,
    fun B hAB j => F.terminalCoeff_ne_zero B hAB j,
    fun B hAB k hk0 hkw hk => F.creation_numerator_ne_zero B hAB _ k hk0 hkw hk,
    fun B hAB d hd0 hdw hd => F.terminal_numerator_ne_zero B hAB _ d hd0 hdw hd⟩

/-- **The flags of a head with a nonzero corner carry a connected diagram.**  There are sorted
anchored embeddings `rows`, `cols` onto the flags whose positions are those of a connected
diagram of span `w`. -/
theorem exists_flagData (hw : 0 < w)
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (hcorner : L 0 (Fin.last w) ≠ 0) :
    ∃ (r : ℕ) (F : FlagData w r), I = Finset.univ.map F.rows ∧ C = Finset.univ.map F.cols := by
  classical
  obtain ⟨h0C, hlI⟩ := mem_of_corner_ne_zero hL hcorner
  have hcard : I.card = C.card := Domino.IsPaddedInverse.card_eq hL
  obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 :=
    ⟨I.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨_, hlI⟩)).symm⟩
  have hnC : C.card = n + 1 := hcard ▸ hn
  set ρ := decEnum I hn with hρdef
  set γ := decEnum C hnC with hγdef
  have hρ : StrictAnti ρ := decEnum_strictAnti I hn
  have hγ : StrictAnti γ := decEnum_strictAnti C hnC
  have hIimg : I = Finset.univ.image ρ := decEnum_image I hn
  have hCimg : C = Finset.univ.image γ := decEnum_image C hnC
  have h0 : γ (Fin.last n) = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, γ i = 0 := by
      have : (0 : Fin (w + 1)) ∈ Finset.univ.image γ := hCimg ▸ h0C
      simpa using this
    exact le_antisymm (hi ▸ hγ.antitone (Fin.le_last i)) (Fin.zero_le _)
  have hl : ρ 0 = Fin.last w := by
    obtain ⟨i, hi⟩ : ∃ i, ρ i = Fin.last w := by
      have : Fin.last w ∈ Finset.univ.image ρ := hIimg ▸ hlI
      simpa using this
    exact le_antisymm (Fin.le_last _) (hi ▸ hρ.antitone (Fin.zero_le i))
  have hconn := flag_connected ρ γ hρ hγ hL hIimg hCimg hcorner h0 hl
  obtain ⟨D, hD, hspan, hrp, hcp⟩ := exists_flagDiagram hw ρ γ hρ hγ h0 hl hconn
  refine ⟨n, ⟨D, flagRows ρ hρ hl, flagCols γ hγ h0, hD, hspan, rfl, rfl,
    fun i => (hrp i).symm, fun j => (hcp j).symm⟩, ?_, ?_⟩
  · rw [flagRows_map]; exact hIimg
  · rw [flagCols_map]; exact hCimg

/-- **A head with a nonzero corner: sorted anchored flag embeddings, the proper block
invertible, and the four coframe nonvanishing statements.** -/
theorem head_flags_nonvanishing (hw : 0 < w)
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (hcorner : L 0 (Fin.last w) ≠ 0) :
    ∃ (r : ℕ) (rows cols : (Fin r ⊕ Unit) ↪ Fin (w + 1)),
      rows (Sum.inr ()) = Fin.last w ∧ cols (Sum.inr ()) = 0 ∧
      I = Finset.univ.map rows ∧ C = Finset.univ.map cols ∧
      ((mulMat w jtSeries).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det ≠ 0 ∧
      CoframeNonvanishing w rows cols := by
  obtain ⟨r, F, hI, hC⟩ := exists_flagData hw hL hcorner
  exact ⟨r, F.rows, F.cols, F.hr, F.hc, hI, hC,
    det_proper_ne_zero_of_corner F.rows F.cols F.hr F.hc hL hI hC hcorner, F.coframeNonvanishing⟩

end FromCorner

end SkewRestorationClock.Compensation
