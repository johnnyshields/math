/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/LiveCapFlags.lean (dependency closure of the cell admission)
import SkewAreaInduction.HalfBand
import SkewRestorationClock.PhysicalPoleTensor
import SkewRestorationClock.UpperRecognition
import SkewRestorationClock.Exit.MixedCapFlagCount

/-!
# True cap flags after live-pole polarization

The final step uses the equality of the two specialized
true cap creation columns with the two connected head coframes. The nonzero coframe
support and the original paired trace exhaust the true cap columns. The lower raw
row equations then use the connected numerator atlas, keeping the possible terminal
row separately. The pole inventory and the creation-column equalities are inputs.
-/

open scoped BigOperators Matrix

namespace SkewRestorationClock

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters physicalCoframe
  physicalCoframeLetters_zero physicalEmbed physicalEmbed_letter physicalCoframe_map)

local notation "K" => PhysicalCoframeField

private theorem physical_coframe_coeff_ne_zero_iff {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) {i : ℕ} (hi : 0 < i) :
    (physicalCoframe D).coeff i ≠ 0 ↔ i ∈ colSet D := by
  rw [← coframe_coeff_ne_zero_iff hD hi, ← physicalCoframe_map D, Polynomial.coeff_map]
  exact (map_ne_zero_iff physicalEmbed physicalEmbed.injective).symm

private theorem physical_numerator_coeff_eq_zero_iff {r : ℕ} {D : BetaDiagram (r + 1)}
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
      PowerSeries.map physicalEmbed (physicalCoframe D : PowerSeries K)) = _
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

/-- The natural inclusion of an actual retained flag list into the full marked band. -/
def capFlag {w : ℕ} (s : Finset (Fin (w + 1))) : (↥s) ↪ Fin (w + 1) :=
  ⟨Subtype.val, Subtype.val_injective⟩

private theorem notMem_range_capFlag {w : ℕ} {s : Finset (Fin (w + 1))} {i : Fin (w + 1)}
    (hi : i ∉ s) : i ∉ Set.range (capFlag s) := by
  rintro ⟨j, rfl⟩
  exact hi j.property

private theorem creation_off_flags {w : ℕ} (H : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    {rows cols : Finset (Fin (w + 1))} (B : Matrix (↥cols) (↥rows) K)
    {i : Fin (w + 1)} (hi : i ≠ 0) (hc : i ∉ cols) :
    creationColumn (embeddedNegativeInverse (capFlag rows) (capFlag cols) B) H
      (Pi.single 0 1) i = 0 := by
  let P := embeddedNegativeInverse (capFlag rows) (capFlag cols) B
  have hE (j : ↥cols) :
      ((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (capFlag cols) id).transpose i j =
        0 := by
    apply Matrix.one_apply_ne
    intro h
    change (j : Fin (w + 1)) = i at h
    exact hc (h ▸ j.property)
  have hP (j : Fin (w + 1)) : P i j = 0 := by
    change (-(((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (capFlag cols) id).transpose *
      B * (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (capFlag rows) id)) i j = 0
    simp only [Matrix.neg_apply, Matrix.mul_apply, hE, zero_mul, Finset.sum_const_zero, neg_zero]
  change creationColumn P H (Pi.single 0 1) i = 0
  simp only [creationColumn, Pi.add_apply, Pi.single_eq_of_ne hi, Matrix.mulVec, dotProduct, hP,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- The original fixed-unit physical raw matrix on the inclusive marked band. -/
noncomputable def rawBeforePole (w : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Shields.toeplitzLower physicalCoframeLetters (w + 1)

private noncomputable def rawAtPole (w : ℕ) (α : K) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Shields.toeplitzLower (fun j => if j = w then α else physicalCoframeLetters j) (w + 1)

private theorem raw_at_pole_eq_of_lower {w : ℕ} (α : K) (i j : Fin (w + 1))
    (h : i.val < w ∨ 0 < j.val) : rawAtPole w α i j = rawBeforePole w i j := by
  unfold rawAtPole rawBeforePole
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · simp only [ite_eq_left hij]
    have hi := i.isLt
    have hn : i.val - j.val ≠ w := by rcases h with h | h <;> omega
    rw [ite_eq_right hn]
  · rw [ite_eq_right hij, ite_eq_right hij]

/-- The specialized creation column of the actual true cap. Its proper matrix uses no
`h_w`: only the actual row equations' exterior input column can depend on that raw. -/
noncomputable def liveCapCreationAtPole {w : ℕ} (α : K)
    {rows cols : Finset (Fin (w + 1))} (B : Matrix (↥cols) (↥rows) K) : Fin (w + 1) → K :=
  creationColumn (embeddedNegativeInverse (capFlag rows) (capFlag cols) B)
    (rawAtPole w α) (Pi.single 0 1)

/-- The original true cap normalized in its actual creation gauge, before specialization. -/
noncomputable def liveCapNormalized {w : ℕ} {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) K) (hzero : 0 ∉ cols) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  normalizedInverse (physicalCapGauge (rawBeforePole w) (capFlag rows) (capFlag cols) B
    (notMem_range_capFlag hzero)) (embeddedNegativeInverse (capFlag rows) (capFlag cols) B)

private theorem series_toeplitz_of_sequence {w : ℕ} (a : ℕ → K) :
    powerSeriesToeplitz w (seriesOf a) = Shields.toeplitzLower a (w + 1) := by
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n (seriesOf a)) (w + 1) = _
  congr 1
  funext i
  exact PowerSeries.coeff_mk i a

private theorem physical_cap_gauge_commutes {w : ℕ} {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) K) (hz : 0 ∉ Set.range (capFlag cols)) :
    Commute (↑(physicalCapGauge (rawBeforePole w) (capFlag rows) (capFlag cols) B hz))
      (rawBeforePole w) := by
  let a := columnCoefficients (creationColumn (embeddedNegativeInverse (capFlag rows)
    (capFlag cols) B) (rawBeforePole w) (Pi.single 0 1))
  change Commute (Shields.toeplitzLower a (w + 1))
    (Shields.toeplitzLower physicalCoframeLetters (w + 1))
  rw [← series_toeplitz_of_sequence a, ← series_toeplitz_of_sequence physicalCoframeLetters]
  exact (Commute.all (seriesOf a) (seriesOf physicalCoframeLetters)).map (powerSeriesToeplitz w)

private theorem trace_live_cap {w : ℕ} {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) K) (hz : 0 ∉ cols)
    (hBA : B * (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) = 1) :
    -Matrix.trace (liveCapNormalized B hz * rawBeforePole w) = (cols.card : K) := by
  simpa only [liveCapNormalized, Fintype.card_coe] using
    neg_trace_normalized_embedded_inverse (capFlag rows) (capFlag cols) (rawBeforePole w) B
      (physicalCapGauge (rawBeforePole w) (capFlag rows) (capFlag cols) B
        (notMem_range_capFlag hz)) hBA (physical_cap_gauge_commutes B (notMem_range_capFlag hz))

/-- The observed paired normalized matrices count both complete retained ranks. -/
theorem trace_paired_live_caps {w : ℕ} {rows cols : Bool → Finset (Fin (w + 1))}
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) K) (hz : ∀ σ, 0 ∉ cols σ)
    (hBA : ∀ σ, B σ * (rawBeforePole w).submatrix (capFlag (rows σ)) (capFlag (cols σ)) = 1) :
    -Matrix.trace ((liveCapNormalized (B false) (hz false) +
      liveCapNormalized (B true) (hz true)) * rawBeforePole w) =
        (((cols false).card + (cols true).card : ℕ) : K) := by
  rw [Matrix.add_mul, Matrix.trace_add, neg_add,
    trace_live_cap (B false) (hz false) (hBA false),
    trace_live_cap (B true) (hz true) (hBA true), Nat.cast_add]

private theorem cap_card_rows_eq_cols {w : ℕ} {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) K)
    (hAB : (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) * B = 1)
    (hBA : B * (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) = 1) :
    rows.card = cols.card := by
  have h := Matrix.trace_mul_comm ((rawBeforePole w).submatrix (capFlag rows) (capFlag cols)) B
  rw [hAB, hBA, Matrix.trace_one, Matrix.trace_one, Fintype.card_coe, Fintype.card_coe] at h
  exact Nat.cast_inj.mp h

private theorem raw_mulvec_coeff {w : ℕ} (p : Polynomial K) (i : Fin (w + 1)) :
    (rawBeforePole w *ᵥ (fun j => p.coeff j.val)) i =
      PowerSeries.coeff i.val (seriesOf physicalCoframeLetters * (p : PowerSeries K)) := by
  have hp : powerSeriesToeplitz w (p : PowerSeries K) *ᵥ Pi.single 0 1 =
      (fun j : Fin (w + 1) => p.coeff j.val) := by
    change Shields.toeplitzLower (fun d => PowerSeries.coeff d (p : PowerSeries K)) (w + 1) *ᵥ
      Pi.single 0 1 = _
    rw [toeplitz_lower_mulVec_first]
    simp only [Polynomial.coeff_coe]
  rw [← hp, Matrix.mulVec_mulVec]
  change ((Shields.toeplitzLower physicalCoframeLetters (w + 1) *
    powerSeriesToeplitz w (p : PowerSeries K)) *ᵥ Pi.single 0 1) i = _
  rw [← series_toeplitz_of_sequence physicalCoframeLetters, ← map_mul]
  change (Shields.toeplitzLower (fun d => PowerSeries.coeff d
    (seriesOf physicalCoframeLetters * (p : PowerSeries K))) (w + 1) *ᵥ Pi.single 0 1) i = _
  rw [toeplitz_lower_mulVec_first]

private theorem proper_col_subset_of_pole_equality {w r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) (hw : span D = w) (α : K) {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) K)
    (hg : liveCapCreationAtPole α B = fun i => (physicalCoframe D).coeff i.val) :
    colSet D ⊆ cols.map Fin.valEmbedding := by
  intro i hi
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
  have hi0 : 0 < i := hj ▸ colPos_pos D j
  have hiw : i < w + 1 := by
    rw [← hj, ← hw]
    exact (colPos_lt_span D j).trans (Nat.lt_succ_self _)
  let u : Fin (w + 1) := ⟨i, hiw⟩
  have hu : u ∈ cols := by
    by_contra hc
    have hug : liveCapCreationAtPole α B u = 0 :=
      creation_off_flags (rawAtPole w α) B (fun h => (Nat.ne_of_gt hi0) (congrArg Fin.val h)) hc
    exact (physical_coframe_coeff_ne_zero_iff hD hi0).mpr hi
      ((congrFun hg u).symm.trans hug)
  exact Finset.mem_map.mpr ⟨u, hu, rfl⟩

/-- If the actual cap creation column at a pole equals a connected head's physical
coframe, every cap row belongs to the head's full row list. The degree-`w`
row is accounted for as the genuine terminal label rather than a proper row. -/
theorem cap_rows_subset_of_pole_equality {w r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) (hw : span D = w) (α : K) {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) K) (hz : 0 ∉ cols)
    (hAB : (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) * B = 1)
    (hg : liveCapCreationAtPole α B = fun i => (physicalCoframe D).coeff i.val) :
    rows.map Fin.valEmbedding ⊆ insert w (rowSet D) := by
  have hAB' : (rawAtPole w α).submatrix (capFlag rows) (capFlag cols) * B = 1 := by
    have he : (rawAtPole w α).submatrix (capFlag rows) (capFlag cols) =
        (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) := by
      ext i j
      change rawAtPole w α (capFlag rows i) (capFlag cols j) =
        rawBeforePole w (capFlag rows i) (capFlag cols j)
      apply raw_at_pole_eq_of_lower
      right
      have hj : (capFlag cols j) ≠ 0 := fun h => hz (h ▸ j.property)
      exact Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    rw [he, hAB]
  intro i hi
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
  change u.val ∈ insert w (rowSet D)
  by_cases he : u.val = w
  · exact Finset.mem_insert.mpr (Or.inl he)
  have huL : u.val < w := by have := u.isLt; omega
  have hrow := congrFun (creation_column_on_retained_rows (capFlag rows) (capFlag cols)
    (rawAtPole w α) B (Pi.single 0 1) hAB') (⟨u, hu⟩ : ↥rows)
  change (rawAtPole w α *ᵥ liveCapCreationAtPole α B) u = 0 at hrow
  rw [hg] at hrow
  have hlow : (rawAtPole w α *ᵥ (fun j => (physicalCoframe D).coeff j.val)) u =
      (rawBeforePole w *ᵥ (fun j => (physicalCoframe D).coeff j.val)) u := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (fun z => z * (physicalCoframe D).coeff j.val)
        (raw_at_pole_eq_of_lower α u j (Or.inl huL))
  rw [hlow, raw_mulvec_coeff] at hrow
  have hpos : 0 < u.val := by
    by_contra h
    have hu0 : u.val = 0 := by omega
    have hn0 := numeratorOf_coeff_zero physicalCoframeLetters D
    rw [physicalCoframeLetters_zero, numeratorOf_coeff, ite_eq_left (span_pos D)] at hn0
    change PowerSeries.coeff 0
      (seriesOf physicalCoframeLetters * (physicalCoframe D : PowerSeries K)) = 1 at hn0
    exact one_ne_zero (hn0.symm.trans (by simpa only [hu0] using hrow))
  have hd : u.val < span D := hw.symm ▸ huL
  have hnum : (numeratorOf physicalCoframeLetters D).coeff u.val = 0 := by
    rw [numeratorOf_coeff, ite_eq_left hd]
    exact hrow
  exact Finset.mem_insert.mpr (Or.inr ((physical_numerator_coeff_eq_zero_iff hD hpos hd).mp hnum))

private theorem erase_one_of_card {S T : Finset ℕ} (h : S ⊆ T) (hc : S.card + 1 = T.card) :
    ∃ j ∈ T, j ∉ S ∧ S = T.erase j := by
  have hn : (T \ S).card = 1 := by rw [Finset.card_sdiff_of_subset h, ← hc]; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hn
  have hm : j ∈ T \ S := by rw [hj]; exact Finset.mem_singleton_self j
  obtain ⟨hjT, hjS⟩ := Finset.mem_sdiff.mp hm
  refine ⟨j, hjT, hjS, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · exact fun k hk => Finset.mem_erase.mpr ⟨fun e => hjS (e ▸ hk), h hk⟩
  · rw [Finset.card_erase_of_mem hjT, ← hc]; omega

/-- In both readings the actual true cap has all and only the proper head columns, and
has the full head rows except for exactly one. The common trace is the source paired
rank, `2r`, where the coequal connected heads have `r + 1` rows. The omitted row can be
terminal. No flag at an occupied unit is suppressed by the trace or by the set comparison. -/
theorem live_cap_flags_of_pole_coframes {w r : ℕ}
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hw : ∀ σ, span (D σ) = w)
    (α : K) (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) K) (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (rawBeforePole w).submatrix (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (rawBeforePole w).submatrix (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (hg : ∀ σ, liveCapCreationAtPole α (B σ) = fun i => (physicalCoframe (D σ)).coeff i.val)
    (htrace : -Matrix.trace ((liveCapNormalized (B false) (hz false) +
      liveCapNormalized (B true) (hz true)) * rawBeforePole w) = ((r + r : ℕ) : K)) :
    ∀ σ, (cols σ).map Fin.valEmbedding = colSet (D σ) ∧
      ∃ s ∈ insert w (rowSet (D σ)), s ∉ (rows σ).map Fin.valEmbedding ∧
        (rows σ).map Fin.valEmbedding = (insert w (rowSet (D σ))).erase s := by
  have hcols σ := proper_col_subset_of_pole_equality (hD σ) (hw σ) α (B σ) (hg σ)
  have hcolcard σ : (colSet (D σ)).card = r := by
    rw [colSet, Finset.card_image_of_injective _ (colPos_injective (D σ)), Finset.card_univ,
      Fintype.card_fin]
  have hlo σ : r ≤ (cols σ).card := by
    simpa only [hcolcard σ, Finset.card_map] using Finset.card_le_card (hcols σ)
  have htotal : (cols false).card + (cols true).card = r + r := by
    apply (Nat.cast_inj (R := K)).mp
    rwa [trace_paired_live_caps B hz hBA] at htrace
  have hcount σ : (cols σ).card = r := by
    have hf := hlo false
    have ht := hlo true
    cases σ <;> omega
  intro σ
  have hcf : (cols σ).map Fin.valEmbedding = colSet (D σ) := by
    symm
    apply Finset.eq_of_subset_of_card_le (hcols σ)
    rw [Finset.card_map, hcount σ, hcolcard σ]
  have hrows := cap_rows_subset_of_pole_equality (hD σ) (hw σ) α (B σ) (hz σ) (hAB σ) (hg σ)
  have hterminal : w ∉ rowSet (D σ) := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hlt := rowPos_lt_span (D σ) j
    rw [hw σ, hj] at hlt
    exact (Nat.lt_irrefl _) hlt
  have hfull : (insert w (rowSet (D σ))).card = r + 1 := by
    rw [Finset.card_insert_of_notMem hterminal, rowSet,
      Finset.card_image_of_injective _ (rowPos_injective (D σ)), Finset.card_univ, Fintype.card_fin]
  refine ⟨hcf, erase_one_of_card hrows ?_⟩
  rw [Finset.card_map, cap_card_rows_eq_cols (B σ) (hAB σ) (hBA σ), hcount σ, hfull]


/-- **The true cap flags of a live head, caps of ranks `r` and `r + 1`.**  The coequal connected
heads have `r + 1` rows (closing row included) and `r` proper columns; the paired cap trace is
`2r + 1`.  One reading has the proper columns exactly and all head rows but one; the other has all the
head rows and the proper columns with one column inserted. -/
theorem mixed_live_cap_flags_of_pole_coframes {w r : ℕ}
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hw : ∀ σ, span (D σ) = w)
    (α : K) (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) K) (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (rawBeforePole w).submatrix (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (rawBeforePole w).submatrix (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (hg : ∀ σ, liveCapCreationAtPole α (B σ) = fun i => (physicalCoframe (D σ)).coeff i.val)
    (htrace : -Matrix.trace ((liveCapNormalized (B false) (hz false) +
      liveCapNormalized (B true) (hz true)) * rawBeforePole w) = ((r + (r + 1) : ℕ) : K)) :
    ∃ τ : Bool,
      ((cols τ).map Fin.valEmbedding = colSet (D τ) ∧
        ∃ s ∈ insert w (rowSet (D τ)), s ∉ (rows τ).map Fin.valEmbedding ∧
          (rows τ).map Fin.valEmbedding = (insert w (rowSet (D τ))).erase s) ∧
      (∃ u, u ∉ colSet (D (!τ)) ∧
        (cols (!τ)).map Fin.valEmbedding = insert u (colSet (D (!τ))) ∧
        (rows (!τ)).map Fin.valEmbedding = insert w (rowSet (D (!τ)))) := by
  have hcols σ := proper_col_subset_of_pole_equality (hD σ) (hw σ) α (B σ) (hg σ)
  have hcolcard σ : (colSet (D σ)).card = r := by
    rw [colSet, Finset.card_image_of_injective _ (colPos_injective (D σ)), Finset.card_univ,
      Fintype.card_fin]
  have hrows σ := cap_rows_subset_of_pole_equality (hD σ) (hw σ) α (B σ) (hz σ) (hAB σ) (hg σ)
  have hterminal σ : w ∉ rowSet (D σ) := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hlt := rowPos_lt_span (D σ) j
    rw [hw σ, hj] at hlt
    exact (Nat.lt_irrefl _) hlt
  have hfull σ : (insert w (rowSet (D σ))).card = r + 1 := by
    rw [Finset.card_insert_of_notMem (hterminal σ), rowSet,
      Finset.card_image_of_injective _ (rowPos_injective (D σ)), Finset.card_univ,
      Fintype.card_fin]
  have htotal : (cols false).card + (cols true).card = r + (r + 1) := by
    apply (Nat.cast_inj (R := K)).mp
    rwa [trace_paired_live_caps B hz hBA] at htrace
  have hsq σ : ((rows σ).map Fin.valEmbedding).card = ((cols σ).map Fin.valEmbedding).card := by
    rw [Finset.card_map, Finset.card_map, cap_card_rows_eq_cols (B σ) (hAB σ) (hBA σ)]
  exact mixed_cap_flag_count (r := r) (fun σ => colSet (D σ))
    (fun σ => insert w (rowSet (D σ))) (fun σ => (cols σ).map Fin.valEmbedding)
    (fun σ => (rows σ).map Fin.valEmbedding) hcolcard hfull hcols hrows hsq
    (by simp only [Finset.card_map]; omega)

end SkewRestorationClock
