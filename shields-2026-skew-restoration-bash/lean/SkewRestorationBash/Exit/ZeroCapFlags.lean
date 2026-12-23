/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapFlags

/-!
# True cap flags when the cap equals the coframe of a spanning zero head

In the all-east two-tail sector the two true caps of the mate evaluate at the root of the spanning
zero head to its coframe, and the exact paired trace is one more than twice the rank of the zero
head.  The caps then have all the head rows, all the proper head columns, and exactly one extra
column.

The paper (`rs:spanning-zero`): "its physical output support contains every proper column of
\(Z'_\sigma\) by that cap's equality with the connected coframe at the pole.  [...] Both cap row
sets are therefore full, and each cap has exactly one additional column beyond the proper zero-head
columns."

Sorry-free.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframe)

local notation "K" => PhysicalCoframeField

-- Private in `LiveCapFlags.lean`.
private theorem zcf_physical_coframe_coeff_ne_zero_iff {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) {i : ℕ} (hi : 0 < i) :
    (physicalCoframe D).coeff i ≠ 0 ↔ i ∈ colSet D := by
  rw [← coframe_coeff_ne_zero_iff hD hi, ← SkewAreaInduction.physicalCoframe_map D,
    Polynomial.coeff_map]
  exact (map_ne_zero_iff SkewAreaInduction.physicalEmbed
    SkewAreaInduction.physicalEmbed.injective).symm

-- Private in `LiveCapFlags.lean`.
private theorem zcf_creation_off_flags {w : ℕ} (H : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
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

/-- **Every proper column of the head is a cap column**, when the cap creation column at the pole
is the head's coframe. -/
theorem zero_cap_proper_cols_subset {w r : ℕ} {D : BetaDiagram (r + 1)}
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
    have hug : liveCapCreationAtPole α B u = 0 := by
      unfold liveCapCreationAtPole
      exact zcf_creation_off_flags _ B (fun h => (Nat.ne_of_gt hi0) (congrArg Fin.val h)) hc
    exact (zcf_physical_coframe_coeff_ne_zero_iff hD hi0).mpr hi
      ((congrFun hg u).symm.trans hug)
  exact Finset.mem_map.mpr ⟨u, hu, rfl⟩

/-- The inverse pair of a cap board is square. -/
theorem zero_cap_card_rows_eq_cols {w : ℕ} {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) K)
    (hAB : (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) * B = 1)
    (hBA : B * (rawBeforePole w).submatrix (capFlag rows) (capFlag cols) = 1) :
    rows.card = cols.card := by
  have h := Matrix.trace_mul_comm ((rawBeforePole w).submatrix (capFlag rows) (capFlag cols)) B
  rw [hAB, hBA, Matrix.trace_one, Matrix.trace_one, Fintype.card_coe, Fintype.card_coe] at h
  exact Nat.cast_inj.mp h

private theorem zcf_erase_one_of_card {S T : Finset ℕ} (h : S ⊆ T) (hc : S.card + 1 = T.card) :
    ∃ j ∈ T, j ∉ S ∧ S = T.erase j := by
  have hn : (T \ S).card = 1 := by rw [Finset.card_sdiff_of_subset h, ← hc]; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hn
  have hm : j ∈ T \ S := by rw [hj]; exact Finset.mem_singleton_self j
  obtain ⟨hjT, hjS⟩ := Finset.mem_sdiff.mp hm
  refine ⟨j, hjT, hjS, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · exact fun k hk => Finset.mem_erase.mpr ⟨fun e => hjS (e ▸ hk), h hk⟩
  · rw [Finset.card_erase_of_mem hjT, ← hc]; omega

/-- **The true caps of the mate in the all-east spanning sector.**  If each cap creation column at
the pole is the coframe of a connected head with \(r + 1\) rows, and the paired trace is
\(2(r + 1)\), then each cap has exactly the full row list of its head (the terminal label
included), all the proper head columns, and exactly one further column. -/
theorem zero_cap_flags_of_pole_coframes {w r : ℕ}
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hw : ∀ σ, span (D σ) = w)
    (α : K) (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) K) (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (rawBeforePole w).submatrix (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (rawBeforePole w).submatrix (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (hg : ∀ σ, liveCapCreationAtPole α (B σ) = fun i => (physicalCoframe (D σ)).coeff i.val)
    (htrace : -Matrix.trace ((liveCapNormalized (B false) (hz false) +
      liveCapNormalized (B true) (hz true)) * rawBeforePole w) = (((r + 1) + (r + 1) : ℕ) : K)) :
    ∀ σ, (rows σ).map Fin.valEmbedding = insert w (rowSet (D σ)) ∧
      colSet (D σ) ⊆ (cols σ).map Fin.valEmbedding ∧ (cols σ).card = r + 1 ∧
      ∃ u ∈ (cols σ).map Fin.valEmbedding, u ∉ colSet (D σ) ∧
        colSet (D σ) = ((cols σ).map Fin.valEmbedding).erase u := by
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
  have hcolcard σ : (colSet (D σ)).card = r := by
    rw [colSet, Finset.card_image_of_injective _ (colPos_injective (D σ)), Finset.card_univ,
      Fintype.card_fin]
  have hle σ : (rows σ).card ≤ r + 1 := by
    have := Finset.card_le_card (hrows σ)
    rwa [Finset.card_map, hfull σ] at this
  have hsq σ : (rows σ).card = (cols σ).card := zero_cap_card_rows_eq_cols (B σ) (hAB σ) (hBA σ)
  have htotal : (cols false).card + (cols true).card = (r + 1) + (r + 1) := by
    apply (Nat.cast_inj (R := K)).mp
    rwa [trace_paired_live_caps B hz hBA] at htrace
  have hcount σ : (cols σ).card = r + 1 := by
    have h0 := hle false
    have h1 := hle true
    have e0 := hsq false
    have e1 := hsq true
    cases σ <;> omega
  intro σ
  have hrf : (rows σ).map Fin.valEmbedding = insert w (rowSet (D σ)) := by
    apply Finset.eq_of_subset_of_card_le (hrows σ)
    rw [Finset.card_map, hsq σ, hcount σ, hfull σ]
  have hsub := zero_cap_proper_cols_subset (hD σ) (hw σ) α (B σ) (hg σ)
  refine ⟨hrf, hsub, hcount σ, ?_⟩
  exact zcf_erase_one_of_card hsub (by rw [hcolcard σ, Finset.card_map, hcount σ])

end SkewRestorationBash
