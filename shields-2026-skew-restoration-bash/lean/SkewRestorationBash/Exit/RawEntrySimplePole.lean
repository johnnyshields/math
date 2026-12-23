/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RawEntryRegularSpanLt

/-!
# Every raw private entry has at most a simple pole at a selected prime

At a selected prime `π`, an entry of the intrinsic inverse of a profile whose Schur function is `π`
is the adjugate entry over `π`.  The monic of the prime is `π` over its top cofactor, so the monic
times the entry is the adjugate entry over the top cofactor, an element of the local ring.  A raw
private entry is zero, an entry of the intrinsic inverse of a placed component, or regular; so
multiplied by the monic it is always the image of a local element.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing
open SkewCornerDescent.Matrix
open SkewCornerDescent.Matrix.SelectedCoordinate
open SkewAreaInduction (profileBetaDiagram profileBetaDiagram_span)
open SkewRibbonPeriod (betaX betaY)
open SkewRibbonRecognition.Comparison (jtMatrix det_jtMatrix_zero cornerIdx cornerIdx_coe dh)
open SkewCoframeRigidity.Coframe

variable {N : ℕ}

private theorem physical_original_complete' (x : Lambda) :
    positiveRawEmbedding (originalMap x) = completeIntoCohField x := by
  unfold positiveRawEmbedding originalMap
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- **An entry of the intrinsic inverse of the profile of the prime has at most a simple pole.** -/
theorem intrinsic_entry_monic_local {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {r w : ℕ} (P : Profile r) (hTop : P.xi 0 = (w : ℤ))
    (hP : CornerGluing.cellSchur D hD.1 = P.schur) (i j : Fin (w + 1)) :
    ∃ v : c.RegularRing, privatePhysicalLocal c v =
      privatePhysicalLocal c (selectedBirthMonic c) * noTailIntrinsicInverse P hTop i j := by
  classical
  let rows := noTailFullRows P hTop
  let cols := noTailFullCols P hTop
  let J := jtMatrix P 0
  let f := completeIntoCohField
  let A := J.map f
  change ∃ v, privatePhysicalLocal c v =
    privatePhysicalLocal c (selectedBirthMonic c) * embeddedNegativeInverse rows cols A⁻¹ i j
  by_cases hi : i ∈ Set.range cols
  · by_cases hj : j ∈ Set.range rows
    · rcases hi with ⟨u, rfl⟩
      rcases hj with ⟨v, rfl⟩
      let b : c.selectedIdeal.primeCompl :=
        ⟨c.coefficient, fun hn => c.not_dvd_coefficient ((c.mem_selectedIdeal _).mp hn)⟩
      refine ⟨-IsLocalization.mk' c.RegularRing (J.adjugate u v) b, ?_⟩
      rw [embedded_entry_at_flags, map_neg, mul_neg]
      apply congrArg Neg.neg
      have hJd : J.det = CornerGluing.cellSchur D hD.1 := (det_jtMatrix_zero P).trans hP.symm
      change positiveRawEmbedding (c.regularEmbedding (IsLocalization.mk' c.RegularRing _ b)) =
        positiveRawEmbedding (c.regularEmbedding (selectedBirthMonic c)) * A⁻¹ u v
      rw [c.regularEmbedding_fraction, selected_birth_monic_embedding, map_div₀,
        map_div₀, physical_original_complete', physical_original_complete']
      have hd : A.det = f J.det := (f.map_det J).symm
      have ha : A.adjugate = f.mapMatrix J.adjugate := (f.map_adjugate J).symm
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hd, ha, hJd]
      have hπ0 : f (CornerGluing.cellSchur D hD.1) ≠ 0 := by
        rw [← physical_original_complete']
        exact (map_ne_zero_iff _ positiveRawEmbedding.injective).2
          ((map_ne_zero_iff _ originalMap_injective).2 (CornerGluing.irreducible_cellSchur hD).ne_zero)
      have hc0 : f c.coefficient ≠ 0 := by
        rw [← physical_original_complete']
        exact (map_ne_zero_iff _ positiveRawEmbedding.injective).2
          ((map_ne_zero_iff _ originalMap_injective).2 c.coefficient_ne_zero)
      change _ = _ * ((f (CornerGluing.cellSchur D hD.1))⁻¹ * f (J.adjugate u v))
      field_simp
      rw [physical_original_complete']
      ring
    · refine ⟨0, ?_⟩
      rw [map_zero, embedded_entry_zero rows cols A⁻¹ i j (Or.inr hj), mul_zero]
  · refine ⟨0, ?_⟩
    rw [map_zero, embedded_entry_zero rows cols A⁻¹ i j (Or.inl hi), mul_zero]

private theorem placed_start_pos {H : NoTailRead N} {a b : ℕ}
    (h : PlacedPositiveComponent (profileBetaDiagram (cellProfile H.diagram).2) a b) : 0 < a := by
  obtain ⟨m, E, _, hEn, _, _, _, e, _, hc⟩ := h
  have hl : E.col (Fin.last m) = 0 := hEn
  have hcol := hc (Fin.last m)
  have hp := colPos_pos (profileBetaDiagram (cellProfile H.diagram).2) (e (Fin.last m)).val
  omega

open scoped Classical in
/-- **A raw private entry has at most a simple pole at every selected prime.** -/
theorem ordinary_private_raw_monic_local {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    (i j : Fin (N + 1)) (hij : i.val < j.val) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z =
      privatePhysicalLocal c (selectedBirthMonic c) * ordinaryPrivateRaw H i j := by
  classical
  by_cases hPos : ordinaryPositiveSeat H.diagram i.val
  · obtain ⟨a, b, hai, hib, hPlaced⟩ := hPos
    have ha := placed_start_pos hPlaced
    obtain ⟨U, hU, hSpan, hb, cL, cR, hWords⟩ :=
      ordinary_placed_private_words H hH ha hPlaced
    by_cases hjb : j.val ≤ b
    · -- the intrinsic window
      let v := b - a
      have hW : a + (v + 1) ≤ N + 1 := by dsimp only [v]; omega
      have hR : a + (v + 1) = b + 1 := by dsimp only [v]; omega
      have ht : (cellProfile U).2.xi 0 = (v : ℤ) := by
        rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hSpan]
      let u₀ : Fin (v + 1) := ⟨i.val - a, by dsimp only [v]; omega⟩
      let u₁ : Fin (v + 1) := ⟨j.val - a, by dsimp only [v]; omega⟩
      have h₀ : strideWindow hW u₀ = i := Fin.ext (by change a + (i.val - a) = i.val; omega)
      have h₁ : strideWindow hW u₁ = j := Fin.ext (by change a + (j.val - a) = j.val; omega)
      have hRead := ordinary_private_raw_connected_window H hH ha hW cL
        (by rwa [hR]) hU hSpan ht hWords
      have hEntry := congrArg (fun M : Matrix (Fin (v + 1)) (Fin (v + 1)) CohField =>
        M u₀ u₁) hRead
      change ordinaryPrivateRaw H (strideWindow hW u₀) (strideWindow hW u₁) =
        noTailIntrinsicInverse (cellProfile U).2 ht u₀ u₁ at hEntry
      rw [h₀, h₁] at hEntry
      by_cases hne : CornerGluing.cellSchur D hD.1 = (cellProfile U).2.schur
      · obtain ⟨z, hz⟩ := intrinsic_entry_monic_local c _ ht hne u₀ u₁
        exact ⟨z, by rw [hz, hEntry]⟩
      · obtain ⟨z, hz⟩ := ordinary_distinct_private_raw_entry_regular c _ ht hne u₀ u₁
        exact ⟨selectedBirthMonic c * z, by rw [map_mul, hz, hEntry]⟩
    · have hZero := ordinary_private_raw_cut H cR i j (by omega) (by omega)
      exact ⟨0, by rw [map_zero, hZero, mul_zero]⟩
  · have hCut := (ordinary_seat_cuts_of_not_positive H.diagram i.val hPos).2
    have hZero := ordinary_private_raw_cut H hCut i j (by omega) (by omega)
    exact ⟨0, by rw [map_zero, hZero, mul_zero]⟩

end SkewRestorationBash
