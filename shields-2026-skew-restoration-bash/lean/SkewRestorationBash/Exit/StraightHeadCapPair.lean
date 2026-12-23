/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/IndividualMiddle.lean (private lemmas, lines 37-38, 504-785)
import SkewRestorationBash.IndividualMiddle
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewRestorationBash.OrdinarySeatGeometry

/-!
# Private cap lemmas of the individual middle, copied for the true-cap pair

Copies of the private declarations of `IndividualMiddle.lean` that the true-cap pair at an
arbitrary precision `p` needs: `proper_cap_top`, `proper_cap_cut`, `coequal_proper_cap_data`,
`proper_cut_after`, `weak_physical_cap_inverse`, `weak_cap_physical_coefficient`,
`restrict_srcR_sorted`, `lower_srcR_prefix`, `upper_srcR_prefix`, `true_cap_product_source_coeff`.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCofactorIndependence (CompleteRing betaBoard complete)
open SkewCoframeRigidity.Coframe (CohField CohRing cohLetters physInclude physInclude_injective)
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewRibbonRecognition.Comparison (partialField partialField_coordElt coordElt
  derivation_det_eq_trace exists_rat_of_partialField_eq_zero)
open SkewRibbonPeriod (LeadC leadC_betaDet)

noncomputable local instance (priority := 1100) : Algebra ℚ CohField :=
  OreLocalization.instAlgebra

section OriginalProfiles

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

private theorem proper_cap_top {D : Diagram} (hD : IsConnectedSkew D) (i : Fin (cellProfile D).1) :
    (profileProperCap (cellProfile D).2).X i < (span D : ℤ) := by
  rw [SkewRibbonPeriod.span_eq_xi_zero hD]
  exact (cellProfile D).2.xi_strictAnti (Fin.succ_pos i)

private theorem proper_cap_cut {D : Diagram} (hD : IsConnectedSkew D)
    {q : ℕ} (hq : 0 < q) (hqs : q ≤ span D) (hH : hwd D ((q : ℤ) - 1) = 1) :
    ∀ i, (profileProperCap (cellProfile D).2).X i < (q : ℤ) ↔
      (profileProperCap (cellProfile D).2).Y i < (q : ℤ) := by
  let P := (cellProfile D).2
  let B := profileBetaDiagram P
  intro i
  have h := nativeCut_of_hwd_pred hD hq hqs hH i
  have hr := rowPos_cast B i
  have hc := colPos_cast B i
  change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hr
  change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  change rowPos B i < q ↔ colPos B i < q at h
  change P.xi i.succ < (q : ℤ) ↔ P.zeta i.castSucc < (q : ℤ)
  omega

private theorem coequal_proper_cap_data {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (h : cellSchur D = cellSchur E) :
    (cellProfile D).1 = (cellProfile E).1 ∧
      (profileProperCap (cellProfile D).2).detA = (profileProperCap (cellProfile E).2).detA := by
  have hr := cellProfile_fst_eq_of_cellSchur_eq hD hE h
  have hsp := span_eq_of_cellSchur_eq hD hE h
  let m : ℕ+ := ⟨span D, by have := span_pos hD; omega⟩
  have htopD : ((m : ℕ) : ℤ) =
      (cellProfile D).2.xi 0 - (cellProfile D).2.zeta (Fin.last _) := by
    rw [(cellProfile D).2.zeta_last, sub_zero, ← SkewRibbonPeriod.span_eq_xi_zero hD]
    rfl
  have htopE : ((m : ℕ) : ℤ) =
      (cellProfile E).2.xi 0 - (cellProfile E).2.zeta (Fin.last _) := by
    rw [(cellProfile E).2.zeta_last, sub_zero, ← SkewRibbonPeriod.span_eq_xi_zero hE, ← hsp]
    rfl
  have hsign : (-1 : Lambda) ^ (cellProfile D).1 = (-1 : Lambda) ^ (cellProfile E).1 :=
    congrArg (fun j : ℕ => (-1 : Lambda) ^ j) hr
  have he := congrArg (MvPolynomial.pderiv m) h
  rw [cellSchur_of_isConnectedSkew hD, cellSchur_of_isConnectedSkew hE,
    SkewRibbonPeriod.pderiv_schur_top _ m htopD, SkewRibbonPeriod.pderiv_schur_top _ m htopE,
    hsign] at he
  refine ⟨hr, ?_⟩
  have eq_det {r : ℕ} (P : Profile r) : (profileProperCap P).detA =
      betaDet (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) := by
    simp only [WeakCap.detA, profileProperCap, betaBoard, betaDet,
      SkewRibbonRecognition.Endpoints.complete_eq_hh]
  rw [eq_det, eq_det]
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

private theorem proper_cut_after {D : Diagram} (hD : IsConnectedSkew D)
    {n w : ℕ} (hspan : span D = n + 1 + w)
    (hR : hwd (rotate D) ((n + 1 : ℕ) - (1 : ℤ)) = 1) :
    ∀ i, (w : ℤ) < (profileProperCap (cellProfile D).2).X i ↔
      (w : ℤ) < (profileProperCap (cellProfile D).2).Y i := by
  have hs : hwd D w = 1 := by
    have e := hR
    rw [hwd_eq_height (isConnectedSkew_rotate hD) (by omega) (by rw [span_rotate, hspan]; omega),
      SkewRibbonPeriod.height_rotate_at hD,
      show (span D : ℤ) - 1 - ((n + 1 : ℕ) - (1 : ℤ)) = (w : ℤ) by omega,
      ← hwd_eq_height hD (by omega) (by omega)] at e
    exact e
  have h := proper_cap_cut hD (q := w + 1) (by omega) (by omega)
    (by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hs)
  intro i
  have q := h i
  omega


end OriginalProfiles

section CoframeReadout

open SkewGluing SkewRibbonPeriod.Response
open SkewRibbonPeriod (TruncEq cutIdx cutIdx_le cutIdx_iff tailIdx tailIdx_strictMono
  winR winR_facts srcL_eq_srcR_rev)

private theorem weak_physical_cap_inverse {n r : ℕ} (B : WeakCap r)
    (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ)) :
    (physicalCoframeCapOfWeakCap B hb).negativeInverse =
      embeddedNegativeInverse (weakCapRowEmbedding B hb) (weakCapColEmbedding B hb)
        (weakCapRawSubmatrix B hb)⁻¹ := by
  have hr : 0 ∉ Set.range (weakCapRowEmbedding B hb) := by
    rintro ⟨i, hi⟩
    have h := weak_cap_row_embedding_int B hb i
    rw [hi] at h
    have hp := (B.Y_pos i).trans_le (B.Y_le i)
    simp at h
    omega
  have hc : 0 ∉ Set.range (weakCapColEmbedding B hb) := by
    rintro ⟨i, hi⟩
    have h := weak_cap_col_embedding_int B hb i
    rw [hi] at h
    have hp := B.Y_pos i
    simp at h
    omega
  exact (physical_coframe_cap_of_embeddings_preserves _ _ _ hr hc
    (weak_cap_raw_mul_inverse B hb) (weak_cap_inverse_mul_raw B hb)).2.2

set_option maxHeartbeats 1000000 in
-- The two complete inverse realizations are compared through their dependent flag indices.
private theorem weak_cap_physical_coefficient {n r : ℕ} (B : WeakCap r)
    (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ)) (k : Fin (n + 1)) :
    coframeCoefficients (physicalCoframeCapOfWeakCap B hb).gauge k =
      ((srcR B.X B.Y).map positiveRawEmbedding).coeff k.val := by
  let p := n + 1
  let K : BoundedWeakCap p r :=
    ⟨B.X, B.Y, B.X_anti, B.Y_anti, hb, B.Y_pos, B.Y_le⟩
  let P := K.profile (Nat.succ_pos n)
  have hx : P.xi = Fin.cases (p : ℤ) B.X := by
    change (Profile.equivBetaPair (K.profile (Nat.succ_pos n))).xi = _
    rw [BoundedWeakCap.profile, Equiv.apply_symm_apply]
  have hy : P.zeta = Fin.lastCases 0 B.Y := by
    change (Profile.equivBetaPair (K.profile (Nat.succ_pos n))).zeta = _
    rw [BoundedWeakCap.profile, Equiv.apply_symm_apply]
  have ht : P.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [hx]
    change Fin.cases (p : ℤ) B.X 0 = (p : ℤ)
    rw [Fin.cases_zero]
  have hRow (i : Fin r) : wholeProperRowFlags P i = B.X i := by
    simp only [wholeProperRowFlags, Function.comp_apply, hx, Fin.cases_succ]
  have hCol (i : Fin r) : wholeProperColFlags P i = B.Y i := by
    simp only [wholeProperColFlags, Function.comp_apply, hy, Fin.lastCases_castSucc]
  have hr : wholeProperRows P ht = weakCapRowEmbedding B hb := by
    ext i
    have hl := (whole_proper_row_int P ht i).trans (hRow i)
    have hh := weak_cap_row_embedding_int B hb i
    omega
  have hc : wholeProperCols P ht = weakCapColEmbedding B hb := by
    ext i
    have hl := (whole_proper_col_int P ht i).trans (hCol i)
    have hh := weak_cap_col_embedding_int B hb i
    omega
  let A := weakCapRawSubmatrix B hb
  have hAB : A * wholeProperInverse P = 1 := by
    have h := (whole_proper_inverse_laws P ht).1
    rw [hr, hc] at h
    exact h
  have hBA : A⁻¹ * A = 1 := weak_cap_inverse_mul_raw B hb
  have hi : wholeProperInverse P = A⁻¹ := by
    calc
      wholeProperInverse P = (A⁻¹ * A) * wholeProperInverse P := by rw [hBA, Matrix.one_mul]
      _ = A⁻¹ := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
  have hP := weak_physical_cap_inverse B hb
  have hcf := whole_creation_coefficients_eq P ht k
  rw [profileForwardCoframe, show wholeProperRowFlags P = B.X from funext hRow,
    show wholeProperColFlags P = B.Y from funext hCol] at hcf
  change (Shields.toeplitzLower (physicalCoframeCapOfWeakCap B hb).coefficients (n + 1)
    *ᵥ Pi.single 0 1) k = _
  rw [toeplitz_lower_mulVec_first, ← hcf]
  unfold PhysicalCoframeCap.coefficients wholeCreationCoefficients
  rw [hP, hr, hc, hi]

private theorem restrict_srcR_sorted {r a : ℕ} (B : WeakCap r) (s : Finset (Fin r))
    (f : Fin a → Fin r) (hf : StrictMono f) (hm : ∀ i, f i ∈ s)
    (hs : ∀ j ∈ s, ∃ i, f i = j) :
    srcR (B.X ∘ f) (B.Y ∘ f) = srcR (weakCapRestrict B s).X (weakCapRestrict B s).Y := by
  let e : Fin a ≃ ↥s := Equiv.ofBijective (fun i => ⟨f i, hm i⟩) (by
    constructor
    · intro i j h; exact hf.injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, hi⟩ := hs j.val j.property
      exact ⟨i, Subtype.ext hi⟩)
  have hsize : a = s.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
  subst a
  rw [Finset.orderEmbOfFin_unique rfl hm hf]
  rfl

private theorem lower_srcR_prefix {r : ℕ} (B : WeakCap r) (p : ℕ) (hp : 0 < p)
    (hcut : ∀ i, B.X i < (p : ℤ) ↔ B.Y i < (p : ℤ)) :
    TruncEq p (srcR B.X B.Y) (srcR (lowerWeakCap B p).X (lowerWeakCap B p).Y) := by
  let f := tailIdx r (cutIdx B.Y p) (cutIdx_le B.Y p)
  have ht := (winR_facts B.X_anti B.Y_anti B.Y_le B.Y_pos hp hcut).1
  have hI := cutIdx_iff B.Y_anti p
  have hR : winR B.X B.Y p = srcR (lowerWeakCap B p).X (lowerWeakCap B p).Y := by
    change srcR (B.X ∘ f) (B.Y ∘ f) = _
    apply restrict_srcR_sorted B (lowerCapSlots B p) f (tailIdx_strictMono _)
    · intro i
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcut _).mpr ((hI _).mpr ?_)⟩
      change cutIdx B.Y p ≤ i.val + cutIdx B.Y p
      omega
    · intro j hj
      have he := (hI j).mp ((hcut j).mp (Finset.mem_filter.mp hj).2)
      have hJ := j.isLt
      refine ⟨⟨j.val - cutIdx B.Y p, by omega⟩, Fin.ext ?_⟩
      change j.val - cutIdx B.Y p + cutIdx B.Y p = j.val
      omega
  rwa [hR] at ht

private theorem upper_srcR_prefix {r : ℕ} (B : WeakCap r) (p w : ℕ) (hp : 0 < p)
    (hS : ∀ i, B.X i < ((p + w : ℕ) : ℤ))
    (hW : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i) :
    TruncEq p (srcL B.X B.Y ((p + w : ℕ) : ℤ))
      (srcR (upperWeakCap B p w hS).X (upperWeakCap B p w hS).Y) := by
  let R := weakCapReflect B ((p + w : ℕ) : ℤ) hS
  let s := upperCapSlots B w
  let f : Fin s.card → Fin r := fun i => (s.orderEmbOfFin rfl i.rev).rev
  have hcut (i : Fin r) : R.X i < (p : ℤ) ↔ R.Y i < (p : ℤ) := by
    have h := hW i.rev
    change ((p + w : ℕ) : ℤ) - B.Y i.rev < (p : ℤ) ↔
      ((p + w : ℕ) : ℤ) - B.X i.rev < (p : ℤ)
    omega
  have hslots (i : Fin r) : i ∈ lowerCapSlots R p ↔ i.rev ∈ s := by
    simp only [lowerCapSlots, upperCapSlots, s, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := hW i.rev
    change ((p + w : ℕ) : ℤ) - B.Y i.rev < (p : ℤ) ↔ (w : ℤ) < B.X i.rev
    omega
  have he := restrict_srcR_sorted R (lowerCapSlots R p) f
    (fun i j hij => Fin.rev_lt_rev.mpr ((s.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij)))
    (fun j => (hslots _).mpr (by
      simp only [f, Fin.rev_rev]; exact Finset.orderEmbOfFin_mem s rfl j.rev))
    (fun j hj => by
      have hm : j.rev ∈ Set.range (s.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact (hslots j).mp hj
      obtain ⟨i, hi⟩ := hm
      exact ⟨i.rev, by simp [f, hi]⟩)
  have hr : R.X ∘ f = (upperWeakCap B p w hS).X := by
    funext i; simp [R, f, upperWeakCap, weakCapReflect, weakCapRestrict, s]
  have hc : R.Y ∘ f = (upperWeakCap B p w hS).Y := by
    funext i; simp [R, f, upperWeakCap, weakCapReflect, weakCapRestrict, s]
  rw [hr, hc] at he
  rw [srcL_eq_srcR_rev]
  change TruncEq p (srcR R.X R.Y) _
  rw [he]
  exact lower_srcR_prefix R p hp hcut

private theorem true_cap_product_source_coeff {r n w : ℕ} (B : WeakCap r)
    (hS : ∀ i, B.X i < ((n + 1 + w : ℕ) : ℤ))
    (hW : ∀ i, (w : ℤ) < B.X i ↔ (w : ℤ) < B.Y i)
    (hP : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ) ↔ B.Y i < ((n + 1 : ℕ) : ℤ))
    (k : Fin (n + 1)) :
    trueCapProductCoefficients B hS hW k =
      positiveRawEmbedding ((srcR B.X B.Y * srcL B.X B.Y ((n + 1 + w : ℕ) : ℤ)).coeff k.val) := by
  let p := n + 1
  let L := lowerWeakCap B p
  let R := upperWeakCap B p w hS
  have hL := lower_srcR_prefix B p (Nat.succ_pos n) hP
  have hR := upper_srcR_prefix B p w (Nat.succ_pos n) hS hW
  unfold trueCapProductCoefficients
  rw [funext (weak_cap_physical_coefficient L (lower_weak_cap_bound B p)),
    funext (weak_cap_physical_coefficient R (upper_weak_cap_bound B p w hS hW)),
    truncated_mul_polynomial_coeff, ← Polynomial.map_mul, Polynomial.coeff_map]
  exact congrArg positiveRawEmbedding ((TruncEq.mul hL hR k.val k.isLt).symm)


end CoframeReadout


section Kappa

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.CapRecognition (WeakCap)

/-- Coequal connected diagrams have the same number of proper rows and the same proper corner
determinant `κ`: the top derivative of the Schur function is determined by the function. -/
theorem properCap_detA_eq_of_cellSchur_eq {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (h : cellSchur D = cellSchur E) :
    (cellProfile D).1 = (cellProfile E).1 ∧
      (profileProperCap (cellProfile D).2).detA = (profileProperCap (cellProfile E).2).detA :=
  coequal_proper_cap_data hD hE h

end Kappa


section CapPair

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewRibbonPeriod (TruncEq)

set_option maxHeartbeats 1000000 in
-- The source coframes and both retained matrices have dependent profile indices.
/-- The true-cap pair of two coequal connected diagrams at precision `p = n + 1`: the lower cap
(flags below `p`) and the upper cap (flags above `w`, reflected about the span `n + 1 + w`) have
the same joint determinant for both diagrams.  Here `w` is any natural number with
`span = n + 1 + w`, not the mark width: for the mate of span `p·M + w₀` take `w = p·M + w₀ - p`, so
that the upper cap is the terminal exterior cap of the whole diagram
(`a27geometry:head-budget`, the true-cap pair applied to `UV = gc mod z^p`). -/
theorem true_cap_pair_of_original_coequal {Y E : Diagram} (hY : IsConnectedSkew Y)
    (hE : IsConnectedSkew E) (hwhole : cellSchur Y = cellSchur E) {n w : ℕ}
    (hYS : span Y = n + 1 + w) (hES : span E = n + 1 + w)
    (hYL : hwd Y ((n + 1 : ℕ) - (1 : ℤ)) = 1) (hEL : hwd E ((n + 1 : ℕ) - (1 : ℤ)) = 1)
    (hYR : hwd (rotate Y) ((n + 1 : ℕ) - (1 : ℤ)) = 1)
    (hER : hwd (rotate E) ((n + 1 : ℕ) - (1 : ℤ)) = 1) :
    ((lowerWeakCap (profileProperCap (cellProfile Y).2) (n + 1)).detA *
        (upperWeakCap (profileProperCap (cellProfile Y).2) (n + 1) w
          (fun i => by simpa only [hYS] using proper_cap_top hY i)).detA =
      (lowerWeakCap (profileProperCap (cellProfile E).2) (n + 1)).detA *
        (upperWeakCap (profileProperCap (cellProfile E).2) (n + 1) w
          (fun i => by simpa only [hES] using proper_cap_top hE i)).detA ∧ (lowerCapSlots (profileProperCap (cellProfile Y).2) (n + 1)).card +
      (upperCapSlots (profileProperCap (cellProfile Y).2) (w)).card =
    (lowerCapSlots (profileProperCap (cellProfile E).2) (n + 1)).card +
      (upperCapSlots (profileProperCap (cellProfile E).2) (w)).card) := by
  let P := (cellProfile Y).2
  let Q := (cellProfile E).2
  have hpY := proper_cap_cut hY (q := n + 1) (by omega) (by omega) hYL
  have hpE := proper_cap_cut hE (q := n + 1) (by omega) (by omega) hEL
  have hSY : ∀ i, (profileProperCap P).X i < ((n + 1 + w : ℕ) : ℤ) := fun i => by
    simpa only [hYS] using proper_cap_top hY i
  have hSE : ∀ i, (profileProperCap Q).X i < ((n + 1 + w : ℕ) : ℤ) := fun i => by
    simpa only [hES] using proper_cap_top hE i
  have hWY := proper_cut_after hY hYS hYR
  have hWE := proper_cut_after hE hES hER
  have hprod : trueCapProductCoefficients (profileProperCap P) hSY hWY =
      trueCapProductCoefficients (profileProperCap Q) hSE hWE := by
    funext k
    rw [true_cap_product_source_coeff _ _ _ hpY, true_cap_product_source_coeff _ _ _ hpE]
    apply congrArg positiveRawEmbedding
    let N : ℕ+ := ⟨n + 1 + w, by omega⟩
    have hN₁ : ((N : ℕ) : ℤ) = P.xi 0 := by
      exact (congrArg (fun t : ℕ => (t : ℤ)) hYS).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hY)
    have hN₂ : ((N : ℕ) : ℤ) = Q.xi 0 := by
      exact (congrArg (fun t : ℕ => (t : ℤ)) hES).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hE)
    have hs : P.schur = Q.schur := by
      rw [cellSchur_of_isConnectedSkew hY, cellSchur_of_isConnectedSkew hE] at hwhole
      exact hwhole
    have hNp : n + 1 ≤ (N : ℕ) := by
      change n + 1 ≤ n + 1 + w
      omega
    have e := profile_paired_product_coeff_eq P Q N hN₁ hN₂ hs ⟨k.val, k.isLt.trans_le hNp⟩
    rw [profile_reflected_coframe_eq, profile_reflected_coframe_eq, ← hN₁, ← hN₂] at e
    exact e
  exact (paired_weak_cap_determinant_rank
    (lowerWeakCap (profileProperCap P) (n + 1)) (upperWeakCap (profileProperCap P) (n + 1) w hSY)
    (lowerWeakCap (profileProperCap Q) (n + 1)) (upperWeakCap (profileProperCap Q) (n + 1) w hSE)
    (lower_weak_cap_bound _ (n + 1)) (upper_weak_cap_bound _ (n + 1) w hSY hWY)
    (lower_weak_cap_bound _ (n + 1)) (upper_weak_cap_bound _ (n + 1) w hSE hWE) hprod)

/-- The exterior true-cap pair identity, with the cut hypotheses stated as physical square cuts
before the precision `p = n + 1` in each diagram and its half-turn. -/
theorem true_cap_pair_of_cuts {Y E : Diagram} (hY : IsConnectedSkew Y)
    (hE : IsConnectedSkew E) (hwhole : cellSchur Y = cellSchur E) {n w : ℕ}
    (hYS : span Y = n + 1 + w) (hES : span E = n + 1 + w)
    (cY : HasPhysicalSquareCutBefore Y (n + 1)) (cE : HasPhysicalSquareCutBefore E (n + 1))
    (cYr : HasPhysicalSquareCutBefore (rotate Y) (n + 1))
    (cEr : HasPhysicalSquareCutBefore (rotate E) (n + 1)) :
    ((lowerWeakCap (profileProperCap (cellProfile Y).2) (n + 1)).detA *
        (upperWeakCap (profileProperCap (cellProfile Y).2) (n + 1) w
          (fun i => by simpa only [hYS] using proper_cap_top hY i)).detA =
      (lowerWeakCap (profileProperCap (cellProfile E).2) (n + 1)).detA *
        (upperWeakCap (profileProperCap (cellProfile E).2) (n + 1) w
          (fun i => by simpa only [hES] using proper_cap_top hE i)).detA ∧ (lowerCapSlots (profileProperCap (cellProfile Y).2) (n + 1)).card +
      (upperCapSlots (profileProperCap (cellProfile Y).2) (w)).card =
    (lowerCapSlots (profileProperCap (cellProfile E).2) (n + 1)).card +
      (upperCapSlots (profileProperCap (cellProfile E).2) (w)).card) := by
  have lt1 : n < span Y := by omega
  have lt2 : n < span E := by omega
  have lt3 : n < span (rotate Y) := by rw [span_rotate]; omega
  have lt4 : n < span (rotate E) := by rw [span_rotate]; omega
  have h1 := (physical_square_cut_after_iff_word_height hY lt1).mp cY
  have h2 := (physical_square_cut_after_iff_word_height hE lt2).mp cE
  have h3 := (physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hY) lt3).mp cYr
  have h4 := (physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hE) lt4).mp cEr
  exact true_cap_pair_of_original_coequal hY hE hwhole hYS hES
    (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)

/-- The exterior true-cap pair of the mate `H` against the source `F`, from the grid cuts at the
first period boundary.  Precision `n + 1 = p`; the terminal cap is the upper cap with
`w = (M - 1) * p + w₀`, reflected about the span `M * p + w₀`. -/
theorem true_cap_pair_exterior {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) {n M w₀ : ℕ} (hM : 1 ≤ M)
    (hFS : span F = M * (n + 1) + w₀) (hHS : span H = M * (n + 1) + w₀)
    (cF : OrdinaryRibbonGridCuts F M (n + 1) w₀)
    (cFr : OrdinaryRibbonGridCuts (rotate F) M (n + 1) w₀)
    (cH : OrdinaryRibbonGridCuts H M (n + 1) w₀)
    (cHr : OrdinaryRibbonGridCuts (rotate H) M (n + 1) w₀) :
    ((lowerWeakCap (profileProperCap (cellProfile H).2) (n + 1)).detA *
        (upperWeakCap (profileProperCap (cellProfile H).2) (n + 1) ((M - 1) * (n + 1) + w₀)
          (fun i => by
            have := proper_cap_top hH i
            have e : n + 1 + ((M - 1) * (n + 1) + w₀) = M * (n + 1) + w₀ := by
              have : M = (M - 1) + 1 := by omega
              conv_rhs => rw [this]
              ring
            rw [hHS] at this
            simpa only [e] using this)).detA =
      (lowerWeakCap (profileProperCap (cellProfile F).2) (n + 1)).detA *
        (upperWeakCap (profileProperCap (cellProfile F).2) (n + 1) ((M - 1) * (n + 1) + w₀)
          (fun i => by
            have := proper_cap_top hF i
            have e : n + 1 + ((M - 1) * (n + 1) + w₀) = M * (n + 1) + w₀ := by
              have : M = (M - 1) + 1 := by omega
              conv_rhs => rw [this]
              ring
            rw [hFS] at this
            simpa only [e] using this)).detA
      ∧ (lowerCapSlots (profileProperCap (cellProfile H).2) (n + 1)).card +
      (upperCapSlots (profileProperCap (cellProfile H).2) ((M - 1) * (n + 1) + w₀)).card =
    (lowerCapSlots (profileProperCap (cellProfile F).2) (n + 1)).card +
      (upperCapSlots (profileProperCap (cellProfile F).2) ((M - 1) * (n + 1) + w₀)).card) := by
  have e : n + 1 + ((M - 1) * (n + 1) + w₀) = M * (n + 1) + w₀ := by
    have : M = (M - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have hH' : span H = n + 1 + ((M - 1) * (n + 1) + w₀) := by rw [hHS, e]
  have hF' : span F = n + 1 + ((M - 1) * (n + 1) + w₀) := by rw [hFS, e]
  have c1 : ∀ D : Diagram, OrdinaryRibbonGridCuts D M (n + 1) w₀ →
      HasPhysicalSquareCutBefore D (n + 1) := fun D cD => by
    simpa using cD.1 1 (by omega) hM
  exact (true_cap_pair_of_cuts hH hF hwhole.symm hH' hF' (c1 H cH) (c1 F cF) (c1 _ cHr)
    (c1 _ cFr))

/-- The determinant of the actual physical raw square of a weak cap is the image of its complete
Jacobi–Trudi determinant `detA`. -/
theorem weakCapRawSubmatrix_det_eq {n r : ℕ} (B : WeakCap r)
    (hb : ∀ i, B.X i < ((n + 1 : ℕ) : ℤ)) :
    (weakCapRawSubmatrix B hb).det = completeIntoCohField B.detA := by
  rw [weak_cap_raw_submatrix_eq_map_betaBoard]
  exact (RingHom.map_det completeIntoCohField (betaBoard B.X B.Y)).symm

end CapPair

end SkewRestorationBash

