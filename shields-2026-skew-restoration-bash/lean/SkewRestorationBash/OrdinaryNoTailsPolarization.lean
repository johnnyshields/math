/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsActualPole
import SkewRestorationBash.OrdinaryNoTailsCapProduct

/-!
# The full live-pole comparison in the original field

A connected panel supplies its own two intrinsic coframes. A singly live
pair uses the genuine paired cap product to recover the opposite cap. At
a doubly live pair the individual intrinsic products force two identical
normalized tensors. Neither argument orders the live marks in the mate.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Kphys" => PhysicalCoframeField
local notation "Mat" K => Matrix (Fin (w + 1)) (Fin (w + 1)) K

/-- The complete cleared residue of an actual local read transports to the
original whole field without changing either of the two lower coframes. -/
theorem ordinary_no_tail_cleared_residue_at_original_raw {α : Low} {A : Mat Kphys}
    {V : Mat Low} (h : HasClearedLiveMatrix (markedCapRawEval w) α A V) :
    HasClearedLiveMatrix (noTailTopEval w) α (A.map positiveRawEmbedding) V := by
  obtain ⟨N, d, hd, hE, hα⟩ := h
  refine ⟨N, d, hd, ?_, hα⟩
  apply Matrix.ext
  intro i j
  change positiveRawEmbedding (markedCapRawEval w (N i j)) =
    positiveRawEmbedding (markedCapRawEval w d) *
      (positiveRawEmbedding (markedCapRawEval w (X - C α)) * positiveRawEmbedding (A i j))
  have hi : markedCapRawEval w (N i j) =
      markedCapRawEval w d * (markedCapRawEval w (X - C α) * A i j) :=
    congrArg (fun M : Mat Kphys => M i j) hE
  rw [hi, map_mul, map_mul]

private theorem no_tail_power_product_coeff {a b : PS} {P Q : Polynomial Kphys}
    (ha : ∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val a) = P.coeff i.val)
    (hb : ∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val b) = Q.coeff i.val)
    (k : ℕ) (hk : k ≤ w) :
    algebraMap Low Kphys (PowerSeries.coeff k (a * b)) = (P * Q).coeff k := by
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [map_mul]
  exact congrArg₂ (· * ·) (ha ⟨ij.1, by omega⟩) (hb ⟨ij.2, by omega⟩)

private theorem no_tail_trunc_product {a b c d : PS} {P Q R S : Polynomial Kphys}
    (ha : ∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val a) = P.coeff i.val)
    (hb : ∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val b) = Q.coeff i.val)
    (hc : ∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val c) = R.coeff i.val)
    (hd : ∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val d) = S.coeff i.val)
    (h : ∀ k ≤ w, (P * Q).coeff k = (R * S).coeff k) :
    PowerSeries.trunc (w + 1) (a * b) = PowerSeries.trunc (w + 1) (c * d) := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
    apply (algebraMap Low Kphys).injective
    have hw := Nat.lt_succ_iff.mp hk
    rw [no_tail_power_product_coeff ha hb k hw, no_tail_power_product_coeff hc hd k hw, h k hw]
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]

private theorem no_tail_panel_receipt_coeffs {U : Diagram} (hU : IsConnectedSkew U)
    {α : Low} {g : PSˣ} {A : Mat Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile U).2) g α A) :
    (∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val P.right) =
      (cellPhysicalCoframe U).coeff i.val) ∧
    (∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val P.left) =
      (cellPhysicalCoframe (rotate U)).coeff i.val) := by
  constructor
  · exact P.right_coeff
  · intro i
    have ht := cellProfile_rotate hU
    change cellProfile (rotate U) = ⟨(cellProfile U).1, (cellProfile U).2.rotate⟩ at ht
    unfold cellPhysicalCoframe
    rw [ht]
    change algebraMap Low Kphys (PowerSeries.coeff i.val P.left) =
      (physicalCoframe (profileBetaDiagram (cellProfile U).2.rotate)).coeff i.val
    rw [profileBetaDiagram_rotate]
    exact P.left_coeff i

/-- At the same intrinsic monic, the two actual connected panels have the
same full inclusive intrinsic product. Their individual coframes need not
agree before the full paired residue has been polarized. -/
theorem ordinary_no_tail_live_intrinsic_products {U V : Diagram}
    (hU : IsConnectedSkew U) (hV : IsConnectedSkew V) (hw : 0 < w)
    (hUw : span U = w) (hVw : span V = w) {α : Low} {g g' : PSˣ} {A A' : Mat Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile U).2) g α A)
    (Q : ConnectedMarkedPole (profileBetaDiagram (cellProfile V).2) g' α A')
    (h : noTailPanelMonic (cellProfile U).2 = noTailPanelMonic (cellProfile V).2) :
    PowerSeries.trunc (w + 1) (P.right * P.left) =
      PowerSeries.trunc (w + 1) (Q.right * Q.left) := by
  obtain ⟨hR, hL⟩ := no_tail_panel_receipt_coeffs hU P
  obtain ⟨hR', hL'⟩ := no_tail_panel_receipt_coeffs hV Q
  exact no_tail_trunc_product hR hL hR' hL'
    (ordinary_no_tail_same_monic_inclusive hU hV hw hUw hVw h)

private theorem no_tail_cap_center_coeff (U : Diagram) {α : Low}
    (hv : NoTailVacant U w) (h₀ : noTailLowerGauge U w α 0 = 1) (k : Fin (w + 1)) :
    algebraMap Low Kphys (PowerSeries.coeff k.val
      (noTailCapSeries (noTailLowerGauge U w α) h₀ : PS)) = (directedMarkedCap U w).coeff k.val := by
  have hc : (markedCapRawEval w).comp Polynomial.C = algebraMap Low Kphys := by
    ext x
    exact Polynomial.aeval_C (physicalCoframeLetters w) x
  have ht := directed_marked_cap_affine U w α
  rw [ordinary_no_tail_vacant_cap_slope hv] at ht
  have hh : (directedMarkedCapCenter U w α).map (algebraMap Low Kphys) =
      directedMarkedCap U w := by
    simpa only [ordinaryRawCoframe, sub_zero, Polynomial.map_zero, mul_zero, add_zero,
      Polynomial.map_map, hc] using ht
  rw [← hh, Polynomial.coeff_map]
  change algebraMap Low Kphys (PowerSeries.coeff k.val
    (PowerSeries.mk (noTailLowerGauge U w α))) = _
  rw [PowerSeries.coeff_mk]
  rfl

/-- The physical paired cap observer, in lower series coordinates, is the
intrinsic coframe product of an actual full-width panel of the selected
monic. The cap vacancies are not replaced by a local factorization hypothesis. -/
theorem ordinary_no_tail_live_cap_product {H U W : Diagram} {α : Low}
    {g : PSˣ} {A : Mat Kphys} (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile U).2) g α A)
    (hU : IsConnectedSkew U) (hW : IsConnectedSkew W) (hw : 0 < w)
    (hUw : span U = w) (hWw : span W = w)
    (hm : noTailPanelMonic (cellProfile W).2 = noTailPanelMonic (cellProfile U).2)
    (hH : NoTailVacant H w) (hHr : NoTailVacant (rotate H) w)
    (h₀ : noTailLowerGauge H w α 0 = 1) (h₁ : noTailLowerGauge (rotate H) w α 0 = 1)
    (hcap : ∀ k ≤ w, (directedMarkedCap H w * directedMarkedCap (rotate H) w).coeff k =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k) :
    PowerSeries.trunc (w + 1) ((noTailCapSeries (noTailLowerGauge H w α) h₀ : PS) *
      (noTailCapSeries (noTailLowerGauge (rotate H) w α) h₁ : PS)) =
      PowerSeries.trunc (w + 1) (P.right * P.left) := by
  obtain ⟨hR, hL⟩ := no_tail_panel_receipt_coeffs hU P
  exact no_tail_trunc_product (no_tail_cap_center_coeff H hH h₀)
    (no_tail_cap_center_coeff (rotate H) hHr h₁) hR hL (fun k hk =>
      (hcap k hk).trans (ordinary_no_tail_same_monic_inclusive hW hU hw hWw hUw hm k hk))

private theorem no_tail_cotrunc {a b : PS} {P : Polynomial Kphys}
    (ha : ∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val a) = P.coeff i.val)
    (hb : ∀ i : Fin (w + 1), algebraMap Low Kphys (PowerSeries.coeff i.val b) = P.coeff i.val) :
    PowerSeries.trunc (w + 1) a = PowerSeries.trunc (w + 1) b := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
    exact (algebraMap Low Kphys).injective ((ha ⟨k, hk⟩).trans (hb ⟨k, hk⟩).symm)
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]

/-- The literal cap of a live native source occurrence is its own creation
coframe; it gives the common normalized tensor in the original field. -/
theorem ordinary_no_tail_native_live_residue {F W : Diagram} (hW : IsConnectedSkew W) {α : Low}
    (hV : NoTailVacant F w) (hc : directedMarkedCap F w = cellPhysicalCoframe W)
    (h₀ : noTailLowerGauge F w α 0 = 1) {A : Mat Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile W).2)
      (noTailCapSeries (noTailLowerGauge F w α) h₀) α A)
    (S : PS) (hS : PowerSeries.trunc (w + 1) (P.right * P.left) = PowerSeries.trunc (w + 1) S) :
    HasClearedLiveMatrix (noTailTopEval w) α (A.map positiveRawEmbedding)
      (-coframeTensor w 1 S) := by
  have h := (no_tail_panel_receipt_coeffs hW P).1
  have hg := no_tail_cotrunc (fun i => (no_tail_cap_center_coeff F hV h₀ i).trans
    (congrArg (fun p => p.coeff i.val) hc)) h
  exact native_live_reference_of_cap_eq (noTailTopEval w) α _ _ _ _ S hg hS
    (ordinary_no_tail_cleared_residue_at_original_raw P.residue)

/-- The single-live split of the actual sum fixes the live tensor without
using either cap separately; the genuine cap product then fixes the
opposite cap in that actual direction. -/
theorem ordinary_no_tail_single_live_polarization {r : ℕ}
    {D : SkewCofactorIndependence.BetaDiagram (r + 1)} {α : Low}
    {g₀ g₁ : PSˣ} {A : Mat Kphys} {Z F : Mat CohField} (P : ConnectedMarkedPole D g₀ α A)
    (hw : 0 < w) (hg₀ : PowerSeries.constantCoeff (g₀ : PS) = 1)
    (hg₁ : PowerSeries.constantCoeff (g₁ : PS) = 1)
    (hpair : F = A.map positiveRawEmbedding + Z)
    (hZ : HasClearedLiveMatrix (noTailTopEval w) α Z 0)
    (S : PS) (hS : PowerSeries.constantCoeff S = 1)
    (hF : HasClearedLiveMatrix (noTailTopEval w) α F (-coframeTensor w 1 S))
    (hcap : PowerSeries.trunc (w + 1) ((g₀ : PS) * (g₁ : PS)) =
      PowerSeries.trunc (w + 1) (P.right * P.left)) :
    HasClearedLiveMatrix (noTailTopEval w) α (A.map positiveRawEmbedding)
      (-coframeTensor w 1 S) ∧
    PowerSeries.trunc (w + 1) (g₀ : PS) = PowerSeries.trunc (w + 1) P.right ∧
    PowerSeries.trunc (w + 1) (g₁ : PS) = PowerSeries.trunc (w + 1) P.left := by
  have he : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hP := ordinary_no_tail_cleared_residue_at_original_raw P.residue
  have hPa := cleared_live_matrix_add (noTailTopEval w) α hP hZ
  rw [← hpair, add_zero] at hPa
  have ht := cleared_live_matrix_unique (noTailTopEval w) he α hPa hF
  have hR : PowerSeries.constantCoeff P.right = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.right_coeff 0
  have hL : PowerSeries.constantCoeff P.left = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.left_coeff 0
  let A' : Bool → Mat CohField := fun b => if b then Z else A.map positiveRawEmbedding
  let g : Bool → PSˣ := fun b => if b then g₁ else g₀
  let r : Bool → PS := fun b => if b then P.left else P.right
  have hb : LiveCapResidueBranch (noTailTopEval w) α F A' g r S :=
    .one false (P.left * (g₀ : PS)) hF hP hZ (by rw [map_mul, hL, hg₀, mul_one])
  have hcal := live_gauges_of_original_pair (noTailTopEval w) he α F A' g r S hpair
    (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)
    hS hcap hb
  exact ⟨ht ▸ hP, hcal false, hcal true⟩

private theorem no_tail_pole_series_units {r : ℕ}
    {D : SkewCofactorIndependence.BetaDiagram (r + 1)} {α : Low} {g : PSˣ} {A : Mat Kphys}
    (P : ConnectedMarkedPole D g α A) (hg : PowerSeries.constantCoeff (g : PS) = 1) :
    PowerSeries.constantCoeff ((↑g⁻¹ : PS) * P.right) = 1 ∧
      PowerSeries.constantCoeff (P.left * (g : PS)) = 1 := by
  have hR : PowerSeries.constantCoeff P.right = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.right_coeff 0
  have hL : PowerSeries.constantCoeff P.left = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.left_coeff 0
  have hg' : PowerSeries.constantCoeff (↑g⁻¹ : PS) = 1 := by
    simpa only [map_mul, hg, mul_one, map_one] using
      congrArg (fun p : PS => PowerSeries.constantCoeff p) (Units.inv_mul g)
  simp only [map_mul, hg', hR, hL, hg, mul_one, and_self]

private theorem no_tail_gauge_of_trivial_output (g : PSˣ) (r : PS)
    (h : PowerSeries.trunc (w + 1) ((↑g⁻¹ : PS) * r) = PowerSeries.trunc (w + 1) 1) :
    PowerSeries.trunc (w + 1) (g : PS) = PowerSeries.trunc (w + 1) r := by
  have hh := congrArg (fun p : Low[X] => PowerSeries.trunc (w + 1) ((g : PS) * (p : PS))) h
  simpa only [PowerSeries.trunc_mul_trunc, ← mul_assoc, Units.mul_inv, one_mul, mul_one]
    using hh.symm

/-- A double-live original pair fixes the complete normalized tensors and
the two literal cap coframes. The products in the premise are the two
individual connected intrinsic products, not a product of their right
coframes in an assumed common orientation. -/
theorem ordinary_no_tail_double_live_polarization {r₀ r₁ : ℕ}
    {D₀ : SkewCofactorIndependence.BetaDiagram (r₀ + 1)}
    {D₁ : SkewCofactorIndependence.BetaDiagram (r₁ + 1)} {α : Low}
    {g₀ g₁ : PSˣ} {A₀ A₁ : Mat Kphys} {F : Mat CohField}
    (P₀ : ConnectedMarkedPole D₀ g₀ α A₀) (P₁ : ConnectedMarkedPole D₁ g₁ α A₁)
    (hw : 0 < w) (hg₀ : PowerSeries.constantCoeff (g₀ : PS) = 1)
    (hg₁ : PowerSeries.constantCoeff (g₁ : PS) = 1)
    (hpair : F = A₀.map positiveRawEmbedding + A₁.map positiveRawEmbedding)
    (S : PS) (hS : PowerSeries.constantCoeff S = 1)
    (hF : HasClearedLiveMatrix (noTailTopEval w) α F
      (-(coframeTensor w 1 S + coframeTensor w 1 S)))
    (h₀ : PowerSeries.trunc (w + 1) (P₀.right * P₀.left) = PowerSeries.trunc (w + 1) S)
    (h₁ : PowerSeries.trunc (w + 1) (P₁.right * P₁.left) = PowerSeries.trunc (w + 1) S) :
    HasClearedLiveMatrix (noTailTopEval w) α (A₀.map positiveRawEmbedding)
      (-coframeTensor w 1 S) ∧
    HasClearedLiveMatrix (noTailTopEval w) α (A₁.map positiveRawEmbedding)
      (-coframeTensor w 1 S) ∧
    PowerSeries.trunc (w + 1) (g₀ : PS) = PowerSeries.trunc (w + 1) P₀.right ∧
    PowerSeries.trunc (w + 1) (g₁ : PS) = PowerSeries.trunc (w + 1) P₁.right := by
  let e := noTailTopEval w
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hP₀ := ordinary_no_tail_cleared_residue_at_original_raw P₀.residue
  have hP₁ := ordinary_no_tail_cleared_residue_at_original_raw P₁.residue
  have hPa := cleared_live_matrix_add e α hP₀ hP₁
  rw [← hpair] at hPa
  have ht := cleared_live_matrix_unique e he α hPa hF
  have hsum : P₀.tensor + P₁.tensor = 2 • coframeTensor w 1 S := by
    rw [two_smul]
    apply neg_injective
    simpa only [neg_add, ConnectedMarkedPole.tensor, ConnectedMarkedPole.output,
      ConnectedMarkedPole.input] using ht
  have prod (g : PSˣ) (r l : PS) :
      ((↑g⁻¹ : PS) * r) * (l * (g : PS)) = r * l := by
    calc
      _ = ((↑g⁻¹ : PS) * (g : PS)) * (r * l) := by ac_rfl
      _ = _ := by rw [Units.inv_mul, one_mul]
  have hprod₀ : PowerSeries.trunc (w + 1) (P₀.output * P₀.input) =
      PowerSeries.trunc (w + 1) (1 * S) := by
    rw [ConnectedMarkedPole.output, ConnectedMarkedPole.input, prod, one_mul]
    exact h₀
  have hprod₁ : PowerSeries.trunc (w + 1) (P₁.output * P₁.input) =
      PowerSeries.trunc (w + 1) (1 * S) := by
    rw [ConnectedMarkedPole.output, ConnectedMarkedPole.input, prod, one_mul]
    exact h₁
  obtain ⟨hc₀, hr₀⟩ := no_tail_pole_series_units P₀ hg₀
  obtain ⟨hc₁, hr₁⟩ := no_tail_pole_series_units P₁ hg₁
  obtain ⟨he₀, he₁⟩ := trunc_factors_of_normalized_coframe_pair_eq_two w
    hc₀ hc₁ hr₀ hr₁ (map_one _) hS two_ne_zero hsum hprod₀ hprod₁
  have hg₀' := no_tail_gauge_of_trivial_output g₀ P₀.right he₀.1
  have hg₁' := no_tail_gauge_of_trivial_output g₁ P₁.right he₁.1
  exact ⟨native_live_reference_of_cap_eq e α _ g₀ _ _ S hg₀' h₀ hP₀,
    native_live_reference_of_cap_eq e α _ g₁ _ _ S hg₁' h₁ hP₁, hg₀', hg₁'⟩

end SkewRestorationBash
