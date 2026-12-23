/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.AffineCapSolve
import SkewRestorationBash.ChartReceipt
import SkewRestorationBash.OrdinaryZeroPencil
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLists
import SkewRestorationBash.LiveCapFlags
import SkewRestorationBash.LivePoleInventory
import SkewRestorationBash.OrdinaryStrideProjection
import SkewAreaInduction.FeasibleMinors

/-!
# Ordinary asymmetric marked heads, chart, and fiber

The live-reference sum in `rs:asymmetric-two-tail` uses the constant and linear
parts of the paired affine cap product. Its quadratic term can be nonzero.
On a singly live pair the original local comparison is then tested against the
candidate's independent gap, before any marked word or chart is inferred.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

section Affine

variable {K : Type*} [Field K] {w : ℕ}
local notation "PS" => PowerSeries K
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1)) K

/-- Present a cap over the polynomial ring of the centered transverse raw. -/
noncomputable def capAffine (R d : PS) : PowerSeries (Polynomial K) :=
  PowerSeries.map Polynomial.C R + PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C d

private theorem map_cap_affine (x : K) (R d : PS) :
    PowerSeries.map (Polynomial.evalRingHom x) (capAffine R d) = R + PowerSeries.C x * d := by
  have he (p : PS) :
      PowerSeries.map (Polynomial.evalRingHom x) (PowerSeries.map Polynomial.C p) = p := by
    ext n
    simp only [PowerSeries.coeff_map]
    exact Polynomial.eval_C
  simp only [capAffine, map_add, map_mul, he, PowerSeries.map_C]
  change R + PowerSeries.C (Polynomial.eval x Polynomial.X) * d = _
  rw [Polynomial.eval_X]

private theorem zcoeff_cap_product (x : K) (R S d e : PS) (k : ℕ) :
    PowerSeries.coeff k ((R + PowerSeries.C x * d) * (S + PowerSeries.C x * e)) =
      PowerSeries.coeff k (R * S) + x * PowerSeries.coeff k (S * d + R * e) +
        x ^ 2 * PowerSeries.coeff k (d * e) := by
  have he : (R + PowerSeries.C x * d) * (S + PowerSeries.C x * e) =
      R * S + PowerSeries.C x * (S * d + R * e) + PowerSeries.C (x ^ 2) * (d * e) := by
    rw [pow_two, map_mul]
    ring
  rw [he]
  simp only [map_add, PowerSeries.coeff_C_mul]

/-- The common paired affine product determines both lower coefficients of its
transversal expansion, without deciding the quadratic term. -/
theorem ordinary_affine_product_linear_parts [CharZero K] {R S d e R' S' d' e' : PS}
    (h : ∀ k ≤ w, PowerSeries.coeff k (capAffine R d * capAffine S e) =
      PowerSeries.coeff k (capAffine R' d' * capAffine S' e')) :
    (∀ k ≤ w, PowerSeries.coeff k (R * S) = PowerSeries.coeff k (R' * S')) ∧
      (∀ k ≤ w, PowerSeries.coeff k (S * d + R * e) =
        PowerSeries.coeff k (S' * d' + R' * e')) := by
  have htest (x : K) (k : ℕ) (hk : k ≤ w) :
      PowerSeries.coeff k ((R + PowerSeries.C x * d) * (S + PowerSeries.C x * e)) =
        PowerSeries.coeff k ((R' + PowerSeries.C x * d') * (S' + PowerSeries.C x * e')) := by
    have h' := congrArg (Polynomial.evalRingHom x) (h k hk)
    rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map,
      map_mul (PowerSeries.map (Polynomial.evalRingHom x)),
      map_mul (PowerSeries.map (Polynomial.evalRingHom x)),
      map_cap_affine, map_cap_affine, map_cap_affine, map_cap_affine] at h'
    exact h'
  constructor
  · intro k hk
    simpa only [map_zero, zero_mul, add_zero] using htest 0 k hk
  · intro k hk
    have hplus := htest 1 k hk
    have hminus := htest (-1) k hk
    rw [zcoeff_cap_product, zcoeff_cap_product] at hplus hminus
    apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    linear_combination hplus - hminus

private theorem asymmetric_tensor_eq {p q : PS}
    (h : ∀ k ≤ w, PowerSeries.coeff k p = PowerSeries.coeff k q) :
    coframeTensor w 1 p = coframeTensor w 1 q := by
  apply Matrix.ext
  intro i j
  unfold coframeTensor coframeRow coframeColumn
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
    h j.rev.val (Nat.lt_succ_iff.mp j.rev.isLt)]

private theorem asymmetric_tensor_add (p q : PS) :
    coframeTensor w 1 (p + q) = coframeTensor w 1 p + coframeTensor w 1 q := by
  apply Matrix.ext
  intro i j
  simp only [coframeTensor, Matrix.vecMulVec_apply, Matrix.add_apply, coframeRow,
    coframeColumn, map_add, mul_add]

/-- The complete actual live reference sums agree for both original parents.
Unlike the balanced nonspanning specialization, this uses all actual affine
coefficients and imposes no vanishing of the product of the cap slopes. -/
theorem ordinary_asymmetric_live_reference_sum [CharZero K] (χ : K) (hχ : χ ≠ 0)
    {g h R S d e g' h' R' S' d' e' : PS}
    (hg : g = R + PowerSeries.C χ * d) (hh : h = S + PowerSeries.C χ * e)
    (hg' : g' = R' + PowerSeries.C χ * d') (hh' : h' = S' + PowerSeries.C χ * e')
    (hpoly : ∀ k ≤ w, PowerSeries.coeff k (capAffine R d * capAffine S e) =
      PowerSeries.coeff k (capAffine R' d' * capAffine S' e'))
    {I J I' J' V W V' W' : Mat} (hcap : I + J = I' + J')
    (hV : χ • V = χ • I - coframeTensor w 1 (S * g))
    (hW : χ • W = χ • J - coframeTensor w 1 (R * h))
    (hV' : χ • V' = χ • I' - coframeTensor w 1 (S' * g'))
    (hW' : χ • W' = χ • J' - coframeTensor w 1 (R' * h')) : V + W = V' + W' := by
  obtain ⟨h₀, h₁⟩ := ordinary_affine_product_linear_parts hpoly
  have hc (g h R S d e : PS) (hg : g = R + PowerSeries.C χ * d)
      (hh : h = S + PowerSeries.C χ * e) :
      S * g + R * h = R * S + R * S + PowerSeries.C χ * (S * d + R * e) := by
    rw [hg, hh]
    ring
  have hb : ∀ n ≤ w, PowerSeries.coeff n (S * g + R * h) =
      PowerSeries.coeff n (S' * g' + R' * h') := by
    intro n hn
    rw [hc _ _ _ _ _ _ hg hh, hc _ _ _ _ _ _ hg' hh']
    simp only [map_add, PowerSeries.coeff_C_mul, h₀ n hn, h₁ n hn]
  have ht := asymmetric_tensor_eq hb
  rw [asymmetric_tensor_add, asymmetric_tensor_add] at ht
  have he : χ • (V + W) = χ • (V' + W') := by
    rw [smul_add, smul_add, hV, hW, hV', hW']
    calc
      _ = χ • (I + J) - (coframeTensor w 1 (S * g) + coframeTensor w 1 (R * h)) := by
        rw [smul_add]; abel
      _ = _ := by rw [hcap, ht, smul_add]; abel
  apply Matrix.ext
  intro i j
  apply mul_left_cancel₀ hχ
  exact congrArg (fun M : Mat => M i j) he

private theorem centered_affine_cap_shift (α : K) (R d : Polynomial K) :
    PowerSeries.map (Polynomial.compRingHom (Polynomial.X + Polynomial.C α))
      (ordinaryRawCoframe α R d : PowerSeries (Polynomial K)) =
        capAffine (R : PS) (d : PS) := by
  let f := Polynomial.compRingHom (Polynomial.X + Polynomial.C α)
  have hfC : f.comp Polynomial.C = Polynomial.C := by
    apply RingHom.ext
    intro q
    exact Polynomial.C_comp
  have hfconst (q : K) : f (Polynomial.C q) = Polynomial.C q := Polynomial.C_comp
  have hfX : f Polynomial.X = Polynomial.X + Polynomial.C α := Polynomial.X_comp
  rw [← Polynomial.polynomial_map_coe]
  have hpoly : (ordinaryRawCoframe α R d).map f =
      R.map Polynomial.C + Polynomial.C Polynomial.X * d.map Polynomial.C := by
    simp only [ordinaryRawCoframe, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_map, Polynomial.map_C, hfX, hfC, hfconst, Polynomial.C_add]
    ring
  rw [hpoly]
  unfold capAffine
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.polynomial_map_coe]

/-- Recenter the original four actual affine cap solves at the selected pole.
The paired product comparison holds as a polynomial, not merely at its
physical value or at one of its coefficients. -/
theorem ordinary_asymmetric_actual_centered_product {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {w : ℕ} (hw₀ : 0 < w) (hw : w < SkewGluing.span F)
    (hFl : SkewGluing.hwd F w = 1) (hFr : SkewGluing.hwd (SkewGluing.rotate F) w = 1)
    (hHl : SkewGluing.hwd H w = 1) (hHr : SkewGluing.hwd (SkewGluing.rotate H) w = 1)
    (α : markedCapLowerField w) :
    let c := fun D => capAffine
      (directedMarkedCapCenter D w α : PowerSeries (markedCapLowerField w))
      (directedMarkedCapSlope D w : PowerSeries (markedCapLowerField w))
    ∀ k ≤ w, PowerSeries.coeff k (c F * c (SkewGluing.rotate F)) =
      PowerSeries.coeff k (c H * c (SkewGluing.rotate H)) := by
  let f := Polynomial.compRingHom (Polynomial.X + Polynomial.C α)
  have h := inclusive_actual_affine_cap_product hF hH hwhole hw₀ hw hFl hFr hHl hHr α
  dsimp only
  intro k hk
  have he := congrArg f (h k hk)
  rw [← Polynomial.coeff_coe, ← Polynomial.coeff_coe,
    ← PowerSeries.coeff_map, ← PowerSeries.coeff_map] at he
  simp only [Polynomial.coe_mul] at he
  rw [map_mul (PowerSeries.map f), map_mul (PowerSeries.map f),
    centered_affine_cap_shift, centered_affine_cap_shift,
    centered_affine_cap_shift, centered_affine_cap_shift] at he
  exact he

end Affine

section CandidateBoards

open SkewGluing
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters
  exists_beta_enumeration physical_minor_ne_zero_iff)
open SkewRibbonPeriod (betaX betaY)

private theorem ordinary_matching_of_height {r : ℕ} (X Y : Fin r → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y)
    (hh : ∀ c, 0 ≤ SkewRibbonPeriod.height (Finset.univ.image X) (Finset.univ.image Y) c) :
    ∀ i, Y i ≤ X i := by
  intro i
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    by_contra! hbad
    have hrow := (SkewRibbonPeriod.lt_iff_lt_card hX (X i) i).not.mp (lt_irrefl _)
    have hcol := (SkewRibbonPeriod.lt_iff_lt_card hY (X i) i).mp hbad
    have h := hh (X i)
    rw [SkewRibbonPeriod.height_image hX hY] at h
    omega

private theorem physical_entry_of_raw {w : ℕ} (i j : Fin (w + 1)) :
    rawBeforePole w i j = algebraMap Lambda PhysicalCoframeField (hh ((i.val : ℤ) - j.val)) := by
  unfold rawBeforePole
  rw [Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, show (i.val : ℤ) - j.val = ((i.val - j.val : ℕ) : ℤ) by omega,
      hh_natCast]
    rfl
  · rw [ite_eq_right h, hh_of_neg (by omega), map_zero]

private theorem lift_ordered_flags {w r : ℕ} (X : Fin r → ℤ) (hX : StrictAnti X)
    (hbound : ∀ i, 0 ≤ X i ∧ X i ≤ w) :
    ∃ (S : Finset (Fin (w + 1))) (e : Fin r ≃ S),
      (∀ i, ((e i : Fin (w + 1)).val : ℤ) = X i) ∧
        ∀ i : Fin (w + 1), i ∈ S ↔ (i.val : ℤ) ∈ Finset.univ.image X := by
  let x (i : Fin r) : Fin (w + 1) := ⟨(X i).toNat, by have := (hbound i).2; omega⟩
  have hx (i : Fin r) : ((x i).val : ℤ) = X i := Int.toNat_of_nonneg (hbound i).1
  let S := Finset.univ.image x
  let f (i : Fin r) : S := ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      apply hX.injective
      exact (hx i).symm.trans ((congrArg (fun a : S => ((a : Fin (w + 1)).val : ℤ)) hij).trans
        (hx j))
    · intro j
      obtain ⟨i, _, h⟩ := Finset.mem_image.mp j.property
      exact ⟨i, Subtype.ext h⟩
  let e := Equiv.ofBijective f hbij
  refine ⟨S, e, hx, ?_⟩
  intro i
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, (hx k).symm.trans (congrArg (fun a : Fin (w + 1) =>
    (a.val : ℤ)) hk)⟩, fun ⟨k, hk⟩ => ⟨k, Fin.ext (Int.ofNat_inj.mp ((hx k).trans hk))⟩⟩

/-- The actual ordered weak minor is invertible over the physical field.
The prefix inequalities may be equalities and genuinely common flags are
retained on both sides of the inverse. -/
theorem exists_ordinary_board_of_prefix {w : ℕ} (X Y : Finset ℤ)
    (hsq : X.card = Y.card)
    (hX : ∀ i ∈ X, 0 ≤ i ∧ i ≤ w) (hY : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ w)
    (hheight : ∀ c, 0 ≤ SkewRibbonPeriod.height X Y c) :
    ∃ B : OrdinaryGapBoard (rawBeforePole w), ∀ i : Fin (w + 1),
      (i ∈ B.rows ↔ (i.val : ℤ) ∈ X) ∧ (i ∈ B.cols ↔ (i.val : ℤ) ∈ Y) := by
  obtain ⟨x, hx, hxim⟩ := exists_beta_enumeration X rfl
  obtain ⟨y, hy, hyim⟩ := exists_beta_enumeration Y hsq.symm
  have hmatch := ordinary_matching_of_height x y hx hy (by simpa only [hxim, hyim] using hheight)
  have hxb (i : Fin X.card) : 0 ≤ x i ∧ x i ≤ w := by
    apply hX
    rw [← hxim]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hyb (i : Fin X.card) : 0 ≤ y i ∧ y i ≤ w := by
    apply hY
    rw [← hyim]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨R, er, her, hR⟩ := lift_ordered_flags x hx hxb
  obtain ⟨C, ec, hec, hC⟩ := lift_ordered_flags y hy hyb
  let A : Matrix (Fin X.card) (Fin X.card) Lambda := Matrix.of fun i j => hh (x i - y j)
  let f := algebraMap Lambda PhysicalCoframeField
  have hdet : (A.map f).det ≠ 0 := by
    change (f.mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr
      ((physical_minor_ne_zero_iff x y hx hy).mpr hmatch)
  let W := A.map f
  have hW : (rawBeforePole w).submatrix (capFlag R) (capFlag C) = W.submatrix er.symm ec.symm := by
    apply Matrix.ext
    intro i j
    have hi := her (er.symm i)
    have hj := hec (ec.symm j)
    rw [er.apply_symm_apply] at hi
    rw [ec.apply_symm_apply] at hj
    change rawBeforePole w (i : Fin (w + 1)) (j : Fin (w + 1)) = f (hh (x _ - y _))
    rw [physical_entry_of_raw, hi, hj]
  have hWR : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hWL : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨⟨R, C, (W⁻¹).submatrix ec.symm er.symm, ?_, ?_⟩, fun i => ?_⟩
  · change (rawBeforePole w).submatrix (capFlag R) (capFlag C) *
      (W⁻¹).submatrix ec.symm er.symm = 1
    rw [hW, Matrix.submatrix_mul_equiv, hWR, Matrix.submatrix_one_equiv]
  · change (W⁻¹).submatrix ec.symm er.symm *
      (rawBeforePole w).submatrix (capFlag R) (capFlag C) = 1
    rw [hW, Matrix.submatrix_mul_equiv, hWL, Matrix.submatrix_one_equiv]
  · exact ⟨(hR i).trans (by rw [hxim]), (hC i).trans (by rw [hyim])⟩

private theorem chart_full_beta_rows {U : Diagram} (hU : IsConnectedSkew U) :
    betaX U = ordinaryFullRows U := by
  ext i
  simp only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hU, ordinaryFullRows,
    Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI]

private theorem chart_full_beta_cols {U : Diagram} (hU : IsConnectedSkew U) :
    betaY U = ordinaryFullCols U := by
  ext i
  simp only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hU, ordinaryFullCols,
    Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC]

/-- The literal bit-zero weak inverse exists in the original physical field for
either actual contact omission, including a spanning zero choice. -/
theorem exists_ordinary_zero_candidate {U : Diagram} (hU : IsConnectedSkew U)
    {w : ℕ} (hw : span U = w) {s t : Fin (w + 1)}
    (hs : (s.val : ℤ) ∈ betaX U) (ht : (t.val : ℤ) ∈ betaY U)
    (V : OrdinaryGapBoard (rawBeforePole w))
    (hV : ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) :
    ∃ Z : OrdinaryGapBoard (rawBeforePole w),
      Z.rows = V.rows.erase s ∧ Z.cols = V.cols.erase t := by
  let X := (betaX U).erase (s.val : ℤ)
  let Y := (betaY U).erase (t.val : ℤ)
  have hsq : X.card = Y.card := by
    change ((betaX U).erase (s.val : ℤ)).card = ((betaY U).erase (t.val : ℤ)).card
    rw [Finset.card_erase_of_mem hs, Finset.card_erase_of_mem ht,
      SkewRibbonPeriod.betaX, SkewRibbonPeriod.betaY,
      Finset.card_image_of_injective _ (cellProfile U).2.xi_strictAnti.injective,
      Finset.card_image_of_injective _ (cellProfile U).2.zeta_strictAnti.injective]
  have hX (i : ℤ) (hi : i ∈ X) : 0 ≤ i ∧ i ≤ w := by
    have h := (SkewRibbonPeriod.mem_betaX_iff_Xw hU i).mp (Finset.mem_of_mem_erase hi)
    rw [hw] at h
    exact ⟨by omega, h.2.1⟩
  have hY (i : ℤ) (hi : i ∈ Y) : 0 ≤ i ∧ i ≤ w := by
    have h := (SkewRibbonPeriod.mem_betaY_iff_Yw hU i).mp (Finset.mem_of_mem_erase hi)
    rw [hw] at h
    exact ⟨h.1, h.2.1.le⟩
  have hhgt (k : ℤ) : 0 ≤ SkewRibbonPeriod.height X Y k := by
    by_cases h₀ : k < 0
    · unfold SkewRibbonPeriod.height
      rw [Finset.filter_false_of_mem (fun i hi hik => by have := (hY i hi).1; omega),
        Finset.filter_false_of_mem (fun i hi hik => by have := (hX i hi).1; omega)]
      simp
    · by_cases h₁ : k < w
      · have hh := ordinary_flag_height_pos hU (by omega : 0 ≤ k) (by omega : k < span U)
        change 0 ≤ SkewRibbonPeriod.height ((betaX U).erase (s.val : ℤ))
          ((betaY U).erase (t.val : ℤ)) k
        rw [ordinary_deleted_height hs ht, chart_full_beta_rows hU, chart_full_beta_cols hU]
        split_ifs <;> omega
      · unfold SkewRibbonPeriod.height
        rw [Finset.filter_true_of_mem (fun i hi => (hY i hi).2.trans (by omega)),
          Finset.filter_true_of_mem (fun i hi => (hX i hi).2.trans (by omega)), hsq, sub_self]
  obtain ⟨Z, hZ⟩ := exists_ordinary_board_of_prefix X Y hsq hX hY hhgt
  refine ⟨Z, ?_, ?_⟩
  · ext i
    rw [(hZ i).1]
    change ((i.val : ℤ) ∈ (betaX U).erase (s.val : ℤ)) ↔ _
    simp only [Finset.mem_erase, ← (hV i).1]
    exact and_congr
      ⟨fun h he => h (congrArg (fun j : Fin (w + 1) => (j.val : ℤ)) he),
        fun h he => h (Fin.ext (Int.ofNat_inj.mp he))⟩ Iff.rfl
  · ext i
    rw [(hZ i).2]
    change ((i.val : ℤ) ∈ (betaY U).erase (t.val : ℤ)) ↔ _
    simp only [Finset.mem_erase, ← (hV i).2]
    exact and_congr
      ⟨fun h he => h (congrArg (fun j : Fin (w + 1) => (j.val : ℤ)) he),
        fun h he => h (Fin.ext (Int.ofNat_inj.mp he))⟩ Iff.rfl

end CandidateBoards

section LiteralCaps

open SkewGluing
open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw
  mem_betaX_rotate mem_betaY_rotate)

private theorem lower_closed_cap_after_omission {H U : Diagram} (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) {w s : ℤ} (hUw : (span U : ℤ) = w)
    (hw : 0 < w) (hHw : w < (span H : ℤ)) {I C : Finset ℤ}
    (hI : I = (betaX U).erase s) (hC : C = (betaY U).erase 0)
    (hclip : ∀ k : ℤ, 0 < k → k ≤ w →
      (k ∈ I ↔ k ∈ betaX H) ∧ (k ∈ C ↔ k ∈ betaY H)) :
    ∀ k : ℤ, 0 ≤ k → k ≤ w →
      (k ∈ betaX H ↔ k ∈ (betaX U).erase s) ∧ (k ∈ betaY H ↔ k ∈ betaY U) := by
  intro k hk hkw
  by_cases h : k = 0
  · subst k
    constructor
    · rw [Finset.mem_erase, mem_betaX_iff_Xw hH, mem_betaX_iff_Xw hU]
      simp
    · rw [mem_betaY_iff_Yw hH, mem_betaY_iff_Yw hU, hUw, Yw_zero, Yw_zero]
      simp [hw, show 0 < span H by omega]
  · obtain ⟨hr, hc⟩ := hclip k (by omega) hkw
    rw [hI] at hr
    rw [hC, Finset.mem_erase, and_iff_right h] at hc
    exact ⟨hr.symm, hc.symm⟩

/-- Convert the two directed true cap lists returned by live-pole calibration
into the original lower and true upper *closed* flag words. The upper word is
the full whole turn of the opposite calibration; the actual row erased there
becomes the forward upper column erased at `t`. -/
theorem ordinary_end_flags_of_directed_omissions {H U : Diagram} (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) {w n s t : ℤ} (hw : 0 < w) (hn : 0 < n)
    (hspan : (span H : ℤ) = n + w) (hUw : (span U : ℤ) = w)
    (I C Io Co : Finset ℤ)
    (hI : I = (betaX U).erase s) (hC : C = (betaY U).erase 0)
    (hIo : Io = (betaX (rotate U)).erase (w - t)) (hCo : Co = (betaY (rotate U)).erase 0)
    (hclip : ∀ k : ℤ, 0 < k → k ≤ w →
      (k ∈ I ↔ k ∈ betaX H) ∧ (k ∈ C ↔ k ∈ betaY H))
    (hclipO : ∀ k : ℤ, 0 < k → k ≤ w →
      (k ∈ Io ↔ k ∈ betaX (rotate H)) ∧ (k ∈ Co ↔ k ∈ betaY (rotate H))) :
    (∀ k : ℤ, 0 ≤ k → k ≤ w →
      (k ∈ betaX H ↔ k ∈ (betaX U).erase s) ∧ (k ∈ betaY H ↔ k ∈ betaY U)) ∧
    (∀ k : ℤ, 0 ≤ k → k ≤ w →
      (n + k ∈ betaX H ↔ k ∈ betaX U) ∧
        (n + k ∈ betaY H ↔ k ∈ (betaY U).erase t)) := by
  refine ⟨lower_closed_cap_after_omission hH hU hUw hw (by omega) hI hC hclip, ?_⟩
  have hh : w < (span (rotate H) : ℤ) := by rw [span_rotate, hspan]; omega
  have hu : (span (rotate U) : ℤ) = w := by rw [span_rotate, hUw]
  have hturn := lower_closed_cap_after_omission (isConnectedSkew_rotate hH)
    (isConnectedSkew_rotate hU) hu hw hh hIo hCo hclipO
  intro k hk hkw
  obtain ⟨hr, hc⟩ := hturn (w - k) (by omega) (by omega)
  rw [Finset.mem_erase, mem_betaX_rotate hH, mem_betaX_rotate hU, hspan, hUw] at hr
  rw [mem_betaY_rotate hH, mem_betaY_rotate hU, hspan, hUw] at hc
  have h1 : n + w - (w - k) = n + k := by ring
  have h2 : w - (w - k) = k := by ring
  rw [h1, h2] at hr hc
  refine ⟨hc, hr.trans ?_⟩
  rw [Finset.mem_erase]
  exact and_congr ⟨fun h e => h (by rw [e]), fun h e => h (by omega)⟩ Iff.rfl

end LiteralCaps


section Heads

variable {K : Type*} [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries K

/-- Restrict the intact original paired equality to a genuine matched marked
window, using the two original cut gauges. The identities identifying the whole
restrictions with the local matrices come from the physical window inverse solves. -/
theorem ordinary_full_marked_pair_of_projected_whole {N a : ℕ} (win : a + (w + 1) ≤ N)
    (F₁ F₂ H₁ H₂ : Matrix (Fin N) (Fin N) K) (f₁ f₂ h₁ h₂ : Mat)
    (hf₁ : F₁.submatrix (strideWindow win) (strideWindow win) = f₁)
    (hf₂ : F₂.submatrix (strideWindow win) (strideWindow win) = f₂)
    (hh₁ : H₁.submatrix (strideWindow win) (strideWindow win) = h₁)
    (hh₂ : H₂.submatrix (strideWindow win) (strideWindow win) = h₂)
    (hwhole : F₁ + F₂ = H₁ + H₂) : f₁ + f₂ = h₁ + h₂ := by
  rw [← hf₁, ← hf₂, ← hh₁, ← hh₂]
  apply Matrix.ext
  intro i j
  exact congrArg (fun A : Matrix (Fin N) (Fin N) K => A (strideWindow win i) (strideWindow win j))
    hwhole

/-- One recorded live bit contributes one occurrence to the selected pole count. -/
def bitCount (b : Bool) : ℕ := if b then 1 else 0

/-- Match a recorded live bit with the true affine pole before using pair coverage. -/
theorem bitCount_of_liveOccurrence {L : Type*} (α : L) (β : Option L) (b : Bool)
    (hb : b = true ↔ β = some α) :
    bitCount b = liveOccurrence α β := by
  classical
  by_cases h : β = some α
  · simp [bitCount, liveOccurrence, h, hb.mpr h]
  · have hn : b ≠ true := fun he => h (hb.mp he)
    simp [bitCount, liveOccurrence, h, hn]

/-- The original paired matrices and their four actual corner observations
produce the exact source/mate multiplicity needed in the zero-head pencil. -/
theorem asymmetric_bit_count_of_original_pair {L : Type*} [Field L] [CharZero L]
    (e : Polynomial L →+* K) (he : Function.Injective e) (α : L)
    (F₁ F₂ H₁ H₂ : Mat) (f₁ f₂ h₁ h₂ : Option L) (b₁ b₂ a₁ a₂ : Bool)
    (hb₁ : b₁ = true ↔ f₁ = some α) (hb₂ : b₂ = true ↔ f₂ = some α)
    (ha₁ : a₁ = true ↔ h₁ = some α) (ha₂ : a₂ = true ↔ h₂ = some α)
    (hF₁ : F₁ 0 (Fin.last w) = observedLiveCorner e f₁)
    (hF₂ : F₂ 0 (Fin.last w) = observedLiveCorner e f₂)
    (hH₁ : H₁ 0 (Fin.last w) = observedLiveCorner e h₁)
    (hH₂ : H₂ 0 (Fin.last w) = observedLiveCorner e h₂)
    (hpair : F₁ + F₂ = H₁ + H₂) :
    bitCount a₁ + bitCount a₂ = bitCount b₁ + bitCount b₂ := by
  rw [bitCount_of_liveOccurrence α h₁ a₁ ha₁, bitCount_of_liveOccurrence α h₂ a₂ ha₂,
    bitCount_of_liveOccurrence α f₁ b₁ hb₁, bitCount_of_liveOccurrence α f₂ b₂ hb₂]
  exact paired_live_pole_inventory e he α F₁ F₂ H₁ H₂ f₁ f₂ h₁ h₂ hF₁ hF₂ hH₁ hH₂ hpair

/-- Pole inventory with no source double zero determines which actual head
can be unknown. The known actual live occurrence is removed from the full
matrix comparison, not from its corner alone. -/
theorem ordinary_asymmetric_free_head_flags {H Ho : Mat}
    (V Z L : OrdinaryGapBoard H) (Vo Lo : OrdinaryGapBoard Ho)
    (s t : Seat) (hr : Z.rows = V.rows.erase s) (hc : Z.cols = V.cols.erase t)
    (G Go : Matˣ) (B : PS) (hB : PowerSeries.constantCoeff B = 1)
    (F₁ F₂ Z₁ Z₂ : Mat) (c₁ c₂ cU : K) (hn₁ : c₁ ≠ 0) (hn₂ : c₂ ≠ 0) (hnU : cU ≠ 0)
    (hsource₁ : F₁ - Z₁ = c₁ • coframeTensor w 1 B)
    (hsource₂ : F₂ - Z₂ = c₂ • coframeTensor w 1 B)
    (hcandidate : normalizedInverse G V.physicalInverse - normalizedInverse G Z.physicalInverse =
      cU • coframeTensor w 1 B)
    (href : F₁ + F₂ =
      normalizedInverse G V.physicalInverse + normalizedInverse Go Vo.physicalInverse)
    (f fo a ao : Bool)
    (hnondouble : f = true ∨ fo = true)
    (hcount : bitCount a + bitCount ao = bitCount f + bitCount fo)
    (hlive : a = true → L.rows = V.rows ∧ L.cols = V.cols)
    (hliveOpp : ao = true →
      normalizedInverse Go Lo.physicalInverse = normalizedInverse Go Vo.physicalInverse)
    (hpair : ((if f then F₁ else Z₁) + (if fo then F₂ else Z₂)) =
      normalizedInverse G L.physicalInverse + normalizedInverse Go Lo.physicalInverse) :
    (L.rows = V.rows ∧ L.cols = V.cols) ∨
      (L.rows = V.rows.erase s ∧ L.cols = V.cols.erase t) := by
  by_cases ha : a = true
  · exact Or.inl (hlive ha)
  have ha₀ : a = false := by cases a <;> simp_all
  have hao : ao = true := by
    cases ao
    · rcases hnondouble with hf | hfo
      · simp [ha₀, hf, bitCount] at hcount
        omega
      · cases f <;> simp [ha₀, hfo, bitCount] at hcount
    · rfl
  have hsrc : (f = false ∧ fo = true) ∨ (f = true ∧ fo = false) := by
    cases f <;> cases fo <;> simp_all [bitCount]
  have hp : (if f then F₁ else Z₁) + (if fo then F₂ else Z₂) =
      normalizedInverse Go Vo.physicalInverse + normalizedInverse G L.physicalInverse := by
    rw [hpair, hliveOpp hao]
    exact add_comm _ _
  let F := (if f then F₁ else Z₁) + (if fo then F₂ else Z₂)
  have he : ∃ μ : K, μ ≠ 0 ∧ F =
      (normalizedInverse Go Vo.physicalInverse + normalizedInverse G V.physicalInverse) -
        μ • coframeTensor w 1 B := by
    rcases hsrc with ⟨hf, hfo⟩ | ⟨hf, hfo⟩
    · refine ⟨c₁, hn₁, ?_⟩
      change (if f then F₁ else Z₁) + (if fo then F₂ else Z₂) = _
      simp only [hf, hfo, Bool.false_eq_true, ite_false, ite_true]
      rw [add_comm (normalizedInverse Go Vo.physicalInverse)
        (normalizedInverse G V.physicalInverse), ← href, ← hsource₁]
      abel
    · refine ⟨c₂, hn₂, ?_⟩
      change (if f then F₁ else Z₁) + (if fo then F₂ else Z₂) = _
      simp only [hf, hfo, Bool.false_eq_true, ite_false, ite_true]
      rw [add_comm (normalizedInverse Go Vo.physicalInverse)
        (normalizedInverse G V.physicalInverse), ← href, ← hsource₂]
      abel
  obtain ⟨μ, hμ, hF⟩ := he
  exact Or.inr (ordinary_zero_head_omissions Z V L Vo s t hr hc G Go F B hB μ cU hμ hnU
    hcandidate hF hp)

end Heads

section ActualChart

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

/-- The actual forward and turned ribbon source bits at a tested grid. -/
noncomputable def ordinarySourceLiveBit (A : Diagram) (j : ℤ) : Bool :=
  decide (Xw A j = 1)

/-- From the transported physical local comparisons and private stationarity, recover
the unchanged specified mate's proper HH chart at the source period, with its actual
ribbon outer and both strict occupied factors. Prescribed-fiber transport is applied
only to that produced chart. The comparison inputs refer to the actual original
forward and whole-turned normalized blocks, not to the output chart. -/
theorem ordinary_asymmetric_chart_from_local_comparisons {n : ℕ} (hJ : JointPackage n)
    {F H U : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    (hwhole : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    {w : ℕ} (hwχ : χ.ω.width = w) (hw : 0 < w) (hUwidth : span U = w)
    {K : Type*} [Field K] {raw rawOpp : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (V Z : OrdinaryGapBoard raw) (Vo : OrdinaryGapBoard rawOpp)
    (L : ℤ → OrdinaryGapBoard raw) (Lo : ℤ → OrdinaryGapBoard rawOpp)
    (s t : Fin (w + 1)) (hs : s ∈ V.rows) (ht : t ∈ V.cols)
    (hs₀ : 0 < s.val) (htw : t.val < w)
    (hZr : Z.rows = V.rows.erase s) (hZc : Z.cols = V.cols.erase t)
    (hV : ∀ c : Fin (w + 1),
      (c ∈ V.rows ↔ (c.val : ℤ) ∈ betaX U) ∧ (c ∈ V.cols ↔ (c.val : ℤ) ∈ betaY U))
    (hL : ∀ j : ℤ, 0 < j → j < span χ.D → ∀ c : Fin (w + 1),
      (c ∈ (L j).rows ↔ j * χ.period + (c.val : ℤ) ∈ betaX H) ∧
        (c ∈ (L j).cols ↔ j * χ.period + (c.val : ℤ) ∈ betaY H))
    (hmin : minContent U = minContent H)
    (hstart : diagLo H (minContent H) = diagLo U (minContent U))
    (hpa : diagLo H (minContent H + χ.period - 1) = diagHi H (minContent H + χ.period - 1))
    (hpb : diagLo H (minContent H + (span χ.D : ℤ) * χ.period - 1) =
      diagHi H (minContent H + (span χ.D : ℤ) * χ.period - 1))
    (hpins : ∀ j : ℤ, 0 ≤ j → j < span χ.D → hwd H (j * χ.period + w) = 1)
    (hcapLo : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      (c ∈ betaX H ↔ c ∈ (betaX U).erase (s.val : ℤ)) ∧ (c ∈ betaY H ↔ c ∈ betaY U))
    (hcapHi : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      ((span χ.D : ℤ) * χ.period + c ∈ betaX H ↔ c ∈ betaX U) ∧
        ((span χ.D : ℤ) * χ.period + c ∈ betaY H ↔ c ∈ (betaY U).erase (t.val : ℤ)))
    (hprivate : ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) → (w : ℤ) < k % χ.period →
      Xw H k = Xw H (k % χ.period) ∧ Yw H k = Yw H (k % χ.period))
    (G Go : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (B : PowerSeries K) (hB : PowerSeries.constantCoeff B = 1)
    (F₁ F₂ Z₁ Z₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (c₁ c₂ cU : K) (hn₁ : c₁ ≠ 0) (hn₂ : c₂ ≠ 0) (hnU : cU ≠ 0)
    (hgap₁ : F₁ - Z₁ = c₁ • coframeTensor w 1 B)
    (hgap₂ : F₂ - Z₂ = c₂ • coframeTensor w 1 B)
    (hgap : normalizedInverse G V.physicalInverse - normalizedInverse G Z.physicalInverse =
      cU • coframeTensor w 1 B)
    (href : F₁ + F₂ =
      normalizedInverse G V.physicalInverse + normalizedInverse Go Vo.physicalInverse)
    (a ao : ℤ → Bool)
    (hnd : ∀ j : ℤ, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = true ∨ ordinarySourceLiveBit (rotate χ.D) j = true)
    (hcount : ∀ j : ℤ, 0 < j → j < span χ.D →
      bitCount (a j) + bitCount (ao j) =
        bitCount (ordinarySourceLiveBit χ.D j) + bitCount (ordinarySourceLiveBit (rotate χ.D) j))
    (hlive : ∀ j : ℤ, 0 < j → j < span χ.D → a j = true →
      (L j).rows = V.rows ∧ (L j).cols = V.cols)
    (hliveOpp : ∀ j : ℤ, 0 < j → j < span χ.D → ao j = true →
      normalizedInverse Go (Lo j).physicalInverse = normalizedInverse Go Vo.physicalInverse)
    (hpair : ∀ j : ℤ, 0 < j → j < span χ.D →
      ((if ordinarySourceLiveBit χ.D j then F₁ else Z₁) +
        (if ordinarySourceLiveBit (rotate χ.D) j then F₂ else Z₂)) =
        normalizedInverse G (L j).physicalInverse + normalizedInverse Go (Lo j).physicalInverse) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = χ.period ∧
      ψ.ω.W = U ∧ ψ.ω.case = .a ∧ ψ.ω.HasPhases (s.val : ℤ) (t.val : ℤ) ∧
      span ψ.D = span χ.D ∧ ψ.D.card = span ψ.D ∧ ψ.D.card < H.card ∧ ψ.ω.E.card < H.card ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hproper : χ.IsProperLegal := hχ.1
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hproper.1 hproper.2.1
  have hp : (w : ℤ) < χ.period := by
    have hlegal := hproper.2.2.2
    have hlt := hlegal.2.2.1.2
    change (χ.ω.width : ℤ) < χ.period at hlt
    rwa [hwχ] at hlt
  have hspanF : (span F : ℤ) = (span χ.D : ℤ) * χ.period + w := by
    obtain ⟨v, hv⟩ := hχ.2.1
    rw [hv, span_translate]
    change (span (χ.ω.compose χ.D) : ℤ) = (span χ.D : ℤ) * χ.ω.period + w
    rw [span_compose_Z hproper.2.2.2 hproper.1]
    change (span χ.D : ℤ) * χ.ω.period + (χ.ω.width : ℤ) = _
    rw [hwχ]
  have hp₀ : 0 < χ.period := by omega
  have hspan : (span H : ℤ) = (span χ.D : ℤ) * χ.period + w := by
    rw [← span_eq_of_cellSchur_eq (isConnectedSkew_of_isSourceMinimal hχ) hH hwhole]
    exact hspanF
  have hN : 0 ≤ (span χ.D : ℤ) * χ.period := mul_nonneg (by omega) hp₀.le
  have hflags j hj hj' := ordinary_asymmetric_free_head_flags V Z (L j) Vo (Lo j)
    s t hZr hZc G Go B hB F₁ F₂ Z₁ Z₂ c₁ c₂ cU hn₁ hn₂ hnU hgap₁ hgap₂ hgap href
    (ordinarySourceLiveBit χ.D j) (ordinarySourceLiveBit (rotate χ.D) j) (a j) (ao j)
    (hnd j hj hj') (hcount j hj hj') (hlive j hj hj') (hliveOpp j hj hj') (hpair j hj hj')
  have hheads := ordinary_free_head_words hH hU hp₀ hUwidth hspan V L s t hs ht hV hL hflags
  obtain ⟨hlow, hhigh⟩ := ordinary_live_words_of_flag_deletions hH hU hN hspan
    (by exact_mod_cast hUwidth) ((hV s).1.mp hs) ((hV t).2.mp ht) hcapLo hcapHi
  have hwords := ordinary_live_pinned_words_of_heads (by omega : 1 ≤ span χ.D) hp
    (by omega : (0 : ℤ) < w) hspan hlow hhigh hheads hprivate
  obtain ⟨ψ, hψ, hψH, hpψ, hW, hcase, hph, -, houter, hR, hDcard, hEcard⟩ :=
    ordinary_live_pinned_chart hH hU hM (by omega) hp (by exact_mod_cast hUwidth) hspan
      (by omega : (0 : ℤ) < s.val) (by have := s.isLt; omega) (by omega) (by omega)
      hmin hstart hpa hpb hlow hhigh hpins hwords
  exact ⟨ψ, hψ, hψH, hpψ, hW, hcase, hph, houter, hR, hDcard, hEcard,
    prescribed_fiber_of_chart hJ hχ hwhole hn hH hψ hψH⟩

end ActualChart

end SkewRestorationBash
