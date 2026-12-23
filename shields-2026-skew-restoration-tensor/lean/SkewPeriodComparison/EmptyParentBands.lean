-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptyParentBands.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptyParentBands.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptyParentBands.lean (dependency closure of the cell admission)
import SkewPeriodComparison.SquareCapRoot
import SkewPeriodComparison.ExactHighIdentity
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Literal end bands for an empty-candidate comparison

The two aligned finite caps meet in the erosion of the mark. Equality with their
union forces literal saturation of each marked band: any additional cell on an
occupied diagonal creates an additional southeast pair.

After a normalized ribbon landing, exact parent corner transport and the
normalized row-probe comparison force the cap degrees to balance. The proof
uses the aligned cap union/intersection, not a classification of the fringes.
-/

namespace SkewPeriodComparison.EmptyParentBands

open Finset CornerGluing CornerGluing.MarkedInner MvPolynomial

private abbrev shiftedUpperCap (ω : MarkedInner) : Diagram :=
  translate (-ω.v) ω.upperCap

private theorem eroded_pair_of_diagonal_extension {D W : Diagram} (hD : IsSkew D)
    (hW : IsConnectedSkew W) (hWD : W ⊆ D) {x : ℤ × ℤ} (hx : x ∈ D)
    (hxW : x ∉ W) (hk : content x ∈ contents W) :
    ∃ y ∈ diagramInterior D, content y = content x ∧ y ∉ diagramInterior W := by
  let k := content x
  have hshape := isConnectedSkew_iff_diagonal.mp hW
  obtain ⟨i, j⟩ := x
  have hijk : j = i + k := by simp only [k, content]; omega
  have hrow : i < diagLo W k ∨ diagHi W k < i := by
    by_contra hn
    apply hxW
    rw [hijk]
    exact hshape.mem_iff.mpr ⟨hk, by omega, by omega⟩
  rcases hrow with hlo | hhi
  · let l := diagLo W k
    have hL : (l, l + k) ∈ W := diagLo_mem hk
    let y : ℤ × ℤ := (l - 1, l - 1 + k)
    have hy : y ∈ D := hD _ hx _ (hWD hL) (by dsimp [l] at hlo ⊢; omega)
      (by dsimp [l] at hlo ⊢; omega) _ (Finset.mem_Icc.mpr (by dsimp [l, y] at hlo ⊢; omega))
      _ (Finset.mem_Icc.mpr (by dsimp [l, y] at hlo ⊢; omega))
    have hy' : y + eCell = (l, l + k) := by ext <;> simp [y, eCell]; ring
    refine ⟨y, mem_filter.mpr ⟨hy, hy' ▸ hWD hL⟩, ?_, ?_⟩
    · exact content_mk_add _ _
    · intro hh
      have hmem := (mem_filter.mp hh).1
      have hh' := (hshape.mem_iff (k := k) (i := l - 1)).mp hmem
      dsimp [l] at hh'
      omega
  · let l := diagHi W k
    have hL : (l, l + k) ∈ W := diagHi_mem hk
    let y : ℤ × ℤ := (l, l + k)
    have hy : y + eCell ∈ D := hD _ (hWD hL) _ hx (by dsimp [l] at hhi ⊢; omega)
      (by dsimp [l] at hhi ⊢; omega) _ (Finset.mem_Icc.mpr (by dsimp [l, y, eCell] at hhi ⊢; omega))
      _ (Finset.mem_Icc.mpr (by dsimp [l, y, eCell] at hhi ⊢; omega))
    refine ⟨y, mem_filter.mpr ⟨hWD hL, hy⟩, ?_, ?_⟩
    · exact content_mk_add _ _
    · intro hh
      have hmem := (mem_filter.mp hh).2
      have hy' : y + eCell = (l + 1, l + 1 + k) := by ext <;> simp [y, eCell]; ring
      rw [hy'] at hmem
      have hh' := hshape.mem_iff.mp hmem
      dsimp [l] at hh'
      omega

/-- Erosion cannot hide an additional cell on any diagonal of a connected
saturated band. The only content hypothesis is that the band and the mark
occupy the same diagonals. -/
theorem band_eq_of_erosion {D W : Diagram} (hD : IsSkew D) (hW : IsConnectedSkew W)
    (hWD : W ⊆ D) (p : ℤ → Prop) [DecidablePred p]
    (hIn : ∀ x ∈ W, p (content x)) (hOut : ∀ k, p k → k ∈ contents W)
    (hErosion : (diagramInterior D).filter (fun x => p (content x)) = diagramInterior W) :
    D.filter (fun x => p (content x)) = W := by
  ext x
  rw [mem_filter]
  refine ⟨?_, fun hx => ⟨hWD hx, hIn x hx⟩⟩
  rintro ⟨hx, hp⟩
  by_contra hn
  obtain ⟨y, hy, hcx, hyW⟩ := eroded_pair_of_diagonal_extension hD hW hWD hx hn (hOut _ hp)
  apply hyW
  rw [← hErosion]
  exact mem_filter.mpr ⟨hy, hcx.symm ▸ hp⟩

/-- A point is in both aligned finite caps exactly when its southeast pair
is in both original copies, i.e. in the erosion of the actual mark. -/
theorem aligned_caps_inter {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty) :
    ω.lowerCap ∩ shiftedUpperCap ω = diagramInterior ω.W := by
  have hn := h.isNonemptyMark hW
  have hWin := h.window_intersection hW
  have hv : content ω.v = ω.period := rfl
  ext x
  constructor
  · intro hx
    obtain ⟨hl, hu⟩ := mem_inter.mp hx
    change x ∈ translate (-ω.v) ω.upperCap at hu
    rw [mem_translate, sub_neg_eq_add] at hu
    have hl' := mem_filter.mp (mem_filter.mp hl).1
    have hu' := mem_filter.mp (mem_filter.mp hu).1
    rw [← hWin]
    apply mem_filter.mpr
    constructor
    · exact mem_inter.mpr ⟨hl'.1, mem_translate.mpr (by rw [sub_neg_eq_add]; exact hu'.1)⟩
    · apply mem_inter.mpr
      refine ⟨hl'.2, mem_translate.mpr ?_⟩
      rw [sub_neg_eq_add, add_right_comm]
      exact hu'.2
  · intro hx
    have hx' := mem_filter.mp hx
    have hc := hn.content_W h.1.1 hx'.1
    have hxl : x ∈ ω.E := hn.2.2.1 hx'.1
    have hel : x + eCell ∈ ω.E := hn.2.2.1 hx'.2
    have hxu : x + ω.v ∈ ω.E := hn.2.2.2.1 (mem_upper.mpr (by simpa using hx'.1))
    have heu : x + ω.v + eCell ∈ ω.E := by
      apply hn.2.2.2.1
      rw [add_right_comm x ω.v eCell]
      exact mem_upper.mpr (by simpa using hx'.2)
    apply mem_inter.mpr
    constructor
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxl, hel⟩, by omega⟩
    · change x ∈ translate (-ω.v) ω.upperCap
      rw [mem_translate, sub_neg_eq_add]
      apply mem_filter.mpr
      rw [content_add, hv]
      exact ⟨mem_filter.mpr ⟨hxu, heu⟩, by omega⟩

/-- The exact fringe identity in `prop:empty-parent-entry` is just the
cardinality identity for the union and intersection of the aligned caps. -/
theorem cap_card_identity {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty) :
    ω.hatMarkWindow.card + (diagramInterior ω.W).card = ω.lowerCap.card + ω.upperCap.card := by
  have hc := Finset.card_union_add_card_inter ω.lowerCap (shiftedUpperCap ω)
  rw [← h.hatMarkWindow_eq_caps hW, aligned_caps_inter h hW] at hc
  have he : (shiftedUpperCap ω).card = ω.upperCap.card := by
    unfold shiftedUpperCap CornerGluing.translate
    exact Finset.card_image_of_injective _ (add_left_injective _)
  rwa [he] at hc

private theorem weighted_cell {D : Diagram} (hs : IsSkew D) :
    (cellSchur D hs).IsWeightedHomogeneous GluingCore.degWeight D.card := by
  rw [cellSchur_eq_gluing]
  exact GluingCore.isWeightedHomogeneous_cellSchur hs

private theorem theta_weight {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty) :
    (ω.normalTheta h).IsWeightedHomogeneous GluingCore.degWeight
      (ω.lowerCap.card + ω.upperCap.card) := by
  simp only [normalTheta, dite_eq_left hW, capTheta]
  exact (weighted_cell (h.isSkew_lowerCap hW)).mul (weighted_cell (h.isSkew_upperCap hW))

private theorem hat_weight {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty) :
    (ω.normalB h).IsWeightedHomogeneous GluingCore.degWeight ω.hatMarkWindow.card := by
  simp only [normalB, dite_eq_left hW, hatMarkB]
  exact weighted_cell (h.isSkew_hatMarkWindow hW)

/-- If there is no fringe in the cap degrees, each finite cap is the
complete erosion of its corresponding literal mark, not merely Schur equal. -/
theorem caps_eq_of_card_balance {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty)
    (hdeg : ω.lowerCap.card + ω.upperCap.card = 2 * ω.hatMarkWindow.card) :
    ω.lowerCap = diagramInterior ω.W ∧ ω.upperCap = diagramInterior ω.upper := by
  have hX : ω.lowerCap ⊆ ω.hatMarkWindow := by
    rw [h.hatMarkWindow_eq_caps hW]
    exact subset_union_left
  have hY : shiftedUpperCap ω ⊆ ω.hatMarkWindow := by
    rw [h.hatMarkWindow_eq_caps hW]
    exact subset_union_right
  have hI : diagramInterior ω.W ⊆ ω.lowerCap ∧ diagramInterior ω.W ⊆ shiftedUpperCap ω := by
    rw [← aligned_caps_inter h hW]
    exact ⟨inter_subset_left, inter_subset_right⟩
  have hcard := cap_card_identity h hW
  have hex : (diagramInterior ω.W).card = ω.hatMarkWindow.card := by omega
  have hXeq := Finset.eq_of_subset_of_card_le hI.1 (by rw [hex]; exact Finset.card_le_card hX)
  have hYeq := Finset.eq_of_subset_of_card_le hI.2 (by rw [hex]; exact Finset.card_le_card hY)
  refine ⟨hXeq.symm, ?_⟩
  have he := congrArg (CornerGluing.translate ω.v) hYeq
  rw [shiftedUpperCap, CornerGluing.translate_translate, add_neg_cancel,
    CornerGluing.translate_zero, ← interior_translate] at he
  exact he.symm

/-- The two literal band equalities needed by `nested_source_frames` follow
from vanishing fringe degree, without a supplied landing or a recognition
claim. Every occupied mark diagonal is used in the erosion argument. -/
theorem source_end_bands_of_card_balance {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty)
    (hdeg : ω.lowerCap.card + ω.upperCap.card = 2 * ω.hatMarkWindow.card) :
    (ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W) ∧
    (ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper) := by
  obtain ⟨hX, hY⟩ := caps_eq_of_card_balance h hW hdeg
  have hn := h.isNonemptyMark hW
  have hu : IsConnectedSkew ω.upper := isConnectedSkew_translate ω.v hn.2.1
  constructor
  · exact band_eq_of_erosion h.1.1.1 hn.2.1 hn.2.2.1
      (fun k => minContent ω.E ≤ k ∧ k < minContent ω.E + ω.width)
      (fun x hx => by have := hn.content_W h.1.1 hx; omega)
      (fun k hk => by
        obtain ⟨x, hx, hcx⟩ := hn.exists_cell_W h.1.1 hk.1 (by omega)
        exact hcx ▸ content_mem_contents hx) (by
        rw [← hX]
        ext x
        simp only [lowerCap, mem_filter]
        have hh : x ∈ diagramInterior ω.E → minContent ω.E ≤ content x :=
          fun h' => (interior_content_strict h.1.1 h').1.le
        tauto)
  · exact band_eq_of_erosion h.1.1.1 hu hn.2.2.2.1
      (fun k => minContent ω.E + ω.period ≤ k ∧ k < minContent ω.E + ω.period + ω.width)
      (fun x hx => by have := hn.content_upper h.1.1 hx; omega)
      (fun k hk => by
        obtain ⟨x, hx, hcx⟩ := hn.exists_cell_W h.1.1 (d := k - ω.period) (by omega) (by omega)
        have hx' : x + ω.v ∈ ω.upper := mem_upper.mpr (by simpa using hx)
        have he := content_mem_contents hx'
        rw [content_add, hcx, show content ω.v = ω.period from rfl] at he
        simpa using he) (by
        rw [← hY]
        ext x
        simp only [upperCap, mem_filter]
        have hh : x ∈ diagramInterior ω.E → content x < minContent ω.E + ω.period + ω.width := by
          intro h'
          have he := (interior_content_strict h.1.1 h').2
          rw [hn.maxContent_E h.1.1] at he
          omega
        constructor
        · exact fun he => ⟨he.1, by have := he.2.1; omega⟩
        · exact fun he => ⟨he.1, by have := he.2; omega, hh he.1⟩)

/-- A square cap in the normalized comparison has both source end bands
literally complete. Schur equality of the two individual caps is not assumed. -/
theorem source_end_bands_of_square {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty)
    (hSquare : ω.normalTheta h = (ω.normalB h) ^ 2) :
    (ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W) ∧
    (ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper) := by
  apply source_end_bands_of_card_balance h hW
  have he := hat_weight h hW |>.pow 2
  rw [← hSquare] at he
  simpa only [two_nsmul, two_mul] using
    (IsWeightedHomogeneous.inj_right h.normal_factors_ne_zero.2.2.2 (theta_weight h hW) he)

section Multiplier

open SquareCapRoot SkewCornerDescent.Matrix

private abbrev weight := GluingCore.degWeight

noncomputable local instance : Algebra ℚ (FractionRing Lambda) :=
  OreLocalization.instAlgebra

private noncomputable abbrev toFraction : Lambda →ₐ[ℚ] FractionRing Lambda :=
  (algebraMap Lambda (FractionRing Lambda)).toRatAlgHom

/-- Project at a nonzero denominator component after clearing the exact
normalized comparison with a homogeneous, possibly nonconstant multiplier. -/
theorem raw_fraction_of_multiplier_cross (β : ℕ+ → Lambda) (K S A B F G : Lambda)
    {c e J s a b : ℕ} (hec : e < c) (hK₀ : K ≠ 0) (hG : G ≠ 0)
    (hβ : ∀ j, (β j).IsWeightedHomogeneous weight (c * (j : ℕ)))
    (hK : K.IsWeightedHomogeneous weight e) (hS : S.IsWeightedHomogeneous weight s)
    (hA : A.IsWeightedHomogeneous weight a) (hB : B.IsWeightedHomogeneous weight b)
    (hw : s + a = c * J + b)
    (hCross : normalizedRowEval β K G * toFraction (S * A) =
      toFraction (K ^ J * B) * normalizedRowEval β K F) :
    ∃ F' G' : Lambda, G' ≠ 0 ∧
      MvPolynomial.aeval β G' * (S * A) = MvPolynomial.aeval β F' * B := by
  classical
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hG
  let n := Finsupp.weight weight d
  let M := J + G.support.sup (Finsupp.weight weight) + F.support.sup (Finsupp.weight weight)
  have hMG (f : ℕ+ →₀ ℕ) (hf : f ∈ G.support) :
      Finsupp.weight weight f ≤ M :=
    (Finset.le_sup (f := Finsupp.weight weight) hf).trans (by dsimp [M]; omega)
  have hMF (f : ℕ+ →₀ ℕ) (hf : f ∈ F.support) :
      Finsupp.weight weight f ≤ M :=
    (Finset.le_sup (f := Finsupp.weight weight) hf).trans (by dsimp [M]; omega)
  have hnM : J + n ≤ M := by
    have hn : n ≤ G.support.sup (Finsupp.weight weight) :=
      Finset.le_sup (f := Finsupp.weight weight) (mem_support_iff.mpr hd)
    dsimp [M]
    omega
  have hClear : clearedNumerator β K G M * (S * A) =
      clearedNumerator β K F M * (K ^ J * B) := by
    apply IsFractionRing.injective Lambda (FractionRing Lambda)
    change toFraction _ = toFraction _
    rw [map_mul toFraction (clearedNumerator β K G M) (S * A),
      map_mul toFraction (clearedNumerator β K F M) (K ^ J * B),
      clearedNumerator_map β K G hK₀ M hMG, clearedNumerator_map β K F hK₀ M hMF]
    change (toFraction K ^ M * normalizedRowEval β K G) * toFraction (S * A) =
      (toFraction K ^ M * normalizedRowEval β K F) * toFraction (K ^ J * B)
    rw [mul_assoc _ (normalizedRowEval β K G), hCross]
    ac_rfl
  have hkJ : (K ^ J).IsWeightedHomogeneous weight (e * J) := by
    rw [Nat.mul_comm e J]
    exact hK.pow J
  have hL :
      weightedHomogeneousComponent weight (e * M + (c - e) * n + (s + a))
          (clearedNumerator β K G M * (S * A)) =
        K ^ (M - n) * MvPolynomial.aeval β (weightedHomogeneousComponent weight n G) * (S * A) :=
    cleared_numerator_weight β hec hβ K (S * A) G hK (hS.mul hA) hMG
  have hR :
      weightedHomogeneousComponent weight (e * M + (c - e) * (J + n) + (e * J + b))
          (clearedNumerator β K F M * (K ^ J * B)) =
        K ^ (M - (J + n)) * MvPolynomial.aeval β
          (weightedHomogeneousComponent weight (J + n) F) * (K ^ J * B) :=
    cleared_numerator_weight β hec hβ K (K ^ J * B) F hK (hkJ.mul hB) hMF
  have hdg : e * M + (c - e) * n + (s + a) = e * M + (c - e) * (J + n) + (e * J + b) := by
    rw [hw]
    have he : c = (c - e) + e := (Nat.sub_add_cancel hec.le).symm
    conv_lhs => rhs; lhs; lhs; rw [he]
    ring
  have hh := congrArg (weightedHomogeneousComponent weight (e * M + (c - e) * n + (s + a))) hClear
  rw [hL, hdg, hR] at hh
  let F' := weightedHomogeneousComponent weight (J + n) F
  let G' := weightedHomogeneousComponent weight n G
  have hG' : G' ≠ 0 := by
    intro hz
    have he := congrArg (fun P : Lambda => P.coeff d) hz
    change G'.coeff d = (0 : Lambda).coeff d at he
    have hzero : (0 : Lambda).coeff d = 0 := rfl
    exact hd (by simpa only [G', coeff_weightedHomogeneousComponent, n, ite_true, hzero] using he)
  refine ⟨F', G', hG', ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (M - n) hK₀)
  have he : K ^ (M - (J + n)) * K ^ J = K ^ (M - n) := by
    rw [← pow_add, show M - (J + n) + J = M - n by omega]
  calc
    _ = K ^ (M - n) * MvPolynomial.aeval β G' * (S * A) := by ring
    _ = K ^ (M - (J + n)) * MvPolynomial.aeval β F' * (K ^ J * B) := hh
    _ = (K ^ (M - (J + n)) * K ^ J) * (MvPolynomial.aeval β F' * B) := by ring
    _ = _ := by rw [he]

/-- If a raw comparison is specialized at a left inverse which keeps the
low numerator nonzero scalar, the low numerator already divides the actual
source polynomial times the original low denominator. -/
theorem low_numerator_dvd_of_cross (Φ ε : Lambda →ₐ[ℚ] Lambda)
    (hε : ε.comp Φ = AlgHom.id ℚ Lambda) (S A B F G : Lambda) (hG : G ≠ 0)
    (r : ℚ) (hr : r ≠ 0) (hB : ε B = C r)
    (hCross : Φ G * (S * A) = Φ F * B) : B ∣ S * A := by
  have hε' (P : Lambda) : ε (Φ P) = P := DFunLike.congr_fun hε P
  have hG₀ : Φ G ≠ 0 := fun hz => hG (by rw [← hε' G, hz, map_zero])
  have h := congrArg (fun P : Lambda => Φ (ε P)) hCross
  simp only [map_mul, hε', hB, algHom_C] at h
  change Φ G * (Φ (ε S) * Φ (ε A)) = Φ F * C r at h
  have he : (S * A) * C r = (Φ (ε S) * Φ (ε A)) * B := by
    apply mul_left_cancel₀ hG₀
    calc
      _ = (Φ G * (S * A)) * C r := by ring
      _ = (Φ F * B) * C r := by rw [hCross]
      _ = (Φ F * C r) * B := by ring
      _ = _ := by rw [← h]; ring
  refine ⟨C r⁻¹ * (Φ (ε S) * Φ (ε A)), ?_⟩
  calc
    _ = (S * A) * C r * C r⁻¹ := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, mul_one]
    _ = _ := by rw [he]; ring

private theorem weight_le_of_dvd {A B : Lambda} {a b : ℕ} (hA₀ : A ≠ 0)
    (hA : A.IsWeightedHomogeneous weight a) (hB : B.IsWeightedHomogeneous weight b)
    (hd : B ∣ A) : b ≤ a := by
  obtain ⟨P, rfl⟩ := hd
  have hP₀ : P ≠ 0 := fun he => hA₀ (by rw [he, mul_zero])
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hP₀
  let k := Finsupp.weight weight d
  have hP : weightedHomogeneousComponent weight k P ≠ 0 := by
    intro hz
    have he := congrArg (fun Q : Lambda => Q.coeff d) hz
    apply hd
    have hzero : (0 : Lambda).coeff d = 0 := rfl
    change (weightedHomogeneousComponent weight k P).coeff d = (0 : Lambda).coeff d at he
    simpa only [k, coeff_weightedHomogeneousComponent, ite_true, hzero] using he
  have hB₀ : B ≠ 0 := fun hz => hA₀ (by rw [hz, zero_mul])
  have hprod : weightedHomogeneousComponent weight (b + k) (B * P) =
      B * weightedHomogeneousComponent weight k P := by
    classical
    conv_lhs => rw [P.as_sum]
    rw [mul_sum, map_sum, weightedHomogeneousComponent_apply, mul_sum, sum_filter]
    refine sum_congr rfl fun j hj => ?_
    have hj' := hB.mul (isWeightedHomogeneous_monomial weight j (P.coeff j) rfl)
    by_cases he : Finsupp.weight weight j = k
    · rw [ite_eq_left he]
      simpa only [he] using hj'.weightedHomogeneousComponent_same
    · rw [ite_eq_right he]
      exact IsWeightedHomogeneous.weightedHomogeneousComponent_ne (b + k) hj'
        (fun hz => he (Nat.add_left_cancel hz.symm))
  have hba : a = b + k := by
    by_contra hn
    have he := IsWeightedHomogeneous.weightedHomogeneousComponent_ne (b + k) hA (Ne.symm hn)
    rw [hprod] at he
    exact mul_ne_zero hB₀ hP he
  omega

private theorem specializes_supported {ε : Lambda →ₐ[ℚ] Lambda} {seed : ℕ+ → ℚ}
    {T : Set ℕ+} (hε : ∀ i ∈ T, ε (X i) = C (seed i)) {P : Lambda}
    (hP : P ∈ supported ℚ T) : ε P = C (MvPolynomial.eval seed P) := by
  let κ := (Algebra.ofId ℚ Lambda).comp (MvPolynomial.aeval seed)
  change ε P = κ P
  have hle : supported ℚ T ≤ AlgHom.equalizer ε κ := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    change ε (X i) = κ (X i)
    rw [show κ (X i) = C (seed i) by
      simp only [κ, AlgHom.comp_apply, MvPolynomial.aeval_X, Algebra.ofId_apply]
      rfl]
    exact hε i hi
  exact hle hP

/-- Specialize the actual rational empty-row coordinates while keeping a
chosen nonzero polynomial of generators below the period nonzero. -/
theorem actual_specialization_low {n : ℕ} (U : Profile n) (B : Lambda)
    (hB₀ : B ≠ 0) (hB : polynomialSpan B < span U.cells) :
    let η := emptyMarkH U.cells
    let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
    ∃ (ε : Lambda →ₐ[ℚ] Lambda) (r : ℚ), r ≠ 0 ∧ ε B = C r ∧
      ε.comp (aeval (η.rowSchur hη)) = AlgHom.id ℚ Lambda := by
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let p : ℕ+ → ℕ+ := fun j => U.topVar * j
  have hp : Function.Injective p := by
    intro i j hij
    apply PNat.coe_injective
    have he := congrArg PNat.val hij
    simp only [p, PNat.mul_coe] at he
    exact mul_left_cancel₀ U.topVar.pos.ne' he
  have hK₀ := cellSchur_ne_zero (diagramInterior U.cells) U.isSkew_cells.interior
  have hK : K ∈ supported ℚ {i : ℕ+ | i < U.topVar} := by
    unfold K
    rw [← map_integralCellSchur]
    exact mem_supported.mpr fun _ hi =>
      (mem_supported.mp U.integralInterior_mem_below) (vars_map _ _ hi)
  have hBelow : {i : ℕ+ | i < U.topVar} ⊆ (Set.range p)ᶜ := by
    intro i hi
    rintro ⟨j, rfl⟩
    have hi' : (p j : ℕ) < U.topVar.val := hi
    rw [show (p j : ℕ) = U.topVar.val * j.val from PNat.mul_coe _ _] at hi'
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ j.pos)) hi'
  have hB' : B ∈ supported ℚ {i : ℕ+ | i < U.topVar} := by
    apply mem_supported.mpr
    intro i hi
    have hl := Finset.le_sup (f := fun j : ℕ+ => (j : ℕ)) hi
    rw [U.span_cells_eq_topVar] at hB
    exact (show (i : ℕ) ≤ polynomialSpan B from hl).trans_lt hB
  obtain ⟨seed, hseed⟩ : ∃ seed : ℕ+ → ℚ, MvPolynomial.eval seed (K * B) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact (mul_ne_zero hK₀ hB₀) (MvPolynomial.funext fun x => by rw [hn x, map_zero])
  rw [map_mul] at hseed
  have haff (j : ℕ+) : ∃ s : ℕ, ∃ R ∈ supported ℚ {i : ℕ+ | i < p j},
      η.rowSchur hη j = ((-1 : Lambda) ^ s * K ^ (j : ℕ)) * X (p j) + R :=
    actual_empty_row_affine U j
  choose s R hR hΦ using haff
  let a : ℕ+ → Lambda := fun j => (-1) ^ s j * K ^ (j : ℕ)
  have ha (j : ℕ+) : a j ∈ supported ℚ ((Set.range p)ᶜ) :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
      (Subalgebra.pow_mem _ (supported_mono hBelow hK) _)
  have ha₀ (j : ℕ+) : MvPolynomial.eval seed (a j) ≠ 0 := by
    simp only [a, map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (left_ne_zero_of_mul hseed))
  obtain ⟨ε, hε, hseed'⟩ := triangular_specialization_with_seed p hp a R seed ha ha₀ hR
  refine ⟨ε, MvPolynomial.eval seed B, right_ne_zero_of_mul hseed,
    specializes_supported hseed' (supported_mono hBelow hB'), ?_⟩
  change ε.comp (aeval (η.rowSchur hη)) = _
  rw [funext hΦ]
  exact hε

private theorem low_dvd_denominator {S A B : Lambda} (hS : Irreducible S)
    (hB : B ≠ 0) (hspan : polynomialSpan B < polynomialSpan S) (hd : B ∣ S * A) :
    B ∣ A := by
  apply UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors hB _ hd
  intro p hpB hpS hprime
  have hassoc : Associated S p := (hprime.irreducible.associated_of_dvd hS hpS).symm
  exact (not_le_of_gt hspan) (polynomialSpan_le_of_dvd hB (hassoc.dvd.trans hpB))

private theorem probe_weight_balance (A B K corner : Lambda)
    {s a b e q J : ℕ} (hA₀ : A ≠ 0) (hCorner₀ : corner ≠ 0)
    (hA : A.IsWeightedHomogeneous weight a) (hB : B.IsWeightedHomogeneous weight b)
    (hK : K.IsWeightedHomogeneous weight e)
    (hCorner : corner.IsWeightedHomogeneous weight (s - q * J))
    (hle : q * J ≤ s) (hEq : corner * A = K ^ J * B) :
    s + a = (q + e) * J + b := by
  have hL := hCorner.mul hA
  have hR := (hK.pow J).mul hB
  rw [← hEq] at hR
  have he := IsWeightedHomogeneous.inj_right (mul_ne_zero hCorner₀ hA₀) hL hR
  have he' : s - q * J + a = J * e + b := he
  calc
    s + a = q * J + (s - q * J + a) := by omega
    _ = (q + e) * J + b := by rw [he']; ring

/-- The actual empty row image has weight equal to its period times the row length. -/
theorem empty_row_weight {n : ℕ} (U : Profile n) (j : ℕ+) :
    let η := emptyMarkH U.cells
    let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
    (η.rowSchur hη j).IsWeightedHomogeneous weight (U.cells.card * (j : ℕ)) := by
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  let T := η.compose (horizontalRow j)
  have hT := hη.isConnectedSkew_compose_horizontalRow_all j.pos
  have hEmpty : η.IsLegalEmpty := ⟨hη, rfl⟩
  have hspan := span_compose (isConnectedSkew_horizontalRow j.pos) hη
  have hzero : ((emptyMarkH U.cells).width : ℤ) = 0 := hEmpty.width_zero
  rw [span_horizontalRow, ← hEmpty.span_eq, hzero, add_zero] at hspan
  change (span T : ℤ) = (j : ℕ) * (span U.cells : ℤ) at hspan
  have hspan' : span T = (j : ℕ) * span U.cells := by exact_mod_cast hspan
  have hc := SkewPeriodComparison.finite_caps_row hη j.pos
  have hc' : cellSchur (diagramInterior T) hT.1.interior =
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ (j : ℕ) := by
    have hE : (emptyMarkH U.cells).E = U.cells := rfl
    have hNone : ¬(emptyMarkH U.cells).W.Nonempty := Finset.not_nonempty_empty
    simpa only [T, normalTheta, normalB, normalC, hNone, hE,
      dite_false, one_pow, one_mul, mul_one] using hc
  have hd := (weighted_cell U.isSkew_cells.interior).pow (j : ℕ)
  rw [← hc'] at hd
  have hD := IsWeightedHomogeneous.inj_right (cellSchur_ne_zero _ _)
    (weighted_cell hT.1.interior) hd
  have hInt : (diagramInterior T).card = j.val * (diagramInterior U.cells).card := hD
  have hcard := card_eq_span_add_interior hT.1
  change T.card = _ at hcard
  rw [hspan', hInt, ← Nat.mul_add, ← card_eq_span_add_interior U.isSkew_cells, Nat.mul_comm] at hcard
  change (cellSchur T hT.1).IsWeightedHomogeneous weight _
  rw [← hcard]
  exact weighted_cell hT.1

/-- A narrow homogeneous multiplier in an actual empty-candidate comparison
cannot have positive weight. The comparison is given as a cleared fraction;
the weights on the actual pivot polynomials are derived from their cell sets. -/
theorem empty_candidate_multiplier_no_positive_weight {n : ℕ} (U : Profile n)
    {D : Diagram} (hD : IsConnectedSkew D) {J a b : ℕ}
    (hspan : span D = span U.cells * J) (hLarge : span U.cells ≤ span D)
    (A B F G : Lambda) (hA₀ : A ≠ 0) (hB₀ : B ≠ 0) (hG₀ : G ≠ 0)
    (hA : A.IsWeightedHomogeneous weight a) (hB : B.IsWeightedHomogeneous weight b)
    (hBspan : polynomialSpan B < span U.cells)
    (hCorner : cellSchur (diagramInterior D) hD.1.interior * A =
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ J * B)
    (hCross : let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      normalizedRowEval β K G * toFraction (cellSchur D hD.1) =
        toFraction (cellSchur (diagramInterior D) hD.1.interior) * normalizedRowEval β K F) :
    b ≤ a := by
  let η := emptyMarkH U.cells
  let β := η.rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let H := cellSchur (diagramInterior D) hD.1.interior
  let S := cellSchur D hD.1
  let e := (diagramInterior U.cells).card
  let q := span U.cells
  have hq : 0 < q := Finset.card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
  have hc : U.cells.card = q + e := card_eq_span_add_interior U.isSkew_cells
  have hDcard := card_eq_span_add_interior hD.1
  have hH : H.IsWeightedHomogeneous weight (D.card - q * J) := by
    have he : D.card - q * J = (diagramInterior D).card := by
      rw [hDcard, hspan]
      exact Nat.add_sub_cancel_left _ _
    rw [he]
    exact weighted_cell hD.1.interior
  have hle : q * J ≤ D.card := by
    change span U.cells * J ≤ D.card
    rw [← hspan, hDcard]
    omega
  have hw := probe_weight_balance A B K H hA₀ (cellSchur_ne_zero _ _) hA hB
    (weighted_cell U.isSkew_cells.interior) hH hle hCorner
  rw [← hc] at hw
  have hG : normalizedRowEval β K G * toFraction (S * A) =
      toFraction (K ^ J * B) * normalizedRowEval β K F := by
    change normalizedRowEval β K G * toFraction S = toFraction H * normalizedRowEval β K F at hCross
    change H * A = K ^ J * B at hCorner
    rw [← hCorner, map_mul toFraction S A, map_mul toFraction H A, ← mul_assoc, hCross]
    ring
  obtain ⟨F', G', hn, he⟩ := raw_fraction_of_multiplier_cross β K S A B F G
    (by omega : e < U.cells.card) (cellSchur_ne_zero _ _) hG₀ (empty_row_weight U)
    (weighted_cell U.isSkew_cells.interior) (weighted_cell hD.1) hA hB hw hG
  obtain ⟨ε, r, hr, hεB, hε⟩ := actual_specialization_low U B hB₀ hBspan
  have hd := low_numerator_dvd_of_cross (aeval β) ε hε S A B F' G' hn r hr hεB he
  apply weight_le_of_dvd hA₀ hA hB
  exact low_dvd_denominator (irreducible_cellSchur hD) hB₀
    (by rw [show polynomialSpan S = span D from polynomialSpan_cellSchur hD]; exact hBspan.trans_le hLarge) hd

private theorem fringe_eq_zero (b k t v e x y : ℕ) (ht : 0 < t)
    (htk : 2 * t ≤ b * k)
    (hFringe : x ≤ 2 * y) (hBalance : (b * k - t) * x = (b * k - 2 * t) * y + (v * k) * e)
    (hObstruction : v * e + b * y ≤ b * x) : x = 2 * y := by
  have ht' : t ≤ b * k := by omega
  have he := congrArg (fun n : ℕ => (n : ℤ)) hBalance
  push_cast [Nat.cast_sub ht', Nat.cast_sub htk] at he
  have h : (k : ℤ) * ((v : ℤ) * e + b * y - b * x) = (t : ℤ) * (2 * y - x) := by
    linear_combination -he
  have hleft : (k : ℤ) * ((v : ℤ) * e + b * y - b * x) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply sub_nonpos.mpr
    exact_mod_cast hObstruction
  have hright : 0 ≤ (2 : ℤ) * y - x := by
    have h' : (x : ℤ) ≤ (2 : ℤ) * y := by exact_mod_cast hFringe
    omega
  have htz : (0 : ℤ) < t := by exact_mod_cast ht
  by_contra hn
  have hr : 0 < (2 : ℤ) * y - x := by
    have hne : (x : ℤ) ≠ (2 : ℤ) * y := by exact_mod_cast hn
    omega
  linarith [mul_pos htz hr]

private theorem cap_card_balance_of_probe {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) (hW : ω.W.Nonempty) {b k t v m J : ℕ}
    (ht : 0 < t) (htk : 2 * t ≤ b * k) (hJ : J + v = (b + 1) * m)
    (hJ₀ : 0 < J) (hw : ω.width < span U.cells) (F G : Lambda) (hG₀ : G ≠ 0)
    (hspan : span (ω.compose (horizontalRow (b + 1))) = span U.cells * J)
    (hInner : cellSchur (diagramInterior ω.E) hω.1.1.1.interior =
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ m)
    (hBalance : ω.normalTheta hω ^ (b * k - t) =
      ω.normalB hω ^ (b * k - 2 * t) *
        cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ (v * k))
    (hCross :
      let D := ω.compose (horizontalRow (b + 1))
      let hD := hω.isConnectedSkew_compose_horizontalRow_all (Nat.le_add_left 1 b)
      let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      normalizedRowEval β K G * toFraction (cellSchur D hD.1) =
        toFraction (cellSchur (diagramInterior D) hD.1.interior) * normalizedRowEval β K F) :
    ω.lowerCap.card + ω.upperCap.card = 2 * ω.hatMarkWindow.card := by
  let Θ := ω.normalTheta hω
  let B := ω.normalB hω
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let D := ω.compose (horizontalRow (b + 1))
  have hD := hω.isConnectedSkew_compose_horizontalRow_all (show 1 ≤ b + 1 by omega)
  let H := cellSchur (diagramInterior D) hD.1.interior
  let x := ω.lowerCap.card + ω.upperCap.card
  let y := ω.hatMarkWindow.card
  let e := (diagramInterior U.cells).card
  have hΘ := hω.normal_factors_ne_zero.2.2.2
  have hB := hω.normal_factors_ne_zero.2.1
  have hK : K ≠ 0 := cellSchur_ne_zero _ _
  have hΘw : Θ.IsWeightedHomogeneous weight x := theta_weight hω hW
  have hBw : B.IsWeightedHomogeneous weight y := hat_weight hω hW
  have hKw : K.IsWeightedHomogeneous weight e := weighted_cell U.isSkew_cells.interior
  have hBspan : polynomialSpan B < span U.cells :=
    (hω.normal_mark_spans.2 |> fun he =>
      (show polynomialSpan B ≤ ω.width by exact_mod_cast he)).trans_lt hw
  have hKspan : polynomialSpan K < span U.cells := by
    have he := (emptyMarkH_isLegal U.isConnectedSkew_cells).empty_cofactor_span_le
      (show (emptyMarkH U.cells).W = ∅ from rfl)
    have hp : (emptyMarkH U.cells).period = (span U.cells : ℤ) :=
      (IsLegalEmpty.span_eq ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩).symm
    change (polynomialSpan K : ℤ) ≤ max 0 ((emptyMarkH U.cells).period - 2) at he
    rw [hp] at he
    have hpos : 0 < span U.cells := Finset.card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
    have he' : (polynomialSpan K : ℤ) < (span U.cells : ℤ) := by omega
    exact_mod_cast he'
  have hBS : polynomialSpan (K ^ v * B ^ b) < span U.cells :=
    (polynomialSpan_mul_le _ _).trans_lt (max_lt
      ((polynomialSpan_pow_le K v).trans_lt hKspan)
      ((polynomialSpan_pow_le B b).trans_lt hBspan))
  have hCorner : H * Θ ^ b = K ^ J * (K ^ v * B ^ b) := by
    have hRow := SkewPeriodComparison.finite_caps_row hω (j := b + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hRow
    have hOne : Θ * ω.normalC hω = K ^ m :=
      hω.interiorSchur_single_normalization.symm.trans hInner
    change H = Θ * ω.normalC hω ^ (b + 1) * B ^ b at hRow
    calc
      _ = (Θ * ω.normalC hω) ^ (b + 1) * B ^ b := by rw [hRow, mul_pow, pow_succ Θ]; ring
      _ = K ^ ((b + 1) * m) * B ^ b := by rw [hOne, ← pow_mul, Nat.mul_comm m]
      _ = _ := by rw [← hJ, pow_add, mul_assoc]
  have hAw : (Θ ^ b).IsWeightedHomogeneous weight (b * x) := hΘw.pow b
  have hBBw : (K ^ v * B ^ b).IsWeightedHomogeneous weight (v * e + b * y) :=
    (hKw.pow v).mul (hBw.pow b)
  have hObstruction := empty_candidate_multiplier_no_positive_weight U hD hspan
    (hspan ▸ Nat.le_mul_of_pos_right _ hJ₀) (Θ ^ b) (K ^ v * B ^ b) F G
    (pow_ne_zero _ hΘ) (mul_ne_zero (pow_ne_zero _ hK) (pow_ne_zero _ hB)) hG₀
    hAw hBBw hBS hCorner hCross
  have hL : (Θ ^ (b * k - t)).IsWeightedHomogeneous weight ((b * k - t) * x) :=
    hΘw.pow _
  have hR : (B ^ (b * k - 2 * t) * K ^ (v * k)).IsWeightedHomogeneous weight
      ((b * k - 2 * t) * y + (v * k) * e) := (hBw.pow _).mul (hKw.pow _)
  change Θ ^ (b * k - t) = B ^ (b * k - 2 * t) * K ^ (v * k) at hBalance
  rw [← hBalance] at hR
  have hDeg := IsWeightedHomogeneous.inj_right (pow_ne_zero _ hΘ) hL hR
  have hFringe : x ≤ 2 * y := by
    have hI : diagramInterior ω.W ⊆ ω.hatMarkWindow := by
      rw [← aligned_caps_inter hω hW, hω.hatMarkWindow_eq_caps hW]
      exact inter_subset_left.trans subset_union_left
    have hI' := Finset.card_le_card hI
    have hCard := cap_card_identity hω hW
    dsimp [x, y]
    omega
  exact fringe_eq_zero b k t v e x y ht htk hFringe hDeg hObstruction

/-- Once the source bands are known to be complete, the normal hat is the
actual mark corner and the two translated finite cap factors are equal. -/
theorem square_and_hat_of_card_balance {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty)
    (hdeg : ω.lowerCap.card + ω.upperCap.card = 2 * ω.hatMarkWindow.card) :
    ω.normalTheta h = (ω.normalB h) ^ 2 ∧
      ω.normalB h = cellSchur (diagramInterior ω.W) (h.isSkew_mark hW).interior := by
  obtain ⟨hl, hu⟩ := caps_eq_of_card_balance h hW hdeg
  have hwu : shiftedUpperCap ω = diagramInterior ω.W := by
    unfold shiftedUpperCap
    rw [hu]
    change CornerGluing.translate (-ω.v)
      (diagramInterior (CornerGluing.translate ω.v ω.W)) = _
    rw [interior_translate, CornerGluing.translate_translate, neg_add_cancel,
      CornerGluing.translate_zero]
  have hh : ω.hatMarkWindow = ω.lowerCap ∪ shiftedUpperCap ω := h.hatMarkWindow_eq_caps hW
  rw [hl, hwu, union_self] at hh
  have hb : ω.normalB h = cellSchur (diagramInterior ω.W) (h.isSkew_mark hW).interior := by
    simp only [normalB, dite_eq_left hW, hatMarkB]
    exact cellSchur_congr hh _ _
  refine ⟨?_, hb⟩
  simp only [normalTheta, dite_eq_left hW, capTheta]
  have hL := cellSchur_congr hl (h.isSkew_lowerCap hW) (h.isSkew_mark hW).interior
  have hU := cellSchur_congr hu (h.isSkew_upperCap hW)
    (isConnectedSkew_translate ω.v (h.isNonemptyMark hW).2.1).1.interior
  have hU' : diagramInterior ω.upper = CornerGluing.translate ω.v (diagramInterior ω.W) :=
    interior_translate ω.W ω.v
  have hU'' := cellSchur_congr hU'
    (isConnectedSkew_translate ω.v (h.isNonemptyMark hW).2.1).1.interior
    (isSkew_translate ω.v (h.isSkew_mark hW).interior)
  rw [hL, hU, hU'', cellSchur_translate, hb, pow_two]

/-- The corner of the landed inner is a power of the candidate corner.
The union is used only through its actual ribbon geometry; the source
mark's completeness is not an input here. -/
theorem source_inner_corner_of_landing {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) {V : Diagram} (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    (hRibbon : diagramInterior V = ∅) (z : ℤ × ℤ)
    (hLanding : ω.E = translate z ((emptyMarkH U.cells).compose V)) :
    cellSchur (diagramInterior ω.E) hω.1.1.1.interior =
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ span V := by
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  have hC := hη.connected_compose hV
  have he : diagramInterior ω.E = translate z (diagramInterior (η.compose V)) :=
    (congrArg diagramInterior hLanding).trans (interior_translate _ _)
  exact (cellSchur_congr he _ (isSkew_translate z hC.1.interior)).trans
    ((cellSchur_translate _ hC.1.interior z).trans
      (empty_outer_corner hη rfl hV hV₂ hRibbon))

/-- The strict beta span and width relations give the exact probe grade
without a weighted-degree or area assumption on the probe. -/
theorem source_probe_span {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) {V : Diagram} (hV : IsConnectedSkew V) (z : ℤ × ℤ)
    (hLanding : ω.E = translate z ((emptyMarkH U.cells).compose V))
    {b d v J : ℕ} (hq : span U.cells = b * d) (hw : ω.width = v * d)
    (hJ : J + v = (b + 1) * span V) :
    span (ω.compose (horizontalRow (b + 1))) = span U.cells * J := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have hVspan := span_compose hV hη.1
  have hu : (span U.cells : ℤ) = η.period := hη.span_eq
  change (span (η.compose V) : ℤ) = (span V : ℤ) * η.period + (η.width : ℤ) at hVspan
  rw [← hu, show (η.width : ℤ) = 0 from hη.width_zero, add_zero] at hVspan
  have hE := hω.1.span_eq
  rw [hLanding, CornerGluing.span_translate, hVspan] at hE
  have hProbe := span_compose (isConnectedSkew_horizontalRow (show 1 ≤ b + 1 by omega)) hω
  rw [span_horizontalRow] at hProbe
  have hqZ : (span U.cells : ℤ) = (b : ℤ) * d := by exact_mod_cast hq
  have hwZ : (ω.width : ℤ) = (v : ℤ) * d := by exact_mod_cast hw
  have hJZ : (J : ℤ) + v = ((b : ℤ) + 1) * span V := by exact_mod_cast hJ
  apply Nat.cast_injective (R := ℤ)
  push_cast at hProbe ⊢
  rw [hProbe]
  calc
    _ = ((b : ℤ) + 1) * ((span V : ℤ) * span U.cells) - (b : ℤ) * ω.width := by
      linear_combination -((b : ℤ) + 1) * hE
    _ = (span U.cells : ℤ) * (((b : ℤ) + 1) * span V - v) := by rw [hqZ, hwZ]; ring
    _ = _ := by rw [← hJZ]; ring

private theorem pow_cancel_positive (X Y : Lambda) (k : ℕ) (hk : 0 < k)
    (hX : PositiveAtOnes X) (hY : PositiveAtOnes Y) (he : X ^ k = Y ^ k) : X = Y := by
  have ha : Associated (X ^ k) (Y ^ k) := he ▸ Associated.refl (Y ^ k)
  obtain ⟨u, hu⟩ := (Associated.pow_iff hk.ne').mp ha
  obtain ⟨r, _, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hr] at hu
  obtain ⟨i, hx, hy⟩ := (hX.and hY).exists
  have hoo := congrArg (onesSpecialization i) he
  simp only [map_pow] at hoo
  have hXY := (pow_left_inj₀ hx.le hy.le hk.ne').mp hoo
  have h := congrArg (onesSpecialization i) hu
  simp only [map_mul, algHom_C, ← hXY] at h
  have hR : (algebraMap ℚ ℝ) r = 1 := by
    apply mul_left_cancel₀ hx.ne'
    simpa only [mul_one] using h
  have hr' : r = 1 := (algebraMap ℚ ℝ).injective (by simpa only [map_one] using hR)
  simpa only [hr', map_one, mul_one] using hu

private theorem common_power_of_coprime {K B : Lambda} {b v : ℕ}
    (hb : 0 < b) (hcop : v.Coprime b) (he : K ^ v = B ^ b) :
    ∃ L : Lambda, K = L ^ b ∧ B = L ^ v := by
  have he' : toFraction K ^ v = toFraction B ^ b := by rw [← map_pow, ← map_pow, he]
  obtain ⟨ρ, hK, hB⟩ := (pow_eq_pow_iff_of_coprime hcop).mp he'
  have hi : IsIntegral Lambda (ρ ^ b) :=
    hK ▸ (isIntegral_algebraMap : IsIntegral Lambda ((algebraMap Lambda (FractionRing Lambda)) K))
  obtain ⟨L, hL⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hb hi
  change toFraction L = ρ at hL
  refine ⟨L, IsFractionRing.injective Lambda (FractionRing Lambda) ?_,
    IsFractionRing.injective Lambda (FractionRing Lambda) ?_⟩
  · change toFraction K = toFraction (L ^ b)
    rw [map_pow, hL, hK]
  · change toFraction B = toFraction (L ^ v)
    rw [map_pow, hL, hB]

private theorem common_corner_power {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) {b k t v : ℕ}
    (hb : 0 < b) (ht : 0 < t) (htk : 2 * t ≤ b * k) (hcop : v.Coprime b)
    (hSquare : ω.normalTheta hω = (ω.normalB hω) ^ 2)
    (hBalance : ω.normalTheta hω ^ (b * k - t) =
      ω.normalB hω ^ (b * k - 2 * t) *
        cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ (v * k)) :
    ∃ L : Lambda, cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = L ^ b ∧
      ω.normalB hω = L ^ v := by
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let B := ω.normalB hω
  have hkb : 0 < k := by
    by_contra h'
    have hk' : k = 0 := by omega
    rw [hk', mul_zero] at htk
    omega
  have hex : 2 * (b * k - t) = (b * k - 2 * t) + b * k := by omega
  have he : B ^ (b * k) = K ^ (v * k) := by
    rw [hSquare, ← pow_mul, hex, pow_add] at hBalance
    exact mul_left_cancel₀ (pow_ne_zero _ hω.normal_factors_ne_zero.2.1) hBalance
  apply common_power_of_coprime hb hcop
  have hh : (K ^ v) ^ k = (B ^ b) ^ k := by rw [← pow_mul, ← pow_mul, he]
  exact pow_cancel_positive _ _ k hkb (PositiveAtOnes.pow (positiveAtOnes_cellSchur _) _)
    (hω.positiveAtOnes_normalFactors.2.1.pow _) hh

/-- Given a normalized ribbon landing, the actual source-row image
comparison and exact parent corner balance produce the two literal bands,
the square-cap identity, and the common corner power. -/
theorem source_end_bands_of_landed_probe {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) (hW : ω.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)
    (hV₂ : 2 ≤ V.card) (hm : 2 ≤ span V) (hRibbon : diagramInterior V = ∅)
    (z : ℤ × ℤ) (hLanding : ω.E = CornerGluing.translate z ((emptyMarkH U.cells).compose V))
    {b d k t v : ℕ} (hv : v < b) (ht : 0 < t) (htk : 2 * t ≤ b * k) (hcop : v.Coprime b)
    (hq : span U.cells = b * d) (hw : ω.width = v * d)
    (F G : Lambda) (hG₀ : G ≠ 0)
    (hBalance : ω.normalTheta hω ^ (b * k - t) =
      ω.normalB hω ^ (b * k - 2 * t) *
        cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ (v * k))
    (hCross :
      let D := ω.compose (horizontalRow (b + 1))
      let hD := hω.isConnectedSkew_compose_horizontalRow_all (Nat.le_add_left 1 b)
      let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      normalizedRowEval β K G * toFraction (cellSchur D hD.1) =
        toFraction (cellSchur (diagramInterior D) hD.1.interior) * normalizedRowEval β K F) :
    (ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W) ∧
    (ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper) ∧
    ω.normalTheta hω = (ω.normalB hω) ^ 2 ∧
    ω.normalB hω = cellSchur (diagramInterior ω.W) (hω.isSkew_mark hW).interior ∧
    ∃ L : Lambda, cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = L ^ b ∧
      ω.normalB hω = L ^ v := by
  let J := (b + 1) * span V - v
  have hb : 0 < b := by omega
  have hd : 0 < d := by
    have hpos : 0 < span U.cells := Finset.card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
    rw [hq] at hpos
    exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos.ne')
  have hUp := Nat.le_mul_of_pos_right (b + 1) (show 0 < span V by omega)
  have hJ : J + v = (b + 1) * span V := by dsimp [J]; omega
  have hJ₀ : 0 < J := by dsimp [J]; omega
  have hWidth : ω.width < span U.cells := by rw [hw, hq]; exact Nat.mul_lt_mul_of_pos_right hv hd
  have hSpan := source_probe_span U hω hV z hLanding hq hw hJ
  have hInner := source_inner_corner_of_landing U hω hV hV₂ hRibbon z hLanding
  have hdeg := cap_card_balance_of_probe U hω hW ht htk hJ hJ₀ hWidth F G hG₀
    hSpan hInner hBalance hCross
  obtain ⟨hLo, hHi⟩ := source_end_bands_of_card_balance hω hW hdeg
  obtain ⟨hSquare, hHat⟩ := square_and_hat_of_card_balance hω hW hdeg
  exact ⟨hLo, hHi, hSquare, hHat, common_corner_power U hω hb ht htk hcop hSquare hBalance⟩

end Multiplier

section ParentCorner

open SkewCornerDescent.Matrix

private theorem span_add_one_eq_rows_add_cols {D : Diagram} (hD : IsConnectedSkew D) :
    (span D : ℤ) + 1 = ((D.image Prod.fst).card : ℤ) + (D.image Prod.snd).card := by
  have h := GluingCore.span_add_one_eq_numRows_add_numCols (show GluingCore.IsConnectedSkew D from hD)
  rw [GluingCore.numCols_eq_card_image_snd] at h
  exact h

private theorem empty_normalizer {n : ℕ} (U : Profile n) (C : Diagram) :
    let η := emptyMarkH U.cells
    let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
    let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
    η.transportScalar hη C = K ^ (span C - span (diagramInterior C)) := by
  have hNone : ¬(emptyMarkH U.cells).W.Nonempty := Finset.not_nonempty_empty
  have hE : (emptyMarkH U.cells).E = U.cells := rfl
  simp only [transportScalar, normalA, normalB, normalC, normalTheta, hNone, hE,
    dite_false, one_pow, one_mul]

/-- Given the literal source section row count and the actual candidate
child inventory, full parent Schur equality gives the exact cap balance.
No equality of cap factors (even up to units) is assumed. -/
theorem cap_balance_of_parent {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) {D C : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hDis : HasDiscreteInterior D)
    {a b k t m v : ℕ} (hClock : a + v = b * m) (htk : 2 * t ≤ b * k)
    (ht : (diagramInterior D).card = t) (hRows : (D.image Prod.fst).card = t + 1)
    (hDspan : span D = 1 + b * k) (hCspan : span C = m + a * k)
    (hCcount : (edgeComponents (diagramInterior C)).card = t)
    (hCchild : let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      ∀ Z : {Z // Z ∈ edgeComponents (diagramInterior C)},
        span Z.1 = m ∧ cellSchur (η.compose Z.1)
          (hη.connected_compose (isConnectedSkew_component hC.1.interior Z.2)).1 =
            cellSchur ω.E hω.1.1.1)
    (hPar : let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (ω.compose D) (hω.connected_compose hD).1 =
        cellSchur (η.compose C) (hη.connected_compose hC).1)
    (hInner : cellSchur (diagramInterior ω.E) hω.1.1.1.interior =
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ m) :
    ω.normalTheta hω ^ (b * k - t) = ω.normalB hω ^ (b * k - 2 * t) *
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ (v * k) := by
  classical
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let Θ := ω.normalTheta hω
  let B := ω.normalB hω
  let Z := ω.normalC hω
  let f := cellSchur ω.E hω.1.1.1
  have hK := cellSchur_ne_zero (diagramInterior U.cells) U.isSkew_cells.interior
  have hcols := span_add_one_eq_rows_add_cols hD
  rw [hDspan, hRows] at hcols
  obtain ⟨hrowsI, hcolsI, hspanI⟩ := SkewPeriodComparison.discrete_interior_counts hD hDis
  rw [ht] at hrowsI hcolsI hspanI
  have hR : (D.image Prod.fst).card - 1 - ((diagramInterior D).image Prod.fst).card = 0 := by omega
  have hC' : (D.image Prod.snd).card - 1 - ((diagramInterior D).image Prod.snd).card =
      b * k - 2 * t := by omega
  have hS : ω.transportScalar hω D = Θ * B ^ (b * k - 2 * t) * Z ^ (1 + b * k - t) := by
    rw [transportScalar, hR, hC', hDspan, hspanI, pow_zero, mul_one]
  have hCS : span (diagramInterior C) = t * m := by
    rw [← sum_component_spans hC.1.interior]
    calc
      _ = ∑ _ ∈ edgeComponents (diagramInterior C), m :=
        sum_congr rfl fun Z hZ => (hCchild ⟨Z, hZ⟩).1
      _ = _ := by rw [sum_const, hCcount]; rfl
  have hprod : η.childProduct hη C hC.1 = f ^ t := by
    unfold childProduct
    calc
      _ = ∏ _ ∈ (edgeComponents (diagramInterior C)).attach, f :=
        prod_congr rfl fun Z _ => (hCchild Z).2
      _ = _ := by simp only [prod_const, card_attach, hCcount]
  have hCorner := interiorSchur_eq_of_cellSchur_eq (hω.connected_compose hD)
    (hη.connected_compose hC) hPar
  rw [SkewPeriodComparison.corner_transport hω hD hD₂,
    SkewPeriodComparison.corner_transport hη hC hC₂, hS, hprod,
    empty_normalizer U C, hCS, hCspan, hω.discrete_child_product hD hDis, ht] at hCorner
  change Θ * B ^ (b * k - 2 * t) * Z ^ (1 + b * k - t) * f ^ t =
    K ^ (m + a * k - t * m) * f ^ t at hCorner
  have hCorner' := mul_right_cancel₀ (pow_ne_zero _ (cellSchur_ne_zero _ _)) hCorner
  have hOne : Θ * Z = K ^ m :=
    hω.interiorSchur_single_normalization.symm.trans hInner
  have hkt : t ≤ b * k := by omega
  have htC : t * m ≤ m + a * k := by
    have hSub := Finset.card_le_card
      (Finset.image_subset_image (f := content) (Finset.filter_subset (fun x => x + eCell ∈ C) C))
    change span (diagramInterior C) ≤ span C at hSub
    rwa [hCS, hCspan] at hSub
  have he : m + a * k - t * m + v * k = m * (1 + b * k - t) := by
    have hmul := congrArg (fun u : ℕ => u * k) hClock
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_sub]
    have he : m * (1 + b * k) = m + a * k + v * k := by
      calc
        _ = m + (b * m) * k := by ring
        _ = _ := by omega
    rw [he, Nat.mul_comm m t]
    omega
  have hL : Θ ^ (b * k - t) * (Θ * B ^ (b * k - 2 * t) * Z ^ (1 + b * k - t)) =
      B ^ (b * k - 2 * t) * K ^ (m * (1 + b * k - t)) := by
    rw [pow_mul, ← hOne, mul_pow, show 1 + b * k - t = (b * k - t) + 1 by omega,
      pow_succ Θ]
    ring
  have hd := congrArg (fun u => Θ ^ (b * k - t) * u) hCorner'
  rw [hL, ← he, pow_add] at hd
  apply mul_right_cancel₀ (pow_ne_zero (m + a * k - t * m) hK)
  linear_combination -hd

private theorem empty_corner_below_period {n : ℕ} (U : Profile n) :
    polynomialSpan (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) <
      span U.cells := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  have hs := hη.1.empty_cofactor_span_le hη.2
  change (polynomialSpan K : ℤ) ≤ max 0 (η.period - 2) at hs
  rw [← hη.span_eq] at hs
  change (polynomialSpan K : ℤ) ≤ max 0 ((span U.cells : ℤ) - 2) at hs
  have hpos : 0 < span U.cells := Finset.card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
  have he : (polynomialSpan K : ℤ) < (span U.cells : ℤ) := by omega
  exact_mod_cast he

private theorem source_scalar_below_candidate {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) (D : Diagram) {m : ℕ} (hw : ω.width < span U.cells)
    (hInner : cellSchur (diagramInterior ω.E) hω.1.1.1.interior =
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ m) :
    polynomialSpan (ω.transportScalar hω D) < span U.cells := by
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  have hK := cellSchur_ne_zero (diagramInterior U.cells) U.isSkew_cells.interior
  have hOne : ω.normalTheta hω * ω.normalC hω = K ^ m :=
    hω.interiorSchur_single_normalization.symm.trans hInner
  have hZ : ω.normalC hω ∣ K ^ m := ⟨ω.normalTheta hω, by rw [← hOne, mul_comm]⟩
  have hZl := (polynomialSpan_le_of_dvd (pow_ne_zero _ hK) hZ).trans
    (polynomialSpan_pow_le K m)
  have hA : polynomialSpan (ω.normalA hω) < span U.cells := by
    have he := hω.normal_mark_spans.1
    exact (show polynomialSpan (ω.normalA hω) ≤ ω.width by exact_mod_cast he).trans_lt hw
  have hB : polynomialSpan (ω.normalB hω) < span U.cells := by
    have he := hω.normal_mark_spans.2
    exact (show polynomialSpan (ω.normalB hω) ≤ ω.width by exact_mod_cast he).trans_lt hw
  have hΘ : polynomialSpan (ω.normalTheta hω) < span U.cells := by
    have he := hω.normalTheta_span_le
    have hw' : (ω.width : ℤ) < (span U.cells : ℤ) := by exact_mod_cast hw
    have hbt : (polynomialSpan (ω.normalTheta hω) : ℤ) < (span U.cells : ℤ) := by omega
    exact_mod_cast hbt
  unfold transportScalar
  refine (polynomialSpan_mul_le _ _).trans_lt (max_lt ?_ ?_)
  · refine (polynomialSpan_mul_le _ _).trans_lt (max_lt ?_ ((polynomialSpan_pow_le _ _).trans_lt hB))
    exact (polynomialSpan_mul_le _ _).trans_lt (max_lt hΘ ((polynomialSpan_pow_le _ _).trans_lt hA))
  · exact (polynomialSpan_pow_le _ _).trans_lt (hZl.trans_lt (empty_corner_below_period U))

/-- In the narrow empty-candidate case, all actual candidate children
have the source inner's Schur function and span `m`, and their number is
the number of source interior cells. This follows from the common actual
corner; no child inventory or component recognition is supplied. -/
theorem candidate_child_inventory_of_parent {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) {D C : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hDis : HasDiscreteInterior D)
    {m : ℕ} (hw : ω.width < span U.cells) (hEspan : span ω.E = m * span U.cells)
    (hInner : cellSchur (diagramInterior ω.E) hω.1.1.1.interior =
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ m)
    (hPar : let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (ω.compose D) (hω.connected_compose hD).1 =
        cellSchur (η.compose C) (hη.connected_compose hC).1) :
    let η := emptyMarkH U.cells
    let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
    (edgeComponents (diagramInterior C)).card = (diagramInterior D).card ∧
    ∀ Z : {Z // Z ∈ edgeComponents (diagramInterior C)},
      span Z.1 = m ∧ cellSchur (η.compose Z.1)
        (hη.connected_compose (isConnectedSkew_component hC.1.interior Z.2)).1 =
          cellSchur ω.E hω.1.1.1 := by
  classical
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  have ηEmpty : η.IsLegalEmpty := ⟨hη, rfl⟩
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let f := cellSchur ω.E hω.1.1.1
  let t := (diagramInterior D).card
  let I := edgeComponents (diagramInterior C)
  have hK := cellSchur_ne_zero (diagramInterior U.cells) U.isSkew_cells.interior
  have hf := irreducible_cellSchur hω.1.1
  have hq : 0 < span U.cells := Finset.card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
  have hE₀ : 0 < span ω.E := Finset.card_pos.mpr (hω.1.1.2.1.image _)
  have hm : 0 < m := by rw [hEspan] at hE₀; exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hE₀.ne')
  have hfs : span U.cells ≤ polynomialSpan f := by
    rw [polynomialSpan_cellSchur hω.1.1, hEspan]
    exact Nat.le_mul_of_pos_left _ hm
  have hSc := source_scalar_below_candidate U hω D hw hInner
  have hPar' := interiorSchur_eq_of_cellSchur_eq (hω.connected_compose hD)
    (hη.connected_compose hC) hPar
  rw [SkewPeriodComparison.corner_transport hω hD hD₂,
    SkewPeriodComparison.corner_transport hη hC hC₂, hω.discrete_child_product hD hDis] at hPar'
  change ω.transportScalar hω D * f ^ t = η.transportScalar hη C * η.childProduct hη C hC.1 at hPar'
  have hChild (Z : {Z // Z ∈ I}) :
      span Z.1 = m ∧ cellSchur (η.compose Z.1)
        (hη.connected_compose (isConnectedSkew_component hC.1.interior Z.2)).1 = f := by
    have hzc := isConnectedSkew_component hC.1.interior Z.2
    let g := cellSchur (η.compose Z.1) (hη.connected_compose hzc).1
    have hg := hη.irreducible_child hC Z.2
    have hgspan := hη.child_span_ge_period hC Z.2
    rw [← ηEmpty.span_eq] at hgspan
    have hgs : span U.cells ≤ polynomialSpan g := by exact_mod_cast hgspan
    have hd : g ∣ η.childProduct hη C hC.1 := by
      unfold childProduct
      exact dvd_prod_of_mem _ (mem_attach _ Z)
    have hd' : g ∣ ω.transportScalar hω D * f ^ t :=
      hPar'.symm ▸ dvd_mul_of_dvd_right hd _
    have hn : ¬ g ∣ ω.transportScalar hω D := by
      intro h
      exact (not_lt_of_ge hgs) (lt_of_le_of_lt
        (polynomialSpan_le_of_dvd (hω.transportScalar_ne_zero D) h) hSc)
    have hgf := hg.prime.dvd_of_dvd_pow ((hg.prime.dvd_mul.mp hd').resolve_left hn)
    have heq : g = f := cellSchur_eq_of_associated _ _ (hg.associated_of_dvd hf hgf)
    have hgs := span_compose hzc hη
    change (span (η.compose Z.1) : ℤ) = (span Z.1 : ℤ) * η.period + (η.width : ℤ) at hgs
    have hzero : (η.width : ℤ) = 0 := ηEmpty.width_zero
    rw [← ηEmpty.span_eq, hzero, add_zero] at hgs
    have he := congrArg polynomialSpan heq
    rw [polynomialSpan_cellSchur (hη.connected_compose hzc), polynomialSpan_cellSchur hω.1.1,
      hEspan] at he
    have hprod : span (η.compose Z.1) = span Z.1 * span U.cells := by exact_mod_cast hgs
    exact ⟨mul_right_cancel₀ hq.ne' (hprod.symm.trans he), heq⟩
  have hprod : η.childProduct hη C hC.1 = f ^ I.card := by
    unfold childProduct
    calc
      _ = ∏ _ ∈ I.attach, f := prod_congr rfl fun Z _ => (hChild Z).2
      _ = _ := by simp only [prod_const, card_attach]
  rw [empty_normalizer U C, hprod] at hPar'
  have hKnot : ¬ f ∣ K := by
    intro hd
    exact (not_lt_of_ge hfs) ((polynomialSpan_le_of_dvd hK hd).trans_lt (empty_corner_below_period U))
  have hScnot : ¬ f ∣ ω.transportScalar hω D := by
    intro hd
    exact (not_lt_of_ge hfs) ((polynomialSpan_le_of_dvd (hω.transportScalar_ne_zero D) hd).trans_lt hSc)
  have he := congrArg (primeOrder f) hPar'
  rw [primeOrder_mul hf.prime (hω.transportScalar_ne_zero D) (pow_ne_zero _ hf.ne_zero),
    primeOrder_mul hf.prime (pow_ne_zero _ hK) (pow_ne_zero _ hf.ne_zero),
    primeOrder_pow hf.prime, primeOrder_pow hf.prime, primeOrder_pow hf.prime,
    primeOrder_eq_zero_of_not_dvd hScnot, primeOrder_eq_zero_of_not_dvd hKnot,
    primeOrder_self hf.prime] at he
  exact ⟨by simpa only [mul_one, mul_zero, zero_add] using he.symm, hChild⟩

/-- Parent corner prime orders determine the source row count. -/
theorem source_rows_of_prime_orders {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) {D C : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hDis : HasDiscreteInterior D)
    {m : ℕ} (hWidth : 0 < ω.width) (hmD : span C ≤ m * span D)
    (hBhat : ¬ ω.normalA hω ∣ ω.normalB hω)
    (hCspan : span (diagramInterior C) = (diagramInterior D).card * m)
    (hCprod : let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      η.childProduct hη C hC.1 = (cellSchur ω.E hω.1.1.1) ^ (diagramInterior D).card)
    (hPar : let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (ω.compose D) (hω.connected_compose hD).1 =
        cellSchur (η.compose C) (hη.connected_compose hC).1)
    (hInner : cellSchur (diagramInterior ω.E) hω.1.1.1.interior =
      cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ^ m) :
    (D.image Prod.fst).card = (diagramInterior D).card + 1 := by
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
  let A := ω.normalA hω
  let B := ω.normalB hω
  let Θ := ω.normalTheta hω
  let Z := ω.normalC hω
  let t := (diagramInterior D).card
  let r := (D.image Prod.fst).card - 1 - ((diagramInterior D).image Prod.fst).card
  let c := (D.image Prod.snd).card - 1 - ((diagramInterior D).image Prod.snd).card
  obtain ⟨hA, hAs⟩ := hω.normalA_irreducible_span hWidth
  have hF := cellSchur_ne_zero ω.E hω.1.1.1
  obtain ⟨_, hB₀, hZ₀, hΘ₀⟩ := hω.normal_factors_ne_zero
  have hΘnot : ¬ A ∣ Θ := by
    intro hd
    have hb := polynomialSpan_le_of_dvd hΘ₀ hd
    rw [hAs] at hb
    have hΘs := hω.normalTheta_span_le
    omega
  have hI := congrArg (primeOrder A) (hω.interiorSchur_single_normalization.symm.trans hInner)
  change primeOrder A (Θ * Z) = primeOrder A (K ^ m) at hI
  rw [primeOrder_mul hA.prime hΘ₀ hZ₀, primeOrder_eq_zero_of_not_dvd hΘnot,
    zero_add, primeOrder_pow hA.prime] at hI
  have hCorner := interiorSchur_eq_of_cellSchur_eq (hω.connected_compose hD)
    (hη.connected_compose hC) hPar
  rw [SkewPeriodComparison.corner_transport hω hD hD₂,
    SkewPeriodComparison.corner_transport hη hC hC₂, hω.discrete_child_product hD hDis,
    empty_normalizer U C, hCprod, hCspan] at hCorner
  have hCorner' := mul_right_cancel₀ (pow_ne_zero _ hF) hCorner
  obtain ⟨hri, _, hsi⟩ := SkewPeriodComparison.discrete_interior_counts hD hDis
  unfold transportScalar at hCorner'
  rw [hsi] at hCorner'
  change Θ * A ^ r * B ^ c * Z ^ (span D - t) = K ^ (span C - t * m) at hCorner'
  have h := congrArg (primeOrder A) hCorner'
  have nz₁ : Θ * A ^ r ≠ 0 := mul_ne_zero hΘ₀ (pow_ne_zero _ hA.ne_zero)
  have nz₂ : Θ * A ^ r * B ^ c ≠ 0 := mul_ne_zero nz₁ (pow_ne_zero _ hB₀)
  rw [primeOrder_mul hA.prime nz₂ (pow_ne_zero _ hZ₀),
    primeOrder_mul hA.prime nz₁ (pow_ne_zero _ hB₀),
    primeOrder_mul hA.prime hΘ₀ (pow_ne_zero _ hA.ne_zero),
    primeOrder_pow hA.prime, primeOrder_pow hA.prime, primeOrder_pow hA.prime,
    primeOrder_pow hA.prime, primeOrder_eq_zero_of_not_dvd hΘnot,
    primeOrder_self hA.prime, primeOrder_eq_zero_of_not_dvd hBhat, hI] at h
  have hE : span C - t * m ≤ (span D - t) * m := by
    rw [Nat.sub_mul, Nat.mul_comm (span D) m]
    exact Nat.sub_le_sub_right hmD _
  have he := Nat.mul_le_mul_right (primeOrder A K) hE
  have hr : r = 0 := by
    change (span C - t * m) * primeOrder (ω.normalA hω) K ≤
      (span D - t) * m * primeOrder (ω.normalA hω) K at he
    simp only [zero_add, mul_one, mul_zero, add_zero, ← mul_assoc] at h
    omega
  have hrows := (SkewPeriodComparison.corner_transport_exponents hD hD₂).1
  dsimp [r, t] at hr
  omega

private theorem twoCellColumn_statistics :
    let P := SquareCapRoot.twoCellColumn
    P.cells.card - (P.cells.image Prod.fst).card = 0 ∧
      P.cells.card - (P.cells.image Prod.snd).card = 1 ∧ P.cells.card - span P.cells = 0 := by
  let P := SquareCapRoot.twoCellColumn
  change P.cells.card - (P.cells.image Prod.fst).card = 0 ∧
    P.cells.card - (P.cells.image Prod.snd).card = 1 ∧ P.cells.card - span P.cells = 0
  exact (by
    have hζ₀ : P.zeta 0 = 1 := by
      norm_num [P, Profile.zeta, SquareCapRoot.twoCellColumn, Fin.sum_univ_one]
    have hζ₁ : P.zeta 1 = 0 := P.zeta_last
    have hx₀ : P.xi 0 = 2 := by rw [Profile.xi, hζ₀]; rfl
    have hx₁ : P.xi 1 = 1 := by rw [Profile.xi, hζ₁]; rfl
    have hc : P.cells = ({(0, 1), (1, 1)} : Diagram) := by
      ext ⟨i, j⟩
      rw [Profile.mem_cells]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨k, hi, hl, hh⟩
        fin_cases k
        · left
          change 0 = i at hi
          change P.zeta 0 + 0 ≤ j at hl
          change j < P.xi 0 + 0 at hh
          rw [hζ₀] at hl
          rw [hx₀] at hh
          exact ⟨by omega, by omega⟩
        · right
          change 1 = i at hi
          change P.zeta 1 + 1 ≤ j at hl
          change j < P.xi 1 + 1 at hh
          rw [hζ₁] at hl
          rw [hx₁] at hh
          exact ⟨by omega, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, rfl, by rw [hζ₀]; decide, by rw [hx₀]; decide⟩
        · exact ⟨1, rfl, by rw [hζ₁]; decide, by rw [hx₁]; decide⟩
    rw [hc]
    norm_num [span, contents, content])

set_option maxHeartbeats 1000000 in
/-- For an ordinary positive-width mark, the mark factor does not divide the hat factor. -/
theorem mark_not_dvd_hat {ω : MarkedInner} (hω : ω.IsLegal) (hWidth : 0 < ω.width)
    (hOrd : ω.case = .a ∨ ω.case = .b) : ¬ ω.normalA hω ∣ ω.normalB hω := by
  let A := ω.normalA hω
  let f := cellSchur ω.E hω.1.1.1
  let P := SquareCapRoot.twoCellColumn
  obtain ⟨hA, hAs⟩ := hω.normalA_irreducible_span hWidth
  have hF := irreducible_cellSchur hω.1.1
  have hNot : ¬ A ∣ f := by
    intro h
    have he := MarkedInner.polynomialSpan_eq_of_associated hF.ne_zero
      (hA.associated_of_dvd hF h)
    rw [hAs, polynomialSpan_cellSchur hω.1.1] at he
    have hs := hω.1.span_eq
    have hp := hω.2.2.1.2
    omega
  have h₁ : ω.rowSchur hω 1 = f := by
    apply cellSchur_congr
    exact (ω.compose_horizontalRow (by decide : 1 ≤ (1 : ℕ))).trans rowCopies_one
  have h := hω.modifiedCompositionMap_cellSchur_ordinary hOrd P.isConnectedSkew_cells
  have hd : P.cells.card - (P.cells.image Prod.fst).card = 0 ∧
      P.cells.card - (P.cells.image Prod.snd).card = 1 ∧ P.cells.card - span P.cells = 0 :=
    twoCellColumn_statistics
  have hp : cellSchur P.cells P.isSkew_cells = (X 1 : Lambda) ^ 2 - X 2 :=
    (cellSchur_cells P).trans SquareCapRoot.twoCellColumn_schur
  rw [hp, map_sub, map_pow,
    SkewPeriodComparison.modified_map_generator, SkewPeriodComparison.modified_map_generator,
    hd.1, hd.2.1, hd.2.2] at h
  have he : f ^ 2 - A * ω.rowSchur hω 2 =
      ω.normalB hω * cellSchur (ω.compose P.cells) (hω.connected_compose P.isConnectedSkew_cells).1 := by
    simpa only [show ((1 : ℕ+) : ℕ) - 1 = 0 by decide,
      show ((2 : ℕ+) : ℕ) - 1 = 1 by decide, pow_zero, pow_one, one_mul, mul_one, h₁] using h
  intro hB
  have hd : A ∣ f ^ 2 - A * ω.rowSchur hω 2 := by
    rw [he]
    exact dvd_mul_of_dvd_left hB _
  have hd' : A ∣ f ^ 2 := by
    have hz := dvd_add hd (dvd_mul_right A (ω.rowSchur hω 2))
    simpa only [sub_add_cancel] using hz
  exact hNot (hA.prime.dvd_of_dvd_pow hd')

/-- The full narrow empty-parent corner comparison after normalized landing.
Only the section span data and the normalized source-probe image-field
witness are supplied; the zero row exponent, candidate child inventory,
cap balance, and square identity are consequences of actual Schur equality. -/
theorem narrow_landed_parent_bands {n : ℕ} (U : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) (hOrd : ω.case = .a ∨ ω.case = .b) (hW : ω.W.Nonempty)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hDis : HasDiscreteInterior D)
    (hV : IsConnectedSkew V) (hm : 2 ≤ span V) (hRibbon : diagramInterior V = ∅)
    (z : ℤ × ℤ) (hLanding : ω.E = CornerGluing.translate z ((emptyMarkH U.cells).compose V))
    {a b d k v : ℕ} (hv : v < b) (hcop : v.Coprime b) (hClock : a + v = b * span V)
    (hq : span U.cells = b * d) (hw : ω.width = v * d)
    (hDspan : span D = 1 + b * k) (hCspan : span C = span V + a * k)
    (ht : 0 < (diagramInterior D).card) (htk : 2 * (diagramInterior D).card ≤ b * k)
    (hPar : let η := emptyMarkH U.cells
      let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
      cellSchur (ω.compose D) (hω.connected_compose hD).1 =
        cellSchur (η.compose C) (hη.connected_compose hC).1)
    (F G : Lambda) (hG₀ : G ≠ 0)
    (hCross :
      let Q := ω.compose (horizontalRow (b + 1))
      let hQ := hω.isConnectedSkew_compose_horizontalRow_all (Nat.le_add_left 1 b)
      let β := (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)
      let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
      SquareCapRoot.normalizedRowEval β K G *
          algebraMap Lambda (FractionRing Lambda) (cellSchur Q hQ.1) =
        algebraMap Lambda (FractionRing Lambda) (cellSchur (diagramInterior Q) hQ.1.interior) *
          SquareCapRoot.normalizedRowEval β K F) :
    (D.image Prod.fst).card = (diagramInterior D).card + 1 ∧
    (ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W) ∧
    (ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper) ∧
    ω.normalTheta hω = (ω.normalB hω) ^ 2 ∧
    ω.normalB hω = cellSchur (diagramInterior ω.W) (hω.isSkew_mark hW).interior ∧
    ∃ L : Lambda, cellSchur (diagramInterior U.cells) U.isSkew_cells.interior = L ^ b ∧
      ω.normalB hω = L ^ v := by
  classical
  let η := emptyMarkH U.cells
  let hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  have hηE : η.IsLegalEmpty := ⟨hη, rfl⟩
  let t := (diagramInterior D).card
  let m := span V
  have hq₀ : 0 < span U.cells := Finset.card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
  have hd : 0 < d := by rw [hq] at hq₀; exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hq₀.ne')
  have hw₀ : 0 < ω.width := Finset.card_pos.mpr (hW.image _)
  have hwq : ω.width < span U.cells := by rw [hw, hq]; exact Nat.mul_lt_mul_of_pos_right hv hd
  have hV₂ : 2 ≤ V.card := hm.trans (Finset.card_image_le)
  have hInner := source_inner_corner_of_landing U hω hV hV₂ hRibbon z hLanding
  have hEspan : span ω.E = m * span U.cells := by
    have he := span_compose hV hη
    change (span (η.compose V) : ℤ) = (span V : ℤ) * η.period + (η.width : ℤ) at he
    have hzero : (η.width : ℤ) = 0 := hηE.width_zero
    rw [← hηE.span_eq, hzero, add_zero] at he
    rw [hLanding, CornerGluing.span_translate]
    exact_mod_cast he
  obtain ⟨hCt, hChild⟩ := candidate_child_inventory_of_parent U hω hD hC hD₂ hC₂ hDis
    hwq hEspan hInner hPar
  have hCS : span (diagramInterior C) = t * m := by
    rw [← sum_component_spans hC.1.interior]
    calc
      _ = ∑ _ ∈ edgeComponents (diagramInterior C), m :=
        sum_congr rfl fun Z hZ => (hChild ⟨Z, hZ⟩).1
      _ = _ := by rw [sum_const, hCt]; rfl
  have hCP : η.childProduct hη C hC.1 = (cellSchur ω.E hω.1.1.1) ^ t := by
    unfold childProduct
    calc
      _ = ∏ _ ∈ (edgeComponents (diagramInterior C)).attach, cellSchur ω.E hω.1.1.1 :=
        prod_congr rfl fun Z _ => (hChild Z).2
      _ = _ := by rw [prod_const, card_attach, hCt]
  have hmD : span C ≤ m * span D := by
    rw [hDspan, hCspan]
    calc
      _ ≤ m + a * k + v * k := Nat.le_add_right _ _
      _ = m + (a + v) * k := by ring
      _ = _ := by rw [hClock]; dsimp [m]; ring
  have hR := source_rows_of_prime_orders U hω hD hC hD₂ hC₂ hDis hw₀ hmD
    (mark_not_dvd_hat hω hw₀ hOrd) hCS hCP hPar hInner
  have hBal := cap_balance_of_parent U hω hD hC hD₂ hC₂ hDis hClock htk
    rfl hR hDspan hCspan hCt hChild hPar hInner
  exact ⟨hR, source_end_bands_of_landed_probe U hω hW hV hV₂ hm hRibbon z hLanding
    hv ht htk hcop hq hw F G hG₀ hBal hCross⟩

end ParentCorner

end SkewPeriodComparison.EmptyParentBands
