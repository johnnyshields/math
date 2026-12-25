/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/NeutralContinuation.lean (cited tensor)
import SkewRestorationClock.Domino.PeriodMotion
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Ribbon.Paired
import SkewRestorationTensor.ProperSquare

/-!
# Continuation from a proper square to the neutral strip

The finite last-column correction, paired weights and row-zero completion in
`shields-2026-skew-restoration-tensor.tex`, `lem:continuation`.
-/

namespace SkewRestorationTensor
namespace NeutralContinuation

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
open SkewRestorationClock.Domino (mulVec_eq_of_supp)
open scoped BigOperators

variable {K : Type*} [Field K] {N p w : ℕ}

/-- Equality of series through the inclusive physical horizon. -/
def Through (N : ℕ) (f g : K⟦X⟧) : Prop := ∀ n ≤ N, coeff n f = coeff n g

namespace Through

protected theorem refl (f : K⟦X⟧) : Through N f f := fun _ _ ↦ rfl

protected theorem of_eq {f g : K⟦X⟧} (h : f = g) : Through N f g := h ▸ Through.refl f

protected theorem symm {f g : K⟦X⟧} (h : Through N f g) : Through N g f :=
  fun n hn ↦ (h n hn).symm

protected theorem trans {f g h : K⟦X⟧} (e : Through N f g) (d : Through N g h) : Through N f h :=
  fun n hn ↦ (e n hn).trans (d n hn)

protected theorem mul {f f' g g' : K⟦X⟧} (hf : Through N f f') (hg : Through N g g') :
    Through N (f * g) (f' * g') := fun n hn ↦ coeff_mul_congr (B := N + 1)
  (fun k hk ↦ hf k (by omega)) (fun k hk ↦ hg k (by omega)) (by omega)

protected theorem add {f f' g g' : K⟦X⟧} (hf : Through N f f') (hg : Through N g g') :
    Through N (f + g) (f' + g') := by
  intro n hn
  rw [map_add, map_add, hf n hn, hg n hn]

protected theorem sub {f f' g g' : K⟦X⟧} (hf : Through N f f') (hg : Through N g g') :
    Through N (f - g) (f' - g') := by
  intro n hn
  rw [map_sub, map_sub, hf n hn, hg n hn]

protected theorem neg {f g : K⟦X⟧} (hf : Through N f g) : Through N (-f) (-g) := by
  intro n hn
  rw [map_neg, map_neg, hf n hn]

protected theorem serD (D : Derivation ℤ K K) {f g : K⟦X⟧} (h : Through N f g) :
    Through N (serD D f) (serD D g) := by
  intro n hn
  rw [coeff_serD, coeff_serD, h n hn]

end Through

private theorem through_iff_coeffVec {f g : K⟦X⟧} :
    Through N f g ↔ coeffVec N f = coeffVec N g := by
  constructor
  · exact coeffVec_ext
  · intro h n hn
    exact congrFun h (⟨n, by omega⟩ : Fin (N + 1))

/-- A series starts at degree `a` or later. -/
def StartsAt (a : ℕ) (f : K⟦X⟧) : Prop := ∀ n < a, coeff n f = 0

/-- The starting-degree bounds add under multiplication. -/
theorem StartsAt.mul {a b : ℕ} {f g : K⟦X⟧} (hf : StartsAt a f) (hg : StartsAt b g) :
    StartsAt (a + b) (f * g) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro k hk
  have he := Finset.mem_antidiagonal.mp hk
  by_cases h : k.1 < a
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega : k.2 < b), mul_zero]

private theorem StartsAt.through_zero {a : ℕ} {f : K⟦X⟧} (h : StartsAt a f) (ha : N < a) :
    Through N f 0 := fun n hn ↦ (h n (lt_of_le_of_lt hn ha)).trans (map_zero _).symm

/-- The polynomial representative of the selected physical column. -/
noncomputable def responseCol (P : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (j : Fin (N + 1)) : K⟦X⟧ :=
  ofVec N (P.col j)

@[simp] theorem coeff_responseCol (P : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (r j : Fin (N + 1)) : coeff (r : ℕ) (responseCol P j) = P r j :=
  coeff_ofVec_fin _ r

private theorem coeffVec_responseCol (P : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (j : Fin (N + 1)) :
    coeffVec N (responseCol P j) = P *ᵥ (Pi.single j 1 : Fin (N + 1) → K) := by
  rw [Matrix.mulVec_single_one, responseCol, coeffVec_ofVec]

/-- The local mask input for the continuation solve: changing the true signal into the
extended neutral signal changes only the allowed input seats. On the tested outputs it
subtracts the terminal monic at the last coordinate, and changes no other test. -/
structure LastMaskExtension (C I : Finset (Fin (N + 1))) (H U u : K⟦X⟧) (χ : K) : Prop where
  input : ∀ i ∉ C, coeffVec N (u - U) i = 0
  output : ∀ i ∈ I, coeffVec N (H * (u - U)) i =
    -χ * (Pi.single (Fin.last N) (1 : K) : Fin (N + 1) → K) i

/-- The mask-extension input follows from unchanged coefficients at forbidden input seats,
zero tests for the extended signal, and the single nonzero true terminal test. -/
theorem lastMaskExtension_of_tests {C I : Finset (Fin (N + 1))} {H U u : K⟦X⟧} {χ : K}
    (input : ∀ i ∉ C, coeffVec N u i = coeffVec N U i)
    (neutral : ∀ i ∈ I, coeffVec N (H * u) i = 0)
    (actual : ∀ i ∈ I, coeffVec N (H * U) i =
      χ * (Pi.single (Fin.last N) (1 : K) : Fin (N + 1) → K) i) :
    LastMaskExtension C I H U u χ := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [coeffVec_sub, Pi.sub_apply, input i hi, sub_self]
  · intro i hi
    rw [mul_sub, coeffVec_sub, Pi.sub_apply, neutral i hi, actual i hi, zero_sub, neg_mul]

/-- Applying the actual padded inverse solves the extension, including when the last output
is untested (the corresponding column of the padded inverse is then zero). -/
theorem last_mask_correction {C I : Finset (Fin (N + 1))} {H U u : K⟦X⟧} {χ : K}
    {L : Matrix (Fin (N + 1)) (Fin (N + 1)) K} (hL : IsPaddedInverse (mulMat N H) L C I)
    (hmask : LastMaskExtension C I H U u χ) :
    Through N u (U - PowerSeries.C χ * responseCol L (Fin.last N)) := by
  let e : Fin (N + 1) → K := Pi.single (Fin.last N) 1
  have hv := mulVec_eq_of_supp hL hmask.input
  rw [mulMat_mulVec] at hv
  have he : L *ᵥ coeffVec N (H * (u - U)) = L *ᵥ (-χ • e) := by
    apply mulVec_congr_of_rows hL.col_eq_zero
    intro i hi
    exact hmask.output i hi
  have he' : coeffVec N (u - U) = coeffVec N (-(PowerSeries.C χ * responseCol L (Fin.last N))) := by
    rw [← hv, he, Matrix.mulVec_smul, Matrix.mulVec_single_one]
    funext i
    simp [Matrix.col, neg_mul]
  intro n hn
  have hh := congrFun he' (⟨n, by omega⟩ : Fin (N + 1))
  simp only [coeffVec_apply, map_sub, map_neg] at hh ⊢
  linear_combination hh

/-- The physical board size in a two-copy comparison. -/
def twoCopySpan (p w : ℕ) : ℕ := 2 * p + w

/-- The proper input column that is translated to the terminal column. -/
def middleColumn (p w : ℕ) : Fin (twoCopySpan p w + 1) :=
  ⟨p + w, by unfold twoCopySpan; omega⟩

/-- Local matrix input for the last-column identification: both relevant columns start in
their own heads; on the final head the neutral column is the translate of the proper one. -/
structure LastColumnReadout (p w : ℕ)
    (P Q : Matrix (Fin (twoCopySpan p w + 1)) (Fin (twoCopySpan p w + 1)) K) : Prop where
  properBefore : ∀ r : Fin (twoCopySpan p w + 1), (r : ℕ) < p → Q r (middleColumn p w) = 0
  neutralBefore : ∀ r : Fin (twoCopySpan p w + 1),
    (r : ℕ) < 2 * p → P r (Fin.last (twoCopySpan p w)) = 0
  headShift : ∀ r : Fin (twoCopySpan p w + 1), 2 * p ≤ (r : ℕ) →
    P r (Fin.last (twoCopySpan p w)) = Q ⟨(r : ℕ) - p, by omega⟩ (middleColumn p w)

/-- The last-column equality on the physical head gives the shifted series through the
horizon, including the zero coefficients below that head. -/
theorem LastColumnReadout.translate
    {P Q : Matrix (Fin (twoCopySpan p w + 1)) (Fin (twoCopySpan p w + 1)) K}
    (hP : LastColumnReadout p w P Q) :
    Through (twoCopySpan p w) (responseCol P (Fin.last (twoCopySpan p w)))
      (X ^ p * responseCol Q (middleColumn p w)) := by
  intro n hn
  rw [PowerSeries.coeff_X_pow_mul']
  let r : Fin (twoCopySpan p w + 1) := ⟨n, by omega⟩
  change coeff (r : ℕ) (responseCol P (Fin.last (twoCopySpan p w))) = _
  rw [coeff_responseCol]
  by_cases hp : p ≤ n
  · rw [ite_eq_left hp]
    let s : Fin (twoCopySpan p w + 1) := ⟨n - p, by omega⟩
    change _ = coeff (s : ℕ) (responseCol Q (middleColumn p w))
    rw [coeff_responseCol]
    by_cases h : 2 * p ≤ n
    · exact hP.headShift r h
    · rw [hP.neutralBefore r (show n < 2 * p by omega),
        hP.properBefore s (show n - p < p by omega)]
  · rw [ite_eq_right hp, hP.neutralBefore r (show n < 2 * p by omega)]

/-- The neutral last-column response starts at the last head. -/
theorem LastColumnReadout.startsAt
    {P Q : Matrix (Fin (twoCopySpan p w + 1)) (Fin (twoCopySpan p w + 1)) K}
    (hP : LastColumnReadout p w P Q) :
    StartsAt (2 * p) (responseCol P (Fin.last (twoCopySpan p w))) := by
  intro n hn
  let r : Fin (twoCopySpan p w + 1) := ⟨n, by unfold twoCopySpan; omega⟩
  change coeff (r : ℕ) _ = 0
  rw [coeff_responseCol, hP.neutralBefore r hn]

private theorem mulMat_last_of_normalized {v : K⟦X⟧} (hv : constantCoeff v = 1) :
    mulMat N v *ᵥ (Pi.single (Fin.last N) 1 : Fin (N + 1) → K) =
      Pi.single (Fin.last N) 1 := by
  rw [Matrix.mulVec_single_one]
  funext r
  by_cases hr : r = Fin.last N
  · subst r
    simp [Matrix.col, coeff_zero_eq_constantCoeff_apply, hv]
  · have hr' : (r : ℕ) < N := Fin.val_lt_last hr
    simp [Matrix.col, hr, show ¬ N ≤ (r : ℕ) by omega]

/-- For a normalized signal, the finite column of `L` is that of the neutral projection
multiplied by `u`. Multiplication by `H*u` fixes the last monomial through the horizon. -/
theorem last_inverse_col {L : Matrix (Fin (N + 1)) (Fin (N + 1)) K} {H u : K⟦X⟧}
    (hH : constantCoeff H = 1) (hu : constantCoeff u = 1) :
    Through N (responseCol L (Fin.last N)) (u * responseCol (projOpOf L H u) (Fin.last N)) := by
  have hv : constantCoeff (H * u) = 1 := by rw [map_mul, hH, hu, one_mul]
  have hmul : mulMat N u * projOpOf L H u = L * mulMat N (H * u) := by
    unfold projOpOf
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mulMat_mul_inv (show constantCoeff u ≠ 0 by
      rw [hu]; exact one_ne_zero), Matrix.one_mul]
  apply through_iff_coeffVec.mpr
  rw [← mulMat_mulVec, coeffVec_responseCol, coeffVec_responseCol, Matrix.mulVec_mulVec, hmul,
    ← Matrix.mulVec_mulVec, mulMat_last_of_normalized hv]

/-- Replacing `u` by `U` in the last-column correction changes it only by a quadratic term
in the last-head response. That term vanishes through the horizon. -/
theorem replace_unit_in_correction {Q U u : K⟦X⟧} {χ : K} {d : ℕ}
    (hs : StartsAt d Q) (hn : N < d + d)
    (hc : Through N u (U - PowerSeries.C χ * (u * Q))) :
    Through N (u * Q) (U * Q) := by
  have hz := (hs.mul hs).through_zero hn
  have he : Through N (u - U) (-(PowerSeries.C χ * (u * Q))) :=
    (hc.sub (Through.refl U)).trans (Through.of_eq (by ring))
  have hfact : -(PowerSeries.C χ * (u * Q)) * Q =
      -(PowerSeries.C χ * u) * (Q * Q) := by ring
  have hh : Through N ((u - U) * Q) 0 :=
    ((he.mul (Through.refl Q)).trans (Through.of_eq hfact)).trans
      (((Through.refl _).mul hz).trans (Through.of_eq (mul_zero _)))
  intro n hn'
  have h := hh n hn'
  rw [sub_mul, map_sub, map_zero] at h
  exact sub_eq_zero.mp h

/-- The two corrected inputs give the linearized paired weight. The product of the two
last-head responses starts beyond the horizon and contributes no physical coefficient. -/
theorem linearized_weight {H U U' u u' Q Q' : K⟦X⟧} {χ : K} {d : ℕ}
    (hQ : StartsAt d Q) (hQ' : StartsAt d Q') (hn : N < d + d)
    (hu : Through N u (U - PowerSeries.C χ * (u * Q)))
    (hu' : Through N u' (U' - PowerSeries.C χ * (u' * Q'))) :
    Through N (wOf H u u') (wOf H U U' * (1 - PowerSeries.C χ * (Q + Q'))) := by
  have h₁ : Through N u (U * (1 - PowerSeries.C χ * Q)) :=
    (hu.trans ((Through.refl U).sub ((Through.refl _).mul
      (replace_unit_in_correction hQ hn hu)))).trans (Through.of_eq (by ring))
  have h₂ : Through N u' (U' * (1 - PowerSeries.C χ * Q')) :=
    (hu'.trans ((Through.refl U').sub ((Through.refl _).mul
      (replace_unit_in_correction hQ' hn hu')))).trans (Through.of_eq (by ring))
  have hcross := (hQ.mul hQ').through_zero hn
  unfold wOf
  refine ((Through.refl H).mul (h₁.mul h₂)).trans ?_
  have he : H * (U * (1 - PowerSeries.C χ * Q) * (U' * (1 - PowerSeries.C χ * Q'))) =
      H * (U * U') * (1 - PowerSeries.C χ * (Q + Q')) +
        H * (U * U') * (PowerSeries.C χ * PowerSeries.C χ) * (Q * Q') := by ring
  rw [he]
  exact ((Through.refl _).add ((Through.refl _).mul hcross)).trans
    (Through.of_eq (by rw [mul_zero, add_zero]))

/-- The proper paired product in the two actual antidiagonal readings of a proper square. -/
noncomputable def properWeight
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (H : K⟦X⟧) : K⟦X⟧ :=
  wOf H (unitU N L H) (unitU N (antiT L) H)

/-- The paired proper response on a series input. -/
noncomputable def properPairedResponse
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (H f : K⟦X⟧) : K⟦X⟧ :=
  projSeries N L H f + projSeries N (antiT L) H f

/-- The finite form of `eq:gradient` comes from the two actual proper log derivatives.
The only Hall-shift input is the coefficient action on the heat series. -/
theorem proper_paired_hall_derivative (D : Derivation ℤ K K)
    {L : Matrix (Fin (N + 1)) (Fin (N + 1)) K} {C I : Finset (Fin (N + 1))}
    {H f : K⟦X⟧} (hL : IsPaddedInverse (mulMat N H) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last N ∉ I) (hH : constantCoeff H ≠ 0)
    (hHall : Through N (serD D H) (H * f)) :
    Through N (serD D (properWeight L H))
      (properWeight L H * (f - properPairedResponse L H f)) := by
  have hL' := hL.antiT
  rw [antiT_mulMat] at hL'
  have h0' : (0 : Fin (N + 1)) ∉ I.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]
    simpa using hlast
  have hlast' : Fin.last N ∉ C.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]
    simpa using h0
  let U := unitU N L H
  let U' := unitU N (antiT L) H
  let W := properWeight L H
  let P := projSeries N L H f
  let P' := projSeries N (antiT L) H f
  have hU : constantCoeff U ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero _ h0)]
    exact one_ne_zero
  have hU' : constantCoeff U' ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero _ h0')]
    exact one_ne_zero
  have hUU' : constantCoeff (U * U') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hU hU'
  have hW : constantCoeff W ≠ 0 := constantCoeff_wOf hH hU hU'
  have hVar : IsVariation D N H f := fun n hn ↦ hHall n hn.le
  have hlogH : Through N (H⁻¹ * serD D H) f :=
    ((Through.refl H⁻¹).mul hHall).trans (Through.of_eq (by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel H hH, one_mul]))
  have hlogU : Through N (U⁻¹ * serD D U) (-P) := by
    intro n hn
    rw [map_neg]
    exact coeff_log_unit D hL hlast hVar hn
  have hlogU' : Through N (U'⁻¹ * serD D U') (-P') := by
    intro n hn
    rw [map_neg]
    exact coeff_log_unit D hL' hlast' hVar hn
  have hlog : Through N (W⁻¹ * serD D W) (f - (P + P')) := by
    change Through N ((H * (U * U'))⁻¹ * serD D (H * (U * U'))) _
    rw [logDeriv_mul D hH hUU', logDeriv_mul D hU hU']
    exact (hlogH.add (hlogU.add hlogU')).trans (Through.of_eq (by ring))
  have he : W * (W⁻¹ * serD D W) = serD D W := by
    rw [← mul_assoc, PowerSeries.mul_inv_cancel W hW, one_mul]
  exact (Through.of_eq he.symm).trans ((Through.refl W).mul hlog)

private theorem top_monomial_mul {W : K⟦X⟧} (hW : constantCoeff W = 1) :
    Through N (W * X ^ N) (X ^ N) := by
  intro n hn
  rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow]
  by_cases he : n = N
  · subst n
    simp [coeff_zero_eq_constantCoeff_apply, hW]
  · simp [he, show ¬ N ≤ n by omega]

/-- `eq:continuation` for the physical two-copy strip. The named mask and column inputs concern
only the local extension of the terminal head; the weight identity is derived. -/
theorem continuation (Dhall : Derivation ℤ K K) (hw : w < p)
    {H u u' : K⟦X⟧} {χ : K}
    {L₀ L L' : Matrix (Fin (twoCopySpan p w + 1)) (Fin (twoCopySpan p w + 1)) K}
    {C₀ I₀ C I C' I' : Finset (Fin (twoCopySpan p w + 1))}
    (hH : constantCoeff H = 1) (hu : constantCoeff u = 1) (hu' : constantCoeff u' = 1)
    (hproper : IsPaddedInverse (mulMat (twoCopySpan p w) H) L₀ C₀ I₀)
    (hC₀ : 0 ∉ C₀) (hI₀ : Fin.last (twoCopySpan p w) ∉ I₀)
    (hL : IsPaddedInverse (mulMat (twoCopySpan p w) H) L C I)
    (hL' : IsPaddedInverse (mulMat (twoCopySpan p w) H) L' C' I')
    (hMask : LastMaskExtension C I H (unitU (twoCopySpan p w) L₀ H) u χ)
    (hMask' : LastMaskExtension C' I' H (unitU (twoCopySpan p w) (antiT L₀) H) u' χ)
    (hcol : LastColumnReadout p w (projOpOf L H u) (projOp (twoCopySpan p w) L₀ H))
    (hcol' : LastColumnReadout p w (projOpOf L' H u') (projOp (twoCopySpan p w) (antiT L₀) H))
    (hHall : Through (twoCopySpan p w) (serD Dhall H) (H * X ^ (p + w))) :
    Through (twoCopySpan p w) (wOf H u u')
      (properWeight L₀ H - PowerSeries.C χ * X ^ twoCopySpan p w +
        PowerSeries.C χ * X ^ p * serD Dhall (properWeight L₀ H)) := by
  let n := twoCopySpan p w
  let W₀ := properWeight L₀ H
  let f : K⟦X⟧ := X ^ (p + w)
  let j := middleColumn p w
  let Q := responseCol (projOpOf L H u) (Fin.last n)
  let Q' := responseCol (projOpOf L' H u') (Fin.last n)
  let B := responseCol (projOp n L₀ H) j + responseCol (projOp n (antiT L₀) H) j
  have hu_c := (last_mask_correction hL hMask).trans
    ((Through.refl _).sub ((Through.refl _).mul (last_inverse_col hH hu)))
  have hu_c' := (last_mask_correction hL' hMask').trans
    ((Through.refl _).sub ((Through.refl _).mul (last_inverse_col hH hu')))
  have hlin : Through n (wOf H u u') (W₀ * (1 - PowerSeries.C χ * (Q + Q'))) :=
    linearized_weight hcol.startsAt hcol'.startsAt (by dsimp [n, twoCopySpan]; omega) hu_c hu_c'
  have hshift : Through n (Q + Q') (X ^ p * B) := by
    exact (hcol.translate.add hcol'.translate).trans (Through.of_eq (mul_add ..).symm)
  have hp : properPairedResponse L₀ H f = B := by
    unfold properPairedResponse B projSeries responseCol
    rw [show f = X ^ (j : ℕ) from rfl, coeffVec_X_pow j, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one]
  have hgrad := proper_paired_hall_derivative Dhall hproper hC₀ hI₀
    (show constantCoeff H ≠ 0 by rw [hH]; exact one_ne_zero) hHall
  rw [hp] at hgrad
  have hW₀ : constantCoeff W₀ = 1 := by
    have hL₀' := hproper.antiT
    rw [antiT_mulMat] at hL₀'
    have h0' : (0 : Fin (n + 1)) ∉ I₀.map Fin.revPerm.toEmbedding := by
      rw [Finset.mem_map_equiv]
      simpa using hI₀
    simp only [W₀, properWeight, wOf, map_mul, hH,
      constantCoeff_unitU _ _ (hproper.row_eq_zero 0 hC₀),
      constantCoeff_unitU _ _ (hL₀'.row_eq_zero 0 h0'), mul_one]
  have hpow : (X : K⟦X⟧) ^ p * f = X ^ n := by
    rw [show f = X ^ (p + w) from rfl, ← pow_add]
    congr 1
    dsimp [n, twoCopySpan]
    omega
  refine hlin.trans ?_
  have hs : Through n (W₀ * (1 - PowerSeries.C χ * (Q + Q')))
      (W₀ * (1 - PowerSeries.C χ * (X ^ p * B))) :=
    (Through.refl W₀).mul ((Through.refl 1).sub ((Through.refl _).mul hshift))
  refine hs.trans ?_
  rw [show W₀ * (1 - PowerSeries.C χ * (X ^ p * B)) =
    W₀ - PowerSeries.C χ * (W₀ * X ^ n) + PowerSeries.C χ * X ^ p * (W₀ * (f - B)) by
      rw [← hpow]
      ring]
  exact ((Through.refl W₀).sub ((Through.refl _).mul (top_monomial_mul hW₀))).add
    ((Through.refl _).mul hgrad.symm)

/-- The actual Hall derivation of the complete letters, through the terminal degree. -/
noncomputable def continuationHallDer (p w : ℕ) : DerOn LambdaField :=
  extendDer (variationDer (p + w) (twoCopySpan p w + 1))

/-- The derivation used in the terminal correction sends the heat series to `H * X^(p+w)`
at every physical coefficient, including the terminal one. -/
theorem continuationHallDer_heat (hw : w < p) :
    Through (twoCopySpan p w) (serD (continuationHallDer p w) jtSeries)
      (jtSeries * X ^ (p + w)) := by
  intro n hn
  exact isVariation_variationDer (p + w) (twoCopySpan p w + 1) (by omega) n (by omega)

/-- Two continuation formulas with the same monic and Hall derivative preserve agreement
of the proper weights through the physical horizon. -/
theorem common_weight_of_continuation (D : Derivation ℤ K K)
    {W W' W₀ W₀' : K⟦X⟧} {χ : K} (hproper : Through N W₀ W₀')
    (hW : Through N W (W₀ - PowerSeries.C χ * X ^ N + PowerSeries.C χ * X ^ p * serD D W₀))
    (hW' : Through N W' (W₀' - PowerSeries.C χ * X ^ N + PowerSeries.C χ * X ^ p * serD D W₀')) :
    Through N W W' := hW.trans
  (((hproper.sub (Through.refl _)).add ((Through.refl _).mul (hproper.serD D))).trans hW'.symm)

/-- With a restored amplitude `a`, any coefficient outside the homogeneous masks is
either zero or this amplitude. The restoration may be at an input or an output seat. -/
structure RestoredMask (C I : Finset (Fin (N + 1))) (H u : K⟦X⟧) (a : K) : Prop where
  amplitude_ne : a ≠ 0
  unit_ne : constantCoeff u ≠ 0
  input : ∀ i ∉ C, coeffVec N u i = 0 ∨ coeffVec N u i = a
  output : ∀ i ∈ I, coeffVec N (H * u) i = 0 ∨ coeffVec N (H * u) i = a

private theorem subtract_amplitude_derivative (D : Derivation ℤ K K) {a : K} (ha : a ≠ 0)
    {u : K⟦X⟧} {n : ℕ} (h : coeff n u = 0 ∨ coeff n u = a) :
    coeff n (serD D u - PowerSeries.C (D a / a) * u) = 0 := by
  rw [map_sub, coeff_serD, coeff_C_mul]
  rcases h with h | h
  · rw [h, map_zero, mul_zero, sub_zero]
  · rw [h, div_mul_cancel₀ _ ha, sub_self]

/-- The neutral response as a truncated series, including its constant coefficient. -/
noncomputable def neutralResponse (L : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (H u f : K⟦X⟧) : K⟦X⟧ := ofVec N (projOpOf L H u *ᵥ coeffVec N f)

/-- Differentiating a restored signal and removing the logarithmic amplitude gives a
homogeneous masked solve. This proof allows the last degree to be among the tests. -/
theorem neutral_log_derivative (D : Derivation ℤ K K)
    {L : Matrix (Fin (N + 1)) (Fin (N + 1)) K} {C I : Finset (Fin (N + 1))}
    {H u f : K⟦X⟧} {a : K} (hL : IsPaddedInverse (mulMat N H) L C I)
    (hmask : RestoredMask C I H u a) (hHall : Through N (serD D H) (H * f)) :
    Through N (u⁻¹ * serD D u) (-neutralResponse L H u f + PowerSeries.C (D a / a)) := by
  let c := D a / a
  let R := serD D u - PowerSeries.C c * u
  have hRs : ∀ i ∉ C, coeffVec N R i = 0 := by
    intro i hi
    exact subtract_amplitude_derivative D hmask.amplitude_ne (hmask.input i hi)
  have htest (i : Fin (N + 1)) (hi : i ∈ I) :
      coeff (i : ℕ) (H * R) = -coeff (i : ℕ) (H * u * f) := by
    have he := subtract_amplitude_derivative D hmask.amplitude_ne (hmask.output i hi)
    rw [serD_mul, show serD D H * u + H * serD D u - PowerSeries.C c * (H * u) =
      serD D H * u + H * R by dsimp [R]; ring, map_add,
      ((hHall.mul (Through.refl u)) (i : ℕ) (by omega)),
      show H * f * u = H * u * f by ring] at he
    exact eq_neg_of_add_eq_zero_right he
  have hsolve : coeffVec N R = -(L *ᵥ coeffVec N (H * u * f)) := by
    have he := mulVec_eq_of_supp hL hRs
    rw [mulMat_mulVec] at he
    rw [← he, ← Matrix.mulVec_neg]
    apply mulVec_congr_of_rows hL.col_eq_zero
    intro i hi
    exact htest i hi
  have hprod : coeffVec N (u⁻¹ * R) = -(projOpOf L H u *ᵥ coeffVec N f) := by
    rw [← mulMat_mulVec, hsolve, Matrix.mulVec_neg, projOpOf, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, mulMat_mulVec]
  have hseries : u⁻¹ * serD D u = u⁻¹ * R + PowerSeries.C c := by
    have he := PowerSeries.inv_mul_cancel u hmask.unit_ne
    have hdu : serD D u = R + PowerSeries.C c * u := by dsimp [R]; ring
    linear_combination PowerSeries.C c * he + u⁻¹ * hdu
  intro n hn
  let i : Fin (N + 1) := ⟨n, by omega⟩
  have he := congrFun hprod i
  change coeff n (u⁻¹ * R) = -(projOpOf L H u *ᵥ coeffVec N f) i at he
  rw [hseries, map_add, map_add, map_neg, he, neutralResponse, coeff_ofVec_of_lt _ i.isLt]

/-- The homogeneous square and the signal for a single directed neutral reading. -/
structure Reading (N : ℕ) (H : K⟦X⟧) where
  /-- Selected columns of the homogeneous square. -/
  cols : Finset (Fin (N + 1))
  /-- Selected test rows of the homogeneous square. -/
  rows : Finset (Fin (N + 1))
  /-- The inverse padded to the physical board. -/
  inverse : Matrix (Fin (N + 1)) (Fin (N + 1)) K
  /-- The unit signal in this reading. -/
  signal : K⟦X⟧
  /-- The common nonzero value allowed at the restored output seat. -/
  amplitude : K
  padded : IsPaddedInverse (mulMat N H) inverse cols rows
  mask : RestoredMask cols rows H signal amplitude

variable {H : K⟦X⟧}

/-- The projection of the homogeneous inverse in the reading's gauges. -/
noncomputable def Reading.projection (F : Reading N H) : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  projOpOf F.inverse H F.signal

/-- The neutral weight of a pair of readings. -/
noncomputable def Reading.weight (F F' : Reading N H) : K⟦X⟧ :=
  wOf H F.signal F'.signal

/-- The exterior compensated operator of one reading of a pair. -/
noncomputable def Reading.compensated (F F' : Reading N H) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  kOp F.inverse F.signal F'.signal

/-- The positive-row paired projection is the heat response minus the paired log derivative.
The two restored amplitudes disappear on these rows. -/
theorem neutral_pair_hall_readout (D : Derivation ℤ K K) (hH : constantCoeff H ≠ 0)
    (F F' : Reading N H) (i j : Fin (N + 1)) (hi : i ≠ 0)
    (hHall : Through N (serD D H) (H * X ^ (j : ℕ))) :
    coeff (i : ℕ) ((F.weight F')⁻¹ * serD D (F.weight F')) =
      coeff (i : ℕ) (X ^ (j : ℕ) : K⟦X⟧) - (F.projection + F'.projection) i j := by
  let f : K⟦X⟧ := X ^ (j : ℕ)
  have hl := neutral_log_derivative D F.padded F.mask hHall
  have hl' := neutral_log_derivative D F'.padded F'.mask hHall
  have hU : constantCoeff (F.signal * F'.signal) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero F.mask.unit_ne F'.mask.unit_ne
  have hHlog : Through N (H⁻¹ * serD D H) f :=
    ((Through.refl H⁻¹).mul hHall).trans (Through.of_eq (by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel H hH, one_mul]))
  have hi₀ : (i : ℕ) ≠ 0 := fun hm ↦ hi (Fin.ext hm)
  have hin : (i : ℕ) ≤ N := by omega
  unfold Reading.weight wOf
  rw [logDeriv_mul D hH hU, logDeriv_mul D F.mask.unit_ne F'.mask.unit_ne]
  simp only [map_add]
  rw [hHlog _ hin, hl _ hin, hl' _ hin]
  simp only [map_add, map_neg, coeff_C_of_ne_zero hi₀, add_zero, neutralResponse, f,
    coeff_ofVec_fin, coeffVec_X_pow, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply,
    Reading.projection, Matrix.add_apply]
  ring

/-- At positive rows and columns the paired projections are common if the neutral
weights agree through the physical horizon. -/
theorem common_positive_paired_projection (hH : constantCoeff H ≠ 0)
    (F F' G G' : Reading N H) (hW : Through N (F.weight F') (G.weight G'))
    (hall : ∀ j : Fin (N + 1), j ≠ 0 → ∃ D : Derivation ℤ K K,
      Through N (serD D H) (H * X ^ (j : ℕ))) :
    ∀ i j : Fin (N + 1), i ≠ 0 → j ≠ 0 →
      (F.projection + F'.projection) i j = (G.projection + G'.projection) i j := by
  intro i j hi hj
  obtain ⟨D, hD⟩ := hall j hj
  have e := coeff_logDeriv_congr D
    (constantCoeff_wOf hH F.mask.unit_ne F'.mask.unit_ne)
    (constantCoeff_wOf hH G.mask.unit_ne G'.mask.unit_ne) hW i.val (by omega)
  change coeff (i : ℕ) ((F.weight F')⁻¹ * serD D (F.weight F')) =
    coeff (i : ℕ) ((G.weight G')⁻¹ * serD D (G.weight G')) at e
  rw [neutral_pair_hall_readout D hH F F' i j hi hD,
    neutral_pair_hall_readout D hH G G' i j hi hD] at e
  linear_combination -e

/-- For an input restoration the unit column is zero; for an output restoration it is
the constant column of the identity. Both have zero positive entries. -/
theorem Reading.unit_column_positive_zero (F : Reading N H)
    (homogeneous : (∀ i ∈ F.rows, coeffVec N (H * F.signal) i = 0) ∨
      (∀ i ∉ F.cols, coeffVec N F.signal i = 0)) (r : Fin (N + 1)) (hr : r ≠ 0) :
    F.projection r 0 = 0 := by
  have hunit : coeffVec N (1 : K⟦X⟧) = Pi.single (0 : Fin (N + 1)) 1 := by
    simpa using coeffVec_X_pow (0 : Fin (N + 1))
  have hcol : F.projection *ᵥ coeffVec N (1 : K⟦X⟧) =
      mulMat N F.signal⁻¹ *ᵥ (F.inverse *ᵥ coeffVec N (H * F.signal)) := by
    rw [Reading.projection, projOpOf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulMat_mulVec,
      mul_one]
  have he : (F.projection *ᵥ coeffVec N (1 : K⟦X⟧)) r = F.projection r 0 := by
    rw [hunit, Matrix.mulVec_single_one]
    rfl
  rcases homogeneous with h | h
  · rw [mulVec_eq_zero_of_vanish F.padded.col_eq_zero h, Matrix.mulVec_zero] at hcol
    rw [← he, hcol, Pi.zero_apply]
  · have hsol := mulVec_eq_of_supp F.padded h
    rw [mulMat_mulVec] at hsol
    rw [hsol, mulMat_mulVec, PowerSeries.inv_mul_cancel _ F.mask.unit_ne] at hcol
    rw [← he, hcol, hunit, Pi.single_eq_of_ne hr]

/-- The row-zero data needed for completion. Translation by `p` reads the initial head
at positive indices; the cut after `w` gives the other row-zero entries. -/
structure RowZeroReadout (p w : ℕ)
    (P : Matrix (Fin (twoCopySpan p w + 1)) (Fin (twoCopySpan p w + 1)) K) : Prop where
  shift : ∀ (j : Fin (twoCopySpan p w + 1)) (hj : (j : ℕ) ≤ w),
    P 0 j = P ⟨p, by unfold twoCopySpan; omega⟩
      ⟨p + (j : ℕ), by unfold twoCopySpan; omega⟩
  cut : ∀ j : Fin (twoCopySpan p w + 1), w < (j : ℕ) → P 0 j = 0

/-- Row-zero readouts can be applied to the paired sum of two neutral readings. -/
theorem RowZeroReadout.add
    {P Q : Matrix (Fin (twoCopySpan p w + 1)) (Fin (twoCopySpan p w + 1)) K}
    (hp : RowZeroReadout p w P) (hq : RowZeroReadout p w Q) :
    RowZeroReadout p w (P + Q) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Matrix.add_apply, Matrix.add_apply, hp.shift j hj, hq.shift j hj]
  · rw [Matrix.add_apply, hp.cut j hj, hq.cut j hj, add_zero]

/-- Positive rows and columns determine the entire paired sum under the initial-head readout
and scalar unit-column conditions. Even the corner `(0,0)` is read at positive indices. -/
theorem complete_paired_projection (hp : 0 < p)
    {A B : Matrix (Fin (twoCopySpan p w + 1)) (Fin (twoCopySpan p w + 1)) K}
    (hA : RowZeroReadout p w A) (hB : RowZeroReadout p w B)
    (positive : ∀ i j, i ≠ 0 → j ≠ 0 → A i j = B i j)
    (unitA : ∀ i, i ≠ 0 → A i 0 = 0) (unitB : ∀ i, i ≠ 0 → B i 0 = 0) : A = B := by
  ext i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : (j : ℕ) ≤ w
    · rw [hA.shift j hj, hB.shift j hj]
      apply positive
      · intro he
        exact hp.ne' (congrArg Fin.val he)
      · intro he
        have := congrArg Fin.val he
        change p + (j : ℕ) = 0 at this
        omega
    · rw [hA.cut j (by omega), hB.cut j (by omega)]
  · by_cases hj : j = 0
    · subst j
      rw [unitA i hi, unitB i hi]
    · exact positive i j hi hj

/-- Once the projection sums and weights are common, compensation gives the same sum of
exterior operators. Only the inverse weight coefficients through the horizon enter. -/
theorem common_compensated_pair_of_projection (hH : constantCoeff H ≠ 0)
    (F F' G G' : Reading N H) (hW : Through N (F.weight F') (G.weight G'))
    (hP : F.projection + F'.projection = G.projection + G'.projection) :
    F.compensated F' + F'.compensated F = G.compensated G' + G'.compensated G := by
  have hf := kOp_pair F.inverse F'.inverse hH F.mask.unit_ne F'.mask.unit_ne
  have hg := kOp_pair G.inverse G'.inverse hH G.mask.unit_ne G'.mask.unit_ne
  have he : mulMat N (F.weight F')⁻¹ = mulMat N (G.weight G')⁻¹ :=
    mulMat_congr (coeff_inv_congr (constantCoeff_wOf hH F.mask.unit_ne F'.mask.unit_ne)
      (constantCoeff_wOf hH G.mask.unit_ne G'.mask.unit_ne) hW)
  unfold Reading.compensated
  rw [← hf.1, ← hf.2, ← hg.1, ← hg.2, ← Matrix.add_mul, ← Matrix.add_mul]
  change (F.projection + F'.projection) * mulMat N (F.weight F')⁻¹ =
    (G.projection + G'.projection) * mulMat N (G.weight G')⁻¹
  rw [he, hP]

/-- Common neutral weights, the row-zero head readouts, and scalar unit columns give
both full sums of `lem:continuation`. -/
theorem common_neutral_pairs (hp : 0 < p) (hH : constantCoeff H ≠ 0)
    (F F' G G' : Reading (twoCopySpan p w) H)
    (hW : Through (twoCopySpan p w) (F.weight F') (G.weight G'))
    (hall : ∀ j : Fin (twoCopySpan p w + 1), j ≠ 0 → ∃ D : Derivation ℤ K K,
      Through (twoCopySpan p w) (serD D H) (H * X ^ (j : ℕ)))
    (hF : RowZeroReadout p w (F.projection + F'.projection))
    (hG : RowZeroReadout p w (G.projection + G'.projection))
    (unitF : ∀ i, i ≠ 0 → (F.projection + F'.projection) i 0 = 0)
    (unitG : ∀ i, i ≠ 0 → (G.projection + G'.projection) i 0 = 0) :
    (F.projection + F'.projection = G.projection + G'.projection) ∧
      (F.compensated F' + F'.compensated F = G.compensated G' + G'.compensated G) := by
  have hP := complete_paired_projection hp hF hG
    (common_positive_paired_projection hH F F' G G' hW hall) unitF unitG
  exact ⟨hP, common_compensated_pair_of_projection hH F F' G G' hW hP⟩

/-- Every positive monomial has a Hall variation through the complete physical board. -/
theorem exists_full_hall_variation (j : Fin (N + 1)) (hj : j ≠ 0) :
    ∃ D : DerOn LambdaField, Through N (serD D jtSeries) (jtSeries * X ^ (j : ℕ)) := by
  have hpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
  exact ⟨extendDer (variationDer j (N + 1)),
    fun n hn ↦ isVariation_variationDer j (N + 1) hpos n (by omega)⟩

/-- Two decompositions into the same full input and output spaces agree on positive rows
when the intersection of those spaces is the scalar line. -/
theorem positive_rows_of_scalar_intersection
    (A B : Submodule K (Fin (N + 1) → K)) {P Q : Matrix (Fin (N + 1)) (Fin (N + 1)) K}
    (hP : ∀ x, P *ᵥ x ∈ A ∧ x - P *ᵥ x ∈ B)
    (hQ : ∀ x, Q *ᵥ x ∈ A ∧ x - Q *ᵥ x ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ c : K, x = c • (Pi.single 0 1 : Fin (N + 1) → K)) :
    ∀ i j, i ≠ 0 → P i j = Q i j := by
  intro i j hi
  let x : Fin (N + 1) → K := Pi.single j 1
  have hA : P *ᵥ x - Q *ᵥ x ∈ A := A.sub_mem (hP x).1 (hQ x).1
  have hB : P *ᵥ x - Q *ᵥ x ∈ B := by
    rw [show P *ᵥ x - Q *ᵥ x = (x - Q *ᵥ x) - (x - P *ᵥ x) by abel]
    exact B.sub_mem (hQ x).2 (hP x).2
  obtain ⟨c, hc⟩ := inter _ hA hB
  have he := congrFun hc i
  simp only [x, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col, Pi.smul_apply,
    Pi.single_eq_of_ne hi, smul_zero] at he
  exact sub_eq_zero.mp he

/-- Neutral projection motion in the restored gauges. The logarithmic amplitude contributes
only a scalar multiplication, which cancels in the commutator. -/
theorem neutral_projection_motion (D : Derivation ℤ K K) (F : Reading N H) {f : K⟦X⟧}
    (hHall : Through N (serD D H) (H * f)) :
    matD D F.projection =
      mulMat N (neutralResponse F.inverse H F.signal f) * F.projection -
        F.projection * mulMat N (neutralResponse F.inverse H F.signal f) +
        F.projection * mulMat N f * (1 - F.projection) := by
  let u := F.signal
  let L := F.inverse
  let c := D F.amplitude / F.amplitude
  let Pf := neutralResponse L H u f
  let q := Pf - PowerSeries.C c
  let A := mulMat N u⁻¹
  let B := mulMat N (H * u)
  let T := mulMat N f
  let S := mulMat N q
  have hu : constantCoeff u ≠ 0 := F.mask.unit_ne
  have hq : Through N (u⁻¹ * serD D u) (-q) :=
    (neutral_log_derivative D F.padded F.mask hHall).trans (Through.of_eq (by dsimp [q]; ring))
  have hDA : matD D A = S * A := by
    change matD D (mulMat N u⁻¹) = mulMat N q * mulMat N u⁻¹
    rw [matD_mulMat, serD_inv D hu, ← mulMat_mul]
    apply mulMat_congr
    intro n hn
    rw [show -(u⁻¹ * u⁻¹ * serD D u) = -(u⁻¹ * (u⁻¹ * serD D u)) by ring, map_neg,
      ((Through.refl u⁻¹).mul hq) n hn, mul_neg, map_neg, neg_neg, mul_comm]
  have hdu : Through N (serD D u) (u * (-q)) :=
    (Through.of_eq (show serD D u = u * (u⁻¹ * serD D u) by
      rw [← mul_assoc, PowerSeries.mul_inv_cancel u hu, one_mul])).trans
      ((Through.refl u).mul hq)
  have hDV : Through N (serD D (H * u)) (H * u * (f - q)) := by
    rw [serD_mul]
    exact ((hHall.mul (Through.refl u)).add ((Through.refl H).mul hdu)).trans
      (Through.of_eq (by ring))
  have hDB : matD D B = B * (T - S) := by
    dsimp only [B, T, S]
    rw [matD_mulMat, ← mulMat_sub, ← mulMat_mul]
    exact mulMat_congr hDV
  have hBA : B * A = mulMat N H := mulMat_mul_inv_mul H u hu
  have hDL : matD D L = -(L * (B * A * T) * L) := by
    rw [hBA, ← mulMat_mul]
    refine F.padded.matD_eq_of_agree D fun i _ j _ ↦ ?_
    rw [matD_mulMat, mulMat_apply, mulMat_apply]
    split_ifs
    · simpa only [coeff_serD] using hHall ((i : ℕ) - (j : ℕ)) (by omega)
    · rfl
  have hDprod : matD D (A * L * B) =
      (S * A) * L * B + A * (-(L * (B * A * T) * L)) * B + A * L * (B * (T - S)) := by
    rw [matD_mul D (A * L) B, matD_mul D A L, hDA, hDL, hDB, Matrix.add_mul]
  have hmotion := gauged_projection_motion A L B T S (mulMat_commute f u⁻¹)
  have hS : S = mulMat N Pf - c • 1 := by
    dsimp only [S, q]
    rw [mulMat_sub, SkewRestorationClock.Domino.mulMat_C']
  change matD D (A * L * B) =
    mulMat N Pf * (A * L * B) - (A * L * B) * mulMat N Pf + (A * L * B) * T * (1 - (A * L * B))
  rw [hDprod, hmotion, hS, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  abel

private theorem projection_column_at_cut {L : Matrix (Fin (N + 1)) (Fin (N + 1)) K}
    {H u : K⟦X⟧} (hV : constantCoeff (H * u) = 1) {r c : Fin (N + 1)} (hr : r ≤ c)
    (cut : ∀ i j, i ≤ c → c < j → L i j = 0) :
    projOpOf L H u r c = (mulMat N u⁻¹ * L) r c := by
  let M := mulMat N u⁻¹ * L
  change (M * mulMat N (H * u)) r c = M r c
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [mulMat_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      hV, mul_one]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [mulMat_apply, ite_eq_right (not_le_of_gt (show (j : ℕ) < c from hj)), mul_zero]
    · have he : M r j = 0 := by
        change (mulMat N u⁻¹ * L) r j = 0
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i ≤ r
        · rw [cut i j (hi.trans hr) hj, mul_zero]
        · rw [mulMat_apply, ite_eq_right (show ¬ (i : ℕ) ≤ r from hi), zero_mul]
      rw [he, zero_mul]
  · simp

private theorem gauged_column_interval (L : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (g : K⟦X⟧) (s r c : Fin (N + 1)) (before : ∀ i < s, L i c = 0) :
    (mulMat N g * L) r c =
      ∑ i ∈ Finset.Icc s r, coeff ((r : ℕ) - (i : ℕ)) g * L i c := by
  rw [Matrix.mul_apply]
  have he :
      (∑ i ∈ Finset.Icc s r, mulMat N g r i * L i c) =
        ∑ i : Fin (N + 1), mulMat N g r i * L i c := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    by_cases hs : i < s
    · rw [before i hs, mul_zero]
    · have hr : ¬ i ≤ r := fun h ↦ hi (Finset.mem_Icc.mpr ⟨le_of_not_gt hs, h⟩)
      rw [mulMat_apply, ite_eq_right (show ¬ (i : ℕ) ≤ r from hr), zero_mul]
  rw [← he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mulMat_apply, ite_eq_left (show (i : ℕ) ≤ r from (Finset.mem_Icc.mp hi).2)]

/-- The local last-column constructor. Matching the two inverse columns on their heads,
the two cut boundaries, and the low unit gauges suffices for the translated projection
readout. No equality of full projections is assumed. -/
theorem last_readout_of_inverse_blocks
    {L L₀ : Matrix (Fin (twoCopySpan p w + 1)) (Fin (twoCopySpan p w + 1)) K}
    {H U u : K⟦X⟧} (hH : constantCoeff H = 1)
    (hU : constantCoeff U = 1) (hu : constantCoeff u = 1) (gauges : Through w u U)
    (beforeLast : ∀ i : Fin (twoCopySpan p w + 1), (i : ℕ) < 2 * p →
      L i (Fin.last (twoCopySpan p w)) = 0)
    (beforeProper : ∀ i : Fin (twoCopySpan p w + 1), (i : ℕ) < p →
      L₀ i (middleColumn p w) = 0)
    (afterProper : ∀ i j, i ≤ middleColumn p w → middleColumn p w < j → L₀ i j = 0)
    (block : ∀ (i : Fin (twoCopySpan p w + 1)) (_ : p ≤ (i : ℕ)) (hi : (i : ℕ) ≤ p + w),
      L ⟨(i : ℕ) + p, by unfold twoCopySpan; omega⟩ (Fin.last (twoCopySpan p w)) =
        L₀ i (middleColumn p w)) :
    LastColumnReadout p w (projOpOf L H u) (projOpOf L₀ H U) := by
  let n := twoCopySpan p w
  let m := middleColumn p w
  let k : Fin (n + 1) := ⟨p, by dsimp [n, twoCopySpan]; omega⟩
  let k' : Fin (n + 1) := ⟨2 * p, by dsimp [n, twoCopySpan]; omega⟩
  have hV : constantCoeff (H * u) = 1 := by simp [hH, hu]
  have hV₀ : constantCoeff (H * U) = 1 := by simp [hH, hU]
  have hnolast : ∀ i j : Fin (n + 1), i ≤ Fin.last n → Fin.last n < j → L i j = 0 := by
    intro i j _ hj
    have h := Fin.lt_def.mp hj
    simp only [Fin.val_last] at h
    omega
  have hg : Through w u⁻¹ U⁻¹ := coeff_inv_congr
    (by rw [hu]; exact one_ne_zero) (by rw [hU]; exact one_ne_zero) gauges
  have hbefore : ∀ i < k, L₀ i m = 0 := beforeProper
  have hbefore' : ∀ i < k', L i (Fin.last n) = 0 := beforeLast
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [projection_column_at_cut hV₀ (show r ≤ m from by change (r : ℕ) ≤ p + w; omega)
      afterProper, gauged_column_interval L₀ U⁻¹ k _ _ hbefore]
    apply Finset.sum_eq_zero
    intro i hi
    have h := Finset.mem_Icc.mp hi
    have h₁ : p ≤ (i : ℕ) := h.1
    have h₂ : (i : ℕ) ≤ r := h.2
    omega
  · intro r hr
    rw [projection_column_at_cut hV (Fin.le_last r) hnolast,
      gauged_column_interval L u⁻¹ k' _ _ hbefore']
    apply Finset.sum_eq_zero
    intro i hi
    have h := Finset.mem_Icc.mp hi
    have h₁ : 2 * p ≤ (i : ℕ) := h.1
    have h₂ : (i : ℕ) ≤ r := h.2
    omega
  · intro r hr
    let r₀ : Fin (n + 1) := ⟨(r : ℕ) - p, by omega⟩
    have hr₀ : r₀ ≤ m := by
      change (r : ℕ) - p ≤ p + w
      have h := r.isLt
      dsimp [n, twoCopySpan] at h
      omega
    rw [projection_column_at_cut hV (Fin.le_last r) hnolast,
      projection_column_at_cut hV₀ hr₀ afterProper,
      gauged_column_interval L u⁻¹ k' _ _ hbefore',
      gauged_column_interval L₀ U⁻¹ k _ _ hbefore]
    refine Finset.sum_bij (fun i _ ↦ (⟨(i : ℕ) - p, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_
    · intro i hi
      have h₁ : 2 * p ≤ (i : ℕ) := (Finset.mem_Icc.mp hi).1
      have h₂ : (i : ℕ) ≤ r := (Finset.mem_Icc.mp hi).2
      apply Finset.mem_Icc.mpr
      exact ⟨show p ≤ (i : ℕ) - p by omega, show (i : ℕ) - p ≤ (r : ℕ) - p by omega⟩
    · intro i hi j hj hij
      have h₁ : 2 * p ≤ (i : ℕ) := (Finset.mem_Icc.mp hi).1
      have h₂ : 2 * p ≤ (j : ℕ) := (Finset.mem_Icc.mp hj).1
      have he := congrArg Fin.val hij
      change (i : ℕ) - p = (j : ℕ) - p at he
      exact Fin.ext (by omega)
    · intro i hi
      have h₁ : p ≤ (i : ℕ) := (Finset.mem_Icc.mp hi).1
      have h₂ : (i : ℕ) ≤ (r : ℕ) - p := (Finset.mem_Icc.mp hi).2
      let j : Fin (n + 1) := ⟨(i : ℕ) + p, by omega⟩
      exact ⟨j, Finset.mem_Icc.mpr
        ⟨show 2 * p ≤ (i : ℕ) + p by omega, show (i : ℕ) + p ≤ r by omega⟩,
        Fin.ext (Nat.add_sub_cancel _ _)⟩
    · intro i hi
      let j : Fin (n + 1) := ⟨(i : ℕ) - p, by omega⟩
      have h₁ : 2 * p ≤ (i : ℕ) := (Finset.mem_Icc.mp hi).1
      have h₂ : (i : ℕ) ≤ r := (Finset.mem_Icc.mp hi).2
      have hm : (r : ℕ) ≤ 2 * p + w := by have h := r.isLt; dsimp [n, twoCopySpan] at h; omega
      have hj : (j : ℕ) = (i : ℕ) - p := rfl
      have hb := block j (by omega) (by omega)
      have he : (⟨(j : ℕ) + p, by omega⟩ : Fin (n + 1)) = i := by
        apply Fin.ext
        change (j : ℕ) + p = (i : ℕ)
        omega
      rw [he] at hb
      change coeff ((r : ℕ) - i) u⁻¹ * L i (Fin.last n) =
        coeff ((r : ℕ) - p - (j : ℕ)) U⁻¹ * L₀ j m
      rw [hg _ (by omega), hb, show (r : ℕ) - i = (r : ℕ) - p - (j : ℕ) by omega]

/-- The last-mask solve already supplies low-gauge equality when the terminal inverse
column vanishes on the low rows. -/
theorem LastMaskExtension.low_unit_agreement
    {H U u : K⟦X⟧} {χ : K} {C I : Finset (Fin (N + 1))}
    {L : Matrix (Fin (N + 1)) (Fin (N + 1)) K} (hmask : LastMaskExtension C I H U u χ)
    (hL : IsPaddedInverse (mulMat N H) L C I) (hw : w ≤ N)
    (before : ∀ i : Fin (N + 1), (i : ℕ) ≤ w → L i (Fin.last N) = 0) : Through w u U := by
  intro n hn
  let i : Fin (N + 1) := ⟨n, by omega⟩
  have he := last_mask_correction hL hmask n (by omega)
  rw [map_sub, coeff_C_mul] at he
  have he₀ : coeff n (responseCol L (Fin.last N)) = 0 := by
    change coeff (i : ℕ) (responseCol L (Fin.last N)) = 0
    rw [coeff_responseCol, before i hn]
  rwa [he₀, mul_zero, sub_zero] at he

/-- For either orientation of restoration, the neutral response at the unit input is a
scalar series. -/
theorem Reading.unit_response_scalar (F : Reading N H)
    (homogeneous : (∀ i ∈ F.rows, coeffVec N (H * F.signal) i = 0) ∨
      (∀ i ∉ F.cols, coeffVec N F.signal i = 0)) :
    ∃ a : K, neutralResponse F.inverse H F.signal 1 = PowerSeries.C a := by
  refine ⟨F.projection 0 0, ?_⟩
  ext n
  by_cases hn : n < N + 1
  · have hunit : coeffVec N (1 : K⟦X⟧) = Pi.single (0 : Fin (N + 1)) 1 := by
      simpa using coeffVec_X_pow (0 : Fin (N + 1))
    let i : Fin (N + 1) := ⟨n, hn⟩
    rw [neutralResponse, hunit, Matrix.mulVec_single_one, coeff_ofVec_of_lt _ hn]
    change F.projection i 0 = coeff n (PowerSeries.C (F.projection 0 0))
    by_cases h : n = 0
    · subst n
      simp [coeff_C, i]
    · rw [coeff_C_of_ne_zero h]
      exact F.unit_column_positive_zero homogeneous i (fun hi ↦ h (congrArg Fin.val hi))
  · rw [neutralResponse, coeff_ofVec_of_not_lt _ hn, coeff_C_of_ne_zero (by omega)]

/-- The right side of the neutral motion equation vanishes on the unit input. -/
theorem neutral_motion_unit_zero (F : Reading N H)
    (homogeneous : (∀ i ∈ F.rows, coeffVec N (H * F.signal) i = 0) ∨
      (∀ i ∉ F.cols, coeffVec N F.signal i = 0)) :
    mulMat N (neutralResponse F.inverse H F.signal 1) * F.projection -
      F.projection * mulMat N (neutralResponse F.inverse H F.signal 1) +
      F.projection * mulMat N (1 : K⟦X⟧) * (1 - F.projection) = 0 := by
  have hid : F.projection * F.projection = F.projection :=
    projOpOf_idem F.inverse H F.signal F.padded.mul_mul_self F.mask.unit_ne
  obtain ⟨a, ha⟩ := F.unit_response_scalar homogeneous
  simp only [ha, SkewRestorationClock.Domino.mulMat_C', Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, sub_self, zero_add, mulMat_one, Matrix.mul_sub, hid]

end NeutralContinuation
end SkewRestorationTensor
