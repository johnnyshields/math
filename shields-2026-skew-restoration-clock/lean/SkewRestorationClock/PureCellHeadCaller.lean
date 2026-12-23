/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.PureCellFreeGrid
import SkewRestorationClock.CentralBandLaurent
import SkewRestorationClock.OrdinaryZeroPencil

/-!
# The original singly and doubly free head entrances

The cut at the end of the first full period is separate from the cut at the
end of the first head. The complete inverse supplies a protected zero column
prefix. For a vacant first head the second-period affine coefficients follow
from the original square, whereas a full child needs its actual bordered
proper-low receipt. The head pencil is read only after taking the regular
part of the original paired diagonal identity.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationClock

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField cohLetters rowPos colPos)
open SkewCoframeRigidity.FixedCap (letterField letterDeriv_apply_letter letterDeriv_mul)
open WithZero (exp)

noncomputable section

noncomputable local instance (priority := 1100) headCallerIntModule : Module ℤ CohField :=
  Algebra.toModule

private theorem vacant_boundary_is_strict {D : Diagram} {q S l : ℕ}
    (h : GridBoundaryReturn D q S l)
    (hw : ¬ PlacedPositiveComponent (chartBeta D) q (q + S)) :
    HasPhysicalSquareCutBefore D (q + l) := by
  classical
  change (if decide (PlacedPositiveComponent (chartBeta D) q (q + S)) then
    CellSlotPrivateCut (chartBeta D) q S l else HasPhysicalSquareCutBefore D (q + l)) at h
  simpa [hw] using h

/-- The entire first-period weak solve at a free first grid is bounded by
true cuts before `p` and `2p`. In particular `p+w+1` was not substituted
for the actual terminal boundary of the first band. -/
theorem free_first_period_true_cuts {D : Diagram} {p S : ℕ}
    (hf : IsFreeGridHead D 0 p S)
    (h₀ : GridBoundaryReturn D 0 S p) (h₁ : GridBoundaryReturn D p S p) :
    HasPhysicalSquareCutBefore D p ∧ HasPhysicalSquareCutBefore D (2 * p) := by
  have hl := vacant_boundary_is_strict h₀ hf.1
  have hm : ¬ PlacedPositiveComponent (chartBeta D) p (p + S) := by
    simpa only [Nat.zero_add] using hf.2
  have hr := vacant_boundary_is_strict h₁ hm
  rw [show p + p = 2 * p by omega] at hr
  exact ⟨by simpa only [Nat.zero_add] using hl, hr⟩

private theorem head_aligned_cut {D : Diagram} {N a : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (ha : HasPhysicalSquareCutBefore D a) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hD i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hD i).val) a := by
  intro i
  change (wholeProperRows (cellProfile D).2 hD i).val < a ↔
    (wholeProperCols (cellProfile D).2 hD i).val < a
  rw [grid_row_coordinates, grid_col_coordinates]
  exact ha i

private theorem head_gauge_lower {N : ℕ} (C : PhysicalCoframeCap N) :
    (C.gauge : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField).IsLowerTriangular := by
  intro i j hij
  change Shields.toeplitzLower C.coefficients (N + 1) i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (show i.val < j.val from hij))]

private theorem original_whole_normalized_cut {D : Diagram} {N a : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (ha : HasPhysicalSquareCutBefore D a) :
    HasPhysicalInverseCut (wholePhysicalCoframeCap (cellProfile D).2 hD).normalized a := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hD
  let rows := wholeProperRows P hD
  let cols := wholeProperCols P hD
  let V := wholeProperInverse P
  have hu := whole_proper_inverse_laws P hD
  have hcut := head_aligned_cut hD ha
  have hP : HasPhysicalInverseCut C.negativeInverse a := by
    change HasPhysicalInverseCut (wholePhysicalCoframeCap P hD).negativeInverse a
    rw [grid_whole_inverse_eq P hD]
    exact physical_embedded_inverse_has_cut rows cols V a hcut hu.1 hu.2
  exact normalized_physical_cut C.gauge (head_gauge_lower C) C.negativeInverse hP

/-- Protected zero prefix of the complete physical response: a square cut in
the original retained flags kills every earlier output of the marked input.
This exact statement is stronger than a regular-part vanishing. -/
theorem original_head_driver_zero_before_cut {D : Diagram} {N p : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore D p) (t : Fin (N + 1)) (ht : p ≤ t.val) :
    ∀ k < p, columnCoefficients
      ((wholePhysicalCoframeCap (cellProfile D).2 hD).normalized *ᵥ Pi.single t 1) k = 0 := by
  let Q := (wholePhysicalCoframeCap (cellProfile D).2 hD).normalized
  have hQ := original_whole_normalized_cut hD hcut
  intro k hk
  by_cases hlt : k < N + 1
  · rw [columnCoefficients, dite_eq_left hlt, Matrix.mulVec_single_one]
    change Q (⟨k, hlt⟩ : Fin (N + 1)) t = 0
    exact hQ _ _ hk ht
  · exact dite_eq_right hlt

private theorem head_deriv_mem_other (S t : ℕ) {x : CohField} (hx : x ∈ centralOtherRaws S) :
    rawLetterDerivation t x ∈ centralOtherRaws S := by
  let K := centralOtherRaws S
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨j, _, rfl⟩ := hx
    rw [raw_letter_derivation_apply, letterDeriv_apply_letter]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  | one => rw [Derivation.map_one_eq_zero]; exact K.zero_mem
  | add x y _ _ hdx hdy => rw [map_add]; exact K.add_mem hdx hdy
  | neg x _ hdx => rw [map_neg]; exact K.neg_mem hdx
  | mul x y hx hy hdx hdy =>
    simp only [raw_letter_derivation_apply, letterDeriv_mul]
    exact K.add_mem (K.mul_mem hx hdy) (K.mul_mem hy hdx)
  | inv x hx hdx =>
    rw [(rawLetterDerivation t).leibniz_inv, smul_eq_mul]
    exact K.mul_mem (K.neg_mem (K.pow_mem (K.inv_mem hx) _)) hdx

private theorem head_anchor_deriv_other {S : ℕ} (t : ℕ) {χ γ : CohField}
    (hχ : χ = cohLetters S + γ) (hγ : γ ∈ centralOtherRaws S) :
    rawLetterDerivation t χ ∈ centralOtherRaws S := by
  rw [hχ, map_add]
  apply (centralOtherRaws S).add_mem _ (head_deriv_mem_other S t hγ)
  rw [raw_letter_derivation_apply, letterDeriv_apply_letter]
  split_ifs
  · exact (centralOtherRaws S).one_mem
  · exact (centralOtherRaws S).zero_mem

/-- At one actual full child, the Laurent normal is its true Schur complement.
Both actual coframe vectors retain their bordering coordinate. The omitted
raw field supplies the derivative for every tied positive spectator. -/
theorem actual_head_anchor_receipt {I : Type*} [Fintype I] [DecidableEq I]
    {S : ℕ} (hS : 0 < S) (rows cols : (I ⊕ Unit) ↪ Fin (S + 1))
    (hr : rows (Sum.inr ()) = Fin.last S) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    let H := physicalRawMatrix (S + 1)
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun i => H (rows (Sum.inr ())) (cols (Sum.inl i))
    let χ := anchorSchur B b v (H (rows (Sum.inr ())) (cols (Sum.inr ())))
    let R := windowSeries (placedAnchorOutput cols B b)
    let L := windowSeries (fun j => placedAnchorInput rows B v j.rev)
    (∃ γ : CohField, γ ∈ centralOtherRaws S ∧ χ = cohLetters S + γ) ∧ χ ≠ 0 ∧
      centralInfinity S χ = exp 1 ∧ (∀ t, rawLetterDerivation t χ ∈ centralOtherRaws S) ∧
      (∀ i j, coframeTensor S R L i j ∈ centralOtherRaws S) := by
  dsimp only
  obtain ⟨⟨γ, hγ, hχ⟩, hnum⟩ := actual_anchor_laurent_data S hS rows cols hr hc B hAB
  have hval := central_infinity_anchor S _ γ hχ hγ
  refine ⟨⟨γ, hγ, hχ⟩, ?_, hval, fun t => head_anchor_deriv_other t hχ hγ, hnum⟩
  rintro h0
  rw [h0, map_zero] at hval
  exact WithZero.exp_ne_zero hval.symm

/-- A vacant first grid pays the complete affine second band and the regular
moving connection, directly from its two original cuts. -/
theorem free_first_head_laurent_driver {D : Diagram} {N p S : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hp : 0 < p) (hpS : p ≤ S)
    (hf : IsFreeGridHead D 0 p S)
    (h₀ : GridBoundaryReturn D 0 S p) (h₁ : GridBoundaryReturn D p S p)
    (χ γ : CohField) (hχ : χ = cohLetters S + γ) (hγ : γ ∈ centralOtherRaws S) (hχ0 : χ ≠ 0)
    (t : Fin (N + 1)) (ht : p ≤ t.val) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hD
    let b := columnCoefficients (C.normalized *ᵥ Pi.single t 1)
    CentralFirstBandAffine C p S χ ∧
      (∀ i < p, b i = 0) ∧ (∀ i < 2 * p, centralInfinity S (b i) ≤ 1) ∧
      (∀ i < 2 * p, centralInfinity S (Shields.recipCoeff C.coefficients i) ≤
        exp (if i < p then 0 else 1 : ℤ)) := by
  obtain ⟨hl, hr⟩ := free_first_period_true_cuts hf h₀ h₁
  let C := wholePhysicalCoframeCap (cellProfile D).2 hD
  have hshape : CentralFirstBandAffine C p S χ :=
    whole_central_first_band_affine_free hD hp hpS hl hr χ γ hχ hγ hχ0
  have hval := central_infinity_anchor S χ γ hχ hγ
  have hin := central_driver_prefix_bounds C t hp ht hpS χ hval
    (head_anchor_deriv_other t.val hχ hγ) (whole_central_initial_coefficients_low hD hl) hshape
  exact ⟨hshape, hin⟩

/-- In the singly free first pair the opposite direction supplies the
protected high seed at `p`. The actual right cut is after its terminal input;
the direction's complete positive-raw columns vanish strictly before `p`. -/
theorem first_single_free_protected_high_seed {D : Diagram} {N p S : ℕ}
    (hDr : (cellProfile (rotate D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hf : IsFreeGridHead D 0 p S) (ho : ¬ IsFreeGridHead (rotate D) 0 p S)
    (h₀ : GridBoundaryReturn D 0 S p) (h₁ : GridBoundaryReturn D p S p) :
    HasPhysicalSquareCutBefore D p ∧ HasPhysicalSquareCutBefore D (2 * p) ∧
      PlacedPositiveComponent (chartBeta (rotate D)) p (p + S) ∧
      HasPhysicalSquareCutBefore (rotate D) p ∧
      HasPhysicalSquareCutBefore (rotate D) (p + (S + 1)) ∧
      ∀ t : Fin (N + 1), p ≤ t.val → ∀ k < p, columnCoefficients
        ((wholePhysicalCoframeCap (cellProfile (rotate D)).2 hDr).normalized *ᵥ Pi.single t 1) k =
          0 := by
  obtain ⟨hl, hr⟩ := free_first_period_true_cuts hf h₀ h₁
  have placed := first_single_free_other_starts ho
  have hchild := placed
  obtain ⟨_, _, _, _, _, before, after, _⟩ := hchild
  have hb : HasPhysicalSquareCutBefore (rotate D) p := before
  have ha : HasPhysicalSquareCutBefore (rotate D) (p + S + 1) := after
  rw [Nat.add_assoc] at ha
  exact ⟨hl, hr, placed, hb, ha, fun t ht => original_head_driver_zero_before_cut hDr hb t ht⟩

/-- The two actually free first bands have independent square cuts at `2p`.
Both moving connections are regular through the second band in the same
original Laurent coordinate. -/
theorem double_free_first_head_laurent_drivers {D : Diagram} {N p S : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hDr : (cellProfile (rotate D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hpS : p ≤ S)
    (hf : IsFreeGridHead D 0 p S) (hr : IsFreeGridHead (rotate D) 0 p S)
    (h₀ : GridBoundaryReturn D 0 S p ∧ GridBoundaryReturn (rotate D) 0 S p)
    (h₁ : GridBoundaryReturn D p S p ∧ GridBoundaryReturn (rotate D) p S p)
    (χ γ : CohField) (hχ : χ = cohLetters S + γ) (hγ : γ ∈ centralOtherRaws S) (hχ0 : χ ≠ 0)
    (t : Fin (N + 1)) (ht : p ≤ t.val) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hD
    let Cr := wholePhysicalCoframeCap (cellProfile (rotate D)).2 hDr
    let b := columnCoefficients (C.normalized *ᵥ Pi.single t 1)
    let br := columnCoefficients (Cr.normalized *ᵥ Pi.single t 1)
    CentralFirstBandAffine C p S χ ∧ CentralFirstBandAffine Cr p S χ ∧
      (∀ k < p, b k = 0 ∧ br k = 0) ∧
      (∀ k < 2 * p, centralInfinity S (b k) ≤ 1 ∧ centralInfinity S (br k) ≤ 1) := by
  obtain ⟨hfA, hf₀, hfR, _⟩ := free_first_head_laurent_driver hD hp hpS hf h₀.1 h₁.1
    χ γ hχ hγ hχ0 t ht
  obtain ⟨hrA, hr₀, hrR, _⟩ := free_first_head_laurent_driver hDr hp hpS hr h₀.2 h₁.2
    χ γ hχ hγ hχ0 t ht
  exact ⟨hfA, hrA, fun k hk => ⟨hf₀ k hk, hr₀ k hk⟩, fun k hk => ⟨hfR k hk, hrR k hk⟩⟩

/-- The singly free first entrance does not apply the vacant-band solve to
the high direction. The occupied affine receipt is independent, and its
original left cut gives both exact protected zeros and the low prefix needed
by the Laurent driver. -/
theorem single_free_first_head_laurent_drivers {D : Diagram} {N p S : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hDr : (cellProfile (rotate D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hpS : p ≤ S)
    (hf : IsFreeGridHead D 0 p S) (ho : ¬ IsFreeGridHead (rotate D) 0 p S)
    (h₀ : GridBoundaryReturn D 0 S p) (h₁ : GridBoundaryReturn D p S p)
    (χ γ : CohField) (hχ : χ = cohLetters S + γ) (hγ : γ ∈ centralOtherRaws S) (hχ0 : χ ≠ 0)
    (hOccupied : CentralFirstBandAffine (wholePhysicalCoframeCap (cellProfile (rotate D)).2 hDr)
      p S χ)
    (t : Fin (N + 1)) (ht : p ≤ t.val) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hD
    let Cr := wholePhysicalCoframeCap (cellProfile (rotate D)).2 hDr
    let b := columnCoefficients (C.normalized *ᵥ Pi.single t 1)
    let br := columnCoefficients (Cr.normalized *ᵥ Pi.single t 1)
    (∀ k < p, b k = 0 ∧ br k = 0) ∧
      (∀ k < 2 * p, centralInfinity S (b k) ≤ 1 ∧ centralInfinity S (br k) ≤ 1) := by
  obtain ⟨_, _, _, hcut, _, hz⟩ := first_single_free_protected_high_seed hDr hf ho h₀ h₁
  obtain ⟨_, hf₀, hfR, _⟩ := free_first_head_laurent_driver hD hp hpS hf h₀ h₁
    χ γ hχ hγ hχ0 t ht
  let Cr := wholePhysicalCoframeCap (cellProfile (rotate D)).2 hDr
  have hval := central_infinity_anchor S χ γ hχ hγ
  obtain ⟨_, hreg, _⟩ := central_driver_prefix_bounds Cr t hp ht hpS χ hval
    (head_anchor_deriv_other t.val hχ hγ) (whole_central_initial_coefficients_low hDr hcut)
    hOccupied
  exact ⟨fun k hk => ⟨hf₀ k hk, hz t ht k hk⟩, fun k hk => ⟨hfR k hk, hreg k hk⟩⟩

private theorem head_normalized_rotate {D : Diagram} (hD : IsConnectedSkew D) {n : ℕ}
    (h : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hr : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile (rotate D)).2 hr).normalized =
      (wholePhysicalCoframeCap (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans h)).normalized := by
  have hP := cellProfile_rotate hD
  generalize cellProfile (rotate D) = P at hP hr ⊢
  subst P
  rfl

/-- Restrict the unchanged original coequal pair to any complete grid head.
Both reads use the entire original directed inverse and its own gauge. -/
theorem original_head_diagonal_pair {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {n q w : ℕ} (hw : q + (w + 1) ≤ n + 1)
    (hFtop : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrtop : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHtop : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrtop : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    let head := fun Q : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
      Q.submatrix (strideWindow hw) (strideWindow hw)
    head (wholePhysicalCoframeCap (cellProfile H).2 hHtop).normalized +
      head (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrtop).normalized =
    head (wholePhysicalCoframeCap (cellProfile F).2 hFtop).normalized +
      head (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrtop).normalized := by
  let F₀ := wholePhysicalCoframeCap (cellProfile F).2 hFtop
  let F₁ := wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrtop
  let H₀ := wholePhysicalCoframeCap (cellProfile H).2 hHtop
  let H₁ := wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrtop
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hF, cellSchur_of_isConnectedSkew hH] using hwhole
  have hsum : H₀.normalized + H₁.normalized = F₀.normalized + F₁.normalized := by
    have hFr : F₁.normalized = (wholePhysicalCoframeCap (cellProfile F).2.rotate
        ((profile_rotate_top (cellProfile F).2).trans hFtop)).normalized :=
      head_normalized_rotate hF hFtop hFrtop
    have hHr : H₁.normalized = (wholePhysicalCoframeCap (cellProfile H).2.rotate
        ((profile_rotate_top (cellProfile H).2).trans hHtop)).normalized :=
      head_normalized_rotate hH hHtop hHrtop
    rw [hFr, hHr]
    exact (whole_global_normalized_sum (cellProfile F).2 (cellProfile H).2 hFtop hHtop hs).symm
  dsimp only
  apply Matrix.ext
  intro i j
  exact congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
    M (strideWindow hw i) (strideWindow hw j)) hsum

private theorem head_coeff_mul_prefix (a b c : PowerSeries CohField) {i : ℕ}
    (h : ∀ j ≤ i, PowerSeries.coeff j b = PowerSeries.coeff j c) :
    PowerSeries.coeff i (a * b) = PowerSeries.coeff i (a * c) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro jk hjk
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
  rw [h _ (by omega)]

/-- The complete high-start pole on its initial diagonal (`H7a`). Only its
output simplifies. The input is the coefficient of the product with the
*whole* gauge, through degree `S` when the input is zero. -/
theorem high_start_head_complete_pole {N q S w l : ℕ}
    (hw : q + (S + 1) ≤ N)
    {P : Matrix (Fin N) (Fin N) CohField} {R L : PowerSeries CohField} {χ : CohField}
    (B : CellBorderWindow (l := l) hw P R L χ)
    (G : (Matrix (Fin N) (Fin N) CohField)ˣ)
    (hG : (G : Matrix (Fin N) (Fin N) CohField).IsLowerTriangular)
    (g : (PowerSeries CohField)ˣ)
    (hwin : regularWindowGauge hw G hG = Units.map (powerSeriesToeplitz S).toMonoidHom g)
    (hown : ∀ i ≤ w, PowerSeries.coeff i (g : PowerSeries CohField) = PowerSeries.coeff i R)
    (i j : Fin (S + 1)) (hi : i.val ≤ w) :
    normalizedInverse G P (strideWindow hw i) (strideWindow hw j) =
      normalizedInverse (Units.map (powerSeriesToeplitz S).toMonoidHom g) B.proper i j -
        if i.val = 0 then χ⁻¹ * PowerSeries.coeff (S - j.val) (L * (g : PowerSeries CohField))
        else 0 := by
  let U := Units.map (powerSeriesToeplitz S).toMonoidHom g
  have hloc := normalized_regular_window hw G P hG B.before B.after
  rw [B.border, hwin] at hloc
  have hs : normalizedInverse U (B.proper - χ⁻¹ • coframeTensor S R L) =
      normalizedInverse U B.proper - χ⁻¹ • normalizedInverse U (coframeTensor S R L) := by
    simp only [normalizedInverse, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
  change (normalizedInverse G P).submatrix (strideWindow hw) (strideWindow hw) =
    normalizedInverse U (B.proper - χ⁻¹ • coframeTensor S R L) at hloc
  rw [hs] at hloc
  have ht : normalizedInverse U (coframeTensor S R L) =
      coframeTensor S ((↑g⁻¹ : PowerSeries CohField) * R) (L * (g : PowerSeries CohField)) :=
    power_series_toeplitz_mul_coframe_tensor S (↑g⁻¹ : PowerSeries CohField) R L ↑g
  rw [ht] at hloc
  have ho : PowerSeries.coeff i.val ((↑g⁻¹ : PowerSeries CohField) * R) =
      PowerSeries.coeff i.val (1 : PowerSeries CohField) := by
    simpa only [Units.inv_mul] using
      head_coeff_mul_prefix (↑g⁻¹ : PowerSeries CohField) R ↑g
        (fun k hk => (hown k (hk.trans hi)).symm)
  have he := congrArg (fun M : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField => M i j) hloc
  change normalizedInverse G P (strideWindow hw i) (strideWindow hw j) = _ at he
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, coframeTensor, Matrix.vecMulVec_apply]
    at he
  simp only [coframeRow, coframeColumn, ho] at he
  have hrev : j.rev.val = S - j.val := by rw [Fin.val_rev]; omega
  rw [hrev, PowerSeries.coeff_one] at he
  by_cases hz : i.val = 0
  · simpa [U, hz] using he
  · simpa [U, hz, Ne.symm hz] using he

private def headCoframeUnit {n : ℕ} (B : PhysicalCoframeCap n) : (PowerSeries CohField)ˣ :=
  normalizedSeriesUnit (PowerSeries.mk B.coefficients) (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact embedded_creation_coefficient_zero B.rowEmbedding B.colEmbedding B.inverse
      B.colEmbedding_ne_zero)

private theorem head_window_gauge {n q S : ℕ} (hw : q + (S + 1) ≤ n + 1)
    (B : PhysicalCoframeCap n) :
    regularWindowGauge hw B.gauge (head_gauge_lower B) =
      Units.map (powerSeriesToeplitz S).toMonoidHom (headCoframeUnit B) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower B.coefficients (n + 1) (strideWindow hw i) (strideWindow hw j) =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k (PowerSeries.mk B.coefficients)) (S + 1) i j
  simp only [Shields.toeplitzLower_apply, PowerSeries.coeff_mk]
  change (if q + j.val ≤ q + i.val then B.coefficients (q + i.val - (q + j.val)) else 0) = _
  by_cases hij : j.val ≤ i.val
  · have h : q + j.val ≤ q + i.val := Nat.add_le_add_left hij q
    rw [ite_eq_left h, ite_eq_left hij,
      show q + i.val - (q + j.val) = i.val - j.val by omega]
  · have h : ¬ q + j.val ≤ q + i.val := by omega
    rw [ite_eq_right h, ite_eq_right hij]

/-- The exact starting-head row in the actual parent.  Its right multiplier
is the original whole creation series, not the isolated child's coframe. -/
theorem actual_high_start_head_pole {D : Diagram} {n q S l p w : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : q + (S + 1) ≤ n + 1)
    {T : PowerSeries CohField} {χ : CohField}
    (B : ActualGridCell (l := l) (p := p) hw (wholePhysicalCoframeCap (cellProfile D).2 hD) T χ)
    (hwp : w < p) (i j : Fin (S + 1)) (hi : i.val ≤ w) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hD
    C.normalized (strideWindow hw i) (strideWindow hw j) =
      normalizedInverse (regularWindowGauge hw C.gauge (head_gauge_lower C)) B.window.proper i j -
        if i.val = 0 then
          χ⁻¹ * PowerSeries.coeff (S - j.val) (B.backward * PowerSeries.mk C.coefficients)
        else 0 := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 hD
  have hown (k : ℕ) (hk : k ≤ w) :
      PowerSeries.coeff k (headCoframeUnit C : PowerSeries CohField) =
        PowerSeries.coeff k B.forward := by
    change PowerSeries.coeff k (PowerSeries.mk C.coefficients) = _
    rw [PowerSeries.coeff_mk]
    exact B.own_prefix k (hk.trans_lt hwp)
  have hwin := head_window_gauge hw C
  dsimp only
  rw [hwin]
  exact high_start_head_complete_pole hw B.window C.gauge (head_gauge_lower C)
    (headCoframeUnit C) hwin hown i j hi

/-- One direction of a double-free head is the original two-cut board,
including every absent coordinate and every genuine unit. The same receipt
also supplies the free direction of a singly free pair. -/
theorem actual_free_head_projection {D : Diagram} {N a p S w : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hw : a + p + (w + 1) ≤ N + 1) (hf : IsFreeGridHead D a p S)
    (h₁ : GridBoundaryReturn D a S p)
    (h₂ : GridBoundaryReturn D (a + p) S (w + 1)) :
    let P := (cellProfile D).2
    let C := wholePhysicalCoframeCap P hD
    let rows := wholeProperRows P hD
    let cols := wholeProperCols P hD
    ∃ (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + p))
      (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val)
        (a + p + (w + 1))),
      let legs := centralBandEmbeddings rows cols ha hb
      C.normalized.submatrix (strideWindow hw) (strideWindow hw) =
        normalizedInverse (regularWindowGauge hw C.gauge (head_gauge_lower C))
          (embeddedNegativeInverse legs.1 legs.2
            ((physicalRawMatrix (w + 1)).submatrix legs.1 legs.2)⁻¹) := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hD
  obtain ⟨ha, hb, _⟩ := free_head_both_true_cuts hf h₁ h₂
  rw [show a + p + w + 1 = a + p + (w + 1) by omega] at hb
  refine ⟨head_aligned_cut hD ha, head_aligned_cut hD hb, ?_⟩
  change (normalizedInverse C.gauge C.negativeInverse).submatrix
    (strideWindow hw) (strideWindow hw) = _
  rw [grid_whole_inverse_eq]
  exact central_normalized_band_of_cuts hw (wholeProperRows P hD) (wholeProperCols P hD)
    (wholeProperInverse P) (whole_proper_inverse_laws P hD).1 (whole_proper_inverse_laws P hD).2
    (head_aligned_cut hD ha) (head_aligned_cut hD hb) C.gauge (head_gauge_lower C)

private def head_pole_convolution (L : PowerSeries CohField) (a : ℕ → CohField)
    (k : ℕ) : CohField :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, PowerSeries.coeff ij.1 L * a ij.2

/-- The constant term of the complete starting pole keeps all terms of
the convolution, even at input zero where `k=S`.  Only the true affine
slope of the whole gauge survives. -/
theorem high_start_pole_regular_constant {S k : ℕ} (hk : k ≤ S)
    (χ : CohField) (hχ₀ : χ ≠ 0) (hχ : centralInfinity S χ = exp 1)
    (L A : PowerSeries CohField) (x a e : ℕ → CohField)
    (hL : ∀ m ≤ S, PowerSeries.coeff m L ∈ centralOtherRaws S)
    (hx : ∀ m ≤ S, x m ∈ centralOtherRaws S)
    (ha : ∀ m ≤ S, a m ∈ centralOtherRaws S)
    (he : ∀ m ≤ S, e m ∈ centralOtherRaws S)
    (hA : ∀ m ≤ S, PowerSeries.coeff m A = x m + χ * a m + χ⁻¹ * e m) :
    let pole := χ⁻¹ * PowerSeries.coeff k (L * A)
    let leading := head_pole_convolution L a k
    centralInfinity S pole ≤ 1 ∧ centralInfinity S (pole - leading) < 1 := by
  let v := centralInfinity S
  let conv (b : ℕ → CohField) := head_pole_convolution L b k
  have hconv (b : ℕ → CohField) (hb : ∀ m ≤ S, b m ∈ centralOtherRaws S) :
      conv b ∈ centralOtherRaws S := by
    unfold conv head_pole_convolution
    apply (centralOtherRaws S).sum_mem
    intro ij hij
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    exact (centralOtherRaws S).mul_mem (hL _ (by omega)) (hb _ (by omega))
  have hprod : PowerSeries.coeff k (L * A) = conv x + χ * conv a + χ⁻¹ * conv e := by
    unfold conv head_pole_convolution
    rw [PowerSeries.coeff_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [hA _ (by omega)]
    ring
  have herr : χ⁻¹ * PowerSeries.coeff k (L * A) - conv a =
      χ⁻¹ * (conv x + χ⁻¹ * conv e) := by
    rw [hprod]
    field_simp [hχ₀]
    ring
  have hsmall : v χ⁻¹ < 1 := by
    rw [map_inv₀, hχ, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  have hr (b : ℕ → CohField) (hb : ∀ m ≤ S, b m ∈ centralOtherRaws S) :
      v (conv b) ≤ 1 := central_infinity_other (hconv b hb)
  have hstrict : v (χ⁻¹ * PowerSeries.coeff k (L * A) - conv a) < 1 := by
    rw [herr, map_mul]
    have hb : v (conv x + χ⁻¹ * conv e) ≤ 1 := by
      apply v.map_add_le (hr x hx)
      rw [map_mul, ← mul_one (1 : ℤᵐ⁰)]
      exact mul_le_mul' hsmall.le (hr e he)
    calc
      v χ⁻¹ * v (conv x + χ⁻¹ * conv e) ≤ v χ⁻¹ :=
        mul_le_of_le_one_right zero_le hb
      _ < 1 := hsmall
  change v (χ⁻¹ * PowerSeries.coeff k (L * A)) ≤ 1 ∧
    v (χ⁻¹ * PowerSeries.coeff k (L * A) - conv a) < 1
  refine ⟨?_, hstrict⟩
  rw [show χ⁻¹ * PowerSeries.coeff k (L * A) =
      (χ⁻¹ * PowerSeries.coeff k (L * A) - conv a) + conv a by abel]
  exact v.map_add_le hstrict.le (hr a ha)

private theorem head_low_omits {p S : ℕ} (hpS : p ≤ S) {u : CohField}
    (hu : u ∈ letterField p) : u ∈ centralOtherRaws S := by
  apply Subfield.closure_mono _ hu
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, ne_of_lt (hj.trans_le hpS), rfl⟩

private theorem head_other_raw {S j : ℕ} (hj : j ≠ S) :
    physicalLetters j ∈ centralOtherRaws S := by
  rw [physicalLetters]
  split_ifs
  · exact (centralOtherRaws S).one_mem
  · exact Subfield.subset_closure ⟨j, hj, rfl⟩

/-- The physical first-grid incoming slope, restricted to the initial head,
is the terminal unit column. On later rows its full slope is retained. -/
theorem first_head_incoming_affine {p w k : ℕ} (hp : 0 < p)
    (g : ℕ → CohField) (hg₀ : g 0 = 1) (hg : ∀ j < p, g j ∈ letterField p)
    (χ γ : CohField) (hχ : χ = cohLetters (p + w) + γ)
    (hγ : γ ∈ centralOtherRaws (p + w)) :
    ∃ x b : CohField, x ∈ centralOtherRaws (p + w) ∧ b ∈ letterField p ∧
      (∑ j ∈ Finset.range p, g j * physicalLetters (p + k - j)) = x + χ * b ∧
      (k ≤ w → b = if k = w then 1 else 0) := by
  let S := p + w
  let A := fun j => if p + k - j = S then -γ else physicalLetters (p + k - j)
  let B := fun j => if p + k - j = S then g j else 0
  have hpS : p ≤ S := Nat.le_add_right _ _
  refine ⟨∑ j ∈ Finset.range p, g j * A j, ∑ j ∈ Finset.range p, B j, ?_, ?_, ?_, ?_⟩
  · apply (centralOtherRaws S).sum_mem
    intro j hj
    apply (centralOtherRaws S).mul_mem (head_low_omits hpS (hg j (Finset.mem_range.mp hj)))
    dsimp only [A]
    split_ifs with he
    · exact (centralOtherRaws S).neg_mem hγ
    · exact head_other_raw he
  · apply (letterField p).sum_mem
    intro j hj
    dsimp only [B]
    split_ifs
    · exact hg j (Finset.mem_range.mp hj)
    · exact (letterField p).zero_mem
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : p + k - j = S
    · have hS₀ : S ≠ 0 := by dsimp only [S]; omega
      simp only [A, B, ite_eq_left he, he, physicalLetters, ite_eq_right hS₀, hχ]
      ring
    · simp only [A, B, ite_eq_right he, mul_zero, add_zero]
  · intro hk
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp)]
    · have hz : (p + k - 0 = S) ↔ k = w := by dsimp only [S]; omega
      simp only [B, hz, hg₀]
    · intro j _ hj
      have hne : p + k - j ≠ S := by dsimp only [S]; omega
      simp only [B, ite_eq_right hne]

/-- The coefficient of the original physical normal in a first-head solve
is the proper last column, not the last column of the full pole-bearing
inverse. The later input rows, including the terminal row of a first full
child, still contribute to both parts of the regular remainder. -/
theorem first_head_slope_of_full_solve {S w o : ℕ}
    (χ : CohField) (hχ : χ ≠ 0) (hw : w ≤ S) (ho : o ≤ w)
    (P T : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField)
    (I x b : Fin (S + 1) → CohField) (hI : I = x + χ • b)
    (hx : ∀ j, x j ∈ centralOtherRaws S) (hb : ∀ j, b j ∈ centralOtherRaws S)
    (hunit : ∀ j : Fin (S + 1), j.val ≤ w → b j = if j.val = w then 1 else 0)
    (hP : ∀ j, P ⟨o, by omega⟩ j ∈ centralOtherRaws S)
    (hT : ∀ j, T ⟨o, by omega⟩ j ∈ centralOtherRaws S)
    (hcut : HasPhysicalInverseCut P (w + 1)) :
    ∃ a e : CohField, a ∈ centralOtherRaws S ∧ e ∈ centralOtherRaws S ∧
      ((P - χ⁻¹ • T) *ᵥ I) ⟨o, by omega⟩ =
        a + χ * P ⟨o, by omega⟩ ⟨w, by omega⟩ + χ⁻¹ * e := by
  let i : Fin (S + 1) := ⟨o, by omega⟩
  let t : Fin (S + 1) := ⟨w, by omega⟩
  have hs : (P *ᵥ b) i = P i t := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · rw [hunit t le_rfl, ite_eq_left rfl, mul_one]
    · intro j _ hj
      by_cases hjw : j.val ≤ w
      · rw [hunit j hjw, ite_eq_right (fun hv => hj (Fin.ext hv)), mul_zero]
      · have hij : i.val < w + 1 := by exact Nat.lt_succ_of_le ho
        have hj' : w + 1 ≤ j.val := Nat.succ_le_of_lt (lt_of_not_ge hjw)
        rw [hcut i j hij hj', zero_mul]
  let K := centralOtherRaws S
  have hm (M : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField) (v : Fin (S + 1) → CohField)
      (hM : ∀ j, M i j ∈ K) (hv : ∀ j, v j ∈ K) : (M *ᵥ v) i ∈ K := by
    rw [Matrix.mulVec, dotProduct]
    exact K.sum_mem fun j _ => K.mul_mem (hM j) (hv j)
  refine ⟨(P *ᵥ x) i - (T *ᵥ b) i, -(T *ᵥ x) i, K.sub_mem (hm P x hP hx) (hm T b hT hb),
    K.neg_mem (hm T x hT hx), ?_⟩
  change ((P - χ⁻¹ • T) *ᵥ I) i = _
  rw [hI, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs]
  field_simp [hχ] <;> ring

section Pencil

variable {K : Type*} [Field K] {w : ℕ}
local notation "HeadMat" => Matrix (Fin (w + 1)) (Fin (w + 1)) K

/-- In the regular paired head identity, subtract the common number of
actual starts, not the number of occupied endpoints. An ending cell has no
start contribution. The source can place its high head on either side. -/
theorem free_head_line_of_paired_start_count
    (Q A F₀ F₁ N₀ N₁ T V : HeadMat) (m m₀ m₁ t t₀ t₁ : K)
    (hpair : Q + A = F₀ + F₁) (hcount : m = m₀ + m₁)
    (hopp : A = N₁ + m • T + t • V)
    (hF₀ : F₀ = N₀ + m₀ • T + t₀ • V)
    (hF₁ : F₁ = N₁ + m₁ • T + t₁ • V) :
    Q = N₀ + (t₀ + t₁ - t) • V := by
  have htotal : Q + (N₁ + m • T + t • V) =
      (N₀ + m • T + (t₀ + t₁) • V) + N₁ := by
    rw [← hopp, hpair, hF₀, hF₁, hcount, add_smul, add_smul]
    abel
  have he : Q + (N₁ + m • T + t • V) =
      (N₀ + (t₀ + t₁ - t) • V) + (N₁ + m • T + t • V) := by
    rw [htotal, sub_smul]
    abel
  exact add_right_cancel he

private theorem undo_head_normalization (G : HeadMatˣ) (P : HeadMat) :
    normalizedInverse G⁻¹ (normalizedInverse G P) = P := by
  change (↑((G⁻¹)⁻¹) : HeadMat) * ((↑G⁻¹ : HeadMat) * P * (↑G : HeadMat)) *
    (↑G⁻¹ : HeadMat) = P
  rw [inv_inv]
  calc
    _ = ((G : HeadMat) * (↑G⁻¹ : HeadMat)) * P * ((G : HeadMat) * (↑G⁻¹ : HeadMat)) := by
      simp only [Matrix.mul_assoc]
    _ = P := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- Consume a calibrated singly free pair. The complete native free inverse
gap must be nonzero and span the residue line. The weak board below is the
actual complete board over the same field, not merely a rank receipt. -/
theorem single_free_head_flags_of_calibrated_pair {H : HeadMat}
    (A B D : OrdinaryGapBoard H) (G : HeadMatˣ)
    (U F₀ F₁ N₁ T V : HeadMat) (c m m₀ m₁ t t₀ t₁ : K)
    (hc : c ≠ 0)
    (hgap : normalizedInverse G B.physicalInverse - normalizedInverse G A.physicalInverse =
      c • V)
    (hpair : normalizedInverse G D.physicalInverse + U = F₀ + F₁)
    (hcount : m = m₀ + m₁)
    (hopp : U = N₁ + m • T + t • V)
    (hF₀ : F₀ = normalizedInverse G A.physicalInverse + m₀ • T + t₀ • V)
    (hF₁ : F₁ = N₁ + m₁ • T + t₁ • V) :
    (D.rows = A.rows ∧ D.cols = A.cols) ∨ (D.rows = B.rows ∧ D.cols = B.cols) := by
  have hline := free_head_line_of_paired_start_count _ _ _ _ _ _ _ _ m m₀ m₁ t t₀ t₁
    hpair hcount hopp hF₀ hF₁
  let r := (t₀ + t₁ - t) / c
  have hscale : r • (normalizedInverse G B.physicalInverse -
      normalizedInverse G A.physicalInverse) = (t₀ + t₁ - t) • V := by
    rw [hgap, smul_smul]
    congr 1
    exact div_mul_cancel₀ _ hc
  rw [← hscale] at hline
  apply ordinary_complete_board_pencil A B D r
  have hh := congrArg (normalizedInverse G⁻¹) hline
  have hadd (X Y : HeadMat) : normalizedInverse G⁻¹ (X + Y) =
      normalizedInverse G⁻¹ X + normalizedInverse G⁻¹ Y := by
    simp only [normalizedInverse, Matrix.mul_add, Matrix.add_mul]
  have hsub (X Y : HeadMat) : normalizedInverse G⁻¹ (X - Y) =
      normalizedInverse G⁻¹ X - normalizedInverse G⁻¹ Y := by
    simp only [normalizedInverse, mul_sub, sub_mul]
  have hsmul (X : HeadMat) : normalizedInverse G⁻¹ (r • X) = r • normalizedInverse G⁻¹ X := by
    simp only [normalizedInverse, Matrix.mul_smul, Matrix.smul_mul]
  simpa only [hadd, hsub, hsmul, undo_head_normalization] using hh

end Pencil

section SamePhysicalField

variable {w : ℕ}
local notation "HeadMat" => Matrix (Fin (w + 1)) (Fin (w + 1)) CohField

private theorem head_omitted_strict_zero {S : ℕ} {x : CohField}
    (hx : x ∈ centralOtherRaws S) (hs : centralInfinity S x < 1) : x = 0 := by
  by_contra hn
  let v := centralInfinity S
  have hi : v x⁻¹ ≤ 1 := central_infinity_other ((centralOtherRaws S).inv_mem hx)
  have hh : v x * v x⁻¹ < 1 :=
    (mul_le_of_le_one_right (show 0 ≤ v x from zero_le) hi).trans_lt hs
  rw [← map_mul, mul_inv_cancel₀ hn, map_one] at hh
  exact (lt_irrefl _ hh)

/-- Return the actual weak head directly in the original physical field.
The paired high-head approximations may have nonzero strictly decaying
errors. They cannot disappear individually before the paired subtraction.
The final difference omits the selected raw, so its strict decay forces an
exact zero without constructing new boards over a residue field. -/
theorem single_free_head_flags_of_regular_pair {S : ℕ} {H : HeadMat}
    (A B D : OrdinaryGapBoard H) (G : HeadMatˣ)
    (U F₀ F₁ N₁ T V E E₀ E₁ : HeadMat) (c m m₀ m₁ t t₀ t₁ : CohField)
    (hc : c ≠ 0)
    (hgap : normalizedInverse G B.physicalInverse - normalizedInverse G A.physicalInverse =
      c • V)
    (hpair : normalizedInverse G D.physicalInverse + U = F₀ + F₁)
    (hcount : m = m₀ + m₁)
    (hopp : U = (N₁ + m • T + t • V) + E)
    (hF₀ : F₀ = (normalizedInverse G A.physicalInverse + m₀ • T + t₀ • V) + E₀)
    (hF₁ : F₁ = (N₁ + m₁ • T + t₁ • V) + E₁)
    (hE : ∀ i j, centralInfinity S (E i j) < 1)
    (hE₀ : ∀ i j, centralInfinity S (E₀ i j) < 1)
    (hE₁ : ∀ i j, centralInfinity S (E₁ i j) < 1)
    (hlo : ∀ i j, (normalizedInverse G D.physicalInverse -
      (normalizedInverse G A.physicalInverse + (t₀ + t₁ - t) • V)) i j ∈ centralOtherRaws S) :
    (D.rows = A.rows ∧ D.cols = A.cols) ∨ (D.rows = B.rows ∧ D.cols = B.cols) := by
  let Q := normalizedInverse G D.physicalInverse
  let N₀ := normalizedInverse G A.physicalInverse
  have herror : Q - (N₀ + (t₀ + t₁ - t) • V) = E₀ + E₁ - E := by
    let C := N₁ + m • T + t • V + E
    let J := N₀ + (t₀ + t₁ - t) • V
    have he : Q + C =
        (N₀ + m₀ • T + t₀ • V + E₀) + (N₁ + m₁ • T + t₁ • V + E₁) := by
      simpa only [Q, C, N₀, hopp, hF₀, hF₁] using hpair
    change Q - J = _
    calc
      Q - J = (Q + C) - (J + C) := by abel
      _ = _ := by
        rw [he]
        dsimp only [C, J]
        rw [hcount, add_smul m₀ m₁ T, sub_smul, add_smul t₀ t₁ V]
        abel
  have hz : Q - (N₀ + (t₀ + t₁ - t) • V) = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.zero_apply]
    apply head_omitted_strict_zero (hlo i j)
    rw [show (normalizedInverse G D.physicalInverse -
      (normalizedInverse G A.physicalInverse + (t₀ + t₁ - t) • V)) i j =
        (E₀ + E₁ - E) i j from congrArg (fun M : HeadMat => M i j) herror]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    let v := centralInfinity S
    let b := max (max (v (E₀ i j)) (v (E₁ i j))) (v (E i j))
    have hb : b < 1 := max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hE₀ i j, hE₁ i j⟩, hE i j⟩
    exact (v.map_sub_le (v.map_add_le ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))) (le_max_right _ _)).trans_lt hb
  have hline := sub_eq_zero.mp hz
  exact single_free_head_flags_of_calibrated_pair A B D G (N₁ + m • T + t • V)
    (N₀ + m₀ • T + t₀ • V) (N₁ + m₁ • T + t₁ • V) N₁ T V c m m₀ m₁ t t₀ t₁ hc hgap
    (by
      change Q + _ = _
      rw [hline, hcount, add_smul m₀ m₁ T, sub_smul, add_smul t₀ t₁ V]
      abel)
    hcount rfl rfl rfl

end SamePhysicalField

end

end SkewRestorationClock
