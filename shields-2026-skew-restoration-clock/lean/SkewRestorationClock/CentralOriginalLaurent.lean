/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralTerminalReadout

/-!
# Original central Laurent return

The terminal regularity estimate is used only in the occupied branch and
only at the original input coordinate. A later central input uses the
actual low diagonal in the same read. The four original derivatives are
paired before any constant coefficient is interpreted as a local path.
-/

open scoped Matrix WithZero

namespace SkewRestorationClock

open SkewCoframeRigidity.Coframe (CohField cohLetters)
open SkewCoframeRigidity.FixedCap (letterField letterDeriv_apply_letter)
open WithZero (exp)
open SkewGluing (Profile)

noncomputable local instance (priority := 1100) centralOriginalLaurentIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

noncomputable section

/-- The geometric data of the actual retained high child followed by a low
central square. The three cuts and the preserved proper inverse all refer
to complete original flag lists. -/
structure CentralHighTerminalReceipt {N c p S : ℕ} (C : PhysicalCoframeCap N)
    (hSmall : c + (S + 1) ≤ N + 1) (χ : CohField) where
  rank : ℕ
  rows : Fin rank ↪ Fin (N + 1)
  cols : Fin rank ↪ Fin (N + 1)
  inverse : Matrix (Fin rank) (Fin rank) CohField
  raw_mul : (physicalRawMatrix (N + 1)).submatrix rows cols * inverse = 1
  mul_raw : inverse * (physicalRawMatrix (N + 1)).submatrix rows cols = 1
  placement : C.negativeInverse = embeddedNegativeInverse rows cols inverse
  before : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) c
  between : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (c + (S + 1))
  after : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (c + 2 * p)
  properRank : ℕ
  childRows : (Fin properRank ⊕ Unit) ↪ Fin (S + 1)
  childCols : (Fin properRank ⊕ Unit) ↪ Fin (S + 1)
  terminalRow : childRows (Sum.inr ()) = Fin.last S
  leastCol : childCols (Sum.inr ()) = 0
  properInverse : Matrix (Fin properRank) (Fin properRank) CohField
  proper_raw_mul : (physicalRawMatrix (S + 1)).submatrix (childRows ∘ Sum.inl)
    (childCols ∘ Sum.inl) * properInverse = 1
  proper_mul_raw : properInverse * (physicalRawMatrix (S + 1)).submatrix
    (childRows ∘ Sum.inl) (childCols ∘ Sum.inl) = 1
  private_cut : HasSquareCutBefore (fun i => (childRows (Sum.inl i)).val)
    (fun i => (childCols (Sum.inl i)).val) p
  placed_border :
    let H := physicalRawMatrix (S + 1)
    let b := fun i => H (childRows (Sum.inl i)) (childCols (Sum.inr ()))
    let v := fun j => H (childRows (Sum.inr ())) (childCols (Sum.inl j))
    let R := windowSeries (placedAnchorOutput childCols properInverse b)
    let L := windowSeries (fun i => placedAnchorInput childRows properInverse v i.rev)
    ∃ cell : CellBorderWindow (l := p) hSmall C.negativeInverse R L χ,
      cell.proper = embeddedNegativeInverse (Function.Embedding.inl.trans childRows)
        (Function.Embedding.inl.trans childCols) properInverse

private theorem central_low_letter_bounded {p S : ℕ} (hpS : p ≤ S) {x : CohField}
    (hx : x ∈ letterField p) : centralInfinity S x ≤ 1 := by
  apply central_infinity_other
  apply Subfield.closure_mono _ hx
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, ne_of_lt (hk.trans_le hpS), rfl⟩

/-- Interpret the full shifted input at its actual seat. The left exceptional
row is used to choose the occupied branch, not set to zero. If the input is
already central, the complete cap diagonal pays it without a crossing bound. -/
theorem central_incoming_of_actual_seats {N a d p w S : ℕ}
    (C : PhysicalCoframeCap N) (q : Fin d) (c u : Fin (N + 1))
    (ha : a + d ≤ N + 1) (hb : a + p + d ≤ N + 1)
    (hap : a = c.val + w + 1) (hpd : p = w + 1 + d) (hS : S = p + w)
    (hu : u.val = c.val + (p + q.val))
    (hBig : c.val + 2 * p ≤ N + 1) (hSmall : c.val + (S + 1) ≤ N + 1)
    (χ : CohField) (hχ : centralInfinity S χ = exp 1)
    (hLow : ∀ k < p, C.coefficients k ∈ letterField p)
    (hRecip : ∀ k < 2 * p, centralInfinity S (Shields.recipCoeff C.coefficients k) ≤
      exp (if k < p then 0 else 1 : ℤ))
    (hB : ∀ i j : Fin d, C.normalized (strideWindow hb i) (strideWindow hb j) ∈ letterField p)
    (hHigh : q.val ≤ w → (∃ j : Fin d, C.normalized c (strideWindow ha j) ≠ 0) →
      Nonempty (CentralHighTerminalReceipt (p := p) C hSmall χ)) :
    ∀ i j : Fin d, C.normalized c (strideWindow ha j) ≠ 0 →
      centralInfinity S (C.normalized (strideWindow hb i) u) ≤ 1 := by
  intro i j hj
  have hpS : p ≤ S := by omega
  have hp : 0 < p := by omega
  by_cases hq : q.val ≤ w
  · obtain ⟨H⟩ := hHigh hq ⟨j, hj⟩
    let n := 2 * p - 1
    have hs : n + 1 = 2 * p := by dsimp [n]; omega
    have hLarge : c.val + (n + 1) ≤ N + 1 := by rw [hs]; exact hBig
    let u₀ : Fin (n + 1) := ⟨p + q.val, by have h := q.isLt; omega⟩
    let j₀ : Fin (n + 1) := ⟨p + w + 1 + i.val, by have h := i.isLt; omega⟩
    obtain ⟨cell, hProper⟩ := H.placed_border
    have hdata := actual_anchor_laurent_data S (hp.trans_le hpS) H.childRows H.childCols
      H.terminalRow H.leastCol H.properInverse H.proper_raw_mul
    have hReg := central_actual_terminal_column_regular hs hS (by omega) hLarge hSmall C
      H.rows H.cols H.inverse H.raw_mul H.mul_raw H.placement H.before
      (by simpa only [hs] using H.after) H.between _ _ χ hχ cell
      (Function.Embedding.inl.trans H.childRows) (Function.Embedding.inl.trans H.childCols)
      H.properInverse H.proper_raw_mul H.proper_mul_raw H.private_cut hProper hdata.2
      hLow hRecip u₀ j₀ (by change p ≤ p + q.val; omega)
    have hu' : strideWindow hLarge u₀ = u := by
      apply Fin.ext
      change c.val + (p + q.val) = u.val
      exact hu.symm
    have hi' : strideWindow hLarge j₀ = strideWindow hb i := by
      apply Fin.ext
      change c.val + (p + w + 1 + i.val) = a + p + i.val
      omega
    rwa [hu', hi'] at hReg
  · let k : Fin d := ⟨q.val - (w + 1), by have := q.isLt; omega⟩
    have hu' : strideWindow hb k = u := by
      apply Fin.ext
      change a + p + (q.val - (w + 1)) = u.val
      omega
    rw [← hu']
    exact central_low_letter_bounded hpS (hB i k)

/-- The actual physical derivative in a directed read reduces to its local
regular path. The incoming estimate is derived from the original absolute
input seat and the actual retained high block, not taken as a Laurent
assumption. -/
theorem physical_central_r2_of_original_bands {N a d p w S : ℕ}
    (C : PhysicalCoframeCap N) (q : Fin d) (t c u : Fin (N + 1)) (ht : t.val = p + q.val)
    (ha : a + d ≤ N + 1) (hb : a + p + d ≤ N + 1)
    (hap : a = c.val + w + 1) (hpd : p = w + 1 + d) (hS : S = p + w)
    (hu : u.val = c.val + t.val)
    (hBig : c.val + 2 * p ≤ N + 1) (hSmall : c.val + (S + 1) ≤ N + 1)
    (χ γ : CohField) (hχ : χ = cohLetters S + γ) (hγ : γ ∈ centralOtherRaws S)
    (hLow : ∀ k < p, C.coefficients k ∈ letterField p)
    (hShape : CentralFirstBandAffine C p S χ)
    (hleft : ∀ (k : Fin (N + 1)) (j : Fin d), k.val < a → k ≠ c →
      C.normalized k (strideWindow ha j) = 0)
    (hright : ∀ (i : Fin d) (k : Fin (N + 1)), a + p + d ≤ k.val →
      C.normalized (strideWindow hb i) k = 0)
    (hA : ∀ i j : Fin d, C.normalized (strideWindow ha i) (strideWindow ha j) ∈ letterField p)
    (hB : ∀ i j : Fin d, C.normalized (strideWindow hb i) (strideWindow hb j) ∈ letterField p)
    (hrow : ∀ j : Fin d, ∃ num : CohField, num ∈ centralOtherRaws S ∧
      C.normalized c (strideWindow ha j) = -num * χ⁻¹)
    (hHigh : q.val ≤ w → (∃ j : Fin d, C.normalized c (strideWindow ha j) ≠ 0) →
      Nonempty (CentralHighTerminalReceipt (p := p) C hSmall χ)) :
    let v := centralInfinity S
    let ρ := IsLocalRing.residue v.valuationSubring
    let Q := C.normalized
    let coeff := columnCoefficients (Q *ᵥ Pi.single t 1)
    let A := Q.submatrix (strideWindow ha) (strideWindow ha)
    let B := Q.submatrix (strideWindow hb) (strideWindow hb)
    let W := Shields.toeplitzLower (fun r => coeff (p + r)) d
    let T := ordinaryStrideShift CohField d q.val
    let D := (matrixDerivative (rawLetterDerivation t.val) Q).submatrix
      (strideWindow hb) (strideWindow ha)
    ∃ (hAr : ∀ i j, v (A i j) ≤ 1) (hBr : ∀ i j, v (B i j) ≤ 1)
      (hTr : ∀ i j, v (T i j) ≤ 1) (hWr : ∀ i j, v (W i j) ≤ 1)
      (hDr : ∀ i j, v (D i j) ≤ 1),
      (regularMatrix v D hDr).map ρ =
        pathEdge ((regularMatrix v T hTr).map ρ) ((regularMatrix v W hWr).map ρ)
          ((regularMatrix v A hAr).map ρ) ((regularMatrix v B hBr).map ρ) := by
  have hp : 0 < p := by omega
  have hpt : p ≤ t.val := by omega
  have hpS : p ≤ S := by omega
  have hχv := central_infinity_anchor S χ γ hχ hγ
  have hdχ : rawLetterDerivation t.val χ ∈ centralOtherRaws S := by
    rw [hχ, map_add]
    apply (centralOtherRaws S).add_mem _ (deriv_mem_other S t.val hγ)
    rw [raw_letter_derivation_apply, letterDeriv_apply_letter]
    split_ifs
    · exact (centralOtherRaws S).one_mem
    · exact (centralOtherRaws S).zero_mem
  obtain ⟨_, _, hRecip⟩ := central_driver_prefix_bounds C t hp hpt hpS
    χ hχv hdχ hLow hShape
  have hu' : u.val = c.val + (p + q.val) := hu.trans (congrArg (c.val + ·) ht)
  have hIncoming := central_incoming_of_actual_seats C q c u ha hb hap hpd hS hu'
    hBig hSmall χ hχv hLow hRecip hB hHigh
  exact physical_central_regular_derivative C t q.val ht ha hb c u hap hpd hu hpS
    χ γ hχ hγ hLow hShape hleft hright hA hB hrow hIncoming

/-- The paired local paths inherit equality from the four original complete
derivatives. Each input is its own regular reduction of the physical read;
the lemma never reduces a singular term or identifies the two gauges. -/
theorem original_r2_paths_pair {N r s a b d S : ℕ} (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = ((N + 1 : ℕ) : ℤ)) (hH : H.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwhole : F.schur = H.schur) (ha : a + d ≤ N + 1) (hb : b + d ≤ N + 1)
    (t : {u : Fin (N + 1) // u ≠ 0}) :
    let v := centralInfinity S
    let ρ := IsLocalRing.residue v.valuationSubring
    let Δ (C : PhysicalCoframeCap N) :=
      (matrixDerivative (rawLetterDerivation t.val.val) C.normalized).submatrix
        (strideWindow hb) (strideWindow ha)
    let FA := Δ (wholePhysicalCoframeCap F hF)
    let FB := Δ (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF))
    let HA := Δ (wholePhysicalCoframeCap H hH)
    let HB := Δ (wholePhysicalCoframeCap H.rotate ((profile_rotate_top H).trans hH))
    ∀ (FP FQ HP HQ : Matrix (Fin d) (Fin d) (IsLocalRing.ResidueField v.valuationSubring)),
      (∃ h : ∀ i j, v (FA i j) ≤ 1, (regularMatrix v FA h).map ρ = FP) →
      (∃ h : ∀ i j, v (FB i j) ≤ 1, (regularMatrix v FB h).map ρ = FQ) →
      (∃ h : ∀ i j, v (HA i j) ≤ 1, (regularMatrix v HA h).map ρ = HP) →
      (∃ h : ∀ i j, v (HB i j) ≤ 1, (regularMatrix v HB h).map ρ = HQ) →
      HP + HQ = FP + FQ := by
  dsimp only
  intro FP FQ HP HQ hFP hFQ hHP hHQ
  obtain ⟨hf, hfp⟩ := hFP
  obtain ⟨hf', hfq⟩ := hFQ
  obtain ⟨hh, hhp⟩ := hHP
  obtain ⟨hh', hhq⟩ := hHQ
  have hpair := whole_paired_central_raw_derivative_eq F H hF hH hwhole ha hb t
  have hreg := central_regular_constant_preserves_pair (centralInfinity S) _ _ _ _
    hh hh' hf hf' hpair
  dsimp only at hreg
  rwa [hhp, hhq, hfp, hfq] at hreg

end

end SkewRestorationClock
