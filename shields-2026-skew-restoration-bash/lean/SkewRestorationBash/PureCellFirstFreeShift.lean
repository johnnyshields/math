/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8FreeAt
import SkewRestorationBash.PureCellTerminalHeads
import SkewRestorationBash.MaximalPacketProjection
import SkewRestorationBash.Exit.CellsWindowCutLift

/-!
# The coframe shift of a first grid that is free

The paper (`subsec:terminal-high-blocks-h4`): ``When grid 1 is free, the exact first-head spectrum
states \(P_L-P_T=a_L\operatorname{rev}_w(L_{\mathrm{own}})\), \(a_L=P_Le_w\). The actual first-grid
and child-tail equations use the same incoming vector \(v=[z^{p+[0,w]}]\mathcal H R\)… Since their
coefficients below \(p\) agree, through degree \(S\) one has \(\mathcal A-R=z^p\chi a_L\).''

For a first grid free in the whole reading, the creation coefficients of the whole on the head
`[p, p + w]` are the head's negative inverse applied to the incoming vector
`v_j = Σ_{k<p} C_k h_{p + j - k}`, which is affine in the letter `h_S` with linear coefficient `e_w`
on `j ≤ w`.  So `C_{p+o} = x_o + χ (P e_w)_o` with `P` the head's negative inverse, and
`P e_w = G (Q e_w)` for the normalized window `Q = G⁻¹ P G`.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField cohLetters)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

local notation "PS" => PowerSeries CohField

/-- **The affine shape of the whole coframe at a free first grid.**  `Q` is the normalized window
of the first head, `G` the window of the gauge; the shape of `C_k`, `k ≤ p + w`, is
`x + χ (G (Q e_w))_{k - p}` with `x` omitting `h_S`. -/
theorem first_free_grid_coframe_shift {D : Diagram} {n p w : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hwp : w < p)
    (hw : p + (w + 1) ≤ n + 1) (hf : FreeAt D p w 1)
    (χ γ : CohField) (hχ : χ = cohLetters (p + w) + γ) (hγ : γ ∈ centralOtherRaws (p + w)) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
    let G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
      (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix
        (strideWindow hw) (strideWindow hw)
    let Q : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
      C.normalized.submatrix (strideWindow hw) (strideWindow hw)
    ∀ k ≤ p + w, ∃ x e : CohField, x ∈ centralOtherRaws (p + w) ∧ e ∈ centralOtherRaws (p + w) ∧
      C.coefficients k = x + χ *
        (if h : p ≤ k ∧ k ≤ p + w then
          (G *ᵥ (Q *ᵥ (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField)))
            ⟨k - p, by omega⟩ else 0) + χ⁻¹ * e := by
  intro C G Q k hk
  have hpS : p ≤ p + w := Nat.le_add_right p w
  have hcuts := freeAt_cuts (g := 1) le_rfl hf
  rw [one_mul] at hcuts
  have ha : HasPhysicalSquareCutBefore D p := hcuts.1
  have hb : HasPhysicalSquareCutBefore D (p + (w + 1)) := by
    have := hcuts.2
    rwa [show p + w + 1 = p + (w + 1) by omega] at this
  have hC₀ : C.coefficients 0 = 1 :=
    embedded_creation_coefficient_zero C.rowEmbedding C.colEmbedding C.inverse
      C.colEmbedding_ne_zero
  have hl := whole_central_initial_coefficients_low hTop ha
  have hlowK (j : ℕ) (hj : j < p) : C.coefficients j ∈ centralOtherRaws (p + w) := by
    apply Subfield.closure_mono _ (hl j hj)
    rintro _ ⟨l, hl', rfl⟩
    exact ⟨l, ne_of_lt ((show l < p from hl').trans_le hpS), rfl⟩
  by_cases hkp : k < p
  · refine ⟨C.coefficients k, 0, hlowK k hkp, Subfield.zero_mem _, ?_⟩
    rw [dite_eq_right (fun h => absurd h.1 (not_le.mpr hkp))]
    ring
  · have hko : k - p ≤ w := by omega
    have hkn : p + (k - p) = k := by omega
    -- the band equation on the head
    have hband := original_first_head_band_creation hTop hp hw ha hb ⟨k - p, by omega⟩
    simp only at hband
    rw [hkn] at hband
    -- the incoming vector is affine in `h_S`
    choose x b hx hb' hv hunit using fun j : Fin (w + 1) =>
      first_head_incoming_affine (w := w) (k := j.val) hp C.coefficients hC₀ hl χ γ hχ hγ
    have hbe : b = (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) := by
      funext j
      rw [hunit j (Nat.le_of_lt_succ j.isLt)]
      by_cases hj : j = Fin.last w
      · subst hj; simp
      · have hj' : j.val ≠ w := fun h => hj (Fin.ext (by simpa using h))
        simp [hj', Pi.single_apply, hj]
    -- the window of the negative inverse
    let Pw := C.negativeInverse.submatrix (strideWindow hw) (strideWindow hw)
    have hlower : (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).IsLowerTriangular := by
      intro i j hij
      change Shields.toeplitzLower C.coefficients (n + 1) i j = 0
      rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (show i.val < j.val from hij))]
    have hG : C.negativeInverse = embeddedNegativeInverse (wholeProperRows (cellProfile D).2 hTop)
        (wholeProperCols (cellProfile D).2 hTop) (wholeProperInverse (cellProfile D).2) :=
      grid_whole_inverse_eq (cellProfile D).2 hTop
    have hlaws := whole_proper_inverse_laws (cellProfile D).2 hTop
    have hlo : HasPhysicalInverseCut C.negativeInverse p := by
      rw [hG]
      exact physical_embedded_inverse_has_cut _ _ _ _
        ((physical_cut_iff_proper hTop p).mp ha) hlaws.1 hlaws.2
    have hhi : HasPhysicalInverseCut C.negativeInverse (p + (w + 1)) := by
      rw [hG]
      exact physical_embedded_inverse_has_cut _ _ _ _
        ((physical_cut_iff_proper hTop (p + (w + 1))).mp hb) hlaws.1 hlaws.2
    have hreg := normalized_regular_window hw C.gauge C.negativeInverse hlower hlo hhi
    let Greg := regularWindowGauge hw C.gauge hlower
    have hQ : Q = normalizedInverse Greg Pw := hreg
    have hPw : Pw = (Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) * Q *
        (↑Greg⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
      rw [hQ, normalizedInverse]
      have h1 : (Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *
          (↑Greg⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) = 1 := Units.mul_inv Greg
      have h3 : (Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *
          ((↑Greg⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) * Pw *
            (Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) *
          (↑Greg⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) =
          ((Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *
            (↑Greg⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) * Pw *
          ((Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *
            (↑Greg⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) := by
        simp only [Matrix.mul_assoc]
      rw [h3, h1, Matrix.one_mul, Matrix.mul_one]
    -- entries omit `h_S`
    have hGent : ∀ i j, (Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j ∈
        centralOtherRaws (p + w) := by
      intro i j
      change Shields.toeplitzLower C.coefficients (n + 1) (strideWindow hw i) (strideWindow hw j) ∈ _
      rw [Shields.toeplitzLower_apply]
      change (if p + j.val ≤ p + i.val then C.coefficients (p + i.val - (p + j.val)) else 0) ∈ _
      by_cases hij : j.val ≤ i.val
      · rw [ite_eq_left (Nat.add_le_add_left hij p),
          show p + i.val - (p + j.val) = i.val - j.val by omega]
        exact hlowK _ (by have := i.isLt; omega)
      · rw [ite_eq_right (show ¬ p + j.val ≤ p + i.val by omega)]
        exact Subfield.zero_mem _
    have hGinv : ∀ i j, (↑Greg⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j ∈
        centralOtherRaws (p + w) := by
      have h := subfield_inverse_entries (centralOtherRaws (p + w))
        (Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) hGent
      intro i j
      rw [Matrix.coe_units_inv]
      exact h i j
    have hw' : (1 - 1) * p + p + (w + 1) ≤ n + 1 := by simpa using hw
    have hQent : ∀ i j, Q i j ∈ centralOtherRaws (p + w) := by
      intro i j
      have h := free_head_window_omits_at hTop hw' hwp hf hl i j
      have e2 : strideWindow hw' = strideWindow hw := by
        funext i; apply Fin.ext; simp [strideWindow]
      rw [e2] at h
      exact h
    have mul_omits (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
        (hX : ∀ i j, X i j ∈ centralOtherRaws (p + w)) (hY : ∀ i j, Y i j ∈ centralOtherRaws (p + w)) :
        ∀ i j, (X * Y) i j ∈ centralOtherRaws (p + w) := fun i j => by
      rw [Matrix.mul_apply]
      exact (centralOtherRaws (p + w)).sum_mem fun k _ =>
        (centralOtherRaws (p + w)).mul_mem (hX i k) (hY k j)
    have hPent : ∀ i j, Pw i j ∈ centralOtherRaws (p + w) := by
      rw [hPw]
      exact mul_omits _ _ (mul_omits _ _ hGent hQent) hGinv
    -- the column
    have hGe : (Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) =
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) := by
      rw [Matrix.mulVec_single_one]
      funext i
      change Shields.toeplitzLower C.coefficients (n + 1) (strideWindow hw i)
        (strideWindow hw (Fin.last w)) = _
      rw [Shields.toeplitzLower_apply]
      change (if p + (Fin.last w).val ≤ p + i.val then
        C.coefficients (p + i.val - (p + (Fin.last w).val)) else 0) = _
      by_cases hi : i = Fin.last w
      · subst hi; simp [hC₀]
      · have hv : i.val < w := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
          (fun h => hi (Fin.ext (by simpa using h)))
        rw [ite_eq_right (show ¬ p + (Fin.last w).val ≤ p + i.val by simp; omega),
          Pi.single_eq_of_ne hi]
    have hGie : (↑Greg⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) =
        (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) := by
      have := congrArg (fun u => (↑Greg⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ u) hGe
      simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
      exact this.symm
    have hPe : Pw *ᵥ (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField) =
        (Greg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
          (Q *ᵥ (Pi.single (Fin.last w) (1 : CohField) : Fin (w + 1) → CohField)) := by
      rw [hPw, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGie]
    -- assemble
    let o : Fin (w + 1) := ⟨k - p, by omega⟩
    have hincoming : (fun j : Fin (w + 1) =>
        ∑ k ∈ Finset.range p, C.coefficients k * physicalLetters (p + j.val - k)) =
        x + χ • b := funext hv
    have hband' : C.coefficients k = (Pw *ᵥ (x + χ • b)) o := by
      rw [← hincoming]
      exact hband
    have hsum : C.coefficients k = (Pw *ᵥ x) o + χ * (Pw *ᵥ b) o := by
      rw [hband', Matrix.mulVec_add, Matrix.mulVec_smul]
      rfl
    refine ⟨(Pw *ᵥ x) o, 0, ?_, Subfield.zero_mem _, ?_⟩
    · rw [Matrix.mulVec, dotProduct]
      exact (centralOtherRaws (p + w)).sum_mem fun j _ =>
        (centralOtherRaws (p + w)).mul_mem (hPent o j) (hx j)
    · rw [dite_eq_left ⟨Nat.le_of_not_gt hkp, hk⟩, hsum, hbe, hPe, mul_zero, add_zero]
      rfl

end

end SkewRestorationBash
