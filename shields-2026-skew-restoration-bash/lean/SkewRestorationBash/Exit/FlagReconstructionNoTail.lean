/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.FlagReconstructionWindows
import SkewRestorationBash.OrdinaryNoTailsPhysical
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# Flag reconstruction for the actual normalized windows

Two diagonal windows of the actual own normalized whole `Q` between genuine square cuts are equal
as soon as they agree on and above the diagonal.  The statement is the passage the paper uses
without display (`rs:interior-cap-separation`): "undoing the common own gauges and using the exact
upper/diagonal inverse support returns their complete actual flag lists".

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **Flag reconstruction for the actual windows.**  If two windows of the actual own normalized
whole, each between two genuine square cuts, agree on and above the diagonal, they are equal. -/
theorem noTailWindow_eq_of_upper {n : ℕ} (D : NoTailRead n) {a b d : ℕ} (ha : a + d ≤ n + 1)
    (hb : b + d ≤ n + 1) (hla : HasPhysicalSquareCutBefore D.diagram a)
    (hra : HasPhysicalSquareCutBefore D.diagram (a + d))
    (hlb : HasPhysicalSquareCutBefore D.diagram b)
    (hrb : HasPhysicalSquareCutBefore D.diagram (b + d))
    (hup : ∀ i j : Fin d, i ≤ j → noTailWindow D a d i j = noTailWindow D b d i j) :
    noTailWindow D a d = noTailWindow D b d := by
  classical
  let P := (cellProfile D.diagram).2
  let hN := D.top
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let B := wholeProperInverse P
  let Hm := physicalRawMatrix (n + 1)
  let W := embeddedNegativeInverse rows cols B
  let g := creationColumn W Hm (Pi.single 0 1)
  have hg0 : columnCoefficients g 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hN)
  let G := toeplitzGaugeUnit (n + 1) (a := columnCoefficients g) hg0
  have hQ : D.Q = (G⁻¹).val * W *
      G.val := rfl
  have hlaws := whole_proper_inverse_laws P hN
  have hflag : FlagSolution Hm W (Set.range rows) (Set.range cols) :=
    embedded_flagSolution rows cols Hm B hlaws.1 hlaws.2
  have hHt : ∀ i j : Fin (n + 1), Hm i j =
      if j.val ≤ i.val then physicalLetters (i.val - j.val) else 0 := fun i j => by
    simp [Hm, physicalRawMatrix]
  have hGt : ∀ i j : Fin (n + 1), G.val i j =
      if j.val ≤ i.val then columnCoefficients g (i.val - j.val) else 0 := fun i j => by
    change Shields.toeplitzLower (columnCoefficients g) (n + 1) i j = _
    simp
  have hGit : ∀ i j : Fin (n + 1), (G⁻¹).val i j =
      if j.val ≤ i.val then Shields.recipCoeff (columnCoefficients g) (i.val - j.val) else 0 :=
    fun i j => by
    change Shields.toeplitzLower (Shields.recipCoeff (columnCoefficients g)) (n + 1) i j = _
    simp
  have hGGi : G.val * (G⁻¹).val = 1 := Units.mul_inv G
  have hGiG : (G⁻¹).val * G.val = 1 := Units.inv_mul G
  have lower : ∀ (T : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField) (q : ℕ → CohField),
      (∀ i j : Fin (n + 1), T i j = if j.val ≤ i.val then q (i.val - j.val) else 0) →
      ∀ i j, i < j → T i j = 0 := by
    intro T q hT i j hij
    rw [hT, if_neg]
    rw [Fin.lt_def] at hij
    omega
  have hWcut : ∀ {s : ℕ}, HasPhysicalSquareCutBefore D.diagram s → ordinarySeatCut W s := by
    intro s hs
    have hq : ordinarySeatCut D.Q s := no_tail_normalized_cut D.diagram D.top hs
    have hW : W = G.val * D.Q * (G⁻¹).val := by
      rw [hQ]
      calc W = (G.val * (G⁻¹).val) * W * (G.val * (G⁻¹).val) := by
            rw [hGGi, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hW]
    exact seatCut_mul (seatCut_mul (seatCut_of_lower (lower _ _ hGt) _) hq)
      (seatCut_of_lower (lower _ _ hGit) _)
  have key := normalized_window_eq_of_upper hHt hGt hGit hGGi hGiG hflag ha hb (hWcut hla)
    (hWcut hra) (hWcut hlb) (hWcut hrb)
  unfold noTailWindow at hup ⊢
  rw [dif_pos ha, dif_pos hb] at hup ⊢
  rw [hQ] at hup ⊢
  exact key hup

/-- **The literal stationarity of the marked bands.**  The marked bands at grids `j₁` and `j₂`, each
between genuine square cuts, are equal as soon as they agree on and above the diagonal.  This
supplies the hypothesis `hZ` of `all_east_interior_eto` from the upper-triangle stationarity of
the private-suffix argument. -/
theorem oneTailBand_eq_of_upper {N : ℕ} (D : NoTailRead N) {p w j₁ j₂ : ℕ}
    (h₁ : j₁ * p + (w + 1) ≤ N + 1) (h₂ : j₂ * p + (w + 1) ≤ N + 1)
    (cl₁ : HasPhysicalSquareCutBefore D.diagram (j₁ * p))
    (cr₁ : HasPhysicalSquareCutBefore D.diagram (j₁ * p + (w + 1)))
    (cl₂ : HasPhysicalSquareCutBefore D.diagram (j₂ * p))
    (cr₂ : HasPhysicalSquareCutBefore D.diagram (j₂ * p + (w + 1)))
    (hup : ∀ i j : Fin (w + 1), i ≤ j → oneTailBand D p w j₁ i j = oneTailBand D p w j₂ i j) :
    oneTailBand D p w j₁ = oneTailBand D p w j₂ :=
  noTailWindow_eq_of_upper D h₁ h₂ cl₁ cr₁ cl₂ cr₂ hup

end SkewRestorationBash
