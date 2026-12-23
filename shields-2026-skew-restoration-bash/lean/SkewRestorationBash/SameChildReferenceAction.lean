/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildWholeStencil

/-!
# Tested reference residue actions on the full child window

The actual forward native reference is compared with its same-span literal
row probe by the checked grid factorization. The genuine final cuts then
transfer each tested ambient action to the closed whole-child window.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

private theorem original_proper_column_zero_absent {n N : ℕ} (P : CornerGluing.Profile n)
    (s : Fin n ↪ Fin (N + 1)) (h : ∀ i, ((s i).val : ℤ) = P.zeta i.castSucc) :
    0 ∉ Set.range s := by
  rintro ⟨i, hi⟩
  have h0 := h i
  rw [hi, Fin.val_zero, Nat.cast_zero] at h0
  have hp := P.zeta_strictAnti (Fin.castSucc_lt_last i)
  rw [P.zeta_last] at hp
  omega

/-- An actual narrow native original and its literal same-span row probe
have the same full normalized action on a fixed-coarse residue tangent.
The needed grid factorization is produced from their original flags. -/
theorem native_profile_reference_action_in_residue
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {ω : MarkedInner} (hω : ω.IsLegal) (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m n r d : ℕ} (hm : 0 < m) (hd : (d : ℤ) = (m : ℤ) * ω.period + ω.widthZ)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : NativeForwardWordReceipt ω P.cells m ω.widthZ 0)
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω m))
    (rows cols : Fin n ↪ Fin (d + 1)) (rows₀ cols₀ : Fin r ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = P.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = P.zeta i.castSucc)
    (hrows₀ : ∀ i, ((rows₀ i).val : ℤ) = Q.xi i.succ)
    (hcols₀ : ∀ i, ((cols₀ i).val : ℤ) = Q.zeta i.castSucc)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (B₀ : Matrix (Fin r) (Fin r) (OtherField c.top))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let grid := nativeProfileGrid cols ω.period.toNat
    let N := embeddedNegativeInverse rows cols B
    let N₀ := embeddedNegativeInverse rows₀ cols₀ B₀
    let v : Fin (d + 1) → OtherField c.top := fun k => δ (residuePhysicalLetters c k.val)
    H.submatrix rows cols * B = 1 → B * H.submatrix rows cols = 1 →
    H.submatrix rows₀ cols₀ * B₀ = 1 → B₀ * H.submatrix rows₀ cols₀ = 1 →
    (∀ j, δ (creationColumn N H (Pi.single 0 1) (grid j)) = 0) →
    normalizedInverse (physicalCapGauge H rows cols B (original_proper_column_zero_absent P cols hcols))
        N *ᵥ v =
      normalizedInverse
        (physicalCapGauge H rows₀ cols₀ B₀ (original_proper_column_zero_absent Q cols₀ hcols₀))
        N₀ *ᵥ v := by
  intro H grid N N₀ v hAB hBA hAB₀ hBA₀ hfixed
  let e : Fin (d + 1) → OtherField c.top := Pi.single 0 1
  let g := creationColumn N H e
  have hz := original_proper_column_zero_absent P cols hcols
  have hz₀ := original_proper_column_zero_absent Q cols₀ hcols₀
  have hg : (0 : Fin (d + 1)) ∉ Set.range grid := by
    rintro ⟨j, hj⟩
    exact hz ⟨j.val, hj⟩
  have h := original_native_profile_factorization hω ha hw hp hm hd P Q hP hQ
    (residuePhysicalLetters c) rows cols rows₀ cols₀ hrows hcols hrows₀ hcols₀
    B B₀ hAB hAB₀ hBA₀
  have hf : g = (physicalCapGauge H rows₀ cols₀ B₀ hz₀ :
      Matrix (Fin (d + 1)) (Fin (d + 1)) (OtherField c.top)) *ᵥ
        gridQuotientColumn grid (g ∘ grid) := h
  exact residue_reference_action_of_native_factorization c rows cols B rows₀ cols₀ B₀ hz hz₀
    grid hg (g ∘ grid) δ hfixed hAB hBA hAB₀ hBA₀ hf

/-- The actual tested ambient reference action restricts to the child's
closed window. The original child and the row probe have real final cuts,
so no later column is silently removed from either action. -/
theorem residue_reference_test_restricts_to_child
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {M d : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {r s : J ↪ Fin d} (W : ResidueChildWindow c M d I J r s)
    (G : (Matrix (Fin M) (Fin M) (OtherField c.top))ˣ)
    (hG : (↑G : Matrix (Fin M) (Fin M) (OtherField c.top)).IsLowerTriangular)
    (Qprobe : Matrix (Fin M) (Fin M) (OtherField c.top))
    (hprobe : HasPhysicalInverseCut Qprobe (W.start + d))
    (v : Fin M → OtherField c.top) (h0 : ∀ j, j.val < W.start → v j = 0)
    (hTest : ∀ i : Fin d,
      (normalizedInverse G W.negative *ᵥ v) (strideWindow W.fits i) =
        (Qprobe *ᵥ v) (strideWindow W.fits i)) :
    ((normalizedInverse G W.negative).submatrix (strideWindow W.fits) (strideWindow W.fits)) *ᵥ
      (v ∘ strideWindow W.fits) =
      (Qprobe.submatrix (strideWindow W.fits) (strideWindow W.fits)) *ᵥ
        (v ∘ strideWindow W.fits) := by
  have hcut := normalized_physical_cut G hG W.negative W.negative_cuts.2
  funext i
  exact (regular_window_spectator_action W.fits _ hcut v h0 i).symm.trans
    ((hTest i).trans (regular_window_spectator_action W.fits _ hprobe v h0 i))

/-- The ambient reference tests for the true input and its lawful translated
tests give exactly the two local hypotheses used in the whole-child stencil.
Compatibility of the translated tangent itself is stated on the closed
physical window, including the terminal input. -/
theorem residue_reference_test_family_restricts
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {M d p : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {r s : J ↪ Fin d} (W : ResidueChildWindow c M d I J r s)
    (G : (Matrix (Fin M) (Fin M) (OtherField c.top))ˣ)
    (hG : (↑G : Matrix (Fin M) (Fin M) (OtherField c.top)).IsLowerTriangular)
    (Qprobe : Matrix (Fin M) (Fin M) (OtherField c.top))
    (hprobe : HasPhysicalInverseCut Qprobe (W.start + d))
    (v : Fin M → OtherField c.top) (shifted : ℕ → Fin M → OtherField c.top)
    (h0 : ∀ j, j.val < W.start → v j = 0)
    (h0shift : ∀ q, 0 < q → p ∣ q → ∀ j, j.val < W.start → shifted q j = 0)
    (hcompat : ∀ q, 0 < q → p ∣ q →
      shifted q ∘ strideWindow W.fits =
        ordinaryStrideShift (OtherField c.top) d q *ᵥ (v ∘ strideWindow W.fits))
    (hbase : ∀ i : Fin d, (normalizedInverse G W.negative *ᵥ v) (strideWindow W.fits i) =
      (Qprobe *ᵥ v) (strideWindow W.fits i))
    (hshift : ∀ q, 0 < q → p ∣ q → ∀ i : Fin d,
      (normalizedInverse G W.negative *ᵥ shifted q) (strideWindow W.fits i) =
        (Qprobe *ᵥ shifted q) (strideWindow W.fits i)) :
    let Qref := (normalizedInverse G W.negative).submatrix (strideWindow W.fits) (strideWindow W.fits)
    let Qloc := Qprobe.submatrix (strideWindow W.fits) (strideWindow W.fits)
    let vloc := v ∘ strideWindow W.fits
    Qref *ᵥ vloc = Qloc *ᵥ vloc ∧
      ∀ q, 0 < q → p ∣ q →
        Qref *ᵥ (ordinaryStrideShift (OtherField c.top) d q *ᵥ vloc) =
          Qloc *ᵥ (ordinaryStrideShift (OtherField c.top) d q *ᵥ vloc) := by
  intro Qref Qloc vloc
  refine ⟨residue_reference_test_restricts_to_child c W G hG Qprobe hprobe v h0 hbase, ?_⟩
  intro q hq hgrid
  have h := residue_reference_test_restricts_to_child c W G hG Qprobe hprobe
    (shifted q) (h0shift q hq hgrid) (hshift q hq hgrid)
  rw [hcompat q hq hgrid] at h
  exact h

end SkewRestorationBash
