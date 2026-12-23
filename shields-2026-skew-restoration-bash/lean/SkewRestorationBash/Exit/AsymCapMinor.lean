/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymCapInverse
import SkewRestorationBash.OrdinaryCapLabels

/-!
# The cap minors are invertible when their prefix charge is nonnegative

For two strictly decreasing lists of the same length whose prefix charge
`#{column ≤ k} - #{row ≤ k}` is nonnegative at every `k`, each column is at most the row of the
same index.  Then the physical Toeplitz board of the two lists has a nonzero determinant.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- Nonnegative prefix charge gives sorted feasibility. -/
theorem sorted_le_of_height_nonneg {m : ℕ} {I C : Fin m → ℤ} (hI : StrictAnti I)
    (hC : StrictAnti C)
    (h : ∀ k : ℤ, 0 ≤ SkewRibbonPeriod.height (Finset.univ.image I) (Finset.univ.image C) k) :
    ∀ i, C i ≤ I i := by
  classical
  intro i
  by_contra hlt
  push_neg at hlt
  have hk := h (I i)
  unfold SkewRibbonPeriod.height at hk
  have hX : (Finset.Ici i).card ≤
      ((Finset.univ.image I).filter (· ≤ I i)).card := by
    have hsub : (Finset.Ici i).image I ⊆ (Finset.univ.image I).filter (· ≤ I i) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      exact hI.antitone (Finset.mem_Ici.mp hj)
    calc (Finset.Ici i).card = ((Finset.Ici i).image I).card :=
          (Finset.card_image_of_injective _ hI.injective).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hY : ((Finset.univ.image C).filter (· ≤ I i)).card ≤ (Finset.Ioi i).card := by
    have hsub : (Finset.univ.image C).filter (· ≤ I i) ⊆ (Finset.Ioi i).image C := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx1
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Ioi.mpr ?_, rfl⟩
      by_contra hj
      have := hC.antitone (not_lt.mp hj)
      omega
    calc _ ≤ ((Finset.Ioi i).image C).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
  rw [Fin.card_Ici] at hX
  rw [Fin.card_Ioi] at hY
  have := i.isLt
  omega

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (letterOf letterOf_of_neg letterOf_of_nonneg)

/-- TODO-COPIED from the private `map_lower_raw_eq_physical` of `OrdinaryCapLabels`. -/
theorem lowerRaw_physical {w : ℕ} {d : ℤ} (hd : d < w) :
    algebraMap (markedCapLowerField w) PhysicalCoframeField (markedCapLowerRaw w d) =
      algebraMap Lambda PhysicalCoframeField (hh d) := by
  rw [← letterOf_physical]
  rcases lt_trichotomy d 0 with h | rfl | h
  · simp [markedCapLowerRaw, show ¬ (0 < d ∧ d < w) by omega, show d ≠ 0 by omega,
      letterOf_of_neg _ h]
  · change _ = physicalCoframeLetters 0
    simp [markedCapLowerRaw]
  · rw [markedCapLowerRaw, dite_eq_left ⟨h, hd⟩, letterOf_of_nonneg _ h.le]
    rfl

/-- The lower-field cap matrix of two finsets of equal size with nonnegative prefix charge, rows
below `w` and positive columns, has a two-sided inverse. -/
theorem lower_cap_matrix_inverse {w : ℕ} {R C : Finset ℤ} (hcard : R.card = C.card)
    (hfeas : ∀ k : ℤ, 0 ≤ SkewRibbonPeriod.height R C k) (hR : ∀ r ∈ R, r ≤ w)
    (hC : ∀ c ∈ C, 0 < c) :
    ∃ B : Matrix C R (markedCapLowerField w),
      B * ordinaryCapMatrix (markedCapLowerRaw w) R C = 1 ∧
      ordinaryCapMatrix (markedCapLowerRaw w) R C * B = 1 := by
  classical
  let m := R.card
  let eR : Fin m ≃o R := R.orderIsoOfFin rfl
  let eC : Fin m ≃o C := C.orderIsoOfFin hcard.symm
  let I : Fin m → ℤ := fun i => (eR (Fin.rev i) : ℤ)
  let Cc : Fin m → ℤ := fun i => (eC (Fin.rev i) : ℤ)
  have hI : StrictAnti I := fun i j hij => by
    exact eR.strictMono (Fin.rev_lt_rev.mpr hij)
  have hCc : StrictAnti Cc := fun i j hij => by
    exact eC.strictMono (Fin.rev_lt_rev.mpr hij)
  have hIim : Finset.univ.image I = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact (eR (Fin.rev i)).2
    · intro hx
      refine Finset.mem_image.mpr ⟨Fin.rev (eR.symm ⟨x, hx⟩), Finset.mem_univ _, ?_⟩
      simp [I]
  have hCim : Finset.univ.image Cc = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact (eC (Fin.rev i)).2
    · intro hx
      refine Finset.mem_image.mpr ⟨Fin.rev (eC.symm ⟨x, hx⟩), Finset.mem_univ _, ?_⟩
      simp [Cc]
  have hle := sorted_le_of_height_nonneg hI hCc (by rw [hIim, hCim]; exact hfeas)
  let fr : Fin m ≃ R := (Fin.revPerm).trans eR.toEquiv
  let fc : Fin m ≃ C := (Fin.revPerm).trans eC.toEquiv
  let A := (ordinaryCapMatrix (markedCapLowerRaw w) R C).submatrix fr fc
  let f := algebraMap (markedCapLowerField w) PhysicalCoframeField
  have hm : A.map f = SkewRibbonPeriod.Response.srcMat I Cc := by
    ext i j
    change f (markedCapLowerRaw w ((I i) - (Cc j))) = algebraMap Lambda PhysicalCoframeField
      (hh (I i - Cc j))
    apply lowerRaw_physical
    have h1 := hR _ (eR (Fin.rev i)).2
    have h2 := hC _ (eC (Fin.rev j)).2
    change (eR (Fin.rev i) : ℤ) - (eC (Fin.rev j) : ℤ) < w
    omega
  have hu := SkewRibbonPeriod.Response.srcMat_unit I Cc
    (SkewRibbonPeriod.jt_det_ne_zero hI hCc hle)
  have hd : A.det ≠ 0 := by
    intro hz
    have hh' := congrArg Matrix.det hm
    change (f.mapMatrix A).det = (SkewRibbonPeriod.Response.srcMat I Cc).det at hh'
    rw [← RingHom.map_det, hz, map_zero] at hh'
    exact hu.ne_zero hh'.symm
  have hv : IsUnit A.det := hd.isUnit
  have hr : ordinaryCapMatrix (markedCapLowerRaw w) R C = A.submatrix fr.symm fc.symm := by
    ext i j
    simp [A]
  refine ⟨(A⁻¹).submatrix fc.symm fr.symm, ?_, ?_⟩
  · rw [hr, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hv, Matrix.submatrix_one_equiv]
  · rw [hr, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hv, Matrix.submatrix_one_equiv]

/-- **The terminal entry of a cap inverse is nonzero** when deleting the terminal row `a` and the
output column `b` leaves a cap minor of nonnegative prefix charge. -/
theorem cap_terminal_entry_ne_zero {w : ℕ} {R C : Finset ℤ} {a b : ℤ} (ha : a ∈ R) (hb : b ∈ C)
    (hcard : R.card = C.card) (hR : ∀ r ∈ R.erase a, r < w) (hC : ∀ c ∈ C, 0 < c)
    (hfeas : ∀ k : ℤ, 0 ≤ SkewRibbonPeriod.height (R.erase a) (C.erase b) k)
    (B : Matrix C R (markedCapLowerField w))
    (hMB : ordinaryCapMatrix (markedCapLowerRaw w) R C * B = 1) :
    B ⟨b, hb⟩ ⟨a, ha⟩ ≠ 0 := by
  classical
  refine corner_ne_zero_of_minor_kernel _ B hMB ⟨a, ha⟩ ⟨b, hb⟩ ?_
  intro u hu
  have hcard' : (R.erase a).card = (C.erase b).card := by
    rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb, hcard]
  obtain ⟨B', hB'M', -⟩ := lower_cap_matrix_inverse hcard' hfeas
    (fun r hr => (hR r hr).le) (fun c hc => hC c (Finset.mem_of_mem_erase hc))
  let eq : ↥(C.erase b) ≃ {k : ↥C // k ≠ ⟨b, hb⟩} :=
    { toFun := fun k => ⟨⟨k.1, Finset.mem_of_mem_erase k.2⟩, fun h =>
        (Finset.ne_of_mem_erase k.2) (congrArg Subtype.val h)⟩
      invFun := fun k => ⟨k.1.1, Finset.mem_erase.mpr ⟨fun h => k.2 (Subtype.ext h), k.1.2⟩⟩
      left_inv := fun k => rfl
      right_inv := fun k => rfl }
  let u' : ↥(C.erase b) → markedCapLowerField w := fun k => u (eq k)
  have hMu : (ordinaryCapMatrix (markedCapLowerRaw w) (R.erase a) (C.erase b)) *ᵥ u' = 0 := by
    funext i
    have h := hu ⟨⟨i.1, Finset.mem_of_mem_erase i.2⟩, fun h' =>
      (Finset.ne_of_mem_erase i.2) (congrArg Subtype.val h')⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← h]
    refine Fintype.sum_equiv eq _ _ (fun k => ?_)
    rfl
  have hu'0 : u' = 0 := by
    have := congrArg (fun x => B' *ᵥ x) hMu
    simp only [Matrix.mulVec_mulVec, hB'M', Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  funext k
  have := congrFun hu'0 (eq.symm k)
  simpa [u'] using this

/-- **The exact least output of a terminal cap slope.**  If the cap `(R, C)` has a zero prefix
charge at `k`, the next position `k + 1` is a column, and deleting the terminal row `w` and that
column leaves nonnegative prefix charge, then the terminal slope has no coefficient below `k + 1`
and a nonzero coefficient at `k + 1`. -/
theorem terminal_slope_least_output {w : ℕ} {R C : Finset ℤ} {k : ℤ} (hk0 : 0 ≤ k)
    (hw : (w : ℤ) ∈ R) (hc : k + 1 ∈ C) (hcard : R.card = C.card)
    (hR : ∀ r ∈ R.erase (w : ℤ), r < w) (hC : ∀ c ∈ C, 0 < c)
    (hcut : SkewRibbonPeriod.height R C k = 0)
    (hfeas : ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height (R.erase (w : ℤ)) (C.erase (k + 1)) l)
    (hkw : k < w)
    (B : Matrix C R (markedCapLowerField w))
    (hMB : ordinaryCapMatrix (markedCapLowerRaw w) R C * B = 1)
    (hBM : B * ordinaryCapMatrix (markedCapLowerRaw w) R C = 1) :
    (∀ n : ℕ, (n : ℤ) ≤ k → (ordinaryTerminalSlope B w).coeff n = 0) ∧
      (ordinaryTerminalSlope B w).coeff (k + 1).toNat ≠ 0 := by
  classical
  have hneg : ∀ d < 0, markedCapLowerRaw w d = 0 := by
    intro d hd
    simp [markedCapLowerRaw, show ¬ (0 < d ∧ d < w) by omega, show d ≠ 0 by omega]
  constructor
  · intro n hn
    unfold ordinaryTerminalSlope
    rw [dif_pos hw, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [Polynomial.coeff_monomial]
    split_ifs with hjn
    · rw [ordinary_cap_inverse_cross_zero hcard hcut (markedCapLowerRaw w) hneg B hBM j ⟨w, hw⟩
        (by have := hC j.1 j.2; have : (j : ℤ).toNat = n := hjn; omega) (by simpa using hkw),
        neg_zero]
    · rfl
  · unfold ordinaryTerminalSlope
    rw [dif_pos hw, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (⟨k + 1, hc⟩ : ↥C)]
    · rw [Polynomial.coeff_monomial, if_pos rfl]
      have := cap_terminal_entry_ne_zero (a := (w : ℤ)) (b := k + 1) hw hc hcard hR hC hfeas B hMB
      exact neg_ne_zero.mpr this
    · intro j _ hj
      rw [Polynomial.coeff_monomial, if_neg]
      intro h
      apply hj
      apply Subtype.ext
      have := hC j.1 j.2
      have := hC (k + 1) hc
      change (j : ℤ) = k + 1
      omega
    · intro h
      exact absurd (Finset.mem_univ _) h

end SkewRestorationBash
