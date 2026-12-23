/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymActualCap
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewRestorationBash.InclusiveCapProduct
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# The slopes of the two mate caps vanish against each other

For a one-sided source whose turned cap has no terminal row, the product of the two source cap
slopes is zero.  The affine cap products of the source and its mate agree through `w` as
polynomials in the top raw, so the quadratic coefficient transfers: the product of the two
actual mate cap slopes vanishes through degree `w`.
-/

open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

/-- **The product of the two mate cap slopes vanishes through `w`.** -/
theorem mate_slope_product_zero {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) {w : ℕ} (hw₀ : 0 < w) (hw : w < span F)
    (cFl : HasPhysicalSquareCutBefore F (w + 1)) (cFr : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cHl : HasPhysicalSquareCutBefore H (w + 1)) (cHr : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (hplus : ∀ i : MarkedCapSeat (rotate F) w, rowPos (nativeBeta (rotate F)) i.val ≠ w) :
    ∀ n ≤ w, (directedMarkedCapSlope H w * directedMarkedCapSlope (rotate H) w).coeff n = 0 := by
  have hspan := span_eq_of_cellSchur_eq hF hH hwhole
  have hwr : w < span (rotate F) := by rwa [span_rotate]
  have hwH : w < span H := by rwa [← hspan]
  have hwHr : w < span (rotate H) := by rwa [span_rotate]
  have hp := inclusive_affine_cap_product_of_cellSchur_eq hF hH hwhole hw₀ hw
    ((physical_square_cut_after_iff_word_height hF hw).mp cFl)
    ((physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hF) hwr).mp cFr)
    ((physical_square_cut_after_iff_word_height hH hwH).mp cHl)
    ((physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hH) hwHr).mp cHr)
    0 (directed_marked_cap_affine F w 0) (directed_marked_cap_affine (rotate F) w 0)
    (directed_marked_cap_affine H w 0) (directed_marked_cap_affine (rotate H) w 0)
  intro n hn
  have h := congrArg (fun p : Polynomial (markedCapLowerField w) => p.coeff 2) (hp n hn)
  simp only [ordinary_raw_product_quadratic] at h
  rw [← h, directed_marked_cap_slope_zero_of_absent_row hplus, mul_zero, Polynomial.coeff_zero]

section Conversions

variable {n : ℕ}

open SkewCofactorIndependence (BetaDiagram)

/-- The row positions of the board of a profile are the row beta set of the diagram. -/
theorem Xpos_profile (D : Diagram) :
    Xpos (profileBetaDiagram (cellProfile D).2) = SkewRibbonPeriod.betaX D := by
  ext x
  have hm : x ∈ SkewRibbonPeriod.betaX D ↔ ∃ i, (cellProfile D).2.xi i = x := by
    unfold SkewRibbonPeriod.betaX; simp
  rw [hm]
  unfold Xpos
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  change (∃ i, (cellProfile D).2.xi i - (cellProfile D).2.zeta (Fin.last _) = x) ↔ _
  rw [Profile.zeta_last]
  simp

/-- The column positions of the board of a profile are the column beta set of the diagram. -/
theorem Ypos_profile (D : Diagram) :
    Ypos (profileBetaDiagram (cellProfile D).2) = SkewRibbonPeriod.betaY D := by
  ext x
  have hm : x ∈ SkewRibbonPeriod.betaY D ↔ ∃ i, (cellProfile D).2.zeta i = x := by
    unfold SkewRibbonPeriod.betaY; simp
  rw [hm]
  unfold Ypos
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  change (∃ i, (cellProfile D).2.zeta i - (cellProfile D).2.zeta (Fin.last _) = x) ↔ _
  rw [Profile.zeta_last]
  simp

/-- The half-turn keeps the largest label. -/
theorem rotation_top_label (U : BetaDiagram (n + 1)) :
    U.rotation.row 0 - U.rotation.col (Fin.last n) = U.row 0 - U.col (Fin.last n) := by
  simp only [BetaDiagram.rotation_row, BetaDiagram.rotation_col, Fin.rev_last, Fin.rev_zero]
  unfold BetaDiagram.largestLabel
  omega

/-- The cap inverse of the half-turn exists as well. -/
theorem e11_cap_inverse_exists_rotation (U : BetaDiagram (n + 1)) (hU : U.Connected) {w s' : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hs' : (s' : ℤ) ∈ Xpos U.rotation)
    (hsw : s' < w) :
    ∃ B : Matrix ↥((Ypos U.rotation).erase 0) ↥((Xpos U.rotation).erase (s' : ℤ))
        (markedCapLowerField w),
      B * ordinaryCapMatrix (markedCapLowerRaw w) ((Xpos U.rotation).erase (s' : ℤ))
        ((Ypos U.rotation).erase 0) = 1 ∧
      ordinaryCapMatrix (markedCapLowerRaw w) ((Xpos U.rotation).erase (s' : ℤ))
        ((Ypos U.rotation).erase 0) * B = 1 :=
  e11_cap_inverse_exists U.rotation hU.rotation (by rw [rotation_top_label]; exact hw) hs' hsw

end Conversions

section CapFlags

variable {w : ℕ} {D W : Diagram}

/-- **The seat positions of an actual cap are the position sets of the closed flags with the
literal deletions.**  If the closed flags `C` of `W` omit the row `s` and column zero in the
actual cap `A`, the position sets of the seats of `A` are `Xpos ∖ {s}` and `Ypos ∖ {0}` of the
board of `W`. -/
theorem actual_cap_position_sets (A : OneTailActualCap D w) (C : OneTailClosedFlags W w)
    (s : Fin (w + 1)) (hI : C.OmitsRow A.physicalBoard s) :
    (Finset.univ.image fun i : MarkedCapSeat D w => ((rowPos (nativeBeta D) i.val : ℕ) : ℤ)) =
        (Xpos (profileBetaDiagram (cellProfile W).2)).erase (s.val : ℤ) ∧
      (Finset.univ.image fun i : MarkedCapSeat D w => ((colPos (nativeBeta D) i.val : ℕ) : ℤ)) =
        (Ypos (profileBetaDiagram (cellProfile W).2)).erase 0 := by
  classical
  have hrows : A.rows = C.rows.erase s := hI.2.1
  have hcols : A.cols = C.cols.erase 0 := hI.2.2
  constructor
  · ext x
    rw [Xpos_profile, ← C.row_labels]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, rfl⟩
      have hr := Finset.mem_erase.mp ((Finset.ext_iff.mp hrows _).mp (A.rowEquiv i).2)
      refine ⟨?_, (A.rowEquiv i).val, hr.2, ?_⟩
      · intro h
        apply hr.1
        apply Fin.ext
        have := A.row_position i
        rw [← this] at h
        exact_mod_cast h
      · rw [A.row_position]
    · rintro ⟨hx, r, hr, rfl⟩
      have hrA : r ∈ A.rows := by
        rw [hrows, Finset.mem_erase]
        exact ⟨fun h => hx (by rw [h]), hr⟩
      refine ⟨A.rowEquiv.symm ⟨r, hrA⟩, ?_⟩
      have := A.row_position (A.rowEquiv.symm ⟨r, hrA⟩)
      rw [A.rowEquiv.apply_symm_apply] at this
      exact_mod_cast this.symm
  · ext x
    rw [Ypos_profile, ← C.col_labels]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, rfl⟩
      have hr := Finset.mem_erase.mp ((Finset.ext_iff.mp hcols _).mp (A.colEquiv i).2)
      refine ⟨?_, (A.colEquiv i).val, hr.2, ?_⟩
      · intro h
        apply hr.1
        apply Fin.ext
        have := A.col_position i
        rw [← this] at h
        simpa using h
      · rw [A.col_position]
    · rintro ⟨hx, r, hr, rfl⟩
      have hrA : r ∈ A.cols := by
        rw [hcols, Finset.mem_erase]
        refine ⟨fun h => hx (by rw [h]; rfl), hr⟩
      refine ⟨A.colEquiv.symm ⟨r, hrA⟩, ?_⟩
      have := A.col_position (A.colEquiv.symm ⟨r, hrA⟩)
      rw [A.colEquiv.apply_symm_apply] at this
      exact_mod_cast this.symm

end CapFlags

end SkewRestorationBash
