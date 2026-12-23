/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymReflect
import SkewRestorationBash.OrdinaryCapLabels

/-!
# The actual cap slope against the position sets of a beta board

The actual directed cap of a diagram has its slope read from the inverse of its seat matrix.  When
the position sets of its seats are those of a beta board with a row and column zero deleted, that
slope is the terminal slope of the finset-indexed cap inverse, so its least output is read from
the height of the board.
-/

open scoped Matrix
open Polynomial

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

/-- **A seat-indexed cap inverse is a finset-indexed one.**  For injective position maps `p`, `q`
on a finite seat type, the reindexed inverse has terminal slope the sum over the seats. -/
theorem terminalSlope_of_seat_inverse {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (p q : ι → ℤ) (hp : Function.Injective p) (hq : Function.Injective q) (raw : ℤ → K)
    (Mi : Matrix ι ι K)
    (hMiM : Mi * Matrix.of (fun i j => raw (p i - q j)) = 1)
    (hMMi : Matrix.of (fun i j => raw (p i - q j)) * Mi = 1) {w : ℕ} (iw : ι) (hiw : p iw = (w : ℤ)) :
    ∃ B : Matrix ↥(Finset.univ.image q) ↥(Finset.univ.image p) K,
      B * ordinaryCapMatrix raw (Finset.univ.image p) (Finset.univ.image q) = 1 ∧
      ordinaryCapMatrix raw (Finset.univ.image p) (Finset.univ.image q) * B = 1 ∧
      ordinaryTerminalSlope B w = ∑ j : ι, monomial (q j).toNat (-Mi j iw) := by
  classical
  let ep : ι ≃ ↥(Finset.univ.image p) := Equiv.ofBijective
    (fun i => ⟨p i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a b h => hp (congrArg Subtype.val h), fun x => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp x.2
      exact ⟨i, Subtype.ext hi⟩⟩
  let eq' : ι ≃ ↥(Finset.univ.image q) := Equiv.ofBijective
    (fun i => ⟨q i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a b h => hq (congrArg Subtype.val h), fun x => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp x.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hM : ordinaryCapMatrix raw (Finset.univ.image p) (Finset.univ.image q) =
      (Matrix.of (fun i j => raw (p i - q j))).submatrix ep.symm eq'.symm := by
    ext a b
    simp only [ordinaryCapMatrix, Matrix.of_apply, Matrix.submatrix_apply]
    congr 1
    have h1 : p (ep.symm a) = (a : ℤ) := congrArg Subtype.val (ep.apply_symm_apply a)
    have h2 : q (eq'.symm b) = (b : ℤ) := congrArg Subtype.val (eq'.apply_symm_apply b)
    rw [h1, h2]
  refine ⟨Mi.submatrix eq'.symm ep.symm, ?_, ?_, ?_⟩
  · rw [hM, Matrix.submatrix_mul_equiv, hMiM, Matrix.submatrix_one_equiv]
  · rw [hM, Matrix.submatrix_mul_equiv, hMMi, Matrix.submatrix_one_equiv]
  · have hw0 : (w : ℤ) ∈ Finset.univ.image p := hiw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hmem : (⟨(w : ℤ), hw0⟩ : ↥(Finset.univ.image p)) = ep iw := Subtype.ext hiw.symm
    unfold ordinaryTerminalSlope
    rw [dif_pos hw0]
    refine Fintype.sum_equiv eq'.symm _ _ (fun j => ?_)
    have h2 : q (eq'.symm j) = (j : ℤ) := congrArg Subtype.val (eq'.apply_symm_apply j)
    simp only [Matrix.submatrix_apply, hmem, Equiv.symm_apply_apply]
    rw [h2]

section Actual

variable {n : ℕ}

/-- `e11_cap_slope_order` for finsets known to be the position sets up to equality. -/
theorem e11_cap_slope_order_of_eq (U : BetaDiagram (n + 1)) (hU : U.Connected) {w s' kmax : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hs' : (s' : ℤ) ∈ Xpos U) (hsw : s' < w)
    (hmax : IsGreatest {k : ℕ | k < s' ∧ heightU U k = 1} kmax) (R C : Finset ℤ)
    (hRe : R = (Xpos U).erase (s' : ℤ)) (hCe : C = (Ypos U).erase 0)
    (B : Matrix ↥C ↥R (markedCapLowerField w))
    (hMB : ordinaryCapMatrix (markedCapLowerRaw w) R C * B = 1)
    (hBM : B * ordinaryCapMatrix (markedCapLowerRaw w) R C = 1) :
    (∀ m : ℕ, m ≤ kmax → (ordinaryTerminalSlope B w).coeff m = 0) ∧
      (ordinaryTerminalSlope B w).coeff (kmax + 1) ≠ 0 := by
  subst hRe hCe
  exact e11_cap_slope_order U hU hw hs' hsw hmax B hMB hBM

/-- **The least output of the actual cap slope.**  The actual directed cap of `D` at `w` has seats
whose position sets are those of a connected beta board `U` with the row `s'` and column zero
deleted.  Its slope has no coefficient up to `kmax` and a nonzero coefficient at `kmax + 1`. -/
theorem e11_actual_cap_slope_order {D : Diagram} (U : BetaDiagram (n + 1))
    (hU : U.Connected) {w s' kmax : ℕ} (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n))
    (hs' : (s' : ℤ) ∈ Xpos U) (hsw : s' < w)
    (hmax : IsGreatest {k : ℕ | k < s' ∧ heightU U k = 1} kmax)
    (iw : MarkedCapSeat D w) (hiw : rowPos (nativeBeta D) iw.val = w)
    (hR : Finset.univ.image (fun i : MarkedCapSeat D w => ((rowPos (nativeBeta D) i.val : ℕ) : ℤ)) =
      (Xpos U).erase (s' : ℤ))
    (hC : Finset.univ.image (fun i : MarkedCapSeat D w => ((colPos (nativeBeta D) i.val : ℕ) : ℤ)) =
      (Ypos U).erase 0) :
    (∀ m : ℕ, m ≤ kmax → (directedMarkedCapSlope D w).coeff m = 0) ∧
      (directedMarkedCapSlope D w).coeff (kmax + 1) ≠ 0 := by
  classical
  let p : MarkedCapSeat D w → ℤ := fun i => ((rowPos (nativeBeta D) i.val : ℕ) : ℤ)
  let q : MarkedCapSeat D w → ℤ := fun i => ((colPos (nativeBeta D) i.val : ℕ) : ℤ)
  have hp : Function.Injective p := fun a b h => by
    have h' : ((rowPos (nativeBeta D) a.val : ℕ) : ℤ) = rowPos (nativeBeta D) b.val := h
    exact Subtype.ext ((SkewCoframeRigidity.Coframe.rowPos_strictAnti (nativeBeta D)).injective
      (by exact_mod_cast h'))
  have hq : Function.Injective q := fun a b h => by
    have h' : ((colPos (nativeBeta D) a.val : ℕ) : ℤ) = colPos (nativeBeta D) b.val := h
    exact Subtype.ext ((SkewCoframeRigidity.Coframe.colPos_strictAnti (nativeBeta D)).injective
      (by exact_mod_cast h'))
  have hMu : IsUnit (markedCapLowerMatrix D w) := retained_lower_matrix_isUnit D w
  have hdet : IsUnit (markedCapLowerMatrix D w).det := (Matrix.isUnit_iff_isUnit_det _).mp hMu
  have hMdef : markedCapLowerMatrix D w = Matrix.of (fun i j => markedCapLowerRaw w (p i - q j)) :=
    rfl
  obtain ⟨B, hBM, hMB, hslope⟩ := terminalSlope_of_seat_inverse p q hp hq (markedCapLowerRaw w)
    (markedCapLowerMatrix D w)⁻¹
    (by rw [← hMdef]; exact Matrix.nonsing_inv_mul _ hdet)
    (by rw [← hMdef]; exact Matrix.mul_nonsing_inv _ hdet) iw (w := w) (by simpa [p] using hiw)
  have hslope' : directedMarkedCapSlope D w = ordinaryTerminalSlope B w := by
    rw [directed_marked_cap_slope_of_terminal_row iw hiw, hslope]
    change (∑ j : MarkedCapSeat D w, monomial (colPos (nativeBeta D) j.val)
      (-(markedCapLowerMatrix D w)⁻¹ j iw)) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [q]
  rw [hslope']
  exact e11_cap_slope_order_of_eq U hU hw hs' hsw hmax _ _ hR hC B hMB hBM

end Actual

end SkewRestorationBash
