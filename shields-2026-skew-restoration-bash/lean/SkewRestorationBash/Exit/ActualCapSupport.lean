/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymActualCap

/-!
# The support of an actual cap slope across a square cut

If the position sets of the seats of an actual directed cap have prefix charge zero at \(k\), the
terminal slope of the cap has no coefficient up to \(k\).  Unlike `e11_actual_cap_slope_order`
this reads the support from the cut alone, with no connectedness of a board that the position sets
come from.

The paper (`rs:spanning-zero`): "The two actual terminal coframe slopes would then start at least
at \(k+1\) and \(w-k\), making their product zero through \(w\)."

Sorry-free.
-/

open scoped Matrix
open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

/-- **The support of an actual cap slope across a square cut.** -/
theorem actual_cap_slope_support {D : Diagram} {w k : ℕ} (iw : MarkedCapSeat D w)
    (hiw : rowPos (nativeBeta D) iw.val = w) (hk : k < w)
    (hcut : SkewRibbonPeriod.height
      (Finset.univ.image fun i : MarkedCapSeat D w => ((rowPos (nativeBeta D) i.val : ℕ) : ℤ))
      (Finset.univ.image fun i : MarkedCapSeat D w => ((colPos (nativeBeta D) i.val : ℕ) : ℤ))
      (k : ℤ) = 0) :
    ∀ m : ℕ, m ≤ k → (directedMarkedCapSlope D w).coeff m = 0 := by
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
  have hneg : ∀ d < 0, markedCapLowerRaw w d = 0 := by
    intro d hd
    simp [markedCapLowerRaw, show ¬ (0 < d ∧ d < w) by omega, show d ≠ 0 by omega]
  have hcard : (Finset.univ.image p).card = (Finset.univ.image q).card := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_image_of_injective _ hq]
  have hw : (w : ℤ) ∈ Finset.univ.image p := by
    have : p iw = (w : ℤ) := by simpa [p] using hiw
    exact this ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  intro m hm
  unfold ordinaryTerminalSlope
  rw [dite_eq_left hw, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.coeff_monomial]
  split_ifs with hjn
  · have hjpos : 0 < (j : ℤ) := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp j.2
      rw [← hi]
      have := SkewCoframeRigidity.Coframe.colPos_pos (nativeBeta D) i.val
      change (0 : ℤ) < ((colPos (nativeBeta D) i.val : ℕ) : ℤ)
      exact_mod_cast this
    rw [ordinary_cap_inverse_cross_zero hcard hcut (markedCapLowerRaw w) hneg B hBM j ⟨w, hw⟩
      (by have : (j : ℤ).toNat = m := hjn; omega) (by change (k : ℤ) < (w : ℤ); exact_mod_cast hk),
      neg_zero]
  · rfl

end SkewRestorationBash
