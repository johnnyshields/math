/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CapBlockProduct
import SkewRestorationBash.Exit.CapDetBridge
import SkewRestorationBash.BirthCount

/-!
# The multiplicity of a prime in an actual cap is its placed count in the cap window

For a connected read `R` with a true cut before `w + 1` and a selected prime `π` of span `B ≤ w`,
the determinant of the actual cap of `R` is `π ^ r` times a factor not divisible by `π`, where `r`
is the number of placed copies of `π` in `R` starting in `[1, w - B]`.  There is no replacement of
column zero in the actual cap of a read: its flags are the proper flags of the read below the cut.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **The cap multiplicity is the placed count in the cap window.** -/
theorem cap_multiplicity_eq_placed {N w : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    (hc : HasPhysicalSquareCutBefore R.diagram (w + 1))
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (hBw : CornerGluing.span D ≤ w) :
    ∃ K : Lambda,
      capRational ((((OneTailActualCap.ofCut R.diagram w hc).physicalBoard).mapBy
          (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
        CornerGluing.cellSchur D hD.1 ^
          placedCount R (CornerGluing.cellSchur D hD.1) (w - CornerGluing.span D) * K ∧
      ¬ CornerGluing.cellSchur D hD.1 ∣ K := by
  classical
  rw [ofCut_capRational_eq_lowerWeakCap_detA hc, lowerWeakCap_detA]
  let P := SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2
  have hcut : ∀ k : Fin (cellProfile R.diagram).1,
      P.xi k.succ < ((w + 1 : ℕ) : ℤ) ↔ P.zeta k.castSucc < ((w + 1 : ℕ) : ℤ) :=
    fun k => physical_cut_xi_zeta hc k
  obtain ⟨K, hK, hK'⟩ := cap_minor_multiplicity (hD := hD) P hcut
  refine ⟨K, ?_, hK'⟩
  have hdet : ((profileJT (cellProfile R.diagram).2).submatrix
        (Subtype.val : (lowerCapSlots (profileProperCap (cellProfile R.diagram).2) (w + 1)) →
          Fin (cellProfile R.diagram).1) Subtype.val).det =
      (((CornerGluing.jtMatrix (fun i : Fin (cellProfile R.diagram).1 => P.xi i.succ)
        (fun j => P.zeta j.castSucc)).submatrix
        (Subtype.val : {k : Fin (cellProfile R.diagram).1 // P.xi k.succ < ((w + 1 : ℕ) : ℤ)} →
          Fin (cellProfile R.diagram).1) Subtype.val).det) := by
    let e : {k : Fin (cellProfile R.diagram).1 // P.xi k.succ < ((w + 1 : ℕ) : ℤ)} ≃
        (lowerCapSlots (profileProperCap (cellProfile R.diagram).2) (w + 1)) :=
      Equiv.subtypeEquivRight (fun k => by
        simp only [lowerCapSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl)
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
  -- the starts below the cut are the starts at most `w - B`
  have hfilter : (selectedNativeBirthStarts (hD := hD) P).filter
        (fun x => decide (x < ((w + 1 : ℕ) : ℤ))) =
      (selectedNativeBirthStarts (hD := hD) P).filter
        (fun x => decide (x ≤ ((w - CornerGluing.span D : ℕ) : ℤ))) := by
    apply List.filter_congr
    intro a ha
    have hseat := selected_start_cut_iff R hR ha hc
    simp only [decide_eq_decide]
    push_cast [Nat.cast_sub hBw]
    omega
  have hlen : ((selectedNativeBirthStarts (hD := hD) P).filter
        (fun x => decide (x < ((w + 1 : ℕ) : ℤ)))).length =
      placedCount R (CornerGluing.cellSchur D hD.1) (w - CornerGluing.span D) := by
    rw [hfilter]
    exact starts_card_eq_placed R hR (w - CornerGluing.span D)
  rw [hdet, hK, hlen]

end SkewRestorationBash
