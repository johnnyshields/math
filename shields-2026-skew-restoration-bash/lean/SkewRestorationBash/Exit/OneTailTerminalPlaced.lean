/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailPairWiring
import SkewRestorationBash.Exit.OneTailPlacedBlock

/-!
# The balance of a cap is the cut of the whole proper flags

For the actual cap of a reading at its first true cut, the balance of its retained lists at a
position \(k\le w+1\) vanishes exactly when the whole proper flags have a square cut
before \(k\).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (colPos rowPos)

namespace BlockCorner

variable {D : Diagram} {w : ℕ}

theorem colPos_le_rowPos' (D : Diagram) (i : Fin (cellProfile D).1) :
    colPos (profileBetaDiagram (cellProfile D).2) i ≤
      rowPos (profileBetaDiagram (cellProfile D).2) i := by
  let B := profileBetaDiagram (cellProfile D).2
  change colPos B i ≤ rowPos B i
  have hB : B.Connected := SkewAreaInduction.profileBetaDiagram_connected _
  have he := hB.2 i.castSucc (by simp)
  change B.col i.castSucc ≤ B.row i.succ at he
  have hr := SkewCoframeRigidity.Coframe.rowPos_sub_colPos B i i
  omega

theorem seat_card_filter (f : MarkedCapSeat D w → ℤ) (hf : Function.Injective f) (k : ℤ) :
    ((Finset.univ.image f).filter (fun x : ℤ => k ≤ x)).card =
      (Finset.univ.filter (fun i => k ≤ f i)).card := by
  classical
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf]

theorem cap_bal_eq (A : OneTailActualCap D w) (k : ℕ) :
    LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding) k =
      ((Finset.univ.filter (fun i : MarkedCapSeat D w => (k : ℤ) ≤ rowZ D w i)).card : ℤ) -
        (Finset.univ.filter (fun i : MarkedCapSeat D w => (k : ℤ) ≤ colZ D w i)).card := by
  classical
  unfold LastComponent.bal
  have h1 := seat_card_filter (rowZ D w) rowZ_injective (k : ℤ)
  have h2 := seat_card_filter (colZ D w) colZ_injective (k : ℤ)
  rw [image_rowZ A, card_filter_map_cast] at h1
  rw [image_colZ A, card_filter_map_cast] at h2
  rw [h1, h2]

theorem cap_bal_zero_iff (A : OneTailActualCap D w)
    (hc : HasPhysicalSquareCutBefore D (w + 1)) (k : ℕ) (hk : k ≤ w + 1) :
    LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding) k = 0 ↔
      HasSquareCutBefore (rowPos (profileBetaDiagram (cellProfile D).2))
        (colPos (profileBetaDiagram (cellProfile D).2)) k := by
  classical
  rw [cap_bal_eq A k]
  have hle : ∀ i : MarkedCapSeat D w, colZ D w i ≤ rowZ D w i := fun i => by
    have := colPos_le_rowPos' D i.val
    simp only [colZ, rowZ]; exact_mod_cast this
  let R : Finset (MarkedCapSeat D w) := Finset.univ.filter (fun i => (k : ℤ) ≤ rowZ D w i)
  let C : Finset (MarkedCapSeat D w) := Finset.univ.filter (fun i => (k : ℤ) ≤ colZ D w i)
  have hsub : C ⊆ R := by
    intro i hi
    simp only [R, C, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (hle i)
  have hcut1 : ∀ j : Fin (cellProfile D).1, ¬ rowPos (profileBetaDiagram (cellProfile D).2) j < w + 1 → ¬ colPos (profileBetaDiagram (cellProfile D).2) j < w + 1 :=
    fun j h hh => h ((hc j).2 hh)
  constructor
  · intro h0
    have h0' : (R.card : ℤ) - C.card = 0 := h0
    have hEq : C = R := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro j
    by_cases hj : rowPos (profileBetaDiagram (cellProfile D).2) j < w + 1
    · let i : MarkedCapSeat D w := ⟨j, hj⟩
      constructor
      · intro hr
        have := colPos_le_rowPos' D j
        omega
      · intro hcj
        by_contra hr
        have hr : k ≤ rowPos (profileBetaDiagram (cellProfile D).2) j := not_lt.mp hr
        have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [rowZ, i]; exact_mod_cast hr⟩
        rw [← hEq] at hiR
        obtain ⟨-, hk'⟩ := Finset.mem_filter.mp hiR
        have : k ≤ colPos (profileBetaDiagram (cellProfile D).2) j := by
          simp only [colZ, i] at hk'; exact_mod_cast hk'
        omega
    · have h2 := hcut1 j hj
      constructor <;> intro h <;> omega
  · intro hcutk
    have hk' : ∀ x : ℕ, (k : ℤ) ≤ (x : ℤ) ↔ ¬ x < k := fun x => by omega
    have hEq : C = R := by
      ext i
      simp only [C, R, Finset.mem_filter, Finset.mem_univ, true_and, colZ, rowZ, hk']
      exact not_congr (hcutk i.val).symm
    show (R.card : ℤ) - C.card = 0
    rw [hEq]; ring


/-- **The last square component of a cap is a placed positive component of the whole.**  A cap
with a last square component starting at \(c\) has, in the canonical decomposition of its whole
proper flags, the placed positive component with endpoints \(c\) and \(w\). -/
theorem readerStart_placed (A : OneTailActualCap D w)
    (hc : HasPhysicalSquareCutBefore D (w + 1)) {c : Fin (w + 1)} (hs : ReaderStart A c) :
    PlacedPositiveComponent (profileBetaDiagram (cellProfile D).2) c.val w := by
  classical
  have hBc : (profileBetaDiagram (cellProfile D).2).Connected :=
    SkewAreaInduction.profileBetaDiagram_connected _
  have hBn : SkewCoframeRigidity.IsNorm (profileBetaDiagram (cellProfile D).2) :=
    (cellProfile D).2.zeta_last
  have hcw := hs.lt
  have cutc : HasSquareCutBefore (rowPos (profileBetaDiagram (cellProfile D).2))
      (colPos (profileBetaDiagram (cellProfile D).2)) c.val :=
    (cap_bal_zero_iff A hc c.val (by omega)).1 hs.bal0
  have ncut : ∀ k, c.val < k → k ≤ w → ¬ HasSquareCutBefore
      (rowPos (profileBetaDiagram (cellProfile D).2))
      (colPos (profileBetaDiagram (cellProfile D).2)) k := by
    intro k h1 h2 hcut
    have h3 := hs.balpos k h1 h2
    have h4 := (cap_bal_zero_iff A hc k (by omega)).2 hcut
    omega
  -- a flag crossing the position `c + 1`
  have hf : ∃ j : Fin (cellProfile D).1,
      colPos (profileBetaDiagram (cellProfile D).2) j < c.val + 1 ∧
        c.val + 1 ≤ rowPos (profileBetaDiagram (cellProfile D).2) j := by
    by_contra hno
    apply ncut (c.val + 1) (by omega) (by omega)
    intro j
    have hle := colPos_le_rowPos' D j
    constructor
    · intro hr; omega
    · intro hcj
      by_contra hr
      exact hno ⟨j, hcj, not_lt.mp hr⟩
  obtain ⟨j, hjc, hjr⟩ := hf
  rcases proper_flag_in_canonical_block hBc hBn j with ⟨hu, -⟩ | ⟨q, t, hB, hq, ht⟩
  · omega
  · have hq' : q ≤ c.val := by omega
    have ht' : c.val + 1 ≤ t := by omega
    have hqc : q = c.val := by
      by_contra hne
      exact placed_no_inner_cut hB (by omega) (by omega) cutc
    have htw : t = w := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨m, E, -, -, -, -, cutt, -⟩ := hB
        exact ncut (t + 1) (by omega) (by omega) cutt
      · exact placed_no_inner_cut hB (by omega) (by omega) hc
    rw [hqc, htw] at hB
    exact hB

end BlockCorner

end SkewRestorationBash
