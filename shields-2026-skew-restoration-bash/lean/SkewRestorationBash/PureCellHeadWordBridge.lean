/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellFirstHeadReturn

/-!
# Actual native source heads

The complete embedded first-head square reads the closed compiler words
at its true physical positions. A source native endpoint is calibrated
before any Laurent comparison, with its actual weak board and full flags.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewAreaInduction (native_beta_words)
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

private theorem proper_interior_closed_words {D : Diagram} (hD : IsConnectedSkew D)
    {n : ℕ} (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (x : Fin (n + 1)) (hx : 0 < x.val) :
    (x ∈ Set.range (wholeProperRows (cellProfile D).2 ht) ↔ Xw D x.val = 1) ∧
      (x ∈ Set.range (wholeProperCols (cellProfile D).2 ht) ↔ Yw D x.val = 1) := by
  let P := (cellProfile D).2
  have hspan : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).trans ht
  have hxN : (x.val : ℤ) < span D := by rw [hspan]; exact_mod_cast x.isLt
  have hx₀ : (0 : ℤ) < x.val := by exact_mod_cast hx
  have h := native_beta_words hD hx₀.le hxN.le
  have hr : x ∈ Set.range (wholeProperRows P ht) ↔ (x.val : ℤ) ∈ betaX D := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, (whole_proper_row_int P ht i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.cases ?_ (fun j hj => ?_) i
      · intro hi
        change P.xi 0 = (x.val : ℤ) at hi
        rw [ht] at hi
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_row_int P ht j).trans hj)⟩
  have hc : x ∈ Set.range (wholeProperCols P ht) ↔ (x.val : ℤ) ∈ betaY D := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, (whole_proper_col_int P ht i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.lastCases ?_ (fun j hj => ?_) i
      · intro hi
        change P.zeta (Fin.last _) = (x.val : ℤ) at hi
        rw [P.zeta_last] at hi
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_col_int P ht j).trans hj)⟩
  exact ⟨hr.trans h.1, hc.trans h.2⟩

/-- The typed actual cut embeddings see the entire closed word on both
axes. The target is strictly interior to the original parent, but its local
coordinate zero and its local last coordinate are both retained. -/
theorem original_head_cut_flags_closed_words {D : Diagram} (hD : IsConnectedSkew D)
    {n q w : ℕ} (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hq : 0 < q) (hw : q + (w + 1) ≤ n + 1)
    (ha : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 ht i).val)
      (fun i => (wholeProperCols (cellProfile D).2 ht i).val) q)
    (hb : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 ht i).val)
      (fun i => (wholeProperCols (cellProfile D).2 ht i).val) (q + (w + 1))) :
    let legs := centralBandEmbeddings (wholeProperRows (cellProfile D).2 ht)
      (wholeProperCols (cellProfile D).2 ht) ha hb
    ∀ x : Fin (w + 1),
      (x ∈ Finset.univ.map legs.1 ↔ Xw D (q + x.val : ℕ) = 1) ∧
      (x ∈ Finset.univ.map legs.2 ↔ Yw D (q + x.val : ℕ) = 1) := by
  let P := (cellProfile D).2
  let rows := wholeProperRows P ht
  let cols := wholeProperCols P ht
  let J := CentralBandFlags (fun i => (rows i).val) q (q + (w + 1))
  let legs := centralBandEmbeddings rows cols ha hb
  have hr (i : J) : (legs.1 i).val + q = (rows i.val.val).val := by
    change (rows i.val.val).val - q + q = (rows i.val.val).val
    have h : ¬ (rows i.val.val).val < q := i.val.property
    omega
  have hc (i : J) : (legs.2 i).val + q = (cols i.val.val).val := by
    change (cols i.val.val).val - q + q = (cols i.val.val).val
    have h : ¬ (cols i.val.val).val < q := fun h => i.val.property ((ha _).mpr h)
    omega
  change ∀ x : Fin (w + 1),
    (x ∈ Finset.univ.map legs.1 ↔ Xw D (q + x.val : ℕ) = 1) ∧
    (x ∈ Finset.univ.map legs.2 ↔ Yw D (q + x.val : ℕ) = 1)
  intro x
  let y := strideWindow hw x
  have hy : y.val = q + x.val := rfl
  have hyq : q ≤ y.val := by omega
  have hyl : y.val < q + (w + 1) := by have := x.isLt; omega
  have hlit := proper_interior_closed_words hD ht y (hq.trans_le hyq)
  rw [hy] at hlit
  constructor
  · rw [← hlit.1, Finset.mem_map]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i.val.val, Fin.ext (by rw [← hr i, hi, hy]; omega)⟩
    · rintro ⟨i, hi⟩
      have hv : (rows i).val = y.val := congrArg Fin.val hi
      have hl : ¬ (rows i).val < q := by omega
      have hh : (rows i).val < q + (w + 1) := by omega
      let k : J := ⟨⟨i, hl⟩, hh⟩
      refine ⟨k, Finset.mem_univ _, Fin.ext ?_⟩
      have hp : (legs.1 k).val + q = (rows i).val := hr k
      omega
  · rw [← hlit.2, Finset.mem_map]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i.val.val, Fin.ext (by rw [← hc i, hi, hy]; omega)⟩
    · rintro ⟨i, hi⟩
      have hv : (cols i).val = y.val := congrArg Fin.val hi
      have hl : ¬ (rows i).val < q := fun h => by
        have hh : (cols i).val < q := (ha i).mp h
        omega
      have hcl : (cols i).val < q + (w + 1) := hv.symm ▸ hyl
      have hh : (rows i).val < q + (w + 1) := (hb i).mpr hcl
      let k : J := ⟨⟨i, hl⟩, hh⟩
      refine ⟨k, Finset.mem_univ _, Fin.ext ?_⟩
      have hp : (legs.2 k).val + q = (cols i).val := hc k
      omega

/-- An actual native source head has the correct calibration in the
original raw field as soon as its complete flags and shared gauge are read.
This is exact even when the native minor is disconnected or nonspanning. -/
theorem first_source_native_calibration {S w : ℕ}
    (A B W : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (T V : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (c : CohField)
    (hc : c ∈ centralOtherRaws S)
    (hgap : normalizedInverse G B.physicalInverse - normalizedInverse G A.physicalInverse = c • V)
    (hflags : (W.rows = A.rows ∧ W.cols = A.cols) ∨ (W.rows = B.rows ∧ W.cols = B.cols)) :
    FirstGridHeadCalibration S 0 (normalizedInverse G W.physicalInverse)
      (normalizedInverse G A.physicalInverse) T V := by
  have hboard (X : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
      (hr : W.rows = X.rows) (hs : W.cols = X.cols) : W.physicalInverse = X.physicalInverse := by
    apply W.solve_unique
    · intro i hi j
      exact W.output_absent hi
    · intro i hi j
      exact X.output_absent (hs ▸ hi)
    · intro i hi j
      rw [W.row_equation hi, X.row_equation (hr ▸ hi)]
  rcases hflags with h | h
  · refine ⟨0, (centralOtherRaws S).zero_mem, fun i j => ?_⟩
    rw [hboard A h.1 h.2]
    simp
  · refine ⟨c, hc, fun i j => ?_⟩
    rw [hboard B h.1 h.2, sub_eq_iff_eq_add.mp hgap]
    simp [add_comm]

end

end SkewRestorationBash
