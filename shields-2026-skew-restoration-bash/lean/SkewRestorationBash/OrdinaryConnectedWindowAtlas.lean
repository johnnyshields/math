/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedSecondPole
import SkewRestorationBash.OrdinaryConnectedHeadProducer

/-!
# Connected atlas of an occupied original window

The occupied window was read in ascending physical order. Reverse both
proper indices, keep the two added flags fixed, and identify the exact
normalized beta diagram. The Schur root and the full normalized inverse
are unchanged by this reindexing.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "a" => livePhysicalLowerLetters w

private theorem second_pole_strict_rows {α : Low} {g : (PowerSeries Low)ˣ}
    {Q : Matrix Seat Seat Kphys} (hw : 0 < w) (S : SecondPoleBorderReceipt (w := w) α g Q)
    (i : Fin (S.size + 1)) : S.board.cols i < S.board.rows i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · by_cases hs : S.size = 0
    · have he : Fin.last S.size = (0 : Fin (S.size + 1)) := Fin.ext (by
        simp only [Fin.val_last, Fin.val_zero, hs])
      have hc : S.board.cols (Fin.last S.size) = 0 := he.symm ▸ S.col_first
      rw [hc, S.row_last]
      exact Fin.lt_def.mpr (by simpa only [Fin.val_zero, Fin.val_last] using hw)
    · let j : Fin S.size := ⟨S.size - 1, by omega⟩
      have he : j.succ = Fin.last S.size := Fin.ext (by
        change S.size - 1 + 1 = S.size
        omega)
      have hg := S.proper_feasible j
      rw [he] at hg
      exact hg.trans_lt (S.board.rows_strict (Fin.castSucc_lt_last j))
  · exact (S.board.cols_strict (show j.castSucc < j.succ by
      apply Fin.lt_def.mpr
      simpa only [Fin.val_castSucc, Fin.val_succ] using Nat.lt_succ_self j.val)).trans_le
      (S.proper_feasible j)

/-- An occupied original window has the exact connected beta diagram on its
actual full physical row and column labels. In particular the matching-pole
constructor can be used without presupposing the connected atlas or changing
the own cap gauge. The returned labels describe the entire board, not just
the nonzero support of its residue. -/
theorem ordinary_connected_atlas_of_occupied_window {α : Low} {g : (PowerSeries Low)ˣ}
    {Q : Matrix Seat Seat Kphys} (hw : 0 < w) (S : SecondPoleBorderReceipt (w := w) α g Q) :
    ∃ D : BetaDiagram (S.size + 1),
      (∀ i, D.row i = ((S.board.rows i.rev).val : ℤ)) ∧
      (∀ i, D.col i = ((S.board.cols i.rev).val : ℤ)) ∧
      Nonempty (ConnectedMarkedPole (w := w) D g α Q) := by
  classical
  let D : BetaDiagram (S.size + 1) :=
    { row := fun i => (S.board.rows i.rev).val
      col := fun i => (S.board.cols i.rev).val
      row_strictAnti := fun i j hij => by
        change ((S.board.rows j.rev).val : ℤ) < (S.board.rows i.rev).val
        exact_mod_cast (Fin.lt_def.mp (S.board.rows_strict (Fin.rev_lt_rev.mpr hij)))
      col_strictAnti := fun i j hij => by
        change ((S.board.cols j.rev).val : ℤ) < (S.board.cols i.rev).val
        exact_mod_cast (Fin.lt_def.mp (S.board.cols_strict (Fin.rev_lt_rev.mpr hij)))
      row_nonempty := fun i => by
        change ((S.board.cols i.rev).val : ℤ) < (S.board.rows i.rev).val
        exact_mod_cast (Fin.lt_def.mp (second_pole_strict_rows hw S i.rev)) }
  have hD : D.Connected := by
    refine ⟨Nat.succ_pos _, ?_⟩
    intro i hi
    let k : Fin (S.size + 1) := ⟨i.val + 1, hi⟩
    let j : Fin S.size := ⟨S.size - (i.val + 1), by omega⟩
    have hc : j.succ = i.rev := Fin.ext (by
      simp only [Fin.val_rev]
      change S.size - (i.val + 1) + 1 = S.size + 1 - (i.val + 1)
      omega)
    have hr : j.castSucc = k.rev := Fin.ext (by
      simp only [Fin.val_rev]
      change S.size - (i.val + 1) = S.size + 1 - (i.val + 1 + 1)
      omega)
    have h := S.proper_feasible j
    rw [hc, hr] at h
    change ((S.board.cols i.rev).val : ℤ) ≤ (S.board.rows k.rev).val
    exact_mod_cast (Fin.le_def.mp h)
  have hD₀ : D.col (Fin.last S.size) = 0 := by
    change ((S.board.cols (Fin.last S.size).rev).val : ℤ) = 0
    simp only [Fin.rev_last, S.col_first, Fin.val_zero, Nat.cast_zero]
  have hDw : span D = w := by
    have h := span_cast D
    rw [BetaDiagram.largestLabel, hD₀, sub_zero] at h
    change (span D : ℤ) = ((S.board.rows (0 : Fin (S.size + 1)).rev).val : ℤ) at h
    rw [Fin.rev_zero, S.row_last, Fin.val_last] at h
    exact_mod_cast h
  let e : Fin S.size ≃ Fin S.size := Fin.revPerm
  let E : Fin S.size ⊕ Unit ≃ Fin S.size ⊕ Unit := Equiv.sumCongr e (Equiv.refl Unit)
  let rr := E.toEmbedding.trans S.rows
  let cc := E.toEmbedding.trans S.cols
  let W := S.lowerInverse.submatrix e e
  have hr : rr (Sum.inr ()) = Fin.last w := S.row_anchor
  have hc : cc (Sum.inr ()) = 0 := S.col_anchor
  have hrp (i : Fin S.size) : (rr (Sum.inl i)).val = rowPos D i := by
    change (S.rows (Sum.inl i.rev)).val = rowPos D i
    rw [S.row_proper]
    have h := rowPos_cast D i
    rw [hD₀, sub_zero] at h
    change (rowPos D i : ℤ) = ((S.board.rows i.succ.rev).val : ℤ) at h
    rw [Fin.rev_succ] at h
    exact_mod_cast h.symm
  have hcp (i : Fin S.size) : (cc (Sum.inl i)).val = colPos D i := by
    change (S.cols (Sum.inl i.rev)).val = colPos D i
    rw [S.col_proper]
    have h := colPos_cast D i
    rw [hD₀, sub_zero] at h
    change (colPos D i : ℤ) = ((S.board.cols i.castSucc.rev).val : ℤ) at h
    rw [Fin.rev_castSucc] at h
    exact_mod_cast h.symm
  let H := Shields.toeplitzLower a (w + 1)
  let A := H.submatrix (S.rows ∘ Sum.inl) (S.cols ∘ Sum.inl)
  have hA : H.submatrix (rr ∘ Sum.inl) (cc ∘ Sum.inl) = A.submatrix e e := rfl
  have hW : H.submatrix (rr ∘ Sum.inl) (cc ∘ Sum.inl) * W = 1 := by
    change H.submatrix (rr ∘ Sum.inl) (cc ∘ Sum.inl) *
      S.lowerInverse.submatrix e e = 1
    have he := congrArg (fun Z : Matrix (Fin S.size) (Fin S.size) Low => Z.submatrix e e)
      (show A * S.lowerInverse = 1 from S.inverse_law)
    rw [hA]
    calc
      A.submatrix e e * S.lowerInverse.submatrix e e = (A * S.lowerInverse).submatrix e e :=
        Matrix.submatrix_mul_equiv A S.lowerInverse e e e
      _ = (1 : Matrix (Fin S.size) (Fin S.size) Low).submatrix e e := he
      _ = 1 := by rw [Matrix.submatrix_one_equiv]
  let b : Fin S.size → Low := fun i => H (S.rows (Sum.inl i)) (S.cols (Sum.inr ()))
  let v : Fin S.size → Low := fun i => H (S.rows (Sum.inr ())) (S.cols (Sum.inl i))
  have hroot : liveSchurRoot a rr cc W = α := by
    change (v ∘ e) ⬝ᵥ (S.lowerInverse.submatrix e e *ᵥ (b ∘ e)) = α
    rw [Matrix.submatrix_mulVec_equiv]
    have hcancel : (b ∘ e) ∘ e.symm = b := by
      funext i
      simp only [Function.comp_apply, e.apply_symm_apply]
    rw [hcancel]
    change (∑ i : Fin S.size, v (e i) * (S.lowerInverse *ᵥ b) (e i)) = α
    rw [Equiv.sum_comp e (fun i => v i * (S.lowerInverse *ᵥ b) i)]
    exact S.root
  let φ := markedCapRawEval w
  let J := affineHeadRaw w a
  have unit_det (u c : (Fin S.size ⊕ Unit) ↪ Seat)
      (hu : u (Sum.inr ()) = Fin.last w) (hc' : c (Sum.inr ()) = 0)
      (V : Matrix (Fin S.size) (Fin S.size) Low)
      (hV : H.submatrix (u ∘ Sum.inl) (c ∘ Sum.inl) * V = 1)
      (hr' : liveSchurRoot a u c V = α) : IsUnit (((J.submatrix u c).map φ).det) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
    intro h
    have hn := (affine_head_det_map_eq_zero_iff φ a u c hu hc' V hV).mp h
    rw [hr'] at hn
    exact Polynomial.X_sub_C_ne_zero α
      ((marked_cap_raw_eval_injective hw) (hn.trans (map_zero φ).symm))
  have hRelays (f : (Fin S.size ⊕ Unit) ↪ Seat) :
      Set.range (E.toEmbedding.trans f) = Set.range f := by
    ext x
    refine ⟨fun ⟨j, hj⟩ => ⟨E j, hj⟩, fun ⟨j, hj⟩ => ⟨E.symm j, ?_⟩⟩
    change f (E (E.symm j)) = x
    rwa [E.apply_symm_apply]
  have heq : embeddedNegativeInverse rr cc ((J.submatrix rr cc).map φ)⁻¹ =
      embeddedNegativeInverse S.rows S.cols ((J.submatrix S.rows S.cols).map φ)⁻¹ :=
    embedded_inverse_eq_of_flag_ranges rr cc S.rows S.cols (J.map φ) _ _
      (Matrix.nonsing_inv_mul _ (unit_det rr cc hr hc W hW hroot))
      (Matrix.mul_nonsing_inv _ (unit_det S.rows S.cols S.row_anchor S.col_anchor S.lowerInverse
        S.inverse_law S.root)) (hRelays S.rows) (hRelays S.cols)
  obtain ⟨R⟩ := ordinary_connected_pole_of_affine_anchor hw D hD hD₀ hDw rr cc hr hc
    hrp hcp W hW α hroot S.polynomialGauge S.gauge_one
  have hGauge : Units.map (PowerSeries.map (evalRingHom α)).toMonoidHom S.polynomialGauge = g :=
    S.gauge_at_root
  have hQ : normalizedInverse (liveGauge w φ S.polynomialGauge)
      (embeddedNegativeInverse rr cc ((J.submatrix rr cc).map φ)⁻¹) = Q := by
    rw [heq]
    exact S.physical_eq.symm
  have hR : Nonempty (ConnectedMarkedPole (w := w) D
      (Units.map (PowerSeries.map (evalRingHom α)).toMonoidHom S.polynomialGauge) α
      (normalizedInverse (liveGauge w φ S.polynomialGauge)
        (embeddedNegativeInverse rr cc ((J.submatrix rr cc).map φ)⁻¹))) := ⟨R⟩
  rw [hGauge, hQ] at hR
  exact ⟨D, fun _ => rfl, fun _ => rfl, hR⟩

end SkewRestorationBash
