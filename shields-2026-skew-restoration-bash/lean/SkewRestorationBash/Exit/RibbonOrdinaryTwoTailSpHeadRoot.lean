/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryConnectedWindowAtlas
import SkewRestorationBash.OrdinaryBalancedMarkedWords
import SkewRestorationBash.CentralPlacedGeometry

/-!
# The monic of an occupied head

An occupied head read at the root \(\alpha\) has a connected board whose top quotient is
\(h_w-\alpha\): the root of the border receipt is the intrinsic root of the profile of that board.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
open SkewCoframeRigidity (IsNorm)
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters connectedBetaProfile)

section HeadRoot

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "a" => livePhysicalLowerLetters w

private theorem tts_placed_rows {m : ℕ} (E : BetaDiagram (m + 1)) (en : IsNorm E)
    (he : E.Connected) (i : Fin (m + 1)) : (connectedBetaProfile E en he).xi i = E.row i := by
  change (Profile.equivBetaPair (n := m) ((Profile.equivBetaPair (n := m)).symm _)).xi i = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem tts_placed_cols {m : ℕ} (E : BetaDiagram (m + 1)) (en : IsNorm E)
    (he : E.Connected) (i : Fin (m + 1)) : (connectedBetaProfile E en he).zeta i = E.col i := by
  change (Profile.equivBetaPair (n := m) ((Profile.equivBetaPair (n := m)).symm _)).zeta i = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The monic of the board of an occupied head.** -/
theorem tts_receipt_monic {α : Low} {g : (PowerSeries Low)ˣ} {Q : Matrix Seat Seat Kphys}
    (hw : 0 < w) (S : SecondPoleBorderReceipt (w := w) α g Q) {D : BetaDiagram (S.size + 1)}
    (hrow : ∀ i, D.row i = ((S.board.rows i.rev).val : ℤ))
    (hcol : ∀ i, D.col i = ((S.board.cols i.rev).val : ℤ))
    (hD : D.Connected) (hDn : D.col (Fin.last S.size) = 0) :
    noTailPanelMonic (connectedBetaProfile D hDn hD) = noTailTopEval w (X - C α) := by
  classical
  let P := connectedBetaProfile D hDn hD
  have hxi : ∀ i, P.xi i = D.row i := tts_placed_rows D hDn hD
  have hzeta : ∀ i, P.zeta i = D.col i := tts_placed_cols D hDn hD
  have hP0 : P.xi 0 = (w : ℤ) := by
    rw [hxi, hrow, Fin.rev_zero, S.row_last, Fin.val_last]
  obtain ⟨-, hmon⟩ := ordinary_no_tail_intrinsic_anchor P hP0 hw
  -- the root of the receipt is the root of the profile
  let e : Fin S.size ≃ Fin S.size := Fin.revPerm
  let E : Fin S.size ⊕ Unit ≃ Fin S.size ⊕ Unit := Equiv.sumCongr e (Equiv.refl Unit)
  let rr := E.toEmbedding.trans S.rows
  let cc := E.toEmbedding.trans S.cols
  let W := S.lowerInverse.submatrix e e
  let H := Shields.toeplitzLower a (w + 1)
  have hrr : noTailPanelRows P hP0 = rr := by
    ext x
    cases x with
    | inl i =>
      change (noTailFullRows P hP0 ((finSuccEquiv S.size).symm (some i))).val =
        (S.rows (Sum.inl i.rev)).val
      rw [finSuccEquiv_symm_some, S.row_proper]
      have h1 : ((noTailFullRows P hP0 i.succ).val : ℤ) = P.xi i.succ :=
        Int.toNat_of_nonneg (P.xi_pos _).le
      have h2 := hrow i.succ
      rw [Fin.rev_succ, ← hxi] at h2
      exact_mod_cast h1.trans h2
    | inr u =>
      cases u
      change (noTailFullRows P hP0 ((finSuccEquiv S.size).symm none)).val =
        (S.rows (Sum.inr ())).val
      rw [finSuccEquiv_symm_none, S.row_anchor, Fin.val_last]
      have h1 : ((noTailFullRows P hP0 0).val : ℤ) = P.xi 0 :=
        Int.toNat_of_nonneg (P.xi_pos _).le
      exact_mod_cast h1.trans hP0
  have hcc : noTailPanelCols P hP0 = cc := by
    ext x
    cases x with
    | inl i =>
      change (noTailFullCols P hP0 (finSuccEquivLast.symm (some i))).val =
        (S.cols (Sum.inl i.rev)).val
      rw [finSuccEquivLast_symm_some, S.col_proper]
      have h1 : ((noTailFullCols P hP0 i.castSucc).val : ℤ) = P.zeta i.castSucc :=
        Int.toNat_of_nonneg (P.zeta_nonneg _)
      have h2 := hcol i.castSucc
      rw [Fin.rev_castSucc, ← hzeta] at h2
      exact_mod_cast h1.trans h2
    | inr u =>
      cases u
      change (noTailFullCols P hP0 (finSuccEquivLast.symm none)).val =
        (S.cols (Sum.inr ())).val
      rw [finSuccEquivLast_symm_none, S.col_anchor, Fin.val_zero]
      have h1 : ((noTailFullCols P hP0 (Fin.last S.size)).val : ℤ) = P.zeta (Fin.last S.size) :=
        Int.toNat_of_nonneg (P.zeta_nonneg _)
      have h2 := hzeta (Fin.last S.size)
      exact_mod_cast h1.trans (h2.trans hDn)
  have hA : noTailProperLower P hP0 = H.submatrix (rr ∘ Sum.inl) (cc ∘ Sum.inl) := by
    unfold noTailProperLower
    rw [hrr, hcc]
  have hW : H.submatrix (rr ∘ Sum.inl) (cc ∘ Sum.inl) * W = 1 := by
    let A := H.submatrix (S.rows ∘ Sum.inl) (S.cols ∘ Sum.inl)
    have hA' : H.submatrix (rr ∘ Sum.inl) (cc ∘ Sum.inl) = A.submatrix e e := rfl
    have he := congrArg (fun Z : Matrix (Fin S.size) (Fin S.size) Low => Z.submatrix e e)
      (show A * S.lowerInverse = 1 from S.inverse_law)
    rw [hA']
    calc
      A.submatrix e e * S.lowerInverse.submatrix e e = (A * S.lowerInverse).submatrix e e :=
        Matrix.submatrix_mul_equiv A S.lowerInverse e e e
      _ = (1 : Matrix (Fin S.size) (Fin S.size) Low).submatrix e e := he
      _ = 1 := by rw [Matrix.submatrix_one_equiv]
  have hroot : liveSchurRoot a rr cc W = α := by
    let b : Fin S.size → Low := fun i => H (S.rows (Sum.inl i)) (S.cols (Sum.inr ()))
    let v : Fin S.size → Low := fun i => H (S.rows (Sum.inr ())) (S.cols (Sum.inl i))
    change (v ∘ e) ⬝ᵥ (S.lowerInverse.submatrix e e *ᵥ (b ∘ e)) = α
    rw [Matrix.submatrix_mulVec_equiv]
    have hcancel : (b ∘ e) ∘ e.symm = b := by
      funext i
      simp only [Function.comp_apply, e.apply_symm_apply]
    rw [hcancel]
    change (∑ i : Fin S.size, v (e i) * (S.lowerInverse *ᵥ b) (e i)) = α
    rw [Equiv.sum_comp e (fun i => v i * (S.lowerInverse *ᵥ b) i)]
    exact S.root
  have hinv : (noTailProperLower P hP0)⁻¹ = W := by
    apply Matrix.inv_eq_right_inv
    rw [hA]; exact hW
  show noTailPanelMonic P = noTailTopEval w (X - C α)
  rw [← hmon]
  congr 3
  rw [hinv, hrr, hcc]
  exact hroot

/-- **The top quotient of the board of an occupied head.** -/
theorem tts_receipt_top_quotient {α : Low} {g : (PowerSeries Low)ˣ} {Q : Matrix Seat Seat Kphys}
    (hw : 0 < w) (S : SecondPoleBorderReceipt (w := w) α g Q) {D : BetaDiagram (S.size + 1)}
    (hrow : ∀ i, D.row i = ((S.board.rows i.rev).val : ℤ))
    (hcol : ∀ i, D.col i = ((S.board.cols i.rev).val : ℤ))
    (hD : D.Connected) (hDn : D.col (Fin.last S.size) = 0) :
    topQuotientOf physicalCoframeLetters D = physicalCoframeLetters w - algebraMap Low Kphys α := by
  obtain ⟨-, htop⟩ := ordinary_spanning_source_root_data (connectedBetaProfile D hDn hD) α
    (tts_receipt_monic hw S hrow hcol hD hDn)
  rwa [placed_profile_beta_eq D hDn hD] at htop

end HeadRoot

end SkewRestorationBash
