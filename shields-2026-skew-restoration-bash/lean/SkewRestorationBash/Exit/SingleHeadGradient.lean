/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleGridContext
import SkewRestorationBash.Exit.SingleEndGradient

/-!
# The derivative of a parent's coframe coefficient at a current head

At an admitted grid `j p`, the coefficient of `z^{j p}` in the forward coframe of a connected parent
has derivative in `h_{j p + v}` equal to minus the logarithmic derivative in `h_v` of the whole of
its current head of span `v`, and zero derivative in every higher raw.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response Hprod MvPolynomial HeadCoeff PeriodBand BandUnion
  SkewCofactorIndependence SkewCoframeRigidity

theorem current_head_gradient {p : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p H j) {Y : Diagram}
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hq : minContent Y - minContent H = ((j * p : ℕ) : ℤ)) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) :
    ∃ (v : ℕ+) (s : Lambda), (v : ℕ) = span Y ∧ s = cellSchur Y ∧
      (∀ M : ℕ+, (M : ℕ) = j * p + span Y →
        gradK M ((profileForwardCoframe (cellProfile H).2).coeff (j * p)) =
          -(iota (pderiv v s) / iota s)) ∧
      (∀ M : ℕ+, j * p + span Y < (M : ℕ) →
        gradK M ((profileForwardCoframe (cellProfile H).2).coeff (j * p)) = 0) := by
  obtain ⟨m, E, Pn, h, hc, hn, hspan, hschur, hGE⟩ := current_head_gridEnd hp hD hj hadm hY hq hN
  set K := profileBetaDiagram (contextProfile hp hj hadm) with hKdef
  have hKn : IsNorm K := (contextProfile hp hj hadm).zeta_last
  obtain ⟨PB, hxB, hzB⟩ := exists_profile_of_beta E hc hn
  obtain ⟨Pr, hxU, hzU⟩ := exists_splice_profile E K hn hKn hc
    (profileBetaDiagram_connected _)
  have hK0 : K.row 0 = ((j * p : ℕ) : ℤ) := by
    change (contextProfile hp hj hadm).xi 0 = _
    unfold contextProfile
    rw [flagProfile_xi_zero]
  have hEtop : E.row 0 = (span Y : ℤ) := by
    rw [Coframe.row_zero_eq E hn, hspan]
  have hPr0 : Pr.xi 0 = ((j * p + span Y : ℕ) : ℤ) := by
    rw [hxU, splice_span E K hn hKn, hK0, hEtop]; push_cast; ring
  have hPB0 : PB.xi 0 = (span Y : ℤ) := by rw [hxB, hEtop]
  obtain ⟨N, hNe⟩ := exists_top_index Pr
  obtain ⟨NB, hNBe⟩ := exists_top_index PB
  have hNval : (N : ℕ) = j * p + span Y := by
    have := hNe; rw [hPr0] at this; exact_mod_cast this
  have hNBval : (NB : ℕ) = span Y := by
    have := hNBe; rw [hPB0] at this; exact_mod_cast this
  have hPBs : PB.schur = cellSchur Y := by
    rw [hschur]; exact profile_schur_eq_board PB E hxB hzB
  -- the coefficient of the parent is the top coefficient of the end
  have hcoeff : (profileForwardCoframe (cellProfile H).2).coeff (j * p) =
      (srcR (fun i : Fin (Pn + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
          (cellProfile H).2.xi (Fin.cast h i).succ)
        (fun i : Fin (Pn + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
          (cellProfile H).2.zeta (Fin.cast h i).castSucc)).coeff
        ((fun i : Fin (Pn + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
          (cellProfile H).2.zeta (Fin.cast h i).castSucc)
          (Fin.natAdd Pn (Fin.rev (Fin.natAdd (unionAt p j (rowsBlock p H j)).card
            (0 : Fin (m + 1)))))).toNat := by
    have e1 := srcR_equiv (finCongr h) (wholeProperRowFlags (cellProfile H).2)
      (wholeProperColFlags (cellProfile H).2)
    have hidx := congrFun hGE.cols (Fin.rev (Fin.natAdd (unionAt p j (rowsBlock p H j)).card
      (0 : Fin (m + 1))))
    rw [Fin.rev_rev, Fin.append_right] at hidx
    have h0 : colSeq E ((0 : Fin (m + 1)) : ℕ) = 0 := by
      show colSeq E 0 = 0
      rw [colSeq_apply E 0 (by omega)]
      exact hn
    simp only [h0, add_zero, hK0] at hidx
    have hidx' : (cellProfile H).2.zeta (Fin.cast h (Fin.natAdd Pn (Fin.rev (Fin.natAdd
        (unionAt p j (rowsBlock p H j)).card (0 : Fin (m + 1)))))).castSucc = ((j * p : ℕ) : ℤ) := by
      simpa using hidx
    have hidx2 : ((fun i : Fin (Pn + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
          (cellProfile H).2.zeta (Fin.cast h i).castSucc)
          (Fin.natAdd Pn (Fin.rev (Fin.natAdd (unionAt p j (rowsBlock p H j)).card
            (0 : Fin (m + 1)))))).toNat = j * p := by
      show ((cellProfile H).2.zeta (Fin.cast h (Fin.natAdd Pn (Fin.rev (Fin.natAdd
        (unionAt p j (rowsBlock p H j)).card (0 : Fin (m + 1)))))).castSucc).toNat = _
      rw [hidx', Int.toNat_natCast]
    rw [hidx2]
    exact (congrArg (fun q => q.coeff (j * p)) e1).symm
  have hgrad := GridEnd.top_gradient' E K hn hKn hGE (contextProfile hp hj hadm) PB Pr rfl rfl hxB hzB
    hxU hzU N NB hNe hNBe
  have hgradL := fun M hM => GridEnd.top_gradient_lower E K hn hKn hGE (contextProfile hp hj hadm) PB
    Pr rfl rfl hxB hzB hxU hzU N NB M hNe hNBe hM
  refine ⟨NB, cellSchur Y, hNBval, rfl, ?_, ?_⟩
  · intro M hM
    have hMN : M = N := PNat.coe_injective (by rw [hM, hNval])
    subst hMN
    rw [hcoeff, hgrad, hPBs]
  · intro M hM
    rw [hcoeff]
    exact hgradL M (by omega)

theorem current_head_lower {p : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p H j) {Y : Diagram}
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hq : minContent Y - minContent H = ((j * p : ℕ) : ℤ)) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (a : ℕ) (ha : a < j * p) :
    InVars (rawsBelow (j * p)) ((profileForwardCoframe (cellProfile H).2).coeff a) := by
  obtain ⟨m, E, Pn, h, hc, hn, hspan, hschur, hGE⟩ := current_head_gridEnd hp hD hj hadm hY hq hN
  have hK0 : (profileBetaDiagram (contextProfile hp hj hadm)).row 0 = ((j * p : ℕ) : ℤ) := by
    change (contextProfile hp hj hadm).xi 0 = _
    unfold contextProfile
    rw [flagProfile_xi_zero]
  have e1 := srcR_equiv (finCongr h) (wholeProperRowFlags (cellProfile H).2)
    (wholeProperColFlags (cellProfile H).2)
  have hcf : profileForwardCoframe (cellProfile H).2 =
      srcR (fun i : Fin (Pn + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
          (cellProfile H).2.xi (Fin.cast h i).succ)
        (fun i : Fin (Pn + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
          (cellProfile H).2.zeta (Fin.cast h i).castSucc) := e1.symm
  rw [hcf]
  have := hGE.mid_inVars' (fun j => rowSeq_nonneg E hn j j.isLt) a (by rw [hK0]; exact_mod_cast ha)
  rwa [hK0, Int.toNat_natCast] at this

/-- The reflected coframe of a parent is the forward coframe of its half-turn. -/
theorem reflected_coframe_eq_rotate {H : Diagram} (hD : IsConnectedSkew H) :
    profileReflectedCoframe (cellProfile H).2 = profileForwardCoframe (cellProfile (rotate H)).2 := by
  have h := cellProfile_rotate hD
  unfold profileReflectedCoframe
  generalize cellProfile (rotate H) = X at h ⊢
  subst h
  rfl

/-- **The reflected end.**  The same statement for the reflected coframe of `H`, read as the forward
coframe of the half-turn `rotate H`. -/
theorem current_head_gradient_reflected {p : ℕ} (hp : 0 < p) {H : Diagram}
    (hD : IsConnectedSkew H) (hDr : IsConnectedSkew (rotate H)) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p (rotate H) j) {Y : Diagram}
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior (rotate H)))
    (hq : minContent Y - minContent (rotate H) = ((j * p : ℕ) : ℤ)) {N0 : ℕ}
    (hN : (cellProfile (rotate H)).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) :
    ∃ (v : ℕ+) (s : Lambda), (v : ℕ) = span Y ∧ s = cellSchur Y ∧
      (∀ M : ℕ+, (M : ℕ) = j * p + span Y →
        gradK M ((profileReflectedCoframe (cellProfile H).2).coeff (j * p)) =
          -(iota (pderiv v s) / iota s)) ∧
      (∀ M : ℕ+, j * p + span Y < (M : ℕ) →
        gradK M ((profileReflectedCoframe (cellProfile H).2).coeff (j * p)) = 0) := by
  rw [reflected_coframe_eq_rotate hD]
  exact current_head_gradient hp hDr hj hadm hY hq hN

end Bridge

end SkewRestorationBash
