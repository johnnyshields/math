/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulDiagram
import SkewRestorationBash.Exit.SingleHprodRaws

/-!
# The faithful-residue theorem in the paper's context

The context is `Q = Y ⋆ W`, the selected component `Y` has whole `g` and span `d`, and the head `B`
is spliced behind `Q`.  The prime `g` is the whole of `Y`, so it involves only raws up to `d` and has
positive degree in `h_d`; the suffix `W` has positive span, so `d < N_Q`.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response MvPolynomial Hprod
  SkewCofactorIndependence SkewCoframeRigidity

/-- The proper determinant of a splice profile is the product of those of its factors. -/
theorem det_jt_proper_splice {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q)
    (PQ : Profile q) (PB : Profile b) (P : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B Q hB hQ).row) (hzU : P.zeta = (splice B Q hB hQ).col) :
    (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det =
      (jtMatrix (wholeProperRowFlags PB) (wholeProperColFlags PB)).det *
        (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det := by
  have hrQ : ∀ i : Fin q, Q.row i.succ < Q.row 0 := fun i => Q.row_strictAnti (Fin.succ_pos i)
  have hcB : ∀ j : Fin b, 0 < B.col j.castSucc := col_pos_of_norm B hB
  rw [profile_proper_rows _ P hxU, profile_proper_cols _ P hzU, splice_proper_rows,
    splice_proper_cols, profile_proper_rows Q PQ hxQ, profile_proper_cols Q PQ hzQ,
    profile_proper_rows B PB hxB, profile_proper_cols B PB hzB]
  exact det_jt_splice (fun i : Fin b => B.row i.succ) (fun j : Fin b => B.col j.castSucc)
    (fun i : Fin q => Q.row i.succ) (fun j : Fin q => Q.col j.castSucc) (Q.row 0)
    (fun i j => by have := hrQ i; have := hcB j; omega)

/-- The faithful-residue injectivity with `Q = Y ⋆ W` and `g` the whole of `Y`. -/
theorem faithful_residue_splice {F : Type*} [Field F] {w y : ℕ} (W : BetaDiagram (w + 1))
    (Y : BetaDiagram (y + 1)) (hW : IsNorm W) (hY : IsNorm Y) (hWc : W.Connected)
    (hYc : Y.Connected) (PW : Profile w) (PY : Profile y) (PQ : Profile (w + y))
    (hxW : PW.xi = W.row) (hzW : PW.zeta = W.col) (hxY : PY.xi = Y.row) (hzY : PY.zeta = Y.col)
    (hxQ : PQ.xi = (splice W Y hW hY).row) (hzQ : PQ.zeta = (splice W Y hW hY).col)
    (res : Faithful.Residue (F := F) PY.schur) (d : ℕ+) (hd : ((d : ℕ) : ℤ) = PY.xi 0)
    (hκ : ¬ PY.schur ∣ (jtMatrix (wholeProperRowFlags PY) (wholeProperColFlags PY)).det *
      (jtMatrix (wholeProperRowFlags PW) (wholeProperColFlags PW)).det)
    (c : F) (hc : c ≠ 0)
    (h h' : Faithful.Head Diagram)
    (hA : ∀ B, h = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ PY.schur ∣ (cellProfile B).2.schur)
    (hA' : ∀ B, h' = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ PY.schur ∣ (cellProfile B).2.schur)
    (hres : Faithful.clearedResidue c (res.bar PQ.schur)
      (thetaOf (splice W Y hW hY) (splice_norm W Y hW hY)
        (splice_connected W Y hW hY hWc hYc) res) h =
      Faithful.clearedResidue c (res.bar PQ.schur)
        (thetaOf (splice W Y hW hY) (splice_norm W Y hW hY)
          (splice_connected W Y hW hY hWc hYc) res) h') :
    Faithful.HeadEquiv h h' := by
  have hQn := splice_norm W Y hW hY
  have hQc := splice_connected W Y hW hY hWc hYc
  have hirr : Irreducible PY.schur := by
    rw [← profileBetaDiagram_schur']
    exact BetaDiagram.schur_irreducible _ (profileBetaDiagram_connected PY)
  have hg : Prime PY.schur := hirr.prime
  have hne : pderiv d PY.schur ≠ 0 := by
    intro h0
    have := profile_top_derivative_ne_zero PY d hd
    rw [h0, map_zero] at this
    exact this rfl
  have hgd : 1 ≤ PY.schur.degreeOf d := Faithful.one_le_degreeOf_of_pderiv_ne_zero d hne
  have hgv : PY.schur.vars ⊆ rawsBelow ((d : ℕ) + 1) := profile_schur_vars PY d hd
  have hQ0 : (splice W Y hW hY).row 0 = Y.row 0 + W.row 0 := splice_span W Y hW hY
  have hWpos : 0 < W.row 0 := top_pos W hW
  have hY0 : PY.xi 0 = Y.row 0 := by rw [hxY]
  have hdQ : ((d : ℕ) : ℤ) < (splice W Y hW hY).row 0 := by rw [hQ0]; omega
  have hkQ : ¬ PY.schur ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det := by
    rw [det_jt_proper_splice W Y hW hY PY PW PQ hxY hzY hxW hzW hxQ hzQ, mul_comm]
    exact hκ
  have hκQ := SkewRibbonPeriod.kappa_ne_zero_profile PQ
  have hκY := SkewRibbonPeriod.kappa_ne_zero_profile PY
  have hRQ : ∀ k : ℕ, k ≤ (d : ℕ) → InVars (rawsBelow d) ((profileForwardCoframe PQ).coeff k) := by
    intro k hk
    have := Hprod.forward_coeff_of_splice_inVars W Y hW hY PY PQ hxY hzY hxQ hzQ hκQ hκY k
      (by omega)
    have hdt : (Y.row 0).toNat = (d : ℕ) := by omega
    rw [hdt] at this
    exact this
  have hsQ : res.bar PQ.schur ≠ 0 := by
    obtain ⟨N, hN⟩ := exists_top_index PQ
    have hPQ0 : PQ.xi 0 = Y.row 0 + W.row 0 := by rw [hxQ]; exact hQ0
    have hNd : (d : ℕ) + 1 ≤ N := by
      have : ((d : ℕ) : ℤ) + 1 ≤ ((N : ℕ) : ℤ) := by rw [hN, hPQ0]; omega
      omega
    have hdeg : PY.schur.degreeOf N = 0 :=
      Faithful.degreeOf_eq_zero_of_notMem_vars fun hm => notMem_rawsBelow N ((d : ℕ) + 1) hNd (hgv hm)
    intro h0
    exact splice_schur_not_dvd W Y hW hY hWc hYc PQ hxQ hzQ N hN hg hdeg ((res.ker _).mp h0)
  exact faithful_residue_diagram (splice W Y hW hY) hQn hQc PQ hxQ hzQ hg res d hgd hgv hdQ hkQ hRQ
    c hc hsQ h h' hA hA' hres

end Bridge

end SkewRestorationBash
