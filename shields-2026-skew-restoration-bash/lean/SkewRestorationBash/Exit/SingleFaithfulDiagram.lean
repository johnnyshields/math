/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulCtx
import SkewRestorationBash.Exit.SingleFaithfulFinal
import SkewRestorationBash.Exit.SingleFaithfulWire

/-!
# The faithful-residue injectivity for diagram heads

The cleared residue of a head `B` in the context `Q` is `bar s_{Q ⋆ B} / bar s_B`, read from the
splice profile of the head's board with `Q`.  Absence, a genuine unit and the positive heads of span
at most `d` have pairwise distinct residues up to translation of the head.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response MvPolynomial Hprod
  SkewCofactorIndependence SkewCoframeRigidity

/-- The splice profile of a head's board with the context `Q`. -/
noncomputable def spliceProfileOf {q : ℕ} (Q : BetaDiagram (q + 1)) (hQ : IsNorm Q)
    (hQc : Q.Connected) (B : Diagram) : Profile ((cellProfile B).1 + q) :=
  Classical.choose (exists_splice_profile (profileBetaDiagram (cellProfile B).2) Q
    (profileBetaDiagram_isNorm _) hQ (profileBetaDiagram_connected _) hQc)

theorem spliceProfileOf_spec {q : ℕ} (Q : BetaDiagram (q + 1)) (hQ : IsNorm Q)
    (hQc : Q.Connected) (B : Diagram) :
    (spliceProfileOf Q hQ hQc B).xi = (splice (profileBetaDiagram (cellProfile B).2) Q
        (profileBetaDiagram_isNorm _) hQ).row ∧
      (spliceProfileOf Q hQ hQc B).zeta = (splice (profileBetaDiagram (cellProfile B).2) Q
        (profileBetaDiagram_isNorm _) hQ).col :=
  Classical.choose_spec (exists_splice_profile (profileBetaDiagram (cellProfile B).2) Q
    (profileBetaDiagram_isNorm _) hQ (profileBetaDiagram_connected _) hQc)

/-- The top label of a profile is a positive integer. -/
theorem exists_top_index {r : ℕ} (P : Profile r) : ∃ N : ℕ+, ((N : ℕ) : ℤ) = P.xi 0 := by
  have := P.xi_pos 0
  exact ⟨⟨(P.xi 0).toNat, by omega⟩, by simp; omega⟩

/-- The cleared residue of a head: `bar s_{Q⋆B} / bar s_B`. -/
noncomputable def thetaOf {F : Type*} [Field F] {q : ℕ} (Q : BetaDiagram (q + 1))
    (hQ : IsNorm Q) (hQc : Q.Connected) {g : Lambda} (res : Faithful.Residue (F := F) g)
    (B : Diagram) : F :=
  res.bar (spliceProfileOf Q hQ hQc B).schur / res.bar (cellProfile B).2.schur

theorem head_top_facts {q : ℕ} (Q : BetaDiagram (q + 1)) (hQ : IsNorm Q) (hQc : Q.Connected)
    (d : ℕ+) (hdQ : ((d : ℕ) : ℤ) < Q.row 0) (B : Diagram) (hB : IsConnectedSkew B)
    (hsp : span B ≤ d) :
    ∃ NB N : ℕ+, (NB : ℕ) = span B ∧ ((NB : ℕ) : ℤ) = (cellProfile B).2.xi 0 ∧
      ((N : ℕ) : ℤ) = (spliceProfileOf Q hQ hQc B).xi 0 ∧ (d : ℕ) + 1 ≤ N ∧
      (spliceProfileOf Q hQ hQc B).xi 0 = Q.row 0 + (cellProfile B).2.xi 0 := by
  have hpos : 0 < span B := by have := SkewGluing.span_pos hB; omega
  have hx := SkewRibbonPeriod.span_eq_xi_zero hB
  obtain ⟨N, hN⟩ := exists_top_index (spliceProfileOf Q hQ hQc B)
  have hP0 : (spliceProfileOf Q hQ hQc B).xi 0 = Q.row 0 + (cellProfile B).2.xi 0 := by
    rw [(spliceProfileOf_spec Q hQ hQc B).1]
    exact splice_span _ Q (profileBetaDiagram_isNorm _) hQ
  refine ⟨⟨span B, hpos⟩, N, rfl, by simpa using hx, hN, ?_, hP0⟩
  have : ((d : ℕ) : ℤ) + 1 ≤ ((N : ℕ) : ℤ) := by
    rw [hN, hP0, ← hx]; push_cast; omega
  omega

/-- The faithful-residue injectivity for diagram heads: absence, a genuine unit and the positive
connected heads of span at most `d` with wholes not divisible by `g` have distinct cleared residues
up to translation of the head. -/
theorem faithful_residue_diagram {F : Type*} [Field F] {q : ℕ} (Q : BetaDiagram (q + 1))
    (hQ : IsNorm Q) (hQc : Q.Connected) (PQ : Profile q)
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col)
    {g : Lambda} (hg : Prime g) (res : Faithful.Residue (F := F) g)
    (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (hgv : g.vars ⊆ rawsBelow ((d : ℕ) + 1))
    (hdQ : ((d : ℕ) : ℤ) < Q.row 0)
    (hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det)
    (hRQ : ∀ k : ℕ, k ≤ (d : ℕ) → InVars (rawsBelow d) ((profileForwardCoframe PQ).coeff k))
    (c : F) (hc : c ≠ 0) (hsQ : res.bar PQ.schur ≠ 0)
    (h h' : Faithful.Head Diagram)
    (hA : ∀ B, h = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ g ∣ (cellProfile B).2.schur)
    (hA' : ∀ B, h' = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ g ∣ (cellProfile B).2.schur)
    (hres : Faithful.clearedResidue c (res.bar PQ.schur) (thetaOf Q hQ hQc res) h =
      Faithful.clearedResidue c (res.bar PQ.schur) (thetaOf Q hQ hQc res) h') :
    Faithful.HeadEquiv h h' := by
  have hnorm : ∀ B : Diagram, IsNorm (profileBetaDiagram (cellProfile B).2) :=
    fun B => profileBetaDiagram_isNorm _
  have hDeg : ∀ N : ℕ+, (d : ℕ) + 1 ≤ N → g.degreeOf N = 0 := fun N hN =>
    Faithful.degreeOf_eq_zero_of_notMem_vars fun hm => notMem_rawsBelow N ((d : ℕ) + 1) hN (hgv hm)
  refine Faithful.faithful_residue hc hsQ (thetaOf Q hQ hQc res)
    (fun B => IsConnectedSkew B ∧ span B ≤ d ∧ ¬ g ∣ (cellProfile B).2.schur) ?_ ?_ ?_ h h' hA hA'
    hres
  · rintro B ⟨hB, hsp, hD⟩
    obtain ⟨NB, N, hNBs, hNB, hN, hdN, hP0⟩ := head_top_facts Q hQ hQc d hdQ B hB hsp
    exact Faithful.theta_ne_zero res.bar res.ker
      (splice_schur_not_dvd (profileBetaDiagram (cellProfile B).2) Q (hnorm B) hQ
        (profileBetaDiagram_connected _) hQc (spliceProfileOf Q hQ hQc B)
        (spliceProfileOf_spec Q hQ hQc B).1 (spliceProfileOf_spec Q hQ hQc B).2 N hN hg
        (hDeg N hdN)) hD
  · rintro B ⟨hB, hsp, hD⟩
    obtain ⟨NB, N, hNBs, hNB, hN, hdN, hP0⟩ := head_top_facts Q hQ hQc d hdQ B hB hsp
    intro heq
    refine splice_ne_unit_profile (profileBetaDiagram (cellProfile B).2) Q (hnorm B) hQ PQ
      (cellProfile B).2 (spliceProfileOf Q hQ hQc B) hxQ hzQ rfl rfl
      (spliceProfileOf_spec Q hQ hQc B).1 (spliceProfileOf_spec Q hQ hQc B).2 N NB hN hNB hg res hD
      (pderiv_eq_zero_of_vars_below hgv N hdN) hkQ d hgd (by omega) ?_
    rw [map_one, div_one]
    exact heq
  · rintro B B' ⟨hB, hsp, hD⟩ ⟨hB', hsp', hD'⟩ heq
    obtain ⟨NB, N, hNBs, hNB, hN, hdN, hP0⟩ := head_top_facts Q hQ hQc d hdQ B hB hsp
    obtain ⟨NB', N', hNBs', hNB', hN', hdN', hP0'⟩ := head_top_facts Q hQ hQc d hdQ B' hB' hsp'
    have heq' : res.bar (spliceProfileOf Q hQ hQc B).schur / res.bar (cellProfile B).2.schur =
        res.bar (spliceProfileOf Q hQ hQc B').schur / res.bar (cellProfile B').2.schur := heq
    rcases lt_trichotomy (span B) (span B') with hlt | hs | hgt
    · exact absurd heq'.symm (theta_ne_of_span_lt (profileBetaDiagram (cellProfile B').2)
        (profileBetaDiagram (cellProfile B).2) Q (hnorm B') (hnorm B) hQ PQ (cellProfile B').2
        (cellProfile B).2 (spliceProfileOf Q hQ hQc B') (spliceProfileOf Q hQ hQc B) hxQ hzQ rfl rfl
        rfl rfl (spliceProfileOf_spec Q hQ hQc B').1 (spliceProfileOf_spec Q hQ hQc B').2
        (spliceProfileOf_spec Q hQ hQc B).1 N' N NB' NB hN' hN hNB' hNB (by omega) hg res hD' hD
        (pderiv_eq_zero_of_vars_below hgv N' hdN') hkQ d hgd (by omega))
    · have hNBe : NB = NB' := PNat.coe_injective (by omega)
      subst hNBe
      have hPP : (spliceProfileOf Q hQ hQc B).xi 0 = (spliceProfileOf Q hQ hQc B').xi 0 := by
        rw [hP0, hP0']; have := hNB; have := hNB'; omega
      have hNNe : N = N' := PNat.coe_injective (by
        have : ((N : ℕ) : ℤ) = ((N' : ℕ) : ℤ) := by rw [hN, hN', hPP]
        exact_mod_cast this)
      subst hNNe
      exact theta_injective_of_residue B B' hB hB' hs (cellProfile B).2 (cellProfile B').2 rfl rfl
        Q hQ PQ hxQ hzQ (spliceProfileOf Q hQ hQc B) (spliceProfileOf Q hQ hQc B')
        (spliceProfileOf_spec Q hQ hQc B).1 (spliceProfileOf_spec Q hQ hQc B).2
        (spliceProfileOf_spec Q hQ hQc B').1 (spliceProfileOf_spec Q hQ hQc B').2
        N NB hN hN' hNB hNB' hg res hD hD' heq' (pderiv_eq_zero_of_vars_below hgv N hdN) hkQ
        (top_derivative_not_dvd (profileBetaDiagram (cellProfile B).2) Q (hnorm B) hQ PQ
          (cellProfile B).2 (spliceProfileOf Q hQ hQc B) hxQ hzQ rfl rfl
          (spliceProfileOf_spec Q hQ hQc B).1 (spliceProfileOf_spec Q hQ hQc B).2 N NB hN hNB
          hg hkQ d hgd (by omega))
        d hgd (by omega) (d : ℕ) le_rfl
        (fun m hm => pderiv_eq_zero_of_vars_below hgv m (by omega))
        (fun k hk => hRQ k (by omega)) (by omega) (by omega)
    · exact absurd heq' (theta_ne_of_span_lt (profileBetaDiagram (cellProfile B).2)
        (profileBetaDiagram (cellProfile B').2) Q (hnorm B) (hnorm B') hQ PQ (cellProfile B).2
        (cellProfile B').2 (spliceProfileOf Q hQ hQc B) (spliceProfileOf Q hQ hQc B') hxQ hzQ rfl rfl
        rfl rfl (spliceProfileOf_spec Q hQ hQc B).1 (spliceProfileOf_spec Q hQ hQc B).2
        (spliceProfileOf_spec Q hQ hQc B').1 N N' NB NB' hN hN' hNB hNB' (by omega) hg res hD hD'
        (pderiv_eq_zero_of_vars_below hgv N hdN) hkQ d hgd (by omega))

end Bridge

end SkewRestorationBash
