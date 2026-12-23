/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.FaithfulContext

/-!
# The faithful-residue injectivity in a connected context

The cleared response `\overline{g^m Ψ_K(B)}` is injective on the allowed heads of a literal
connected context `K`, with `g` the whole of the last occurrence `Y`, of span `d`.  The span of
`Y`, the nonvanishing of the windows of the spliced contexts, the cofactor of the last occurrence
and the non-divisibility of the interior corner, of the whole of `K` and of the whole of
`P = U ⋆ Y` are all derived from the context board.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod.Response MvPolynomial
open SkewCoframeRigidity.CapRecognition (WeakCap)

variable {u q wK : ℕ}

/-- **The faithful-residue injectivity for the last occurrence of a block in a connected
context.**  The span `d` of the selected block is `ρ_{u+q} - γ_{u+1}`. -/
theorem faithful_residue_psi_ctx {F : Type*} [Field F] (K : BetaDiagram (u + q + wK + 1 + 1))
    (hK : IsNorm K)
    (hb1K : ∀ i j, i < u → u + 1 ≤ j → j < u + q + wK + 2 → rowSeq K i < colSeq K j)
    (hb2K : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + wK + 2 →
      rowSeq K i < colSeq K j)
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (hQc : (qBoard K hrc).Connected)
    (PQ : Profile (q + wK)) (hxQ : PQ.xi = (qBoard K hrc).row) (hzQ : PQ.zeta = (qBoard K hrc).col)
    {g : Lambda} (hg : Prime g)
    (hgf : g = DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 1)) (q + 1))
    (res : Faithful.Residue (F := F) g)
    (d : ℕ+) (hd : ((d : ℕ) : ℤ) = rowSeq K (u + q) - colSeq K (u + 1))
    (hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det)
    (hRQ : ∀ k : ℕ, k ≤ (d : ℕ) → InVars (rawsBelow d) ((profileForwardCoframe PQ).coeff k))
    (hKc : K.Connected)
    (hlast : ∀ (comp : Multiset CapComponent) (uu : ℕ),
      DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK =
        (comp.map fun x => x.2.schur).prod →
      wK = (comp.map fun x => x.1 + 1).sum + uu → ∀ x ∈ comp, ¬ Associated g x.2.schur)
    (ε : F) {uK : Lambda}
    (huK : ∃ k : ℕ, DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) u = g ^ k * uK ∧
      ¬ g ∣ uK)
    (hε : ε ≠ 0)
    (h h' : Faithful.Head Diagram)
    (hA : ∀ B, h = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ g ∣ (cellProfile B).2.schur)
    (hA' : ∀ B, h' = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ g ∣ (cellProfile B).2.schur)
    (hres : Faithful.clearedResponse res.bar ε
      (uK * DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK)
      K.schur
      (fun B => (splice (profileBetaDiagram (cellProfile B).2) K
        (profileBetaDiagram_isNorm _) hK).schur) (fun B => (cellProfile B).2.schur) h =
      Faithful.clearedResponse res.bar ε
      (uK * DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK)
      K.schur
      (fun B => (splice (profileBetaDiagram (cellProfile B).2) K
        (profileBetaDiagram_isNorm _) hK).schur) (fun B => (cellProfile B).2.schur) h') :
    Faithful.HeadEquiv h h' := by
  obtain ⟨d2, hd2, hgd, hgv, hdQ⟩ := block_span_facts K hK hrc hKc hQc hg hgf
  have hdd : d = d2 := PNat.coe_injective (by exact_mod_cast hd.trans hd2.symm)
  subst hdd
  have hLK : DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) u *
      DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK ≠ 0 :=
    mul_ne_zero (DD_window_ne_zero K hK hKc 0 u (by omega))
      (DD_window_ne_zero K hK hKc (u + q + 1) wK (by omega))
  -- `g` does not divide the whole of `P = U ⋆ Y`
  have hP : ¬ g ∣ DD hh (rowSeq K) (colSeq K) (fun k => k)
      (fun k => if k < u + 1 then k else k + 1) (u + q + 1) := by
    intro hdvd
    have hQK : (qBoard K hrc).schur = DD hh (rowSeq K) (colSeq K) (selS u q)
        (fun t => t + u + 1) (q + wK + 1) := by
      unfold qBoard; exact boardOfSel_schur _ _ _ _ _ _ _ _ _
    have hKcond := board_condensation' (u := u) (q := q) (w := wK) (n := u + q + wK + 1) rfl K
      hb1K hb2K hLK
    have hDJ₁ : DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q * K.schur =
        DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => if k < u + 1 then k else k + 1)
          (u + q + 1) * (qBoard K hrc).schur -
        g * DD hh (rowSeq K) (colSeq K) (fun k => if k < u + q then k else k + 1)
          (fun k => if k < u + 1 then k else k + 1) (u + q + wK + 1) := by
      unfold selS at hQK
      rw [hQK, hgf]
      linear_combination hKcond
    have hdiv : g ∣ DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q *
        K.schur := by
      rw [hDJ₁]
      exact dvd_sub (dvd_mul_of_dvd_left hdvd _) (dvd_mul_right _ _)
    have hKd : ((d : ℕ) : ℤ) < K.row 0 := by
      have h1 := HeadCoeff.colSeq_nonneg K hK (u + 1) (by omega)
      rw [qBoard_row0] at hdQ
      omega
    rcases hg.dvd_or_dvd hdiv with h1 | h1
    · exact not_dvd_kappa_block K hrc hQc hg hgf h1
    · exact not_dvd_context_schur K hK hKc hg hgv hKd h1
  -- the windows of the spliced contexts are nonzero
  have hLB : ∀ B : Diagram, IsConnectedSkew B → span B ≤ d → ¬ g ∣ (cellProfile B).2.schur →
      DD hh (rowSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
        (colSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK)) (fun k => k) (fun k => k + 1) u *
      DD hh (rowSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
        (colSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK)) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2))
        (wK + (cellProfile B).1) ≠ 0 := by
    intro B _ _ _
    have hK'c := splice_connected _ K (profileBetaDiagram_isNorm (cellProfile B).2) hK
      (profileBetaDiagram_connected _) hKc
    have hK'n := splice_norm _ K (profileBetaDiagram_isNorm (cellProfile B).2) hK
    exact mul_ne_zero (DD_window_ne_zero _ hK'n hK'c 0 u (by omega))
      (DD_window_ne_zero _ hK'n hK'c (u + q + 1) (wK + (cellProfile B).1) (by omega))
  exact faithful_residue_psi_last K hK hb1K hb2K hrc hQc PQ hxQ hzQ hg hgf res d hgd hgv hdQ hkQ
    hRQ hKc hlast ε huK hε hP hLB h h' hA hA' hres

end Bridge

end SkewRestorationBash
