/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.FaithfulQ

/-!
# The faithful-residue theorem for a literal connected context

`Theorem hi:faithful-residue`.  Let `K` be a literal actual connected context, with the last proper
component `Y` of whole `g` and span `d`, and a prefix and suffix on either side.  The cleared
response `\overline{g^m Ψ_K(B)}` is injective on absence, a genuine unit and the allowed positive
heads: two heads with equal cleared responses are equivalent.

Everything the injectivity needs about the context is derived from the board of `K`: the span `d`,
the cofactor of the prefix, the primality to `g` of the suffix, the interior corner, the whole of
`K` and the whole of `P = U ⋆ Y`, the nonvanishing of the windows of every spliced context, and the
proper determinant and low coframe of the board `Q` of the block.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod.Response MvPolynomial
open SkewCoframeRigidity.CapRecognition (WeakCap)

variable {u q wK : ℕ}

/-- **`hi:faithful-residue`.**  The hypotheses are the context `K` (a literal connected board with
separated prefix and suffix windows), the selected prime `g` as the whole of the last block, the
span `d` of that block, the last-occurrence clause on the suffix window, the cofactor `uK` of the
prefix window, and the allowed heads. -/
theorem faithful_residue_context {F : Type*} [Field F] (K : BetaDiagram (u + q + wK + 1 + 1))
    (hK : IsNorm K)
    (hb1K : ∀ i j, i < u → u + 1 ≤ j → j < u + q + wK + 2 → rowSeq K i < colSeq K j)
    (hb2K : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + wK + 2 →
      rowSeq K i < colSeq K j)
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (hQc : (qBoard K hrc).Connected) (hKc : K.Connected)
    {g : Lambda} (hg : Prime g)
    (hgf : g = DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 1)) (q + 1))
    (res : Faithful.Residue (F := F) g)
    (d : ℕ+) (hd : ((d : ℕ) : ℤ) = rowSeq K (u + q) - colSeq K (u + 1))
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
  obtain ⟨PQ, hxQ, hzQ⟩ := exists_profile_of_beta (qBoard K hrc) hQc (qBoard_norm K hrc)
  have hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det := by
    rw [kappaQ_eq K hb2K hrc PQ hxQ hzQ]
    intro hdvd
    rcases hg.dvd_or_dvd hdvd with h1 | h1
    · exact not_dvd_kappa_block K hrc hQc hg hgf h1
    · exact suffix_not_dvd K hK hKc hg hlast h1
  exact faithful_residue_psi_ctx K hK hb1K hb2K hrc hQc PQ hxQ hzQ hg hgf res d hd hkQ
    (forward_coeff_Q_inVars K hK hb2K hrc PQ hxQ hzQ d hd) hKc hlast ε huK hε h h' hA hA' hres

end Bridge

end SkewRestorationBash
