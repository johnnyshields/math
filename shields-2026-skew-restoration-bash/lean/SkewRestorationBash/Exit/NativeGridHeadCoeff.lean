/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleGridContext
import SkewRestorationBash.Exit.CondensationMinors
import SkewRestorationBash.Exit.NativeGridSeriesRecurrence

/-!
# The coefficient of the actual coframe at a positive current head is `Ψ_{K_j}(B_j)`

For a connected parent `H` whose preceding bands are admitted and a positive current head `Y` at the
grid `j p`, the coefficient of the forward coframe of `H` at the grid seat `j p` is
`-(-1)^k s_{K⋆E} / (κ_K s_E)`, that is `Ψ_{K_j}(E)` of `a7setup:Psi` with `r(K) = k + 1` rows.

Sorry-free.
-/

namespace SkewRestorationBash

namespace HeadCoeff

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewCoframeRigidity
  SkewCofactorIndependence SkewAreaInduction Bridge PeriodBand BandUnion Hprod

/-- **The coefficient of the actual forward coframe at the seat of a positive current head.**  For a
connected parent `H` whose bands before the grid `j` are admitted and a positive current head `Y`
placed at the seat `j p`, the coefficient of the forward coframe of `H` at `z^{jp}` is
`-(-1)^k s_{K⋆E} / (κ_K s_E)`, where `K` is the context of the preceding complete bands (with
`k` proper rows, so `k + 1` rows with the top row `j p`), `E` the board of the head and `κ_K` the
proper corner of `K`.  This is `Ψ_{K_j}(E)` of `a7setup:Psi`, with `r(K) = k + 1`. -/
theorem forward_coeff_at_head {p : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H) {j : ℕ}
    (hj : 0 < j) (hadm : BandsFeasible p H j) {Y : Diagram}
    (hY : Y ∈ edgeComponents (interior H))
    (hq : minContent Y - minContent H = ((j * p : ℕ) : ℤ)) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) :
    ∃ (m : ℕ) (E : BetaDiagram (m + 1)) (hE : IsNorm E),
      E.Connected ∧ cellSchur Y = E.schur ∧
      (profileForwardCoframe (cellProfile H).2).coeff (j * p) =
        -((-1) ^ (unionAt p j (rowsBlock p H j)).card *
          iota (splice E (profileBetaDiagram (contextProfile hp hj hadm)) hE
            (contextProfile hp hj hadm).zeta_last).schur /
          (iota (rawMatrix hh
              (fun i : Fin (unionAt p j (rowsBlock p H j)).card =>
                rowSeq (profileBetaDiagram (contextProfile hp hj hadm)) i)
              (fun i : Fin (unionAt p j (rowsBlock p H j)).card =>
                colSeq (profileBetaDiagram (contextProfile hp hj hadm)) (i + 1))).det *
            iota E.schur)) := by
  classical
  obtain ⟨m, E, P, h, hc, hn, hspan, hsch, hGE⟩ := current_head_gridEnd hp hD hj hadm hY hq hN
  refine ⟨m, E, hn, hc, hsch, ?_⟩
  have htop := GridEnd.top_coeff E (profileBetaDiagram (contextProfile hp hj hadm)) hn
    (contextProfile hp hj hadm).zeta_last hGE
  have hcast : srcR (fun i : Fin (P + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
        (cellProfile H).2.xi (Fin.cast h i).succ)
      (fun i : Fin (P + ((unionAt p j (rowsBlock p H j)).card + (m + 1))) =>
        (cellProfile H).2.zeta (Fin.cast h i).castSucc) =
      profileForwardCoframe (cellProfile H).2 :=
    srcR_equiv (finCongr h) (wholeProperRowFlags (cellProfile H).2)
      (wholeProperColFlags (cellProfile H).2)
  rw [hcast] at htop
  have hK0 : (profileBetaDiagram (contextProfile hp hj hadm)).row 0 = ((j * p : ℕ) : ℤ) := by
    change (contextProfile hp hj hadm).xi 0 = _
    unfold contextProfile
    rw [flagProfile_xi_zero]
  have hcol := congrFun hGE.cols (Fin.rev (Fin.natAdd (unionAt p j (rowsBlock p H j)).card
    (0 : Fin (m + 1))))
  simp only [Fin.rev_rev, Fin.append_right, Fin.val_zero] at hcol
  rw [colSeq_zero_of_norm E hn, hK0, add_zero] at hcol
  rw [hcol, Int.toNat_natCast] at htop
  exact htop

end HeadCoeff

end SkewRestorationBash
