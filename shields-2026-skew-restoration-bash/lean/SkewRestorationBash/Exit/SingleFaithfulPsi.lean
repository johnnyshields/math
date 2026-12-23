/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleHDJ
import SkewRestorationBash.Exit.SingleFaithfulDiagram

/-!
# The cleared response `g^m Ψ_K(B)` of a diagram head

The response of a head `B` in a context `K` is read from the splice board `K ⋆ B`; the residue
modulo `g` of the cleared response is the prefactor times `bar s_{Q⋆B} / bar s_B`, by the board
condensation identity.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod.Response MvPolynomial
  SkewRibbonPeriod.Response MvPolynomial

/-- The splice profile of a head's board has the schur function of the splice board. -/
theorem spliceProfileOf_schur {q : ℕ} (Q : BetaDiagram (q + 1)) (hQ : IsNorm Q)
    (hQc : Q.Connected) (B : Diagram) :
    (spliceProfileOf Q hQ hQc B).schur =
      (splice (profileBetaDiagram (cellProfile B).2) Q (profileBetaDiagram_isNorm _) hQ).schur := by
  have hboard : profileBetaDiagram (spliceProfileOf Q hQ hQc B) =
      splice (profileBetaDiagram (cellProfile B).2) Q (profileBetaDiagram_isNorm _) hQ :=
    SamePrefix.beta_ext _ _ (spliceProfileOf_spec Q hQ hQc B).1 (spliceProfileOf_spec Q hQ hQc B).2
  rw [← hboard, profileBetaDiagram_schur']

/-- The cleared response of an allowed head is the cleared residue, given the condensation relations
for the allowed heads only. -/
theorem clearedResponse_eq_of_allowed {R F β : Type*} [CommRing R] [Field F]
    (bar : R →+* F) {g : R} (hker : ∀ x, bar x = 0 ↔ g ∣ x) (ε : F)
    {u κW κY sP sQ sK sZ₀ : R} (sKB sB sQB sZ : β → R) (allowed : β → Prop)
    (hDJ : ∀ B, allowed B → κY * sKB B = sP * sQB B - g * sZ B)
    (hDJ₁ : κY * sK = sP * sQ - g * sZ₀)
    (hκY : ¬ g ∣ κY) (hu : ¬ g ∣ u) (hκW : ¬ g ∣ κW) (hB : ∀ B, allowed B → ¬ g ∣ sB B)
    (h : Faithful.Head β) (hA : ∀ B, h = Faithful.Head.pos B → allowed B) :
    Faithful.clearedResponse bar ε (u * κW) sK sKB sB h =
      Faithful.clearedResidue (ε * bar sP / bar (κY * u * κW)) (bar sQ)
        (fun B => bar (sQB B) / bar (sB B)) h := by
  cases h with
  | absent => simp [Faithful.clearedResponse, Faithful.clearedResidue]
  | unit =>
    have := PeriodBand.cleared_residue_formula bar hker ε (sB := 1) (sQB := sQ) (sZ := sZ₀) hDJ₁
      hκY hu hκW (fun h => by
        have : bar 1 = 0 := (hker _).mpr h
        simp at this)
    simpa [Faithful.clearedResponse, Faithful.clearedResidue] using this
  | pos B =>
    have hAB := hA B rfl
    exact PeriodBand.cleared_residue_formula bar hker ε (hDJ B hAB) hκY hu hκW (hB B hAB)

variable {u q wK : ℕ}

/-- The faithful-residue injectivity in the paper's cleared form `bar(g^m Ψ_K(B))`, for a context
board `K` with a positive proper block whose whole is `g`. -/
theorem faithful_residue_psi {F : Type*} [Field F] (K : BetaDiagram (u + q + wK + 1 + 1))
    (hK : IsNorm K)
    (hb1K : ∀ i j, i < u → u + 1 ≤ j → j < u + q + wK + 2 → rowSeq K i < colSeq K j)
    (hb2K : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + wK + 2 →
      rowSeq K i < colSeq K j)
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (hQc : (qBoard K hrc).Connected)
    (hLK : DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) u *
      DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK ≠ 0)
    (PQ : Profile (q + wK)) (hxQ : PQ.xi = (qBoard K hrc).row) (hzQ : PQ.zeta = (qBoard K hrc).col)
    {g : Lambda} (hg : Prime g)
    (hgf : g = DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 1)) (q + 1))
    (res : Faithful.Residue (F := F) g)
    (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (hgv : g.vars ⊆ rawsBelow ((d : ℕ) + 1))
    (hdQ : ((d : ℕ) : ℤ) < (qBoard K hrc).row 0)
    (hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det)
    (hRQ : ∀ k : ℕ, k ≤ (d : ℕ) → InVars (rawsBelow d) ((profileForwardCoframe PQ).coeff k))
    (ε : F) {uK κW : Lambda}
    (hκY : ¬ g ∣ DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q)
    (hu : ¬ g ∣ uK) (hκW : ¬ g ∣ κW) (hε : ε ≠ 0)
    (hP : ¬ g ∣ DD hh (rowSeq K) (colSeq K) (fun k => k)
      (fun k => if k < u + 1 then k else k + 1) (u + q + 1))
    (hLB : ∀ B : Diagram, IsConnectedSkew B → span B ≤ d → ¬ g ∣ (cellProfile B).2.schur →
      DD hh (rowSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
        (colSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK)) (fun k => k) (fun k => k + 1) u *
      DD hh (rowSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
        (colSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK)) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2))
        (wK + (cellProfile B).1) ≠ 0)
    (h h' : Faithful.Head Diagram)
    (hA : ∀ B, h = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ g ∣ (cellProfile B).2.schur)
    (hA' : ∀ B, h' = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ g ∣ (cellProfile B).2.schur)
    (hres : Faithful.clearedResponse res.bar ε (uK * κW) K.schur
      (fun B => (splice (profileBetaDiagram (cellProfile B).2) K
        (profileBetaDiagram_isNorm _) hK).schur) (fun B => (cellProfile B).2.schur) h =
      Faithful.clearedResponse res.bar ε (uK * κW) K.schur
      (fun B => (splice (profileBetaDiagram (cellProfile B).2) K
        (profileBetaDiagram_isNorm _) hK).schur) (fun B => (cellProfile B).2.schur) h') :
    Faithful.HeadEquiv h h' := by
  have hQn : IsNorm (qBoard K hrc) := qBoard_norm K hrc
  have hPQboard : profileBetaDiagram PQ = qBoard K hrc := SamePrefix.beta_ext _ _ hxQ hzQ
  have hPQ : PQ.schur = (qBoard K hrc).schur := by rw [← hPQboard, profileBetaDiagram_schur']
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
  have hDJ : ∀ B : Diagram, (IsConnectedSkew B ∧ span B ≤ d ∧ ¬ g ∣ (cellProfile B).2.schur) →
      DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q *
        (splice (profileBetaDiagram (cellProfile B).2) K (profileBetaDiagram_isNorm _) hK).schur =
      DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => if k < u + 1 then k else k + 1)
          (u + q + 1) *
        (splice (profileBetaDiagram (cellProfile B).2) (qBoard K hrc)
          (profileBetaDiagram_isNorm _) hQn).schur -
      g * DD hh (rowSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
        (colSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
          (fun k => if k < u + q then k else k + 1) (fun k => if k < u + 1 then k else k + 1)
          (u + q + (wK + (cellProfile B).1) + 1) := by
    rintro B ⟨hc, hs, hD⟩
    have := board_hDJ K hK (profileBetaDiagram (cellProfile B).2) (profileBetaDiagram_isNorm _)
      hb1K hb2K hrc (hLB B hc hs hD)
    rw [hgf]
    linear_combination this
  have hQn' : IsNorm (qBoard K hrc) := hQn
  have hirrQ : Irreducible PQ.schur := by
    rw [hPQ]; exact BetaDiagram.schur_irreducible _ hQc
  have hsQ : res.bar PQ.schur ≠ 0 := by
    obtain ⟨N, hN⟩ := exists_top_index PQ
    have hPQ0 : PQ.xi 0 = (qBoard K hrc).row 0 := by rw [hxQ]
    have hNd : (d : ℕ) + 1 ≤ N := by
      have : ((d : ℕ) : ℤ) + 1 ≤ ((N : ℕ) : ℤ) := by rw [hN, hPQ0]; omega
      omega
    have hdeg : g.degreeOf N = 0 :=
      Faithful.degreeOf_eq_zero_of_notMem_vars fun hm => notMem_rawsBelow N ((d : ℕ) + 1) hNd (hgv hm)
    have hne : pderiv N PQ.schur ≠ 0 := by
      intro h0
      have := profile_top_derivative_ne_zero PQ N hN
      rw [h0, map_zero] at this
      exact this rfl
    intro h0
    exact Faithful.not_dvd_of_degreeOf hg hirrQ N hdeg
      (Faithful.one_le_degreeOf_of_pderiv_ne_zero N hne) ((res.ker _).mp h0)
  have hden : ¬ g ∣ DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q * uK * κW := by
    intro h0
    rcases hg.dvd_or_dvd h0 with h1 | h1
    · rcases hg.dvd_or_dvd h1 with h2 | h2
      · exact hκY h2
      · exact hu h2
    · exact hκW h1
  have hc : ε * res.bar (DD hh (rowSeq K) (colSeq K) (fun k => k)
      (fun k => if k < u + 1 then k else k + 1) (u + q + 1)) /
      res.bar (DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q * uK * κW)
      ≠ 0 := div_ne_zero (mul_ne_zero hε (fun h0 => hP ((res.ker _).mp h0)))
    (fun h0 => hden ((res.ker _).mp h0))
  have e₀ := clearedResponse_eq_of_allowed res.bar res.ker ε (u := uK) (κW := κW)
    (fun B => (splice (profileBetaDiagram (cellProfile B).2) K (profileBetaDiagram_isNorm _) hK).schur)
    (fun B => (cellProfile B).2.schur)
    (fun B => (splice (profileBetaDiagram (cellProfile B).2) (qBoard K hrc)
      (profileBetaDiagram_isNorm _) hQn).schur)
    (fun B => DD hh (rowSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
        (colSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
          (fun k => if k < u + q then k else k + 1) (fun k => if k < u + 1 then k else k + 1)
          (u + q + (wK + (cellProfile B).1) + 1))
    (fun B => IsConnectedSkew B ∧ span B ≤ d ∧ ¬ g ∣ (cellProfile B).2.schur)
    hDJ hDJ₁ hκY hu hκW (fun B hB => hB.2.2) h hA
  have e₁ := clearedResponse_eq_of_allowed res.bar res.ker ε (u := uK) (κW := κW)
    (fun B => (splice (profileBetaDiagram (cellProfile B).2) K (profileBetaDiagram_isNorm _) hK).schur)
    (fun B => (cellProfile B).2.schur)
    (fun B => (splice (profileBetaDiagram (cellProfile B).2) (qBoard K hrc)
      (profileBetaDiagram_isNorm _) hQn).schur)
    (fun B => DD hh (rowSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
        (colSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
          (fun k => if k < u + q then k else k + 1) (fun k => if k < u + 1 then k else k + 1)
          (u + q + (wK + (cellProfile B).1) + 1))
    (fun B => IsConnectedSkew B ∧ span B ≤ d ∧ ¬ g ∣ (cellProfile B).2.schur)
    hDJ hDJ₁ hκY hu hκW (fun B hB => hB.2.2) h' hA'
  have hΘ : (fun B : Diagram => res.bar (splice (profileBetaDiagram (cellProfile B).2) (qBoard K hrc)
      (profileBetaDiagram_isNorm _) hQn).schur / res.bar (cellProfile B).2.schur) =
      thetaOf (qBoard K hrc) hQn hQc res := by
    funext B
    unfold thetaOf
    rw [spliceProfileOf_schur]
  rw [e₀, e₁] at hres
  rw [hΘ, ← hPQ] at hres
  exact faithful_residue_diagram (qBoard K hrc) hQn hQc PQ hxQ hzQ hg res d hgd hgv hdQ hkQ hRQ
    _ hc hsQ h h' hA hA' hres

end Bridge

end SkewRestorationBash
