-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperWindowProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperWindowProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PaperWindowProfile.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NoncellEndWindows
import SkewRibbonPeriod.Aligned.Lift.BlockProfileData

/-!
# The lower window of the parent is that of an occurrence profile

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "the first
and last `q` windows of `F` are the complete windows of" the occurrences of the high prime, read on
the pairs of proper-list entries whose column lies below `q`.

For the parent `F` with the function of `C ∘_η U` and a noncell component `Z` of the interior of
`C`, the first occurrence of `s_{Z ∘_η U}` in the proper matrix of `F` has a block profile `G`
with `s_G = s_{Z ∘_η U}`, and the pairs `(ξ_{i+1}, ζ_i)` with `ζ_i < q` of `F` and of `G` coincide
(`paper_window_profile`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Polynomial SkewCoframeRigidity.CapRecognition

/-- The lower window cap of a profile. -/
noncomputable def capLow {m : ℕ} (G : Profile m) (q : ℕ) : WeakCap (m - cutIdx (G.zeta ∘ Fin.castSucc) q) :=
  winCap (q := q) (G.xi ∘ Fin.succ) (G.zeta ∘ Fin.castSucc)
    (fun a b h => G.xi_strictAnti (Fin.succ_lt_succ_iff.2 h))
    (fun a b h => G.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h))
    (fun i => G.zeta_le_xi_succ i) (proper_zeta_pos G)

theorem srcR_capLow {m : ℕ} (G : Profile m) (q : ℕ) :
    srcR (capLow G q).X (capLow G q).Y = lowW G q := rfl

/-- The pairs of a lower window cap are the pairs of the proper lists with column below `q`. -/
theorem capLow_pairs {m : ℕ} (G : Profile m) (q : ℕ) (a b : ℤ) :
    (∃ i, (capLow G q).X i = a ∧ (capLow G q).Y i = b) ↔
      ∃ j : Fin m, G.xi j.succ = a ∧ G.zeta j.castSucc = b ∧ b < q := by
  have hC : StrictAnti (G.zeta ∘ Fin.castSucc) :=
    fun a b h => G.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)
  have hcut := cutIdx_iff hC q
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨tailIdx m (cutIdx (G.zeta ∘ Fin.castSucc) q) (cutIdx_le _ q) i, h1, h2, ?_⟩
    have := (hcut (tailIdx m (cutIdx (G.zeta ∘ Fin.castSucc) q) (cutIdx_le _ q) i)).2
      (by change cutIdx _ q ≤ (i : ℕ) + cutIdx _ q; omega)
    rw [← h2]
    exact this
  · rintro ⟨j, h1, h2, h3⟩
    have hj : cutIdx (G.zeta ∘ Fin.castSucc) q ≤ (j : ℕ) := (hcut j).1 (by simpa [h2] using h3)
    refine ⟨⟨(j : ℕ) - cutIdx (G.zeta ∘ Fin.castSucc) q, by have := j.2; omega⟩, ?_, ?_⟩
    · have : tailIdx m (cutIdx (G.zeta ∘ Fin.castSucc) q) (cutIdx_le _ q)
          ⟨(j : ℕ) - cutIdx (G.zeta ∘ Fin.castSucc) q, by have := j.2; omega⟩ = j :=
        Fin.ext (by simp only [tailIdx]; omega)
      change (G.xi ∘ Fin.succ) (tailIdx m _ (cutIdx_le _ q) _) = a
      rw [this]; exact h1
    · have : tailIdx m (cutIdx (G.zeta ∘ Fin.castSucc) q) (cutIdx_le _ q)
          ⟨(j : ℕ) - cutIdx (G.zeta ∘ Fin.castSucc) q, by have := j.2; omega⟩ = j :=
        Fin.ext (by simp only [tailIdx]; omega)
      change (G.zeta ∘ Fin.castSucc) (tailIdx m _ (cutIdx_le _ q) _) = b
      rw [this]; exact h2

/-- Caps with the same flags have the same pairs. -/
theorem cap_pairs_of_cast {r r' : ℕ} (c : WeakCap r) (c' : WeakCap r') (e : r = r')
    (h : ∀ i : Fin r, c'.X (Fin.cast e i) = c.X i ∧ c'.Y (Fin.cast e i) = c.Y i) (a b : ℤ) :
    (∃ i, c.X i = a ∧ c.Y i = b) ↔ (∃ i, c'.X i = a ∧ c'.Y i = b) := by
  subst e
  simp only [Fin.cast_eq_self] at h
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, (h i).1.trans h1, (h i).2.trans h2⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, ((h i).1).symm.trans h1, ((h i).2).symm.trans h2⟩

/-- **The lower window of the parent is that of an occurrence profile.** -/
theorem paper_window_profile {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C F Z : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hF : IsConnectedSkew F) (hFC : cellSchur F = cellSchur (η.compose C))
    (hZ : Z ∈ edgeComponents (interior C)) (hZn : 2 ≤ Z.card) :
    ∃ (m : ℕ) (G : Profile m), G.schur = cellSchur (η.compose Z) ∧
      ∀ a b : ℤ, (∃ j : Fin (cellProfile F).1, (cellProfile F).2.xi j.succ = a ∧
          (cellProfile F).2.zeta j.castSucc = b ∧ b < η.period.toNat) ↔
        ∃ j : Fin m, G.xi j.succ = a ∧ G.zeta j.castSucc = b ∧ b < η.period.toNat := by
  have hZc : IsConnectedSkew Z := isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hZ
  have hZsp := span_component_lt hC hC2 hZ
  have hZ1 : 1 ≤ span Z := by have := SkewGluing.span_pos hZc; omega
  have hC3 : 2 ≤ span C := by omega
  obtain ⟨L, hL, hdisj, hord, hne, hQL, hcomp, hflat⟩ :=
    chain_links_flat_all hη hC hC2 hF hFC hZ (J := span C + 1) le_rfl
  have hZ2 : 2 ≤ span Z := by
    by_contra h
    obtain ⟨c, hc⟩ := SkewGluing.MarkedInner.eq_singleton_of_span_one hZc (by omega)
    rw [hc] at hZn
    simp at hZn
  have hocc' : OccurrenceData η Z := occurrenceData_of_two_le hη hq hZc hZ2
  obtain ⟨c1, c2⟩ := whole_parent_cuts' hη hq hC hC3 hF hFC
  have hGc := hη.isConnectedSkew_compose hC
  have hspF : span F = span (η.compose C) := span_eq_of_cellSchur_eq hF hGc hFC
  have htop : (cellProfile F).2.xi 0 = ((span C * η.period.toNat + η.width : ℕ) : ℤ) := by
    have hd : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg (by omega)
    rw [← span_eq_xi_zero hF, hspF, MarkedInner.span_compose hC hη]
    push_cast; rw [hd]
  have ctx : ChainCtx η Z (cellProfile F).2 (span C + 1) (span C) L :=
    { legal := hη, period2 := hq, conn := hZc, occ := hocc', cut1 := c1, cut2 := c2, top := htop
      topJ := by omega, topK := by omega, blocks := hL, disj := hdisj, ord := hord
      div := hQL, comp := hcomp, flat := hflat }
  obtain ⟨r, s, cFp, cFm, hFp, hFm, hall⟩ :=
    noncell_end_windows ctx (rowProbeCapIndep hη hq) hne
  obtain ⟨y, l, hLy⟩ := List.exists_cons_of_ne_nil hne
  have hy : y ∈ L := by rw [hLy]; exact List.mem_cons_self
  obtain ⟨s2, e2, hb, rfl⟩ := ctx.blocks y hy
  have hdiv : cellSchur (η.compose Z) ∣
      Chain.win (jtFun (cellProfile F).2) ((s2 : ℕ) + 1) s2 ((e2 : ℕ) - s2 + 1) := by
    simpa using ctx.div _ hy
  obtain ⟨G, hGs, hG1, hG2⟩ := block_data (cellProfile F).2 hb (hη.isConnectedSkew_compose hZc) hdiv
  have hlowG : occLow (cellProfile F).2 ((s2 : ℕ) + 1, (e2 : ℕ) - s2 + 1) η.period.toNat =
      lowW G η.period.toNat := by
    rw [occLow_eq _ hb.le]
    exact blockLowW_eq _ G hG1 hG2 _
  have hup : occUp (cellProfile F).2 ((s2 : ℕ) + 1, (e2 : ℕ) - s2 + 1) η.period.toNat =
      upW G η.period.toNat := by
    rw [occUp_eq _ hb.le]
    exact blockUpW_eq _ G hG1 hG2 _
  obtain ⟨r', cVp, h1⟩ := exists_cap_upW G η.period.toNat
  obtain ⟨-, ⟨e, hcast⟩⟩ := (hall _ hy).2 r' _ cVp (capLow G η.period.toNat)
    (h1.trans hup.symm) ((srcR_capLow G _).trans hlowG.symm)
  obtain ⟨e2', h2'⟩ := srcR_injective cFm (capLow (cellProfile F).2 η.period.toNat)
    (hFm.trans (srcR_capLow _ _).symm)
  refine ⟨_, G, hGs, fun a b => ?_⟩
  rw [← capLow_pairs, ← capLow_pairs, ← cap_pairs_of_cast cFm (capLow G _) e hcast,
    ← cap_pairs_of_cast cFm (capLow (cellProfile F).2 _) e2' h2']

end SkewRibbonPeriod
