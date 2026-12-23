/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PaperWindowProfile

/-!
# Both windows of the parent are those of one occurrence profile

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "For each
selected noncell occurrence `G_i`, let `V_i` be the permitted transport ... Its first and last
`q`-windows ...", with the link identities showing that the lower and the reflected upper source
windows are those of the same occurrence.

`orientation_profile` strengthens `paper_window_profile`: the one occurrence profile `G` of the high
prime carries both the pairs of the lower window of the parent (column below `q`) and the pairs of
its upper window (the reflected pairs, row below `q` after reflection).

**Differs from the paper's route.**  The upper window is read at the level of pairs of proper-list
entries through `winCap`, as the lower window is.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Polynomial SkewCoframeRigidity.CapRecognition

/-- The upper window cap of a profile. -/
noncomputable def capUp {m : ℕ} (G : Profile m) (q : ℕ) :
    WeakCap (m - cutIdx (reflC (G.xi ∘ Fin.succ) (G.xi 0)) q) :=
  winCap (q := q) (reflI (G.zeta ∘ Fin.castSucc) (G.xi 0)) (reflC (G.xi ∘ Fin.succ) (G.xi 0))
    (reflI_anti (fun _ _ h => G.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)) (G.xi 0))
    (reflC_anti (fun _ _ h => G.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)) (G.xi 0))
    (refl_le (fun i => G.zeta_le_xi_succ i) (G.xi 0))
    (refl_pos (fun i => G.xi_strictAnti (Fin.succ_pos i)))

theorem srcR_capUp {m : ℕ} (G : Profile m) (q : ℕ) :
    srcR (capUp G q).X (capUp G q).Y = upW G q := rfl

/-- The pairs of a window cap are the pairs of the lists with second entry below `q`. -/
theorem winCap_pairs {n q : ℕ} (I C : Fin n → ℤ) (hI : StrictAnti I) (hC : StrictAnti C)
    (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j) (a b : ℤ) :
    (∃ i, (winCap (q := q) I C hI hC hle hpos).X i = a ∧
        (winCap (q := q) I C hI hC hle hpos).Y i = b) ↔
      ∃ j : Fin n, I j = a ∧ C j = b ∧ b < q := by
  have hcut := cutIdx_iff hC q
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨tailIdx n (cutIdx C q) (cutIdx_le _ q) i, h1, h2, ?_⟩
    have := (hcut (tailIdx n (cutIdx C q) (cutIdx_le _ q) i)).2
      (by change cutIdx _ q ≤ (i : ℕ) + cutIdx _ q; omega)
    rw [← h2]
    exact this
  · rintro ⟨j, h1, h2, h3⟩
    have hj : cutIdx C q ≤ (j : ℕ) := (hcut j).1 (by simpa [h2] using h3)
    refine ⟨⟨(j : ℕ) - cutIdx C q, by have := j.2; omega⟩, ?_, ?_⟩
    · have : tailIdx n (cutIdx C q) (cutIdx_le _ q)
          ⟨(j : ℕ) - cutIdx C q, by have := j.2; omega⟩ = j :=
        Fin.ext (by simp only [tailIdx]; omega)
      change I (tailIdx n _ (cutIdx_le _ q) _) = a
      rw [this]; exact h1
    · have : tailIdx n (cutIdx C q) (cutIdx_le _ q)
          ⟨(j : ℕ) - cutIdx C q, by have := j.2; omega⟩ = j :=
        Fin.ext (by simp only [tailIdx]; omega)
      change C (tailIdx n _ (cutIdx_le _ q) _) = b
      rw [this]; exact h2

/-- The pairs of an upper window cap, reflected: the pairs `(N - ζ_j, N - ξ_{j+1})` with
`N - ξ_{j+1} < q`. -/
theorem capUp_pairs {m : ℕ} (G : Profile m) (q : ℕ) (a b : ℤ) :
    (∃ i, (capUp G q).X i = a ∧ (capUp G q).Y i = b) ↔
      ∃ j : Fin m, G.xi 0 - G.zeta j.castSucc = a ∧ G.xi 0 - G.xi j.succ = b ∧ b < q := by
  rw [capUp, winCap_pairs]
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨Fin.rev j, by simpa [reflI] using h1, by simpa [reflC] using h2, h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    refine ⟨Fin.rev j, ?_, ?_, h3⟩
    · simpa [reflI] using h1
    · simpa [reflC] using h2


/-- **Both windows of the parent are those of one occurrence profile.** -/
theorem orientation_profile {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C F Z : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hF : IsConnectedSkew F) (hFC : cellSchur F = cellSchur (η.compose C))
    (hZ : Z ∈ edgeComponents (interior C)) (hZn : 2 ≤ Z.card) :
    ∃ (m : ℕ) (G : Profile m), G.schur = cellSchur (η.compose Z) ∧
      (∀ a b : ℤ, (∃ j : Fin (cellProfile F).1, (cellProfile F).2.xi j.succ = a ∧
          (cellProfile F).2.zeta j.castSucc = b ∧ b < η.period.toNat) ↔
        ∃ j : Fin m, G.xi j.succ = a ∧ G.zeta j.castSucc = b ∧ b < η.period.toNat) ∧
      ∀ a b : ℤ, (∃ j : Fin (cellProfile F).1,
          (cellProfile F).2.xi 0 - (cellProfile F).2.zeta j.castSucc = a ∧
          (cellProfile F).2.xi 0 - (cellProfile F).2.xi j.succ = b ∧ b < η.period.toNat) ↔
        ∃ j : Fin m, G.xi 0 - G.zeta j.castSucc = a ∧ G.xi 0 - G.xi j.succ = b ∧
          b < η.period.toNat := by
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
  obtain ⟨⟨eu, hcastu⟩, ⟨e, hcast⟩⟩ := (hall _ hy).2 _ _ (capUp G η.period.toNat)
    (capLow G η.period.toNat) ((srcR_capUp G _).trans hup.symm)
    ((srcR_capLow G _).trans hlowG.symm)
  obtain ⟨e2', h2'⟩ := srcR_injective cFm (capLow (cellProfile F).2 η.period.toNat)
    (hFm.trans (srcR_capLow _ _).symm)
  obtain ⟨eu2, hu2⟩ := srcR_injective cFp (capUp (cellProfile F).2 η.period.toNat)
    (hFp.trans (srcR_capUp _ _).symm)
  refine ⟨_, G, hGs, fun a b => ?_, fun a b => ?_⟩
  · rw [← capLow_pairs, ← capLow_pairs, ← cap_pairs_of_cast cFm (capLow G _) e hcast,
      ← cap_pairs_of_cast cFm (capLow (cellProfile F).2 _) e2' h2']
  · rw [← capUp_pairs, ← capUp_pairs, ← cap_pairs_of_cast cFp (capUp G _) eu hcastu,
      ← cap_pairs_of_cast cFp (capUp (cellProfile F).2 _) eu2 hu2]

end SkewRibbonPeriod
