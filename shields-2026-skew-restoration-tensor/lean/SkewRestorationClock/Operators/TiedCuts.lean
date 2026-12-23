/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedCuts.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.TiedWindow
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# Cuts of the four boards at an arbitrary position

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Thus the two cuts separating the middle `[d + 1, w - d - 1]` hold through
both ends and transfer."

`four_cuts_of_heights`: for profiles with the same Schur function, a position `q` with
`H_F(q - 1) = 1` and `H_F(N - q) = 1` (`N` the span) is a cut of the four boards `L_F`, `antiT L_F`,
`L_H`, `antiT L_H` (`isCut_properPadded` for the source and its turn, `isCut_transfer` for the mate).
`winCuts_of_heights` assembles `WinCuts` at two positions, so the leading interval `[j p, j p + d]`
and the terminal interval of a head are windows with the cuts of `lem_span_head_main_src_dich_win`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words PowerSeries Matrix

/-- **The four cuts at a position of height `1`.** -/
theorem four_cuts_of_heights {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : q ≤ Prof.span PF) (h1 : heightB PF.cells (q - 1) = 1)
    (h2 : heightB PF.cells (Prof.span PF - q) = 1) :
    (IsCut (Prof.properPaddedInverse PF) q ∧ IsCut (antiT (Prof.properPaddedInverse PF)) q) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) q ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) q) := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχ : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  have c1 : IsCut (Prof.properPaddedInverse PF) q := isCut_properPadded PF hq1 hq h1
  have c2 : IsCut (antiT (Prof.properPaddedInverse PF)) q := by
    refine isCut_antiT_of _ (by omega) ?_
    have e : Prof.span PF + 1 - q = Prof.span PF + 1 - q := rfl
    refine isCut_properPadded PF (by omega) (by omega) ?_
    have e2 : Prof.span PF + 1 - q - 1 = Prof.span PF - q := by omega
    rw [e2]; exact h2
  obtain ⟨t1, t2⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ c1 c2
  exact ⟨⟨c1, c2⟩, ⟨t1, t2⟩⟩

/-- A cut at `0` is vacuous. -/
theorem isCut_zero {K : Type*} [Field K] {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    IsCut L 0 := fun k l hk _ => absurd hk (Nat.not_lt_zero _)

/-- **`WinCuts` from heights.**  The window `[a, b)` of the four boards has cuts at `a` and `b` when
the heights of the source word at `a - 1`, `N - a`, `b - 1`, `N - b` are `1` (the first two are
vacuous at `a = 0`). -/
theorem winCuts_of_heights {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {a b : ℕ}
    (ha : a = 0 ∨ (1 ≤ a ∧ a ≤ Prof.span PF ∧ heightB PF.cells (a - 1) = 1 ∧
      heightB PF.cells (Prof.span PF - a) = 1))
    (hb : 1 ≤ b ∧ b ≤ Prof.span PF ∧ heightB PF.cells (b - 1) = 1 ∧
      heightB PF.cells (Prof.span PF - b) = 1) : WinCuts PF PH hm a b := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  obtain ⟨⟨cb, cba⟩, ⟨db, dba⟩⟩ := four_cuts_of_heights PF PH hS hm hb1 hb2 hb3 hb4
  rcases ha with rfl | ⟨ha1, ha2, ha3, ha4⟩
  · exact ⟨⟨isCut_zero _, cb, isCut_zero _, cba⟩, ⟨isCut_zero _, db, isCut_zero _, dba⟩⟩
  · obtain ⟨⟨ca, caa⟩, ⟨da, daa⟩⟩ := four_cuts_of_heights PF PH hS hm ha1 ha2 ha3 ha4
    exact ⟨⟨ca, cb, caa, cba⟩, ⟨da, db, daa, dba⟩⟩

/-- **`lem:tied`, the leading interval.**  The chart heights `H(j p + w) = H((j + 1) p - 1) = 1` of a
ribbon outer (`h1`, `h2`), `N = M p + w`, and the heights `1` of the source word at `j p + d` and
`N - (j p + d + 1)` for the head `t` and for the initial head (the cuts separating the middle
`[d + 1, w - d - 1]`, `htd`): the leading window `[t p, t p + d]` of the four boards has the cuts of
`lem_span_head_main_src_dich_win`.  Then the support inclusion of a spanning mate head on the leading
interval holds, with the spanning statements `hspanp`, `hspanm`, the source inclusions `hsrcIncl`
and the equal terminal Schur complements `hχeq` of `lem_span_head_main_src_win` left as inputs. -/
theorem tied_leading_cuts {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {M p w d t : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span PF = M * p + w) (hdw : d + 1 ≤ w) (ht : t < M)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (htd : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + d + 1)) = 1)
    (htd0 : heightB PF.cells d = 1 ∧ heightB PF.cells (Prof.span PF - (d + 1)) = 1) :
    WinCuts PF PH hm (t * p) (t * p + (d + 1)) ∧ WinCuts PF PH hm (0 * p) (d + 1) := by
  have hMt : (t + 1) * p ≤ M * p := Nat.mul_le_mul_right p ht
  have hMt1 : (t + 1) * p = t * p + p := by ring
  constructor
  · refine winCuts_of_heights PF PH hS hm ?_ ⟨by omega, by omega, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact Or.inl (by simp)
      · right
        have hMi : M * p = t * p + (M - t) * p := by rw [← add_mul]; congr 1; omega
        have hpos := Nat.mul_pos ht0 hp
        refine ⟨hpos, by omega, ?_, ?_⟩
        · have := h2 (t - 1) (by omega)
          have e : (t - 1 + 1) * p = t * p := by congr 1; omega
          rwa [e] at this
        · have e : Prof.span PF - t * p = (M - t) * p + w := by omega
          rw [e]; exact h1 (M - t) (by omega) ▸ rfl
    · have := htd.1; simpa [Nat.add_assoc] using this
    · have : Prof.span PF - (t * p + (d + 1)) = Prof.span PF - (t * p + d + 1) := by omega
      rw [this]; exact htd.2
  · refine winCuts_of_heights PF PH hS hm (Or.inl (by simp)) ⟨by omega, by omega, ?_, ?_⟩
    · simpa using htd0.1
    · simpa using htd0.2

/-- **`lem:tied`, support inclusion on the leading interval.**  With the heights `1` of
`tied_leading_cuts` (the chart heights of a ribbon outer and the cuts `d + 1` separating the middle),
a spanning mate head on the leading window `[t p, t p + d]` has its selected columns among those of the
initial head (and likewise for the reflected reading), given the spanning statements of the two mate
readings and the source inclusions on that window. -/
theorem lem_tied_leading {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {M p w d t : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span PF = M * p + w) (hdw : d + 1 ≤ w) (ht : t < M) (hd0 : 0 < d)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (htd : heightB PF.cells (t * p + d) = 1 ∧
      heightB PF.cells (Prof.span PF - (t * p + d + 1)) = 1)
    (htd0 : heightB PF.cells d = 1 ∧ heightB PF.cells (Prof.span PF - (d + 1)) = 1)
    (hw : t * p + (d + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' →
      Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH'))
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d (t * p) (by omega) hw CF IF ∧
      Incl d (Prof.span PF + 1 - (t * p + (d + 1))) (by omega) (by omega) CF IF ∧
      Incl d (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl d (Prof.span PF + 1 - (t * p + (d + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (t * p) d hw CH →
        ∃ h : d + 1 ≤ Prof.span PF + 1, winEmb 0 d (by omega) x ∈ CH) ∧
      ((0 : Fin (d + 1)) ∈ winSel (t * p) d hw (IH.map Fin.revPerm.toEmbedding) →
        ∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (t * p) d hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : d + 1 ≤ Prof.span PF + 1,
          winEmb 0 d (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨hc, hc0⟩ := tied_leading_cuts PF PH hS hm hp hspan hdw ht h1 h2 htd htd0
  exact lem_span_head_main_src_dich_win p PF PH hS t hm hc hc0 hd0 hw hspanp hspanm hsrcIncl

end SkewRestorationClock.Operators
