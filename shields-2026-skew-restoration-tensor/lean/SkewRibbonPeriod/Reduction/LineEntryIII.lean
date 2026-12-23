-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/LineEntryIII.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/LineEntryIII.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/LineEntryIII.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonDecomp
import SkewRibbonPeriod.Reduction.RibbonRows
import SkewRibbonPeriod.Reduction.LineEntryI

/-!
# `prop:line-entry` (iii) over the core charts

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:line-entry`(iii)): if `D` is a ribbon but not a line, then, in a genuine
row or column orientation, every row or every column length of `D` is divisible by `B`, and
`D = D₁ ∘_∅ V_B` literally for the `B`-cell line `V_B` and a proper ribbon `D₁`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem rows_dvd_of_schur_eq {X Y : Diagram} (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y)
    (h : cellSchur X = cellSchur Y) {B n : ℕ} {P : Profile n} (hP : cellProfile Y = ⟨n, P⟩)
    (hdiv : ∀ i, B ∣ P.r i) :
    ∃ (m : ℕ) (Px : Profile m), cellProfile X = ⟨m, Px⟩ ∧ m = n ∧ ∀ i, B ∣ Px.r i := by
  obtain ⟨m, Px, hPx⟩ : ∃ (m : ℕ) (Px : Profile m), cellProfile X = ⟨m, Px⟩ :=
    ⟨_, (cellProfile X).2, rfl⟩
  rw [cellSchur_of_isConnectedSkew hX, cellSchur_of_isConnectedSkew hY, hPx, hP] at h
  simp only at h
  obtain ⟨hmn, hrows⟩ := Profile.rows_eq_of_schur_eq h
  refine ⟨m, Px, hPx, hmn, fun i => ?_⟩
  have : Px.r i ∈ P.rowMultiset := by
    rw [← hrows]; exact Profile.mem_rowMultiset.mpr ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := Profile.mem_rowMultiset.mp this
  rw [← hk]; exact hdiv k

theorem ribbon_of_sameFn {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hI : interior D = ∅) (h : SameFnUpToAT D D') : interior D' = ∅ := by
  have key : ∀ {X : Diagram}, IsConnectedSkew X → interior X = ∅ → cellSchur D' = cellSchur X →
      interior D' = ∅ := by
    intro X hX hIX hs
    obtain ⟨n, P, hP, hg⟩ := ribbon_profile hX hIX
    obtain ⟨m, P', hP'⟩ : ∃ (m : ℕ) (P' : Profile m), cellProfile D' = ⟨m, P'⟩ :=
      ⟨_, (cellProfile D').2, rfl⟩
    rw [cellSchur_of_isConnectedSkew hD', cellSchur_of_isConnectedSkew hX, hP', hP] at hs
    simp only at hs
    obtain ⟨hmn, -⟩ := Profile.rows_eq_of_schur_eq hs
    subst hmn
    have hgm := Profile.gaps_eq_of_schur_eq hs
    refine interior_empty_of_profile_gaps_zero hD' hP' (fun j => ?_)
    have : P'.g j ∈ P.gapMultiset := by
      rw [← hgm]; exact Profile.mem_gapMultiset.mpr ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := Profile.mem_gapMultiset.mp this
    rw [← hk]; exact hg k
  rcases h with h | h
  · exact key hD hI h
  · exact key (isConnectedSkew_antitranspose hD) ((interior_antitranspose_eq_empty hD.1).2 hI)
      (by rw [h, cellSchur_antitranspose])

/-- From a diagram `Y` with the function of `D` or `ι` of it and all rows divisible by `B`, the
ribbon `D` splits as `D₁ ∘_∅ V_B` along a row or a column. -/
theorem decomp_of_sameFn {D Y : Diagram} (hD : IsConnectedSkew D) (hI : interior D = ∅)
    (hY : IsConnectedSkew Y) (h : SameFnUpToAT D Y) {B : ℕ} (hB : 2 ≤ B) {n : ℕ}
    {P : Profile n} (hP : cellProfile Y = ⟨n, P⟩) (hn : 1 ≤ n) (hdiv : ∀ i, B ∣ P.r i) :
    (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
      D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose D₁)) ∨
    (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
      D = translate v ((emptyMarkH (antitranspose (rowCells 0 (B : ℤ)))).compose D₁)) := by
  rcases h with h | h
  · obtain ⟨m, Px, hPx, hmn, hd⟩ := rows_dvd_of_schur_eq hD hY h.symm hP hdiv
    subst hmn
    exact Or.inl (ribbon_row_decomp hD hI hB hPx hn hd)
  · have hDa := isConnectedSkew_antitranspose hD
    obtain ⟨m, Px, hPx, hmn, hd⟩ := rows_dvd_of_schur_eq hDa hY
      (by rw [cellSchur_antitranspose]; exact h.symm) hP hdiv
    subst hmn
    exact Or.inr (ribbon_col_decomp hD hI hB hPx hn hd)

/-- **`prop:line-entry` (iii).** -/
theorem line_entry_iii {n : ℕ} {R' : Diagram → Diagram → Prop} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (d : CoreChartPairR2 SameFnUpToAT R' F H χ χ')
    (hnd1 : ¬ χ.period ∣ χ'.period) (hnd2 : ¬ χ'.period ∣ χ.period) {A B : ℕ}
    (hc : Nat.Coprime A B) (hB : 2 ≤ B) (hper : c.p * B = c.q * A) (hnl : ¬ IsLine χ.D) :
    (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
      χ.D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose D₁)) ∨
    (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
      χ.D = translate v ((emptyMarkH (antitranspose (rowCells 0 (B : ℤ)))).compose D₁)) := by
  have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc := connected_of_isChartOf c.minH.1 c.minH.2.1
  obtain ⟨ψ, ψ', hp, hp', hψF, hψ'H, hper0, hper0', hw, hw', ho, ho', hE, hE', hT⟩ :=
    d.terminal c.joint c.area hFc hHc hnd1 hnd2
  obtain ⟨g, P, Q, Ft, Ht, χt, χt', hg, hP, hQ, ht, ht', htF, htH, hPt, hQt, hax, hD1, hD1',
    hs, hFcard, hHcard, hg1⟩ := hT.stripped
  have hχD : IsConnectedSkew χ.D := c.minF.1.1
  have hψD : IsConnectedSkew ψ.D := hp.1
  have hD1c : IsConnectedSkew χt.D := ht.1
  have hribt : interior χt.D = ∅ :=
    ribbon_of_sameFn hψD hD1c (ribbon_of_sameFn hχD hψD c.ribbon ho) hD1
  have hfn : SameFnUpToAT χ.D χt.D := ho.trans hD1
  have hnlt : ¬ IsLine χt.D := fun hl => hnl (isLine_of_sameFn hD1c hχD hfn.symm' hl)
  have e3 : c.p = P * g := by
    have := congrArg Int.toNat hP
    unfold Comparison.p
    rw [hper0, Int.toNat_natCast] at this; exact this
  have e4 : c.q = Q * g := by
    have := congrArg Int.toNat hQ
    unfold Comparison.q
    rw [hper0', Int.toNat_natCast] at this; exact this
  have hPQ : P * B = Q * A := by
    have h1 : (P * g) * B = (Q * g) * A := by rw [← e3, ← e4]; exact hper
    have h2 : g * (P * B) = g * (Q * A) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hg h2
  have e5 : χt.period.toNat = P := by rw [hPt]; simp
  have e6 : χt'.period.toNat = Q := by rw [hQt]; simp
  rcases hax with ⟨hr, hr'⟩ | ⟨hcol, hcol'⟩
  · obtain ⟨m, Pt, hPt0, hm1, hdiv⟩ := terminal_ribbon_rows ht ht' htF htH hs hr hr' hribt
      (fun h => hnlt (Or.inl h)) hc (by rw [e5, e6]; exact hPQ)
    exact decomp_of_sameFn hχD c.ribbon hD1c hfn hB hPt0 hm1 hdiv
  · obtain ⟨ρ, hρ, hρP, hρper, hρrow, hρD⟩ := column_to_row ht hcol
    obtain ⟨ρ', hρ', hρP', hρper', hρrow', hρD'⟩ := column_to_row ht' hcol'
    have hρF : ρ.IsChartOf (antitranspose Ft) := by
      obtain ⟨t0, ht0⟩ := htF
      refine ⟨atVec t0, ?_⟩
      rw [ht0, antitranspose_translate, ← hρP]
    have hρ'H : ρ'.IsChartOf (antitranspose Ht) := by
      obtain ⟨t0, ht0⟩ := htH
      refine ⟨atVec t0, ?_⟩
      rw [ht0, antitranspose_translate, ← hρP']
    have hs2 : cellSchur (antitranspose Ft) = cellSchur (antitranspose Ht) := by
      rw [cellSchur_antitranspose, cellSchur_antitranspose, hs]
    have hρDc : IsConnectedSkew ρ.D := hρ.1
    have hfn2 : SameFnUpToAT χ.D ρ.D := hfn.trans hρD.toFn
    have hribρ : interior ρ.D = ∅ := ribbon_of_sameFn hD1c hρDc hribt hρD.toFn
    have hnlρ : ¬ IsLine ρ.D := fun hl => hnl (isLine_of_sameFn hρDc hχD hfn2.symm' hl)
    obtain ⟨m, Pt, hPt0, hm1, hdiv⟩ := terminal_ribbon_rows hρ hρ' hρF hρ'H hs2 hρrow hρrow'
      hribρ (fun h => hnlρ (Or.inl h)) hc (by rw [hρper, hρper', e5, e6]; exact hPQ)
    exact decomp_of_sameFn hχD c.ribbon hρDc hfn2 hB hPt0 hm1 hdiv

end SkewRibbonPeriod
