/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/HeadCuts.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.DriverSource
import SkewRestorationClock.Ribbon.CompInv
import SkewRestorationClock.Operators.HeadSum
import SkewRestorationClock.Domino.WordCut
import SkewRestorationClock.Ribbon.Reduction

/-!
# Cuts of the four boards at the window boundaries of a ribbon outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, "The calculation uses only these cut squares in both reads") from `lem:paired`
("A cut present in both source readings transfers to both mate readings") and `prop:two-slots`
(`H_B(jp + w) = H_B((j + 1) p - 1) = 1` for a ribbon outer).

For a proper legal chart of pitch `p` and width `w` of `F` with a ribbon outer of length `M`, and a
connected mate `H` with `s_H = s_F`, the four boards `L_F`, `antiT L_F`, `L_H`, `antiT L_H` (the
proper padded inverses of `M_𝓗`) have `IsCut` at `i p` and `i p + w + 1` for every `i < M`
(`chart_head_cuts`).  The source cuts are the heights `1` of the closed word
(`isCut_properPadded`); the mate cuts follow by `cutTransfer_jt` (`isCut_transfer`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

section Cuts

variable {K : Type*} [Field K] {m : ℕ}

/-- A cut of the turned board is a cut of the board at the reflected boundary. -/
theorem isCut_antiT_of (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {d : ℕ} (hd : d ≤ m + 1)
    (h : IsCut L (m + 1 - d)) : IsCut (antiT L) d := by
  intro k l hk hl
  unfold Operators.ext
  by_cases hkl : k < m + 1 ∧ l < m + 1
  · simp only [hkl, and_self, ↓reduceDIte]
    rw [antiT_apply]
    have := h (m - l) (m - k) (by omega) (by omega)
    have e := Operators.ext_fin L (Fin.rev ⟨l, hkl.2⟩) (Fin.rev ⟨k, hkl.1⟩)
    have hv1 : ((Fin.rev ⟨l, hkl.2⟩ : Fin (m + 1)) : ℕ) = m - l := by
      simp only [Fin.val_rev]; omega
    have hv2 : ((Fin.rev ⟨k, hkl.1⟩ : Fin (m + 1)) : ℕ) = m - k := by
      simp only [Fin.val_rev]; omega
    rw [hv1, hv2] at e
    rw [← e]; exact this
  · simp only [hkl, ↓reduceDIte]

/-- A cut of a matrix is a cut of its projection `M_{1/U} L M_V`. -/
theorem cutAt_projOp_of_isCut (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H : K⟦X⟧) {d : ℕ}
    (h : IsCut L d) : CutAt (projOp m L H) d := by
  intro a b ha hb
  by_contra hne
  obtain ⟨x, y, hx, hy, hL⟩ := proj_entry_exists (mulMat m (unitU m L H)⁻¹) L
    (mulMat m (valueV m L H)) (fun a x => mulMat_lower _ a x) (fun y b => mulMat_lower _ y b)
    a b (by rw [projOp_eq] at hne; exact hne)
  apply hL
  have := h x y (by have := Fin.le_def.mp hx; omega) (by have := Fin.le_def.mp hy; omega)
  rwa [Operators.ext_fin] at this

end Cuts

section Boards

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}

/-- A cut of the projection of a board is a cut of the board. -/
theorem isCut_of_cutAt_jt (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C) {d : ℕ}
    (h : CutAt (projOp m L jtSeries) d) : IsCut L d := by
  have hU : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0)
  refine isCut_of_cutAt_projOp L jtSeries (unitU m L jtSeries) (by rw [hU]; exact one_ne_zero)
    (by rw [map_mul, hU, constantCoeff_jtSeries, one_mul]; exact one_ne_zero) fun a b ha hb => ?_
  exact h a b ha hb

/-- **Cut transfer in the form of the heads.**  Two proper boards of `M_𝓗` with the same terminal
Schur complement: a cut at `d` of the source board and of its turn is a cut of the mate board and
of its turn. -/
theorem isCut_transfer {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)) {d : ℕ}
    (c1 : IsCut LF d) (c2 : IsCut (antiT LF) d) : IsCut LH d ∧ IsCut (antiT LH) d := by
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  obtain ⟨t1, t2⟩ := cutTransfer_jt hF hH h0F h0H hlastF hlastH hχ d
    (cutAt_projOp_of_isCut LF jtSeries c1) (cutAt_projOp_of_isCut (antiT LF) jtSeries c2)
  exact ⟨isCut_of_cutAt_jt hH h0H t1, isCut_of_cutAt_jt hH' h0H' t2⟩

end Boards

section Source

variable {r : ℕ}

/-- **The height `1` of the closed word is a cut of the proper board.**  If `H_B(d - 1) = 1`, the
proper padded inverse has no entry from an input at or after `d` to an output before `d`. -/
theorem isCut_properPadded (P : Profile (r + 1)) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ Prof.span P)
    (hh : heightB P.cells (d - 1) = 1) : IsCut (Prof.properPaddedInverse P) d := by
  intro k l hk hl
  unfold Operators.ext
  by_cases hkl : k < Prof.span P + 1 ∧ l < Prof.span P + 1
  · simp only [hkl, and_self, ↓reduceDIte]
    by_cases hkC : (⟨k, hkl.1⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properCol P)
    · by_cases hlI : (⟨l, hkl.2⟩ : Fin (Prof.span P + 1)) ∈
          Finset.univ.image (Prof.properRow P)
      · exact Domino.padded_inverse_cut (Prof.isPaddedInverse_properPaddedInverse P)
          (fun i c h => mulMat_lower _ i c h)
          ((Domino.cut_iff_heightB P (show d - 1 < Prof.span P by omega)).mpr hh) hkC
          (by simp only; omega) hlI (by simp only; omega)
      · exact (Prof.isPaddedInverse_properPaddedInverse P).col_eq_zero _ _ hlI
    · exact (Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero _ hkC _
  · simp only [hkl, ↓reduceDIte]

/-- **The four source cuts of a head window.**  Let `H_B(jp + w) = H_B((j + 1) p - 1) = 1` for
`j < M`, with `N = M p + w` and `p ≥ 1`.  Then for `i < M` the board `L` and its turn have cuts at
`i p` and `i p + w + 1`. -/
theorem head_cuts_source (P : Profile (r + 1)) {M p w : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span P = M * p + w)
    (h1 : ∀ j, j < M → heightB P.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB P.cells ((j + 1) * p - 1) = 1) {i : ℕ} (hi : i < M) :
    IsCut (Prof.properPaddedInverse P) (i * p) ∧
      IsCut (Prof.properPaddedInverse P) (i * p + w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse P)) (i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse P)) (i * p + w + 1) := by
  have hiM : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hMi : M * p = i * p + (M - i) * p := by
    rw [← add_mul]; congr 1; omega
  have hpos : 1 ≤ (M - i) * p := Nat.mul_pos (by omega) hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · intro k l hk; omega
    · have := h2 (i - 1) (by omega)
      have e : (i - 1 + 1) * p = i * p := by congr 1; omega
      rw [e] at this
      exact isCut_properPadded P (Nat.mul_pos hi0 hp) (by omega) this
  · have := h1 i hi
    exact isCut_properPadded P (by omega) (by omega) (by simpa using this)
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · intro k l hk; omega
    · refine isCut_antiT_of _ (by omega) ?_
      have e : Prof.span P + 1 - i * p = (M - i) * p + w + 1 := by omega
      rw [e]
      have := h1 (M - i) (by omega)
      exact isCut_properPadded P (by omega) (by have := Nat.mul_pos hi0 hp; omega)
        (by simpa using this)
  · refine isCut_antiT_of _ (by omega) ?_
    have e : Prof.span P + 1 - (i * p + w + 1) = (M - i) * p := by omega
    rw [e]
    have := h2 (M - i - 1) (by omega)
    have e2 : (M - i - 1 + 1) * p = (M - i) * p := by congr 1; omega
    rw [e2] at this
    exact isCut_properPadded P hpos (by omega) this

end Source

/-- **The eight cuts at a head window, from the heights of the source word.**  Let `P_F`, `P_H` be
profiles with the same Schur function, `N_F = M p + w`, and `H_F(jp + w) = H_F((j + 1) p - 1) = 1`
for `j < M`.  For `i < M` the four boards `L_F`, `antiT L_F`, `L_H`, `antiT L_H` (the mate
transported along `span P_H = span P_F`) have `IsCut` at `i p` and `i p + w + 1`. -/
theorem head_cuts_of_heights {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1) {i : ℕ} (hi : i < M) :
    ∃ hm : Prof.span PH = Prof.span PF,
      (IsCut (Prof.properPaddedInverse PF) (i * p) ∧
        IsCut (Prof.properPaddedInverse PF) (i * p + w + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + w + 1)) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p + w + 1) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p + w + 1)) := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hm : Prof.span PH = Prof.span PF := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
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
  obtain ⟨c1, c2, c3, c4⟩ := head_cuts_source PF hp hspan h1 h2 hi
  obtain ⟨t1, t2⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ c1 c3
  obtain ⟨t3, t4⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ c2 c4
  exact ⟨hm, ⟨c1, c2, c3, c4⟩, ⟨t1, t3, t2, t4⟩⟩

/-- **`chart_head_cuts`.**  Let `F = D ∘_ω E` have a proper legal chart `χ` of pitch `p` and width
`w` whose outer `D` is a ribbon of length `M`, and let `H` be a connected diagram with `s_H = s_F`
(`P_F`, `P_H` the profiles of `F`, `H`).  For `i < M` the four boards `L_F`, `antiT L_F`, `L_H`,
`antiT L_H` have `IsCut` at the window boundaries `i p` and `i p + w + 1`.  At `i = 0` the first is
vacuous and the second is the initial head. -/
theorem chart_head_cuts {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {i : ℕ} (hi : i < span χ.D) :
    ∃ hm : Prof.span PH = Prof.span PF,
      (IsCut (Prof.properPaddedInverse PF) (i * p) ∧
        IsCut (Prof.properPaddedInverse PF) (i * p + χ.ω.width + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + χ.ω.width + 1)) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p + χ.ω.width + 1) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p + χ.ω.width + 1)) := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF
    exact isConnectedSkew_translate t (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  refine head_cuts_of_heights PF PH hS (M := span χ.D) (p := p) (w := χ.ω.width) (by omega)
    hspanP (fun j hj => ?_) (fun j hj => ?_) hi
  · obtain ⟨e1, -, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      nlinarith), ← e1]
    exact hD.2 j hj
  · obtain ⟨e1, e2, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      omega), ← e2, ← e1]
    exact hD.2 j hj

end SkewRestorationClock.Ribbon
