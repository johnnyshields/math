/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedMid.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedPlug
import SkewRestorationClock.Operators.TiedMiddle
import SkewRestorationClock.Ribbon.DetTrace
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The tied case, middle interval of the first internal head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, both top signatures coincide at positive span): "On the middle interval
\([d+1,w-d-1]\), \eqref{eq:free-first} gives equality of the first internal and terminal principal
blocks, since the correction column begins at \(w-d\) or later by the trailing component. [...]
Hence the first internal and initial middle determinants and ranks agree by the trace tests of
`lem:paired`."

* `mid_blk_eq`: the rank-one correction of `eq:free-first` has its column supported at rows
  `≥ w - d`, so the principal blocks of the first internal and terminal heads agree on the rows
  `< w - d`.
* `tied_mid_hDelta_of_end`, `tied_mid_hDelta`: the middle windows of the initial and the first
  internal head have equal traces `tr (S_v B)` for `v ≤ w'`, from the blocks of `mid_blk_eq` and
  the equal traces of the initial and terminal middle windows (`hend`; from the equal counts of
  every prime color, `hcount`, and the equal ranks, `hrank`).
* `mid_of_flags`: equal selections of the windows `d + 1` and `d + 1 + p` are the middle-zone
  statement of `rest_of_zones`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words Matrix PowerSeries

/-- A cut kills the extension by zero of the entries across it. -/
theorem ext_eq_zero_of_cutAt {m : ℕ} {P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {q k l : ℕ} (h : CutAt P q) (hk : k < q) (hl : q ≤ l) : Operators.ext P k l = 0 := by
  unfold Operators.ext
  split_ifs with hh
  · exact h _ _ hk hl
  · rfl

/-- **The principal blocks of the first internal and terminal heads agree on the rows above the
trailing component.**  `hfree` is `eq:free-first` on `R_0` (the correction is the rank-one term
`(B e_w) ρ`), `hW` the nonvanishing of `ρ(e_w) = [z^0] W`, and the cuts at `p + (w - d)`,
`b + (w - d)` are the trailing components of the two heads: the last columns of both blocks vanish
above the row `w - d`. -/
theorem mid_blk_eq {m : ℕ} {P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) {d w p b : ℕ} (hdw : d ≤ w)
    (cp : CutAt P (p + (w - d))) (cb : CutAt P (b + (w - d)))
    (hfree : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      blk P p p (w + 1) *ᵥ x = blk P b b (w + 1) *ᵥ x)
    (i j : Fin (w + 1)) (hi : (i : ℕ) < w - d) :
    blk P p p (w + 1) i j = blk P b b (w + 1) i j := by
  have hρ : rhoRow w W (Fin.last w) = constantCoeff W := by
    simp [rhoRow]
  set c := constantCoeff W with hc
  have hlast : ∀ q : ℕ, CutAt P (q + (w - d)) →
      blk P q q (w + 1) i (Fin.last w) = 0 := by
    intro q hq
    unfold Operators.blk
    simp only [Matrix.of_apply, Fin.val_last]
    exact ext_eq_zero_of_cutAt hq (by omega) (by omega)
  set x : Fin (w + 1) → LambdaField :=
    Pi.single j 1 - (rhoRow w W j / c) • Pi.single (Fin.last w) 1 with hx
  have hρx : rhoRow w W ⬝ᵥ x = 0 := by
    rw [hx, dotProduct_sub, dotProduct_smul]
    simp [hρ, hW]
  have h := congrFun (hfree x hρx) i
  rw [hx, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul] at h
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul,
    Matrix.col_apply] at h
  rw [hlast p cp, hlast b cb] at h
  simpa using h

/-- A sub-window block is a block of the enclosing window. -/
theorem blk_sub_window {m : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    {c a0 ℓ ℓ' : ℕ} (h : a0 + ℓ' ≤ ℓ) (i j : Fin ℓ') :
    blk X (a0 + c) (a0 + c) ℓ' i j =
      blk X c c ℓ ⟨a0 + i, by have := i.2; omega⟩ ⟨a0 + j, by have := j.2; omega⟩ := by
  unfold Operators.blk
  simp only [Matrix.of_apply]
  rw [show a0 + c + (i : ℕ) = c + (a0 + i) by omega, show a0 + c + (j : ℕ) = c + (a0 + j) by omega]

/-- **The end traces of the middle windows of the initial and the first internal head agree**,
from those of the initial and the terminal head (`hend`: the conclusion of `lem_tied_hDelta_cross`
with `b = M p`) and `eq:free-first`: the first internal and terminal blocks agree on the middle
rows (`mid_blk_eq`).  This is the input `hΔ` of `tied_middle_flags` for `M = 1`, `s = p`,
`a = d + 1`. -/
theorem tied_mid_hDelta_of_end {m : ℕ} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : 0 ∉ CH)
    (hlastH : Fin.last m ∉ IH)
    {d w w' p b : ℕ} (hww : w = 2 * d + 2 + w') (hwb : b + (w + 1) ≤ m + 1)
    (cp : CutAt (projOp m LH jtSeries) (p + (w - d))) (cb : IsCut LH (b + (w - d)))
    (hfree : ∀ x, rhoRow w (boardW m LH jtSeries) ⬝ᵥ x = 0 →
      blk (projOp m LH jtSeries) p p (w + 1) *ᵥ x =
        blk (projOp m LH jtSeries) b b (w + 1) *ᵥ x)
    (hend : ∀ v, v < w' + 1 →
      Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp m LH jtSeries) (d + 1 + b) (d + 1 + b) (w' + 1)) =
        Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp m LH jtSeries) (d + 1) (d + 1) (w' + 1))) :
    ∀ v, v < w' + 1 →
      Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp m LH jtSeries) (d + 1 + 1 * p) (d + 1 + 1 * p) (w' + 1)) =
        Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp m LH jtSeries) (d + 1 + 0 * p) (d + 1 + 0 * p) (w' + 1)) := by
  have hW : constantCoeff (boardW m LH jtSeries) ≠ 0 := by
    have hL' := Ribbon.board_antiT hH h0H hlastH
    obtain ⟨hL'', h0', -⟩ := hL'
    have hHc : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
      rw [constantCoeff_jtSeries]; exact one_ne_zero
    refine constantCoeff_wOf hHc ?_ ?_
    · rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
    · rw [constantCoeff_unitU _ _ (hL''.row_eq_zero 0 h0')]; exact one_ne_zero
  intro v hv
  have hb : blk (projOp m LH jtSeries) (d + 1 + 1 * p) (d + 1 + 1 * p) (w' + 1) =
      blk (projOp m LH jtSeries) (d + 1 + b) (d + 1 + b) (w' + 1) := by
    ext i j
    rw [show d + 1 + 1 * p = (d + 1) + p by omega, show d + 1 + b = (d + 1) + b from rfl,
      blk_sub_window _ (c := p) (ℓ := w + 1) (by omega),
      blk_sub_window _ (c := b) (ℓ := w + 1) (by omega)]
    exact mid_blk_eq hW (by omega) cp
      (cutAt_projOp_of_isCut LH jtSeries cb) hfree _ _ (by have := i.2; simp only; omega)
  rw [hb]
  simpa using hend v hv

/-- **The same, with `hend` from the counts**: the initial and terminal middle windows have, for
every prime color, the same number of starts (`hcount`, the threshold count of the tied lemma) and
the same rank (`hrank`, the unit count), whence equal traces
by `blk_trace_shift_eq_of_counts`. -/
theorem tied_mid_hDelta {m : ℕ} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : 0 ∉ CH)
    (hlastH : Fin.last m ∉ IH) (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ))
    {d w w' p b : ℕ} (hww : w = 2 * d + 2 + w') (hwb : b + (w + 1) ≤ m + 1)
    (c1 : IsCut LH (d + 1)) (c2 : IsCut LH (d + 1 + (w' + 1)))
    (c3 : IsCut LH (d + 1 + b)) (c4 : IsCut LH (d + 1 + b + (w' + 1)))
    (cp : IsCut LH (p + (w - d))) (cb : IsCut LH (b + (w - d)))
    (hfree : ∀ x, rhoRow w (boardW m LH jtSeries) ⬝ᵥ x = 0 →
      blk (projOp m LH jtSeries) p p (w + 1) *ᵥ x =
        blk (projOp m LH jtSeries) b b (w + 1) *ᵥ x)
    (hcount : ∀ s : Lambda, Prime s →
      ((startsColor eH s).filter fun t => d + 1 ≤ t ∧ t < d + 1 + (w' + 1)).card =
        ((startsColor eH s).filter fun t => d + 1 + b ≤ t ∧ t < d + 1 + b + (w' + 1)).card)
    (hrank : Matrix.trace (blk (projOp m LH jtSeries) (d + 1 + b) (d + 1 + b) (w' + 1)) =
      Matrix.trace (blk (projOp m LH jtSeries) (d + 1) (d + 1) (w' + 1))) :
    ∀ v, v < w' + 1 →
      Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp m LH jtSeries) (d + 1 + 1 * p) (d + 1 + 1 * p) (w' + 1)) =
        Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp m LH jtSeries) (d + 1 + 0 * p) (d + 1 + 0 * p) (w' + 1)) :=
  tied_mid_hDelta_of_end hH h0H hlastH hww hwb (cutAt_projOp_of_isCut LH jtSeries cp) cb hfree
    fun v hv => by
    simpa using blk_trace_shift_eq_of_counts hH h0H hlastH eH heH hwH (a := d + 1)
      (a' := d + 1 + b) (w := w') (by omega) (by omega) c1 c2 c3 c4 hcount hrank v hv

/-- **Equal selections of the windows `d + 1` and `d + 1 + p` are the middle-zone statement.** -/
theorem mid_of_flags {m : ℕ} {C I : Finset (Fin (m + 1))} {d w w' p : ℕ}
    (hww : w = 2 * d + 2 + w') (hw1 : d + 1 + 1 * p + (w' + 1) ≤ m + 1)
    (hw0 : d + 1 + (w' + 1) ≤ m + 1)
    (hI : winSel (d + 1 + 1 * p) w' hw1 I = winSel (d + 1) w' hw0 I)
    (hC : winSel (d + 1 + 1 * p) w' hw1 C = winSel (d + 1) w' hw0 C) :
    ∀ x : ℕ, d < x → x < w - d →
      (x ∈ natSet I → p + x ∈ natSet I) ∧ (p + x ∈ natSet C → x ∈ natSet C) := by
  intro x hx1 hx2
  obtain ⟨j, hj⟩ : ∃ j : Fin (w' + 1), x = d + 1 + (j : ℕ) :=
    ⟨⟨x - (d + 1), by omega⟩, by simp only; omega⟩
  have hxm : x < m + 1 := by omega
  have hpm : p + x < m + 1 := by omega
  have key : ∀ S T : Finset (Fin (m + 1)),
      winSel (d + 1 + 1 * p) w' hw1 S = winSel (d + 1) w' hw0 S →
      ((⟨x, hxm⟩ : Fin (m + 1)) ∈ S ↔ (⟨p + x, hpm⟩ : Fin (m + 1)) ∈ S) := by
    intro S _ h
    have hmem : ∀ (a : ℕ) (hw : a + (w' + 1) ≤ m + 1) (S : Finset (Fin (m + 1))),
        j ∈ winSel a w' hw S ↔ (⟨a + j, by have := j.2; omega⟩ : Fin (m + 1)) ∈ S :=
      fun a hw S => by
        unfold winSel
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    have := Finset.ext_iff.mp h j
    rw [hmem, hmem] at this
    have e1 : (⟨d + 1 + 1 * p + (j : ℕ), by omega⟩ : Fin (m + 1)) = ⟨p + x, hpm⟩ :=
      Fin.ext (by simp only; omega)
    have e2 : (⟨d + 1 + (j : ℕ), by omega⟩ : Fin (m + 1)) = ⟨x, hxm⟩ :=
      Fin.ext (by simp only; omega)
    rw [e1, e2] at this
    exact this.symm
  have hI' := key I I hI
  have hC' := key C C hC
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : (⟨x, hxm⟩ : Fin (m + 1)) ∈ I := by
      rw [← mem_natSet_iff] at *; exact h
    have := hI'.mp this
    have h2 := (mem_natSet_iff I ⟨p + x, hpm⟩).mpr this
    exact h2
  · have : (⟨p + x, hpm⟩ : Fin (m + 1)) ∈ C := (mem_natSet_iff C ⟨p + x, hpm⟩).mp h
    exact (mem_natSet_iff C ⟨x, hxm⟩).mpr (hC'.mpr this)

/-- **The middle zone of the first internal head** (`mid` of `rest_of_zones`): the selections of the
mate's windows `d + 1` and `d + 1 + p` agree, by `tied_middle_flags` for the single edge `0 → 1`
(`M = 1`, `s = p`, `a = d + 1`) with `hΔ` from `tied_mid_hDelta_of_end`.  The source inputs are the
chain cuts of the edge and the stationarity of the source middle blocks (`stp`, `stm`); the cut of
the trailing component at the first internal head is the transfer of the chain cut `cFp`; the
other mate inputs are the cut at the terminal head, `eq:free-first` on `R_0`, and the equal end
traces `hend` of the middle windows of the initial and terminal heads. -/
theorem tied_mid_zone {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {d w w' p b : ℕ} (hp : 1 ≤ p) (hww : w = 2 * d + 2 + w') (hwb : b + (w + 1) ≤ m + 1)
    (hsℓ : p + (w' + 1) ≤ m + 1) (hw1 : d + 1 + 1 * p + (w' + 1) ≤ m + 1)
    (cFp : ChainCuts (projOp m LF jtSeries) p (w' + 1) (d + 1) 1)
    (cFm : ChainCuts (projOp m (antiT LF) jtSeries) p (w' + 1) (d + 1) 1)
    (stp : ∀ i ≤ 1, blk (projOp m LF jtSeries) (d + 1 + i * p) (d + 1 + i * p) (w' + 1) =
      blk (projOp m LF jtSeries) (d + 1) (d + 1) (w' + 1))
    (stm : ∀ i ≤ 1, blk (projOp m (antiT LF) jtSeries) (d + 1 + i * p) (d + 1 + i * p) (w' + 1) =
      blk (projOp m (antiT LF) jtSeries) (d + 1) (d + 1) (w' + 1))
    (cb : IsCut LH (b + (w - d)))
    (hfree : ∀ x, rhoRow w (boardW m LH jtSeries) ⬝ᵥ x = 0 →
      blk (projOp m LH jtSeries) p p (w + 1) *ᵥ x =
        blk (projOp m LH jtSeries) b b (w + 1) *ᵥ x)
    (hend : ∀ v, v < w' + 1 →
      Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp m LH jtSeries) (d + 1 + b) (d + 1 + b) (w' + 1)) =
        Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp m LH jtSeries) (d + 1) (d + 1) (w' + 1))) :
    ∀ x : ℕ, d < x → x < w - d →
      (x ∈ natSet IH → p + x ∈ natSet IH) ∧ (p + x ∈ natSet CH → x ∈ natSet CH) := by
  have hcp : CutAt (projOp m LH jtSeries) (p + (w - d)) := by
    have := (chainCuts_transfer hF hH h0F h0H hlastF hlastH hχ cFp cFm).1.2.2 1 le_rfl
    rwa [show d + 1 + 1 * p + (w' + 1) = p + (w - d) by omega] at this
  have hΔ := tied_mid_hDelta_of_end hH h0H hlastH hww hwb hcp cb hfree hend
  have hw0 : d + 1 + (w' + 1) ≤ m + 1 := by omega
  have key := tied_middle_flags hF hH h0F h0H hlastF hlastH hχ (s := p) (w := w') (a := d + 1)
    (M := 1) hp hsℓ hw1 cFp cFm stp stm hΔ 1 le_rfl hw1 hw0
  exact mid_of_flags hww hw1 hw0 key.1.2 key.1.1

end SkewRestorationClock.Cell
