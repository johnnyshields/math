/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadRows.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.SpanHeadColsAbs
import SkewRestorationClock.Operators.ConjBoards
import SkewRestorationClock.Operators.WindowProfile

/-!
# `lem:span-head`, the rows half

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "a spanning member on the mate has support contained in its initial
support pair".

The columns half is `span_head_cols_abs`.  The rows half, `I_0 ⊆ I_t` for the plus head at the
window `t p` (the absent rows of the head are absent rows of the initial window), is the columns
half for the conjugate profiles: the boards of `conjProfile PF`, `conjProfile PH` are native boards
of the conjugate pair (equal Schur functions, `conjProfile_schur_eq`), their selected columns are
the unselected rows of `[1, m - 1]` (`mem_natC_conj`), the window heights and cuts are those of the
original pair (`heightB_conj_iff`), the window selections are the complements of the original ones,
the source inclusions pass to the conjugate selection (`incl_conj`), and the plus head at `t p` is
the
full padded inverse of the conjugate of the head profile.

`lem_span_head_rows` has the inputs of `lem_span_head_main_src_dich` without a chart: the heights of
the source word at the window boundaries, the nonzero corner `hcorner` of the plus head, the source
inclusions
`hsrcIncl`, and `conjN ≥ 1` for the two diagrams (at least two columns).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The rows of the spanning plus head are rows of the initial window** (`lem:span-head`):
`I_0 ⊆ I_t` for the plus board of the mate. -/
theorem lem_span_head_rows {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      winSel 0 w (by omega) IH ⊆ winSel (t * p) w hw IH := by
  have hjp : ∀ j, j < M → j * p + p ≤ M * p := fun j hj => by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  have htp : t * p + p ≤ M * p := hjp t htM
  have htp1 : 1 ≤ t * p := Nat.mul_pos ht1 hp
  have hbm : t * p + (w + 1) ≤ Prof.span PF := by omega
  -- the original boards, cuts and head profile
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    head_cuts_of_heights PF PH hS hp hspan h1 h2 htM
  have e : t * p + w + 1 = t * p + (w + 1) := by omega
  rw [e] at cH'
  obtain ⟨n, P, hs, hhead, hCs, hIs⟩ := window_profile_of_corner hw0 hw hH cH cH' hcorner
  -- the conjugate profiles and their boards
  obtain ⟨sF, hsF⟩ := hconjF
  obtain ⟨sH, hsH⟩ := hconjH
  obtain ⟨QF, hQF, hQFs⟩ := exists_conj_succ PF hsF
  obtain ⟨QH, hQH, hQHs⟩ := exists_conj_succ PH hsH
  have hSc : QF.schur = QH.schur := by rw [hQFs, hQHs, hS]
  have hspF : Prof.span QF = Prof.span PF := hQF.2.2
  have hspH : Prof.span QH = Prof.span PH := hQH.2.2
  have hmc : Prof.span QH = Prof.span QF := by omega
  have hspQ : Prof.span QF = M * p + w := by omega
  obtain ⟨CFc, IFc, CHc, IHc, hFc, hHc, h0Fc, h0Hc, hlFc, hlHc, hKc⟩ :=
    span_head_boards QF QH hSc hmc
  have h1c : ∀ j, j < M → heightB QF.cells (j * p + w) = 1 := fun j hj =>
    (heightB_conj_iff hQF (p := j * p + w) (by have := hjp j hj; omega)).mpr (h1 j hj)
  have h2c : ∀ j, j < M → heightB QF.cells ((j + 1) * p - 1) = 1 := fun j hj =>
    (heightB_conj_iff hQF (p := (j + 1) * p - 1) (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
      have h3 : 1 ≤ (j + 1) * p := Nat.mul_pos (by omega) hp
      omega)).mpr (h2 j hj)
  obtain ⟨_, ⟨cFc, cFc', cFac, cFac'⟩, ⟨cHc, cHc', cHac, cHac'⟩⟩ :=
    head_cuts_of_heights QF QH hSc hp hspQ h1c h2c htM
  obtain ⟨_, ⟨_, f0c', _, f0ac'⟩, ⟨_, c0c', _, c0ac'⟩⟩ :=
    head_cuts_of_heights QF QH hSc hp hspQ h1c h2c (show 0 < M by omega)
  rw [e] at cHc'
  have e0 : 0 * p + w + 1 = w + 1 := by omega
  rw [e0] at f0c' f0ac' c0c' c0ac'
  have hwc : t * p + (w + 1) ≤ Prof.span QF + 1 := by omega
  -- values of the selections
  have hFnat : natSet CF = natC PF ∧ natSet IF = natR PF := by
    obtain ⟨e1, e2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse PF)
    rw [e1, e2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hHnat : natSet CH = natC PH ∧ natSet IH = natR PH := by
    have := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
    rw [this.1, this.2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hFcnat : natSet CFc = natC QF ∧ natSet IFc = natR QF := by
    obtain ⟨e1, e2⟩ := padded_sel_unique hFc (Prof.isPaddedInverse_properPaddedInverse QF)
    rw [e1, e2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  have hHcnat : natSet CHc = natC QH ∧ natSet IHc = natR QH := by
    have := natSet_sel_cast hmc (Prof.isPaddedInverse_properPaddedInverse QH) hHc
    rw [this.1, this.2, natSet_image_properCol, natSet_image_properRow]; exact ⟨rfl, rfl⟩
  -- the source inclusions pass to the conjugate selection
  obtain ⟨i1, i2, i3, i4⟩ := hsrcIncl CF IF hF
  have hCC : ∀ y : ℕ, y ∈ natSet CFc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet IF := fun y => by
    rw [hFcnat.1, hFnat.2]; exact mem_natC_conj hQF y
  have hII : ∀ y : ℕ, y ∈ natSet IFc ↔ 1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet CF := fun y => by
    rw [hFcnat.2, hFnat.1]; exact mem_natR_conj hQF y
  have hCCr : ∀ y : ℕ, y ∈ natSet (IFc.map Fin.revPerm.toEmbedding) ↔
      1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet (CF.map Fin.revPerm.toEmbedding) := fun y => by
    rw [mem_natSet_map_rev, mem_natSet_map_rev, hII]
    have e' : Prof.span QF - y = Prof.span PF - y := by omega
    rw [e']
    constructor
    · rintro ⟨h1', h2', h3', h4'⟩
      exact ⟨by omega, by omega, fun ⟨_, hA⟩ => h4' hA⟩
    · rintro ⟨h1', h2', h3'⟩
      exact ⟨by omega, by omega, by omega, fun hA => h3' ⟨by omega, hA⟩⟩
  have hIIr : ∀ y : ℕ, y ∈ natSet (CFc.map Fin.revPerm.toEmbedding) ↔
      1 ≤ y ∧ y + 1 ≤ Prof.span PF ∧ y ∉ natSet (IF.map Fin.revPerm.toEmbedding) := fun y => by
    rw [mem_natSet_map_rev, mem_natSet_map_rev, hCC]
    have e' : Prof.span QF - y = Prof.span PF - y := by omega
    rw [e']
    constructor
    · rintro ⟨h1', h2', h3', h4'⟩
      exact ⟨by omega, by omega, fun ⟨_, hA⟩ => h4' hA⟩
    · rintro ⟨h1', h2', h3'⟩
      exact ⟨by omega, by omega, by omega, fun hA => h3' ⟨by omega, hA⟩⟩
  have ha' : (t * p + (w + 1)) + (Prof.span PF + 1 - (t * p + (w + 1))) = Prof.span QF + 1 := by
    omega
  have ic1 := incl_conj (by omega) hw (by omega) hwc hbm hCC hII i1
  have ic2 := incl_conj (by omega) (by omega) (by omega) (by omega) (by omega) hCC hII i2
  have ic3 := incl_conj (by omega) hw (by omega) hwc hbm hCCr hIIr i3
  have ic4 := incl_conj (by omega) (by omega) (by omega) (by omega) (by omega) hCCr hIIr i4
  -- the window selections of the conjugate boards are the complements
  have hspP : Prof.span P = w := hs
  have hspQP : Prof.span (conjProfile P) = w := by
    have : Prof.span (conjProfile P) = Prof.span P := (isConjOf_conjProfile P).2.2
    omega
  have hpH : pSpan PH = Prof.span PH := rfl
  have hIs2 : winSel (t * p) w hw IH = insert (Fin.last w) (Prof.selI P w) := hIs
  have hCs2 : winSel (t * p) w hw CH = insert 0 (Prof.selC P w) := hCs
  have hCsc : winSel (t * p) w hwc CHc = insert 0 (Prof.selC (conjProfile P) w) := by
    ext x
    rw [mem_insert_selC_conj P hs hw0, ← hIs2, mem_winSel_iff, mem_winSel_iff, hHcnat.1,
      hHnat.2, mem_natC_conj hQH]
    have := x.2
    constructor
    · rintro ⟨_, _, h3⟩ h4
      exact h3 h4
    · intro h
      exact ⟨by omega, by omega, h⟩
  have hIsc : winSel (t * p) w hwc IHc = insert (Fin.last w) (Prof.selI (conjProfile P) w) := by
    ext x
    rw [mem_insert_selI_conj P hs hw0, ← hCs2, mem_winSel_iff, mem_winSel_iff, hHcnat.2,
      hHnat.1, mem_natR_conj hQH]
    have := x.2
    constructor
    · rintro ⟨_, _, h3⟩ h4
      exact h3 h4
    · intro h
      exact ⟨by omega, by omega, h⟩
  have hheadc : blk (hmc ▸ Prof.properPaddedInverse QH) (t * p) (t * p) (w + 1) =
      hspQP ▸ Prof.fullPaddedInverse (conjProfile P) := by
    have hb := isPaddedInverse_blk hHc hwc cHc cHc'
    have hb' : IsPaddedInverse (mulMat w jtSeries)
        (blk (hmc ▸ Prof.properPaddedInverse QH) (t * p) (t * p) (w + 1))
        (insert 0 (Prof.selC (conjProfile P) w))
        (insert (Fin.last w) (Prof.selI (conjProfile P) w)) := by
      rw [← hCsc, ← hIsc]; exact hb
    exact padded_unique hb' (full_window_data (conjProfile P) hspQP)
  have hconc := span_head_cols_abs (m := Prof.span QF) (a := t * p)
    (a' := Prof.span PF + 1 - (t * p + (w + 1))) (w := w) hw0 ha' hFc hHc h0Fc h0Hc hlFc hlHc
    hKc cFc cFc' cFac cFac' cHc cHc' cHac cHac' f0c' f0ac' c0c' c0ac' (conjProfile P) hspQP
    hheadc ⟨ic1, ic2, ic3, ic4⟩
  refine ⟨CH, IH, hH, fun x hx => ?_⟩
  by_contra hne
  have hx1 : (x : ℕ) ∈ natR PH := by
    have := (mem_winSel_iff (by omega) IH x).mp hx
    rwa [zero_add, hHnat.2] at this
  have hax : t * p + (x : ℕ) ∉ natR PH := by
    intro hc
    exact hne ((mem_winSel_iff hw IH x).mpr (by rwa [hHnat.2]))
  have hx0 : x ≠ 0 := by
    intro h0
    have := natR_lt PH hx1
    rw [h0] at this
    simp at this
  have hxc : x ∈ winSel (t * p) w hwc CHc := by
    rw [mem_winSel_iff, hHcnat.1, mem_natC_conj hQH]
    have := x.2
    exact ⟨by omega, by omega, hax⟩
  have h3 := hconc x hx0 hxc
  have h4 : (0 + (x : ℕ)) ∈ natSet CHc := by
    rw [show 0 + (x : ℕ) = ((winEmb 0 w (by omega) x : Fin (Prof.span QF + 1)) : ℕ) from rfl,
      mem_natSet_iff]
    exact h3
  rw [hHcnat.1, mem_natC_conj hQH, zero_add] at h4
  exact h4.2.2 hx1

end SkewRestorationClock.Operators
