-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Assembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Assembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Assembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Cross
import SkewRibbonRecognition.Completion.ActivationProofs8Assembly

/-!
# The compound data of a mixed (d) upper

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` and `ph:activation`
(`sec:comparison`), the mixed case (d).  At a matched pair of mixed (d) uppers on a landing, the
signed compound identity of each source

`k̃ T_Q(E) - s_E Ã = - det H · s_{Row₂ ∘ E}`,   `k̃ = ± det K_t`,

holds with a common `k̃` (`kTil_eq`), a common `det H` and a common two-copy Schur function, and
`k̃` is nonzero of ordinary degree at most the row count.  This is `CompoundData L`
(`compoundData_d`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

open SkewGluing Matrix SkewCoframeRigidity.Coframe Endpoints

section Signed

variable {μ : MarkedInner} {s t : ℤ}

theorem sign_sq (a b c : ℤ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) :
    (a * b * c) ^ 2 = 1 := by
  calc (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by ring
    _ = 1 := by rw [ha, hb, hc]; norm_num

/-- The signed `k̃ = sM sG sZ · k_t`. -/
noncomputable def MxPack.kTil (P : MxPack μ s t) : Lambda :=
  ((P.sM * P.sG * P.sZ : ℤ) : Lambda) * lamKt (mxRho μ) (mxColV μ s t)

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

/-- **The signed compound identity of the actual mixed source.** -/
theorem MxPack.signed (P : MxPack μ s t) :
    P.kTil * raisedTrace (cellProfile μ.E).2 μ.period -
        cellSchur μ.E * (((P.sM * P.sG * P.sZ : ℤ) : Lambda) *
          lamAt μ.period (mxRho μ) (mxColV μ s t)) =
      -(lamH (mxRho μ) (mxColV μ s t)).det * cellSchur (twoCopy μ) := by
  have hid := MxPack.identity hl hc hph P
  have hσ : (((P.sM * P.sG * P.sZ : ℤ) : Lambda)) ^ 2 = 1 := by
    have := sign_sq P.sM P.sG P.sZ (permSign_sq _) (permSign_sq _) (permSign_sq _)
    exact_mod_cast congrArg (fun z : ℤ => (z : Lambda)) this
  unfold MxPack.kTil
  push_cast at hid hσ ⊢
  linear_combination ((P.sM : Lambda) * P.sG * P.sZ) * hid -
    ((lamH (mxRho μ) (mxColV μ s t)).det * cellSchur (twoCopy μ)) * hσ

theorem MxPack.kTil_ne_zero (P : MxPack μ s t) : P.kTil ≠ 0 := by
  unfold MxPack.kTil
  have hσ : ((P.sM * P.sG * P.sZ : ℤ) : Lambda) ≠ 0 := by
    intro h0
    have h1 := sign_sq P.sM P.sG P.sZ (permSign_sq _) (permSign_sq _) (permSign_sq _)
    have h2 : P.sM * P.sG * P.sZ = 0 := by exact_mod_cast h0
    rw [h2] at h1; norm_num at h1
  exact mul_ne_zero hσ (lamKt_ne_zero hl hc hph P)

theorem MxPack.kTil_degree (P : MxPack μ s t) :
    P.kTil.totalDegree ≤ (cellProfile μ.E).1 := by
  unfold MxPack.kTil
  have hsq := sign_sq P.sM P.sG P.sZ (permSign_sq _) (permSign_sq _) (permSign_sq _)
  have hpm : P.sM * P.sG * P.sZ = 1 ∨ P.sM * P.sG * P.sZ = -1 := by
    have h0 : (P.sM * P.sG * P.sZ - 1) * (P.sM * P.sG * P.sZ + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp h0 with h | h
    · left; linarith
    · right; linarith
  have hdeg : (lamKt (mxRho μ) (mxColV μ s t)).totalDegree ≤ (cellProfile μ.E).1 := by
    unfold lamKt
    have h1 := totalDegree_det_le (lamCore (lamM (mxRho μ) (mxColV μ s t)))
      (fun _ => 1) (fun i j => totalDegree_hh_le _)
    have hc1 : Fintype.card (MxI (mxG μ) (mxK μ) (mxB μ)) = (cellProfile μ.E).1 + 1 := by
      rw [Fintype.card_congr P.er]; simp
    have hc2 : Fintype.card (MxI (mxG μ) (mxK μ) (mxB μ)) =
        Fintype.card (MxJ (mxG μ) (mxK μ) (mxB μ)) + 1 := by
      simp only [Fintype.card_sum, Fintype.card_unit]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
    omega
  rcases hpm with h | h <;> rw [h] <;> simp [hdeg]

omit hl hc hph in
/-- The corner `Δ = ∂_{h_S} e` of the source. -/
noncomputable def cornerΔ (μ : MarkedInner) : Lambda :=
  dh (cornerIdx (cellProfile μ.E).2) (cellSchur μ.E)

theorem cornerΔ_ne_zero : cornerΔ μ ≠ 0 := by
  unfold cornerΔ
  rw [cellSchur_of_isConnectedSkew hl.1.1]
  exact kappa_ne_zero _

theorem MxPack.sM_cast_sq (P : MxPack μ s t) : ((P.sM : ℤ) : Lambda) ^ 2 = 1 := by
  have := permSign_sq (P.ec.trans P.er.symm)
  exact_mod_cast congrArg (fun z : ℤ => (z : Lambda)) this

theorem MxPack.kTil_zero (P : MxPack μ s t) (ht : t = 0) :
    P.kTil = ((P.sG * P.sZ : ℤ) : Lambda) * cornerΔ μ := by
  unfold MxPack.kTil
  rw [lamKt_zero hl hc hph P ht]
  have hsM := P.sM_cast_sq hl hc hph
  unfold cornerΔ
  push_cast
  linear_combination ((P.sG : Lambda) * P.sZ * dh (cornerIdx (cellProfile μ.E).2) (cellSchur μ.E)) * hsM

theorem MxPack.kTil_ne (P : MxPack μ s t) (ht : t ≠ 0) :
    P.kTil * (lamG0 (mxRho μ) (mxColV μ s t) t).det =
      -((P.sG * P.sZ : ℤ) : Lambda) * (lamG (mxRho μ) (mxColV μ s t)).det * cornerΔ μ := by
  unfold MxPack.kTil
  have h1 := lamKt_ne hl hc hph P ht
  have hsM := P.sM_cast_sq hl hc hph
  unfold cornerΔ
  push_cast at h1 ⊢
  linear_combination ((P.sM : Lambda) * P.sG * P.sZ) * h1 -
    ((P.sG : Lambda) * P.sZ * (lamG (mxRho μ) (mxColV μ s t)).det *
      dh (cornerIdx (cellProfile μ.E).2) (cellSchur μ.E)) * hsM

theorem lamG_det_ne_zero (P : MxPack μ s t) : (lamG (mxRho μ) (mxColV μ s t)).det ≠ 0 := by
  have h := lamKt_ne_zero hl hc hph P
  rw [lamKt_blocks P.vals.kg_lt P.vals.bl_lt] at h
  exact right_ne_zero_of_mul h

end Signed

section Matched

variable {E U : Diagram} {w : ℕ} {ω ω' : MarkedInner} {s t : ℤ}

theorem cornerΔ_eq (h : WindowPair E U w ω ω') (hs : cellSchur E = cellSchur U)
    (hE : IsConnectedSkew E) (hU : IsConnectedSkew U) : cornerΔ ω = cornerΔ ω' := by
  unfold cornerΔ
  rw [h.hE, h.hU]
  have e : cornerIdx (cellProfile E).2 = cornerIdx (cellProfile U).2 := by
    apply PNat.eq
    have h1 := cornerIdx_coe (cellProfile E).2
    have h2 := cornerIdx_coe (cellProfile U).2
    have h3 := span_eq_xi_zero hE
    have h4 := span_eq_xi_zero hU
    have h5 : span E = span U := h.win.1
    omega
  rw [e, hs]

variable (h : WindowPair E U w ω ω') (hs : cellSchur E = cellSchur U)
  (hEc : IsConnectedSkew E) (hUc : IsConnectedSkew U)
  (hc : ω.case = .d) (hph : ω.HasPhases s t) (hph' : ω'.HasPhases s t)
  (hk : (privRows ω).card = (privRows ω').card)
include h hs hEc hUc hc hph hph' hk

/-- **`k̃` is common to a matched pair.** -/
theorem kTil_eq (P : MxPack ω s t) (P' : MxPack ω' s t) : P.kTil = P'.kTil := by
  have hl := h.legal
  have hl' := h.legal'
  have hc' : ω'.case = .d := h.hcase ▸ hc
  have hg : (mxHr ω).card = (mxHr ω').card := by rw [mxHr_eq h]
  have hb : (markRows ω).card = (markRows ω').card := by rw [markRows_eq h]
  have eG := sG_eq h hc hph hph' P P'
  have eZ := sZ_eq h hc hph hph' hg hk hb P P'
  have eΔ := cornerΔ_eq h hs hEc hUc
  by_cases ht : t = 0
  · rw [P.kTil_zero hl hc hph ht, P'.kTil_zero hl' hc' hph' ht, eG, eZ, eΔ]
  · have a1 := P.kTil_ne hl hc hph ht
    have a2 := P'.kTil_ne hl' hc' hph' ht
    rw [det_lamG0, det_lamG] at a1 a2
    rw [G0d_eq h] at a1
    rw [Gd_eq h] at a1
    rw [eG, eZ, eΔ] at a1
    have hG0 : G0d (markRows ω') (markCols ω' t) t ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at a2
      have hG := lamG_det_ne_zero hl' hc' hph' P'
      rw [det_lamG] at hG
      have hΔ := cornerΔ_ne_zero hl' hc' hph'
      have hσ : ((P'.sG * P'.sZ : ℤ) : Lambda) ≠ 0 := by
        have n1 : P'.sG ≠ 0 := fun h0 => by
          have := permSign_sq (P'.cm.trans P'.up)
          unfold MxPack.sG at h0; rw [h0] at this; norm_num at this
        have n2 : P'.sZ ≠ 0 := fun h0 => by
          have := permSign_sq (P'.ecZ.trans P'.erZ.symm)
          unfold MxPack.sZ at h0; rw [h0] at this; norm_num at this
        exact_mod_cast mul_ne_zero n1 n2
      have : -((P'.sG * P'.sZ : ℤ) : Lambda) * Hd (markRows ω') (markCols ω' t) * cornerΔ ω' ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ) hG) hΔ
      exact this a2.symm
    exact mul_right_cancel₀ hG0 (a1.trans a2.symm)

end Matched

/-- **The compound data of a mixed (d) upper on a landing.** -/
theorem compoundData_d (L : LandingData) (ω ω' : MarkedInner) (hl : ω.IsLegal)
    (hl' : ω'.IsLegal) (hE : ω.E = L.E) (hU : ω'.E = L.U) (hw : ω.width = L.w)
    (hw' : ω'.width = L.w) (hpar : cellSchur (twoCopy ω) = cellSchur (twoCopy ω'))
    (hcc : ω.case = ω'.case) (hd : ω.case = .d) : CompoundData L := by
  have hM : WindowPair L.E L.U L.w ω ω' :=
    ⟨hl, hl', hE, hU, hw, hw', hcc, windowAgree_landing L⟩
  obtain ⟨s, t, hph⟩ := hl.exists_hasPhases
  obtain ⟨s', t', hph'⟩ := hl'.exists_hasPhases
  have hd' : ω'.case = .d := hcc ▸ hd
  obtain ⟨rfl, rfl⟩ := mixed_phases_eq hM hd hph hph'
  have hEc : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose L.connV
  have hUc : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose L.connV'
  have hs : cellSchur L.E = cellSchur L.U :=
    cellSchur_compose_eq L.legal L.connV L.connV' L.schur_eq
  have hk := privRows_card_eq hs hEc hUc hd hph hph' hM
  obtain ⟨P⟩ := MxPack.nonempty hl hd hph
  obtain ⟨P'⟩ := MxPack.nonempty hl' hd' hph'
  have hkt := kTil_eq hM hs hEc hUc hd hph hph' hk P P'
  have idE := P.signed hl hd hph
  have idU := P'.signed hl' hd' hph'
  have hQ : ω.period = L.Q := by
    have := (matched_period hM).1
    show ω.period = (span L.E : ℤ) - L.w
    exact this
  have hQ' : ω'.period = L.Q := by
    have := (matched_period hM).2
    show ω'.period = (span L.E : ℤ) - L.w
    exact this
  refine ⟨P.kTil, ((P.sM * P.sG * P.sZ : ℤ) : Lambda) *
      lamAt ω.period (mxRho ω) (mxColV ω s t),
    ((P'.sM * P'.sG * P'.sZ : ℤ) : Lambda) * lamAt ω'.period (mxRho ω') (mxColV ω' s t),
    -(lamH (mxRho ω) (mxColV ω s t)).det * cellSchur (twoCopy ω),
    P.kTil_ne_zero hl hd hph, ?_, ?_, ?_⟩
  · have := P.kTil_degree hl hd hph
    rwa [hE] at this
  · unfold diagramRaisedTrace
    rw [← hE, ← hQ, ← cellSchur_of_isConnectedSkew hl.1.1]
    exact idE
  · unfold diagramRaisedTrace
    rw [← hU, ← hQ', ← cellSchur_of_isConnectedSkew hl'.1.1, hkt]
    have hc2 : -(lamH (mxRho ω) (mxColV ω s t)).det * cellSchur (twoCopy ω) =
        -(lamH (mxRho ω') (mxColV ω' s t)).det * cellSchur (twoCopy ω') := by
      rw [det_lamH, det_lamH, Hd_eq hM, hpar]
    rw [hc2]
    exact idU

end SkewRibbonRecognition.Comparison
