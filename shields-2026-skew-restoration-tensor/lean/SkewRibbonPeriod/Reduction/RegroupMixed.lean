-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupMixed.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupLegalAnti
import SkewRibbonPeriod.Reduction.NonlineExit
import SkewGluing.MixedFold.Legal
import SkewGluing.Coding.Caps
import SkewGluing.Aligned

/-!
# `lem:regroup` for a mixed mark

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`), the mixed reading: for a legal mixed mark `ω` of period `q` and
a connected outer `V` of span `N_V`, the composite `G = V ∘_ω E` carries the legal mark
`regroupMarkMixed ω V` of displacement `N_V v`, copy `G ∩ (G - N_V v)` and the case of `ω`; its
width is that of `ω`, its period `N_V q`, and `ω ∘ (D₁ ∘_∅ V) = ω_B ∘ D₁`.

In case (d) the southwest-normalized composite satisfies the diagonal data `MixFoldDiag` with
period `N_V q`, row shift `N_V p` and the phases of `ω`: the conditions live on the first and last
windows of `G`, where `shields-2026-skew-gluing.tex#eq:gluing-mixed-profile` reads them off `E`
(`regroupMixed_mixFoldDiag`).  Case (c) follows by rotation.  The copy identity is `reassoc_empty`
(`shields-2026-skew-gluing.tex#lem:gluing-aligned` with the empty lower mark).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The regrouped mark of a mixed mark `ω` through the outer `V`: displacement `N_V v`. -/
def regroupMarkMixed (ω : MarkedInner) (V : Diagram) : MarkedInner where
  E := ω.compose V
  W := (ω.compose V).filter fun x => x + (span V : ℤ) • ω.v ∈ ω.compose V
  v := (span V : ℤ) • ω.v
  case := ω.case

theorem diagLo_normalize {G : Diagram} (hG : IsConnectedSkew G) {k : ℤ} (h0 : 0 ≤ k)
    (h1 : k < span G) :
    diagLo (SkewGluing.normalize G) k = diagLo G (minContent G + k) - (sw G).1 := by
  have hsp := span_eq_of_isConnectedSkew hG
  have hk : minContent G + k ∈ contents G :=
    (isConnectedSkew_iff_diagonal.mp hG).mem_contents_iff.mpr ⟨by omega, by omega⟩
  have := diagLo_translate (-(sw G)) _ hk
  have hc : content (-(sw G)) = -minContent G := by
    have := content_sw hG.2.1
    simp only [content, Prod.fst_neg, Prod.snd_neg] at this ⊢; linarith
  rw [hc, show minContent G + k + -minContent G = k by ring] at this
  unfold SkewGluing.normalize
  rw [this]; simp; ring

theorem diagHi_normalize {G : Diagram} (hG : IsConnectedSkew G) {k : ℤ} (h0 : 0 ≤ k)
    (h1 : k < span G) :
    diagHi (SkewGluing.normalize G) k = diagHi G (minContent G + k) - (sw G).1 := by
  have hsp := span_eq_of_isConnectedSkew hG
  have hk : minContent G + k ∈ contents G :=
    (isConnectedSkew_iff_diagonal.mp hG).mem_contents_iff.mpr ⟨by omega, by omega⟩
  have := diagHi_translate (-(sw G)) _ hk
  have hc : content (-(sw G)) = -minContent G := by
    have := content_sw hG.2.1
    simp only [content, Prod.fst_neg, Prod.snd_neg] at this ⊢; linarith
  rw [hc, show minContent G + k + -minContent G = k by ring] at this
  unfold SkewGluing.normalize
  rw [this]; simp; ring

/-- The heights of a connected outer at its two ends. -/
theorem profile_ends {V : Diagram} (hV : IsConnectedSkew V) :
    profM V (minContent V - 1) = 0 ∧ profM V (minContent V) = 1 ∧
      profM V (maxContent V) = 1 ∧ profM V (maxContent V + 1) = 0 ∧
      profS V (minContent V) = 1 ∧ profS V (maxContent V + 1) = 1 := by
  refine ⟨?_, aligned_profM_first hV, aligned_profM_last hV, ?_, ?_, ?_⟩ <;>
    simp only [profM, profS] <;> split_ifs <;> first | rfl | omega

/-- **The diagonal data of the regrouped mixed mark, case (d).**  The southwest-normalized
composite `V ∘_ω E` satisfies `MixFoldDiag` with period `N_V q`, the width of `ω`, row shift
`N_V p` and the phases of `ω`. -/
theorem regroupMixed_mixFoldDiag {ω : MarkedInner} (h : ω.IsLegalNonempty) (hd : ω.case = .d)
    {V : Diagram} (hV : IsConnectedSkew V) {s t : ℤ} (hph : ω.IsPhases s t) :
    MixFoldDiag (SkewGluing.normalize (ω.compose V)) (span V * ω.period.toNat) ω.width
      ((span V : ℤ) * ω.rowShift) s t := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hlt := h.phases_lt (Or.inr hd) hph
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hG := h.1.isConnectedSkew_compose hV
  have hmM : minContent V ≤ maxContent V := minContent_le (maxContent_mem hV.2.1)
  have hsp := span_eq_of_isConnectedSkew hV
  have hspG := span_compose hV h.1
  have hminG := h.1.minContent_compose hV
  have hQ : ((span V * ω.period.toNat : ℕ) : ℤ) = (span V : ℤ) * ω.period := by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]
  have hwZ : (ω.width : ℤ) = ω.widthZ := rfl
  obtain ⟨pM0, pM1, pMM, pMM1, pSm, pSM1⟩ := profile_ends hV
  have hsingE : height ω.E (minContent ω.E + ω.widthZ) = 1 := by
    have := h.lo_w_eq_hi_w; unfold MarkedInner.lo MarkedInner.hi at this; unfold height; omega
  have hsingQ : height ω.E (minContent ω.E + (ω.period - 1)) = 1 := by
    have := h.lo_pred_period_eq_hi; unfold MarkedInner.lo MarkedInner.hi at this; unfold height
    omega
  obtain ⟨-, cA, cAt, -, -, -⟩ := h.caps_d hV hd hph
  obtain ⟨-, ⟨hdHi0, hhiq, -⟩⟩ := d_caps h hd
  have hn1 : (1 : ℤ) ≤ span V := by omega
  have hnq : ω.period ≤ (span V : ℤ) * ω.period := by nlinarith
  have hspGZ : (span (ω.compose V) : ℤ) = span V * ω.period + ω.widthZ := hspG
  -- the composite on its diagonal classes
  have prof := fun (J a : ℤ) (ha0 : 0 ≤ a) (haq : a < ω.period)
    (hv : ValidClass (minContent V) (maxContent V) ω.widthZ J a) =>
      h.mixed_profile hV hd hph hlt ha0 haq hv
  have vm : ∀ a, ValidClass (minContent V) (maxContent V) ω.widthZ (minContent V) a :=
    fun a => Or.inl ⟨le_refl _, hmM⟩
  have vM : ∀ a, ValidClass (minContent V) (maxContent V) ω.widthZ (maxContent V) a :=
    fun a => Or.inl ⟨hmM, le_refl _⟩
  have vM1 : ∀ a, a < ω.widthZ →
      ValidClass (minContent V) (maxContent V) ω.widthZ (maxContent V + 1) a :=
    fun a ha => Or.inr ⟨rfl, ha⟩
  have eF : ∀ k, minContent (ω.compose V) + k =
      minContent ω.E + (minContent V * ω.period + k) := fun k => by rw [hminG]; ring
  have eL : ∀ a, minContent (ω.compose V) + (a + (span V : ℤ) * ω.period) =
      minContent ω.E + ((maxContent V + 1) * ω.period + a) := fun a => by
    rw [hminG]; linear_combination ω.period * hsp
  have eL' : minContent (ω.compose V) + ((span V : ℤ) * ω.period - 1) =
      minContent ω.E + (maxContent V * ω.period + (ω.period - 1)) := by
    rw [hminG]; linear_combination ω.period * hsp
  have hpL : (maxContent V + 1) * ω.rowShift =
      minContent V * ω.rowShift + (span V : ℤ) * ω.rowShift := by
    linear_combination (-ω.rowShift) * hsp
  have dLo := fun k (h0 : 0 ≤ k) (h1 : k < (span (ω.compose V) : ℤ)) => diagLo_normalize hG h0 h1
  have dHi := fun k (h0 : 0 ≤ k) (h1 : k < (span (ω.compose V) : ℤ)) => diagHi_normalize hG h0 h1
  refine ⟨isConnectedSkew_normalize hG, ?_, ?_, by omega, ?_, ht1, hlt, by omega, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have := content_sw (isConnectedSkew_normalize hG).2.1
    rw [sw_normalize_eq hG] at this
    simpa [content] using this.symm
  · rw [span_normalize, hQ, hspGZ]; rfl
  · have : (ω.width : ℤ) < ((span V * ω.period.toNat : ℕ) : ℤ) := by rw [hQ]; omega
    exact_mod_cast this
  · intro a h0 h1
    have h1' : a < ω.widthZ := h1
    rw [hQ, dHi _ (by omega) (by omega), dHi _ h0 (by omega), eL, eF,
      (prof _ _ h0 (by omega) (vM1 a h1')).1, (prof _ _ h0 (by omega) (vm a)).1]
    linarith
  · intro a h0 h1
    have h1' : a < ω.widthZ := h1
    rw [hQ, dLo _ (by omega) (by omega), dLo _ h0 (by omega), eL, eF]
    have HL := prof _ _ h0 (by omega) (vM1 a h1')
    have HF := prof _ _ h0 (by omega) (vm a)
    unfold height at HL HF
    by_cases hat : a < t
    · have l1 := HL.2.2.1 hat; have f1 := HF.2.2.1 hat
      rw [show maxContent V + 1 - 1 = maxContent V by ring, pMM] at l1
      rw [pM0] at f1
      simp only [hat, ↓reduceIte]; linarith [HL.1, HF.1]
    · by_cases has : a < s
      · have l1 := HL.2.2.2.1 (by omega) has; have f1 := HF.2.2.2.1 (by omega) has
        rw [pSM1] at l1; rw [pSm] at f1
        simp only [hat, has, ↓reduceIte]; linarith [HL.1, HF.1]
      · have l1 := HL.2.2.2.2 (by omega) h1'; have f1 := HF.2.2.2.2 (by omega) h1'
        rw [pMM1] at l1; rw [pM1] at f1
        simp only [hat, has, ↓reduceIte]; linarith [HL.1, HF.1]
  · rw [hwZ, dLo _ (by omega) (by omega), dHi _ (by omega) (by omega), eF]
    have H := (prof (minContent V) ω.widthZ (by omega) hq (vm _)).2.1 le_rfl
    rw [pM1, hsingE] at H
    unfold height at H
    omega
  · have e : (((span V * ω.period.toNat : ℕ) : ℤ) - 1) = (span V : ℤ) * ω.period - 1 := by rw [hQ]
    rw [e, dLo _ (by omega) (by omega), dHi _ (by omega) (by omega), eL']
    have H := (prof (maxContent V) (ω.period - 1) (by omega) (by omega) (vM _)).2.1 (by omega)
    rw [pMM, hsingQ] at H
    unfold height at H
    omega
  · have := cA
    unfold wordA bitA at this
    rw [dLo _ (by omega) (by omega), dLo _ (by omega) (by omega),
      show minContent (ω.compose V) + (s - 1) = minContent (ω.compose V) + s - 1 by ring]
    omega
  · intro _
    rw [hQ, dHi _ (by omega) (by omega), dHi _ (by omega) (by omega), eL']
    have e0 : minContent (ω.compose V) + (span V : ℤ) * ω.period =
        minContent ω.E + ((maxContent V + 1) * ω.period + 0) := by
      rw [hminG]; linear_combination ω.period * hsp
    rw [e0, (prof (maxContent V) (ω.period - 1) (by omega) (by omega) (vM _)).1,
      (prof (maxContent V + 1) 0 le_rfl (by omega) (vM1 0 (by omega))).1]
    unfold MarkedInner.dHi MarkedInner.hi at hdHi0
    unfold MarkedInner.hi at hhiq
    rw [zero_add] at hdHi0
    linarith
  · intro _
    have := cAt
    unfold wordA bitA at this
    rw [hspGZ] at this
    rw [hQ, dLo _ (by omega) (by omega), dLo _ (by omega) (by omega)]
    have e1 : minContent (ω.compose V) + ((span V : ℤ) * ω.period + t - 1) =
        minContent (ω.compose V) + ((span V : ℤ) * ω.period + ω.widthZ - ω.widthZ + t) - 1 := by
      ring
    have e2 : minContent (ω.compose V) + ((span V : ℤ) * ω.period + t) =
        minContent (ω.compose V) + ((span V : ℤ) * ω.period + ω.widthZ - ω.widthZ + t) := by ring
    rw [e1, e2]
    omega

theorem regroupMixed_disp (ω : MarkedInner) (V : Diagram) (hq : 0 ≤ ω.period) :
    (span V : ℤ) • ω.v = ((span V : ℤ) * ω.rowShift,
      (span V : ℤ) * ω.rowShift + ((span V * ω.period.toNat : ℕ) : ℤ)) := by
  have hQ : ((span V * ω.period.toNat : ℕ) : ℤ) = (span V : ℤ) * ω.period := by
    push_cast; rw [Int.toNat_of_nonneg hq]
  rw [hQ]
  unfold MarkedInner.rowShift MarkedInner.period content
  ext
  · simp
  · simp; ring

/-- **`lem:regroup`, legality of the regrouped mark, case (d).** -/
theorem regroupMixed_isLegal_d {ω : MarkedInner} (h : ω.IsLegalNonempty) (hd : ω.case = .d)
    {V : Diagram} (hV : IsConnectedSkew V) :
    (regroupMarkMixed ω V).IsLegal ∧ (regroupMarkMixed ω V).W.Nonempty := by
  obtain ⟨s, t, hph⟩ := h.exists_phases
  obtain ⟨hleg, -⟩ := (regroupMixed_mixFoldDiag h hd hV hph).legal
  have hG := h.1.isConnectedSkew_compose hV
  have hv := regroupMixed_disp ω V h.1.period_pos.le
  have e : regroupMarkMixed ω V = (mixFoldMark (SkewGluing.normalize (ω.compose V))
      (span V * ω.period.toNat) ((span V : ℤ) * ω.rowShift)).translate (sw (ω.compose V)) := by
    refine mi_ext ?_ ?_ ?_ (by simp [regroupMarkMixed, mixFoldMark, MarkedInner.translate, hd])
    · ext x
      change x ∈ ω.compose V ↔ x ∈ SkewGluing.translate _ (SkewGluing.normalize _)
      rw [mem_translate, mem_normalize, sub_add_cancel]
    · ext x
      change x ∈ (ω.compose V).filter _ ↔ x ∈ SkewGluing.translate _
        ((SkewGluing.normalize (ω.compose V)).filter _)
      rw [Finset.mem_filter, mem_translate, Finset.mem_filter, mem_normalize, mem_normalize,
        sub_add_cancel, hv]
      have : x - sw (ω.compose V) + ((span V : ℤ) * ω.rowShift,
          (span V : ℤ) * ω.rowShift + ((span V * ω.period.toNat : ℕ) : ℤ)) +
          sw (ω.compose V) = x + ((span V : ℤ) * ω.rowShift,
          (span V : ℤ) * ω.rowShift + ((span V * ω.period.toNat : ℕ) : ℤ)) := by abel
      rw [this]
    · exact hv
  rw [e]
  refine ⟨isLegal_translate _ hleg.1, ?_⟩
  obtain ⟨x, hx⟩ := hleg.2
  exact ⟨x + sw (ω.compose V), mem_translate.mpr (by simpa using hx)⟩

theorem regroupMarkMixed_rotate {ω : MarkedInner} {V : Diagram} (hV : V.Nonempty) :
    (regroupMarkMixed ω V).rotate = regroupMarkMixed ω.rotate (SkewGluing.rotate V) := by
  have hc := rotate_compose hV ω
  have hsp : span (SkewGluing.rotate V) = span V := span_rotate
  refine mi_ext ?_ ?_ ?_ rfl
  · exact hc.symm
  · ext y
    change y ∈ SkewGluing.rotate (SkewGluing.translate _ ((ω.compose V).filter _)) ↔
      y ∈ (ω.rotate.compose (SkewGluing.rotate V)).filter _
    rw [hc, mem_rotate, mem_translate, Finset.mem_filter, Finset.mem_filter, mem_rotate,
      mem_rotate, hsp]
    change -y - (span V : ℤ) • ω.v ∈ ω.compose V ∧ -y - (span V : ℤ) • ω.v + (span V : ℤ) • ω.v ∈
        ω.compose V ↔ -y ∈ ω.compose V ∧ -(y + (span V : ℤ) • ω.v) ∈ ω.compose V
    rw [sub_add_cancel, neg_add', and_comm]
  · change (span V : ℤ) • ω.v = (span (SkewGluing.rotate V) : ℤ) • ω.v
    rw [hsp]

end SkewRibbonPeriod
