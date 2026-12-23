-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/CrossedAgree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/CrossedAgree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/CrossedAgree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.ZeroPortCrossed

/-!
# Self-rotation from aligned crossed native words

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Signed cap routing" (`app:boundary`,
`ge:crossed-cover`, the aligned alternative: "If the holes align, the full native comparison and
`ge:ordinary-reflection` identify the same full mark").

Let `S` carry a proper legal ordinary or EMPTY chart through `κ` and `T` one through `κ*`, of
equal span.  If the row ports of the two closed row words align under a shift `u` and their
one-filled native words agree under it (the output of `signed_cap_aligned`), then the full marked
inner is self-rotational (`crossed_self_rotation`).  No exact comparison of the whole words is
used, only the agreement of the native residues.

* `crossed_reflection_of_agree`: the residue form, from alignment and agreement.
* `ordinary_reflection_mark`: `ge:ordinary-reflection` as stated in the paper.
* `crossed_agree_a`, `crossed_agree_b`, `crossed_agree_empty`: the three non-mixed cases.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-- **The crossed residue form from aligned agreement.** -/
theorem crossed_reflection_of_agree {f v pS pT u : ℕ} {US UT FS FT : ℕ → ℤ} (hv : v < f)
    (hpT : pT ≤ v) (hal : (pS + u) % f = pT)
    (hag : ShiftAgrees f u (filledNative US pS 1) (filledNative UT pT 1))
    (hFS : ∀ z < f, filledNative US pS 1 z = FS z)
    (hFT : ∀ y < f, filledNative UT pT 1 y = FT ((v + f - y) % f)) :
    ∀ z w, z < f → w < f → (z + w) % f = (pS + v - pT) % f → FS z = FT w := by
  have hf : 0 < f := by omega
  intro z w hz hw hzw
  have hb := hag z hz
  set y := (z + u) % f with hy
  have hyf : y < f := Nat.mod_lt _ hf
  have key : (v + f - y) % f = w := by
    have : NeZero f := ⟨by omega⟩
    rw [← Nat.mod_eq_of_lt hw]
    apply (ZMod.natCast_eq_natCast_iff' _ _ f).1
    have e1 : ((y : ℕ) : ZMod f) = z + u := by rw [hy, ZMod.natCast_mod]; push_cast; ring
    have e2 := (ZMod.natCast_eq_natCast_iff' (pS + u) pT f).2
      (by rw [hal, Nat.mod_eq_of_lt (by omega)])
    have e3 := (ZMod.natCast_eq_natCast_iff' (z + w) (pS + v - pT) f).2 hzw
    push_cast [show y ≤ v + f by omega, show pT ≤ pS + v by omega] at e2 e3 ⊢
    rw [e1, ZMod.natCast_self]
    linear_combination -e3 - e2
  rw [← hFS z hz, ← key, ← hFT y hyf]
  exact hb.symm

/-- **Aligned crossed agreement, case (a).** -/
theorem crossed_agree_a {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω.rotate).IsProperLegal)
    (hW : ω.W.Nonempty) (hca : ω.case = .a) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω.rotate).IsChartOf T) {s t : ℤ}
    (hph0 : ω.IsPhases s t) {u : ℕ}
    (hal : (s.toNat + u) % ω.period.toNat = ω.width - t.toNat)
    (hag : ShiftAgrees ω.period.toNat u (filledNative (closedX S) s.toNat 1)
      (filledNative (closedX T) (ω.width - t.toNat) 1)) :
    ω.rotate.EquivTranslate ω := by
  have hl : ω.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  have hph := hph0
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hmix : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  set f := ω.period.toNat with hf
  set v := ω.width with hv
  have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hvr := hw.v_lt
  have hv1 := hw.v_pos
  have hs0 := hph.1; have ht0 := hph.2.2.1
  set pS := s.toNat with hpS'
  set pT := v - t.toNat with hpT'
  set A : ℕ → ℤ := fun k : ℕ => wordA ω.E k with hA
  set B : ℕ → ℤ := fun k : ℕ => wordB ω.E k with hB
  have hFS : ∀ z < f, filledNative (closedX S) pS 1 z = natB B s.toNat z := by
    intro z hz
    unfold filledNative natB
    by_cases hzp : z = pS
    · simp only [hzp, ↓reduceIte, hpS', show s.toNat ≠ 0 by omega]
    · rw [ite_eq_right hzp]
      rcases Nat.eq_zero_or_pos z with rfl | hz0
      · simp [closedX_zero]
      · rw [closedX_chart_first hχ hW hS hz0 hz]
        simp [show z ≠ 0 by omega, show z ≠ s.toNat by omega, hB]
  have hFT : ∀ y < f, filledNative (closedX T) pT 1 y = natC A ((v + f - y) % f) := by
    intro y hy
    rw [refl_mod hvr hy]
    unfold filledNative natC
    by_cases hyp : y = pT
    · rw [ite_eq_left hyp, ite_eq_left (show y ≤ v by omega), show v - y = t.toNat by omega]
      rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
      · simp [h0]
      · rw [ite_eq_right (by omega)]; exact (hw.capA hpos).symm
    · rw [ite_eq_right hyp]
      rcases Nat.eq_zero_or_pos y with rfl | hy0
      · simp only [closedX_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
          show v ≠ 0 by omega]
        exact hw.A_v.symm
      rw [closedX_rotChart_first hχ' hl hT hy0 hy]
      change A (f + v - y) = _
      rcases lt_trichotomy y v with hyv | hyv | hyv
      · rw [ite_eq_left hyv.le, ite_eq_right (by omega), show f + v - y = f + (v - y) by omega,
          hw.copyA (v - y) (by omega) (by omega), ite_eq_right (by omega), sub_zero]
      · have ht1 : 1 ≤ t.toNat := by
          by_contra h
          exact hyp (by rw [hpT']; omega)
        rw [ite_eq_left hyv.le, show v - y = 0 by omega, show f + v - y = f by omega, hw.A_r,
          ite_eq_left ht1]; simp
      · rw [ite_eq_right (show ¬ y ≤ v by omega), ite_eq_right (show v + f - y ≠ 0 by omega),
          show f + v - y = v + f - y by omega]
  have hrefl := crossed_reflection_of_agree hvr (by omega) hal hag hFS hFT
  have hc0 : pS + v - pT = s.toNat + t.toNat := by omega
  rw [hc0] at hrefl
  have hR : ∀ z w, z < f → w < f → (z + w) % f = (s.toNat + t.toNat) % f →
      natB B s.toNat z = natC A w := hrefl
  exact rotate_equivTranslate_of_reflection hl hca hph hR (ordWords_reflection hw hR)

/-- **Aligned crossed agreement, case (b)**, read through the antitransposed inner. -/
theorem crossed_agree_b {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω.rotate).IsProperLegal)
    (hW : ω.W.Nonempty) (hcb : ω.case = .b) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω.rotate).IsChartOf T) {s t : ℤ}
    (hph0 : ω.IsPhases s t) {u : ℕ}
    (hal : (t.toNat + u) % ω.period.toNat = ω.width - s.toNat)
    (hag : ShiftAgrees ω.period.toNat u (filledNative (closedX S) t.toNat 1)
      (filledNative (closedX T) (ω.width - s.toNat) 1)) :
    ω.rotate.EquivTranslate ω := by
  have hl : ω.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  have hla := anti_isLegalNonempty hl
  have hJ : IsConnectedSkew ω.E := hl.1.1.1
  have hcaA : ω.anti.case = .a := by simp [hcb, AttachCase.anti]
  have hph := hph0
  have hphA := hl.isPhases_anti hph
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hla hcaA hphA
  have hmix : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hcb]
  rw [period_anti, width_anti] at hw
  set f := ω.period.toNat with hf
  set v := ω.width with hv
  have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hvr := hw.v_lt
  have hv1 := hw.v_pos
  have hs0 := hph.1; have ht0 := hph.2.2.1
  set pS := t.toNat with hpS'
  set pT := v - s.toNat with hpT'
  have hN : span ω.E = f + v := span_E_nat hl
  set A : ℕ → ℤ := fun k : ℕ => wordA ω.anti.E k with hA
  set B : ℕ → ℤ := fun k : ℕ => wordB ω.anti.E k with hB
  have eB : ∀ k : ℕ, 1 ≤ k → k < f + v → wordB ω.E k = 1 - A k := by
    intro k hk1 hk2
    change wordB ω.E k = 1 - wordA (antitranspose ω.E) k
    rw [ordFold_wordA_antitranspose hJ (by exact_mod_cast hk1) (by rw [hN]; exact_mod_cast hk2)]
    ring
  have eA : ∀ k : ℕ, 1 ≤ k → k < f + v → wordA ω.E k = 1 - B k := by
    intro k hk1 hk2
    change wordA ω.E k = 1 - wordB (antitranspose ω.E) k
    rw [ordFold_wordB_antitranspose hJ (by exact_mod_cast hk1) (by rw [hN]; exact_mod_cast hk2)]
    ring
  set FS : ℕ → ℤ := fun z => 1 - natC A z + if z = t.toNat then 1 else 0 with hFSd
  set FT : ℕ → ℤ := fun w => 1 - natB B s.toNat w + if w = s.toNat then 1 else 0 with hFTd
  have hFS : ∀ z < f, filledNative (closedX S) pS 1 z = FS z := by
    intro z hz
    simp only [hFSd]
    unfold filledNative natC
    by_cases hzp : z = pS
    · rw [ite_eq_left hzp, ite_eq_left (show z = t.toNat by omega)]
      rcases Nat.eq_zero_or_pos z with h0 | hpos
      · rw [ite_eq_left h0]; ring
      · rw [ite_eq_right (show z ≠ 0 by omega), show z = t.toNat by omega,
          hw.capA (by omega)]; ring
    · rw [ite_eq_right hzp, ite_eq_right (show z ≠ t.toNat by omega), add_zero]
      rcases Nat.eq_zero_or_pos z with h0 | hpos
      · rw [h0, closedX_zero]; simp
      · rw [closedX_chart_first hχ hW hS hpos hz, eB z hpos (by omega),
          ite_eq_right (show z ≠ 0 by omega)]
  have hFT : ∀ y < f, filledNative (closedX T) pT 1 y = FT ((v + f - y) % f) := by
    intro y hy
    simp only [hFTd]
    rw [refl_mod hvr hy]
    unfold filledNative natB
    by_cases hyp : y = pT
    · rw [ite_eq_left hyp, ite_eq_left (show y ≤ v by omega),
        show v - y = s.toNat by omega, ite_eq_right (show s.toNat ≠ 0 by omega),
        ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hyp]
      rcases Nat.eq_zero_or_pos y with h0 | hy0
      · have hsv : s.toNat < v := by
          by_contra h
          exact hyp (by rw [hpT']; omega)
        rw [h0, closedX_zero, ite_eq_left (Nat.zero_le v), Nat.sub_zero,
          ite_eq_right (show v ≠ 0 by omega), ite_eq_right (show v ≠ s.toNat by omega),
          ite_eq_right (show v ≠ s.toNat by omega), hw.B_v, ite_eq_left hsv]
        ring
      rw [closedX_rotChart_first hχ' hl hT hy0 hy, eA _ (by omega) (by omega)]
      rcases lt_trichotomy y v with hyv | hyv | hyv
      · have hbs : v - y ≠ s.toNat := fun h => hyp (by rw [hpT']; omega)
        rw [ite_eq_left hyv.le, ite_eq_right (show v - y ≠ 0 by omega), ite_eq_right hbs,
          ite_eq_right hbs, show f + v - y = f + (v - y) by omega]
        change 1 - B (f + (v - y)) = _
        rw [hw.copyB (v - y) (by omega) (by omega), ite_eq_right hbs]
        ring
      · rw [ite_eq_left hyv.le, show v - y = 0 by omega, ite_eq_left rfl,
          ite_eq_right (show (0 : ℕ) ≠ s.toNat by omega), show f + v - y = f by omega]
        rw [hw.B_r]; ring
      · rw [ite_eq_right (show ¬ y ≤ v by omega), ite_eq_right (show v + f - y ≠ 0 by omega),
          ite_eq_right (show v + f - y ≠ s.toNat by omega),
          ite_eq_right (show v + f - y ≠ s.toNat by omega), show f + v - y = v + f - y by omega]
        ring
  have hrefl := crossed_reflection_of_agree hvr (by omega) hal hag hFS hFT
  have hc0 : pS + v - pT = s.toNat + t.toNat := by omega
  rw [hc0] at hrefl
  have hR : ∀ z w, z < f → w < f → (z + w) % f = (s.toNat + t.toNat) % f →
      natB B s.toNat z = natC A w := by
    intro z w hz hw' hzw
    have e := hrefl w z hw' hz (by rw [Nat.add_comm]; exact hzw)
    have hiff : w = t.toNat ↔ z = s.toNat := by
      constructor
      · intro h; subst h
        have h2 := Nat.ModEq.add_right_cancel' _ (hzw : z + _ ≡ s.toNat + _ [MOD f])
        unfold Nat.ModEq at h2
        rwa [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt (by omega)] at h2
      · intro h; subst h
        have h2 := Nat.ModEq.add_left_cancel' _ (hzw : _ + w ≡ _ + t.toNat [MOD f])
        unfold Nat.ModEq at h2
        rwa [Nat.mod_eq_of_lt hw', Nat.mod_eq_of_lt (by omega)] at h2
    simp only [hFSd, hFTd] at e
    by_cases h1 : w = t.toNat
    · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1)] at e; linarith
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.2 h))] at e; linarith
  have hRA : ∀ z w, z < ω.anti.period.toNat → w < ω.anti.period.toNat →
      (z + w) % ω.anti.period.toNat = (s.toNat + t.toNat) % ω.anti.period.toNat →
      natB (fun k : ℕ => wordB ω.anti.E k) s.toNat z =
        natC (fun k : ℕ => wordA ω.anti.E k) w := by
    rw [period_anti]; exact hR
  have hc := ordWords_reflection hw hR
  refine rotate_equivTranslate_of_anti hl hmix ?_
  exact rotate_equivTranslate_of_reflection hla hcaA hphA hRA (by rw [width_anti]; exact hc)

/-- **Aligned crossed agreement, the EMPTY mark.** -/
theorem crossed_agree_empty {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω.rotate).IsProperLegal)
    (hW : ω.W = ∅) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω.rotate).IsChartOf T) {u : ℕ}
    (hal : u % ω.period.toNat = 0)
    (hag : ShiftAgrees ω.period.toNat u (filledNative (closedX S) 0 1)
      (filledNative (closedX T) 0 1)) :
    ω.rotate.EquivTranslate ω := by
  have hω : ω.IsLegal := hχ.2.2.2
  have he : ω.IsLegalEmpty := ⟨hω, hW⟩
  have heR : ω.rotate.IsLegalEmpty := ⟨isLegal_rotate hω, rotate_W_empty hW⟩
  have hca := he.case_a
  have hJ : IsConnectedSkew ω.E := hω.1.1
  set f := ω.period.toNat with hfdef
  have hf : 0 < f := by have := hω.period_pos; omega
  have hspE : span ω.E = f := by
    have := he.span_eq; have := period_toNat hω; omega
  have hXS : ∀ z, 1 ≤ z → z < f → closedX S z = wordB ω.E z :=
    fun z h1 h2 => closedX_chart_first_empty hχ hW hS h1 h2
  have hXT : ∀ y, 1 ≤ y → y < f → closedX T y = wordA ω.E ((f - y : ℕ) : ℤ) := by
    intro y h1 h2
    rw [closedX_chart_first_empty hχ' heR.2 hT h1 h2, MarkedInner.rotate_E, wordB_rotate hJ, hspE]
    congr 1; push_cast [h2.le]; ring
  have hrefl : ∀ z, 1 ≤ z → z < f → wordA ω.E ((f - z : ℕ) : ℤ) = wordB ω.E z := by
    intro z hz1 hz
    have hb := hag z hz
    have hzu : (z + u) % f = z := by
      rw [Nat.add_mod, hal, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hz]
    rw [hzu] at hb
    unfold filledNative at hb
    simp only [show z ≠ 0 by omega, ↓reduceIte] at hb
    rw [← hXT z hz1 hz, ← hXS z hz1 hz, hb]
  have hrc := isConnectedSkew_rotate hJ
  obtain ⟨t', ht'⟩ := eq_translate_of_bits hJ hrc span_rotate.symm
    (fun k hk1 hk => by
      change wordA ω.E k = wordA (SkewGluing.rotate ω.E) k
      rw [hspE] at hk
      rw [wordA_rotate hJ, hspE]
      have := hrefl (f - k) (by omega) (by omega)
      rw [show f - (f - k) = k by omega] at this
      rw [this]; congr 1; push_cast [hk.le]; ring)
    (fun k hk1 hk => by
      change wordB ω.E k = wordB (SkewGluing.rotate ω.E) k
      rw [hspE] at hk
      rw [wordB_rotate hJ, hspE, ← hrefl k hk1 hk]
      congr 1; push_cast [hk.le]; ring)
  exact rotate_equivTranslate_of_diagram hω (Or.inl hca) ht'

/-- **`ge:ordinary-reflection`.**  On a legal type-(a) mark with phases `(s, t)`, if the native row
and column words satisfy `B(z) = C(w)` whenever `z + w ≡ s + t (mod r)`, then `s + t = v` and the
full marked inner is self-rotational. -/
theorem ordinary_reflection_mark {ω : MarkedInner} (hl : ω.IsLegalNonempty) (hca : ω.case = .a)
    {s t : ℤ} (hph : ω.IsPhases s t)
    (hR : ∀ z w, z < ω.period.toNat → w < ω.period.toNat →
      (z + w) % ω.period.toNat = (s.toNat + t.toNat) % ω.period.toNat →
      natB (fun k : ℕ => wordB ω.E k) s.toNat z = natC (fun k : ℕ => wordA ω.E k) w) :
    s.toNat + t.toNat = ω.width ∧ ω.rotate.EquivTranslate ω := by
  have h := ordWords_reflection (SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph) hR
  exact ⟨h, rotate_equivTranslate_of_reflection hl hca hph hR h⟩

end SkewRibbonRecognition
