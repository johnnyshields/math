/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CalibrationNoFree.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.StartCutChart
import SkewRestorationClock.Grid.CalibrationExport
import SkewRestorationClock.Grid.CalibrationBounds
import SkewRestorationClock.Grid.CalibrationMarks
import SkewRestorationClock.Grid.ChartMark

/-!
# `lem:calibration` with no hypothesis on the free heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`).  The proof uses a cut of the mate's proper board only at the first boundary
`(m / p + 1) p` after a least defect `m`, where `m` lies in no large interval of either reading.  The
head `m / p + 1` is then contained in no forward interval and strictly covered by no turned interval, so
`start_cut_of_chart` gives the cut from the paired sum and the head start of the source: the cuts of
the free heads of `lem:cell-blocks` are not needed.

* `mate_cut_after'`, `lem_calibration_final_nofree`, `lem_calibration_of_composites_marks_nofree`,
  `lem_calibration_of_chart_source_marks_nofree`: the earlier forms with `hfree` replaced by `hstart`;
* `lem_calibration_extension_chart_source_nofree`: `lem:calibration` and `lem:extension` for a chart
  source and any Schur mate, for the inputs `hIH`, `hlarge` and the legal mark of `K`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  PowerSeries MvPolynomial

/-- **The cut at the first head boundary after `m`**, when the head is not covered in the forward read
and not strictly covered in the turned read. -/
theorem mate_cut_after' {m' : ℕ} {LH : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField}
    {p w M : ℕ} {large large' : ℕ → ℕ → Prop}
    (hcutH : ∀ a l, large a l → IsCut LH (a * p) ∧ IsCut LH (a * p + (l * p + w + 1)))
    (hstart : ∀ i ≤ M, ¬ (∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) →
      ¬ (∃ a l, large' a l ∧ a < i ∧ i ≤ a + l) → IsCut LH (i * p))
    (hp : 0 < p) {m : ℕ} (hi0 : m / p + 1 ≤ M)
    (hnot : ∀ a l, large a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w))
    (hnot' : ∀ a l, large' a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) :
    IsCut LH ((m / p + 1) * p) := by
  have h3 : m < (m / p + 1) * p := by
    have := Nat.div_add_mod m p
    have := Nat.mod_lt m hp
    rw [Nat.add_mul, one_mul]
    nlinarith
  by_cases hcov : ∃ a l, large a l ∧ a ≤ m / p + 1 ∧ m / p + 1 ≤ a + l
  · obtain ⟨a, l, hl, h1, h2⟩ := hcov
    by_cases ha : a = m / p + 1
    · rw [← ha]; exact (hcutH a l hl).1
    · exfalso
      refine hnot a l hl ⟨?_, ?_⟩
      · have : a ≤ m / p := by omega
        exact le_trans (Nat.mul_le_mul_right p this) (Nat.div_mul_le_self m p)
      · have h4 : (m / p + 1) * p ≤ (a + l) * p := Nat.mul_le_mul_right p h2
        omega
  · refine hstart (m / p + 1) hi0 hcov ?_
    rintro ⟨a, l, hl, h1, h2⟩
    refine hnot' a l hl ⟨?_, ?_⟩
    · have : a ≤ m / p := by omega
      exact le_trans (Nat.mul_le_mul_right p this) (Nat.div_mul_le_self m p)
    · have h4 : (m / p + 1) * p ≤ (a + l) * p := Nat.mul_le_mul_right p h2
      omega

/-- **`lem:calibration`, assembled, with the cut after a defect from the heads that no interval
strictly covers in the turned reading.**  `hfree` of `lem_calibration_final''` is replaced by
`hstart`: the cut at `i p` of a head that no forward interval contains and no turned interval strictly
covers. -/
theorem lem_calibration_final_nofree {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det) {p w t : ℕ} (hp : p ≠ 0)
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a) {Rp Rm : PowerSeries LambdaField}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hts : t * p ≤ s) (hspan : s ≤ Prof.span P₂) (hmax : ∃ a, a * p = O₂.a 1 ∧ largeP a t)
    {M : ℕ} (hMt : t ≤ M)
    (hcutH : ∀ a l, largeP a l → IsCut (Prof.properPaddedInverse P₂) (a * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (a * p + (l * p + w + 1)))
    (hstart : ∀ i ≤ M, ¬ (∃ a l, largeP a l ∧ a ≤ i ∧ i ≤ a + l) →
      ¬ (∃ a l, largeM a l ∧ a < i ∧ i ≤ a + l) →
      IsCut (Prof.properPaddedInverse P₂) (i * p))
    (hdata : ∀ m, m < t * p → (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
      BorderData O₁ O₂ s.toPNat' p m Rp) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm := by
  obtain ⟨c, r, hfe, hc, hcS, hrS⟩ := prime_form_of_profileOcc O₂ hs hd
  have hcoe : ((s.toPNat' : ℕ+) : ℕ) = s := PNat.toPNat'_coe hs
  have hp0' : 0 < p := Nat.pos_of_ne_zero hp
  refine lem_calibration hposP hposM hp0 hm0 hprod hextp hextm
    (defectExcluded_of_border_gen hp ?_)
  intro m hmt hmd hgp hgm hnp hnm hopp hlp hlm
  have hms : m < s := lt_of_lt_of_le hmt hts
  have hma : m < O₂.a 1 := by
    obtain ⟨a, ha, hl⟩ := hmax
    by_contra h
    push_neg at h
    refine hlp a t hl ⟨by rw [ha]; exact h, ?_⟩
    nlinarith [Nat.zero_le w, Nat.zero_le (a * p)]
  have hi0 : m / p + 1 ≤ M := by
    have : m / p < t := (Nat.div_lt_iff_lt_mul hp0').2 hmt
    omega
  have hcut := mate_cut_after' hcutH hstart hp0' hi0 hlp hlm
  have hq : (m / p + 1) * p ≤ t * p := Nat.mul_le_mul_right p (by
    have : m / p < t := (Nat.div_lt_iff_lt_mul hp0').2 hmt
    omega)
  have hmq : m < (m / p + 1) * p := by
    have := Nat.div_add_mod m p
    have := Nat.mod_lt m hp0'
    rw [Nat.add_mul, one_mul]
    nlinarith
  have hin : BorderInput O₁ O₂ s.toPNat' p m Rp :=
    borderInput_of_low' hf O₁ O₂ hs hd (occ_of_profile O₂ 0 O₂.r_pos) hms.le hfe hc hcS hrS
      (borderInputLow_of_data O₁ O₂ (hdata m hmt hlp) hmq (by omega) (bal_of_isCut_profile P₂ hcut)
        (by omega) (by rw [hcoe]; omega))
  obtain ⟨UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hD, hfree'⟩ :=
    normalBorderData_of_inputs hf hfs hs hd O₁ O₂ hM hMne hP (occ_of_profile O₁)
      (occ_of_profile O₂) hms hma hin
  exact ⟨s.toPNat', f, c, r, UH, UY, UL, UR, UT, ΓE, ΓK, g₁, g₂, hf, hfe, hc, hcS, hrS, hfree', hD⟩


variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **`lem:calibration` for a source over `ωE` and a mate and trial over `ωK`.** -/
theorem lem_calibration_of_composites_marks_nofree {t : ℕ} (S : Setting p w s f P₁ P₂)
    {ωK ωE : MarkedInner} (hωK : ωK.IsLegal) (hωE : ωE.IsLegal) (hperK : ωK.period = p)
    (hperE : ωE.period = p) (hf2 : 2 ≤ p) {R T AF : Diagram} {N MT MF : ℕ}
    {vF : ℤ × ℤ} (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hAF : IsConnectedSkew AF)
    (hspR : span R = N) (hspT : span T = MT) (hspF : span AF = MF)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hTN : MT < N) (hFN : MF < N)
    (hnT : t * p ≤ MT * p) (hnF : t * p ≤ MF * p)
    (hcellsF : P₁.cells = translate vF (ωE.compose AF))
    (hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ωE.compose D))
    (hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (ωK.compose D))
    {kY : ℕ} (hkY : kY < S.O₂.r)
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a)
    (hextp : ExtendsThrough p w largeP (ratioP P₂ (ωK.compose T)))
    (hextm : ExtendsThrough p w largeM (ratioM P₂ (ωK.compose T)))
    (hts : t * p ≤ s) (hspan : s ≤ Prof.span P₂) (hmax : ∃ a, a * p = S.O₂.a 1 ∧ largeP a t)
    {M : ℕ} (hMt : t ≤ M)
    (hcutH : ∀ a l, largeP a l → IsCut (Prof.properPaddedInverse P₂) (a * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (a * p + (l * p + w + 1)))
    (hstart : ∀ i ≤ M, ¬ (∃ a l, largeP a l ∧ a ≤ i ∧ i ≤ a + l) →
      ¬ (∃ a l, largeM a l ∧ a < i ∧ i ≤ a + l) →
      IsCut (Prof.properPaddedInverse P₂) (i * p))
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU (ωK.compose T)) =
      coeff k (diagU (ωK.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
      LowCoeffs s.toPNat' m (diagU (ωK.compose R) * gridExpand p lT)) :
    GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose T)) ∧
      GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose T)) := by
  have hp0 : p ≠ 0 := by omega
  have hRCK := hωK.isConnectedSkew_compose hR
  have hRCE := hωE.isConnectedSkew_compose hR
  have hk0 : 0 < S.O₂.r := S.O₂.r_pos
  obtain ⟨DY, uY, MY, hDY, hsY, hMYN, hnY, huY⟩ := hocc₂ kY hkY
  obtain ⟨DZ, uZ, MZ, hDZ, hsZ, hMZN, hnZ, huZ⟩ := hocc₁ 0 S.O₁.r_pos
  have hcpY : cellProfile (ωK.compose DY) = ⟨_, compProfile (S.O₂.flags.comp kY hkY)⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm huY)
  have hcpZ : cellProfile (ωE.compose DZ) = ⟨_, compProfile (S.O₁.flags.comp 0 S.O₁.r_pos)⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm huZ)
  have hsm : Prof.span (cellProfile (ωK.compose DY)).2 = s := by
    have := congrArg (fun c : (n : ℕ) × Profile n => Prof.span c.2) hcpY
    exact this.trans (S.span_comp₂ hkY)
  have hss : Prof.span (cellProfile (ωE.compose DZ)).2 = s := by
    have := congrArg (fun c : (n : ℕ) × Profile n => Prof.span c.2) hcpZ
    exact this.trans (S.span_comp₁ S.O₁.r_pos)
  have hts' : t * p ≤ s + 1 := by omega
  have h1 : ∃ ε : ℤˣ, (cellProfile (ωE.compose DZ)).2.schur = ((ε : ℤ) : Lambda) * f := by
    obtain ⟨ε, he⟩ := compProfile_schur_occ S.O₁ S.O₁.r_pos
    exact ⟨ε, (congrArg (fun c : (n : ℕ) × Profile n => c.2.schur) hcpZ).trans he⟩
  have h2 : ∃ ε : ℤˣ, (cellProfile (ωK.compose DY)).2.schur = ((ε : ℤ) : Lambda) * f := by
    obtain ⟨ε, he⟩ := compProfile_schur_occ S.O₂ hkY
    exact ⟨ε, (congrArg (fun c : (n : ℕ) × Profile n => c.2.schur) hcpY).trans he⟩
  obtain ⟨lY, lY', -, hlY, hlY', sY, sY', -⟩ :=
    lem_strip hωK hperK hf2 hDY hR hsY hspR hMYN hRrow
  obtain ⟨lZ, lZ', -, hlZ, hlZ', sZ, sZ', -⟩ :=
    lem_strip hωE hperE hf2 hDZ hR hsZ hspR hMZN hRrow
  have hG : AgreeBelow (t * p) (pairedG (ωK.compose DY)) (pairedG (ωE.compose DZ)) :=
    agreeBelow_pairedG_of_schur (f := f) (hsm.trans hss.symm) (by rw [hss]; exact S.hs) h1 h2
      (by omega)
  have hratio : GriddedBelow p (t * p)
      (pairedG (ωE.compose R) * (pairedG (ωK.compose R))⁻¹) :=
    gammaRatio_gridded hp0 hRCE hRCK hlY hlY' hlZ hlZ' (fun k hk => sY k (by omega))
      (fun k hk => sY' k (by omega)) (fun k hk => sZ k (by omega))
      (fun k hk => sZ' k (by omega)) hG
  have hprod : GriddedBelow p (t * p) (ratioP P₂ (ωK.compose T) * ratioM P₂ (ωK.compose T)) := by
    have := strict_product_of_composites (f := f) hf2 (P₁ := P₁) (P₂ := P₂) (n := t * p) S.hM
      (by omega) hωK hωE hperK hperE hR hR hAF hT hDY hDZ hspR hspR hspF hspT hsY hsZ hFN hTN
      hMYN hMZN hRrow hRrow hnF hnT hnY hnZ
      (cellProfile_of_eq_translate (eq_translate_symm hcellsF))
      (hsm.trans hss.symm) (by rw [hss]; exact S.hs) h1 h2 (by omega)
    exact this
  obtain ⟨D₀, u₀, M₀, hD₀, hs₀, hM₀N, hn₀, hu₀⟩ := hocc₂ 0 hk0
  obtain ⟨l', hl', hchild⟩ := childTurned_of_composite S hωK hperK hf2 hk0 hD₀ hR hs₀ hspR hRrow
    hM₀N hn₀ hu₀
  have hends := (stripEndsBelow_of_composite S hωE hperE hf2 hAF hR hspF hspR hRrow hFN hnF
    hcellsF hocc₁).2
  refine lem_calibration_final_nofree S.hf S.hfs S.hs S.hd S.O₁ S.O₂ S.hM S.hMne S.hP hp0 hposP hposM
    (ratio_p_const P₂) (ratio_m_const P₂ _) hprod hextp hextm hts hspan hmax hMt hcutH hstart
    (fun m hm hnot => ?_)
  exact borderData_of_strips S.O₁ S.O₂ hp0 (n := t * p) (by omega) hRCK hRCE rfl hlT hl' sT
    (hlowT m hm hnot) hchild hends (hratio.mono (by omega))


/-- **`lem:calibration` for a chart source over `ωE` and the trial over `ωK`, with the layout
derived from the positive components of the mate.**  The mate is not assumed to be a composite.
The layout inputs are `hextp`, `hextm` (`ExtendsThrough` over the large positive components), the
start cuts `hstart` of the heads that no interval covers, and `hlowT`. -/
theorem lem_calibration_of_chart_source_marks_nofree {t : ℕ} (S : Setting p w s f P₁ P₂)
    (hps : p ≤ s) (hwp : w < p) (hst : s = t * p + w)
    (h1 : OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell 1))
    {ωK ωE : MarkedInner} (hωK : ωK.IsLegal) (hωE : ωE.IsLegal) (hperK : ωK.period = p)
    (hperE : ωE.period = p) (hf2 : 2 ≤ p) {R T AF : Diagram} {N MT MF : ℕ}
    {vF : ℤ × ℤ} (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hAF : IsConnectedSkew AF)
    (hspR : span R = N) (hspT : span T = MT) (hspF : span AF = MF)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hTN : MT < N) (hFN : MF < N)
    (hnT : t * p ≤ MT * p) (hnF : t * p ≤ MF * p)
    (hcellsF : P₁.cells = translate vF (ωE.compose AF))
    (hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ωE.compose D))
    (hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (ωK.compose D))
    {kY : ℕ} (hkY : kY < S.O₂.r)
    (hextp : ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose T)))
    (hextm : ExtendsThrough p w (LargeComp P₂.rotate p w) (ratioM P₂ (ωK.compose T)))
    {M : ℕ} (hM : Prof.span P₂ = M * p + w)
    (hstart : ∀ i ≤ M, ¬ (∃ a l, LargeComp P₂ p w a l ∧ a ≤ i ∧ i ≤ a + l) →
      ¬ (∃ a l, LargeComp P₂.rotate p w a l ∧ a < i ∧ i ≤ a + l) →
      IsCut (Prof.properPaddedInverse P₂) (i * p))
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU (ωK.compose T)) =
      coeff k (diagU (ωK.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → (∀ a l, LargeComp P₂ p w a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
      LowCoeffs s.toPNat' m (diagU (ωK.compose R) * gridExpand p lT)) :
    GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose T)) ∧
      GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose T)) := by
  have hp0 : 0 < p := by omega
  obtain ⟨a₁, ha₁, hl₁⟩ := hmax_of_clause S hps hwp hst h1
  have hts : t * p ≤ s := by omega
  have hspan := s_le_span S
  have hMt : t ≤ M := by
    have : t * p ≤ M * p := by omega
    exact Nat.le_of_mul_le_mul_right this hp0
  exact lem_calibration_of_composites_marks_nofree S hωK hωE hperK hperE hf2 hR hT hAF hspR hspT hspF
    hRrow hTN hFN hnT hnF hcellsF hocc₁ hocc₂ hkY (largeP := LargeComp P₂ p w)
    (largeM := LargeComp P₂.rotate p w) (fun a l h => h.pos) (fun a l h => h.pos) hextp hextm
    hts hspan ⟨a₁, ha₁, hl₁⟩ hMt (hcutH_of_largeComp P₂ p w)
    hstart hlT sT hlowT


/-- **`lem:calibration` and `lem:extension` for one trial, with no hypothesis on the free heads.**
The start cuts of the heads that no large interval covers come from the paired sum
(`start_cut_of_chart`).  The inputs are `hIH`, `hlarge`, the legal mark `ωK`. -/
theorem lem_calibration_extension_chart_source_nofree {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    :
    ∃ t : ℕ, 1 ≤ t ∧ (∃ a, LargeComp P₂ p w a t) ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
        GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        ExtendsThrough p w (LargeComp P₂.rotate p w)
          (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  classical
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hD' : IsConnectedSkew χ.D := hχ.1
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + w := by
    have h := Prof.span_cells (P := P₁)
    exact h.symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  have hwK : ωK.width = w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hKspan, hperK] at hspE
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  have hωKp : ωK.period = (p : ℤ) := hperK
  obtain ⟨u, hu⟩ := hch
  have hcellsF : P₁.cells = translate u (χ.ω.compose χ.D) := hu
  have hxi : P₁.xi 0 = P₂.xi 0 := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega
  have hP := Cell.properDet_eq_of_schur_eq hS hxi
  obtain ⟨hgrid, hcharts⟩ := chart_source_children hS hχ ⟨u, hu⟩ hper hwid hspD hIH hωK hperK
    hKspan hKwin
  -- a large positive component of greatest span
  obtain ⟨A₀, B₀, h00, hl0⟩ := hlarge
  let Q : ℕ → Prop := fun n => ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A ∧
    B - A = n
  have hbound : ∀ n, Q n → n ≤ Prof.span P₂ := by
    rintro n ⟨A, B, hc, -, rfl⟩
    have := rows_lt_span P₂ (posComp_b hc).1
    omega
  have hQ0 : Q (Nat.findGreatest Q (Prof.span P₂)) :=
    Nat.findGreatest_spec (P := Q) (hbound _ ⟨A₀, B₀, h00, hl0, rfl⟩) ⟨A₀, B₀, h00, hl0, rfl⟩
  have hQmax : ∀ n, Q n → n ≤ Nat.findGreatest Q (Prof.span P₂) :=
    fun n hn => Nat.le_findGreatest (hbound n hn) hn
  obtain ⟨A, B, h0, hl, hn⟩ := hQ0
  obtain ⟨S, ⟨i0, hi0, hAi0⟩, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl hwp
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    omega
  have hsle : B - A ≤ Prof.span P₂ := s_le_span S
  have htM : t * p ≤ M * p := by omega
  have htM' : t ≤ M := Nat.le_of_mul_le_mul_right htM hp0
  have h1 : OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell 1) :=
    S.opensOnGridClosesAtPhase S.matchingC (by omega) 1 S.O₂.r_pos
  have hwin : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
    windows_of_chart S hχ ⟨u, hu⟩ hper hwid hp2 hM2 hwp hl hspF
      ht1 (by rw [hwid]; exact hst)
  -- the maximum
  have hmaxl : ∀ a l, LargeComp P₂ p w a l → l ≤ t := by
    rintro a l ⟨A', B', hc', hl', hA', hB'⟩
    have := hQmax (B' - A') ⟨A', B', hc', hl', rfl⟩
    have h2 : B' - A' = l * p + w := by rw [hB', hA']; ring_nf; omega
    have : l * p ≤ t * p := by omega
    exact Nat.le_of_mul_le_mul_right this hp0
  have hmaxA : ∃ a, LargeComp P₂ p w a t := by
    obtain ⟨a, l', hA, hB⟩ := hgrid A B h0 hl
    refine ⟨a, A, B, h0, hl, hA, ?_⟩
    have h2 : (a + l') * p = a * p + l' * p := by ring
    have : l' * p = t * p := by omega
    have := Nat.eq_of_mul_eq_mul_right hp0 this
    rw [hB, this]
  -- the components as composites over the mark of `K`
  have hocc₂ := hocc_of_windows S hωK hperK hwp hKspan hKwin hwin (hIH A B h0 hl S)
    (t := t) (N := M + 1) ht1 hst (by omega)
  have hkids := hkids_of_charts (P₂ := P₂) (w := w) hωK hperK hcharts
  obtain ⟨r', a, Dk, hlay, hchd, hchildren⟩ :=
    exists_trial_layout P₂ (ω := ωK) hp0 (by omega) hspP₂ hkids
  have hTc := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  have hspP₂K : Prof.span P₂ = M * p + ωK.width := by rw [hwK]; exact hspP₂
  obtain ⟨hextp, hextm⟩ := lem_extension_of_layout (P₂ := P₂) hωK hωKp hp2 hR hlay hspR
    (by omega) hRrow hspP₂K hchd (by rw [hwK]; exact hchildren)
  rw [hwK] at hextp hextm
  have hstart : ∀ i ≤ M, ¬ (∃ a l, LargeComp P₂ p w a l ∧ a ≤ i ∧ i ≤ a + l) →
      ¬ (∃ a l, LargeComp P₂.rotate p w a l ∧ a < i ∧ i ≤ a + l) →
      IsCut (Prof.properPaddedInverse P₂) (i * p) := fun i hi h1 h2 =>
    start_cut_of_chart hS hχ ⟨u, hu⟩ hper hwid hspD hgrid hi
      (fun ⟨a', l', hl', x, y⟩ => h1 ⟨a', l', hl', by omega, y⟩) h2
  obtain ⟨lT, hlT, sT, hlow⟩ := lem_strip_trial_low (P₂ := P₂) (t := t) hωK hωKp hp2 hwK hlay
    hchd hR hspR (by omega) hRrow htM'
  -- the source as a composite over `ωE`
  obtain ⟨s', t', hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s' to ℕ using hs0
  lift t' to ℕ using ht0
  have hLH : LargeHeights (χ.ω.compose χ.D) p χ.ω.width (Prof.span P₁) := by
    have hh := largeHeights_compose hω hωp hp2 hph hD'
    have hs2 : span (χ.ω.compose χ.D) = Prof.span P₁ := by
      rw [span_compose_nat hω hωp hD', hspD, hwid, hspP₁]
    rwa [hs2] at hh
  have hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < M + 1 ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (χ.ω.compose D) := by
    intro k hk
    obtain ⟨D, hD, hsD, u', hu'⟩ := exists_composite_occ P₁ S.O₁ hω hωp hp2 hD' hcellsF hLH
      (t := t) ht1 (by rw [hwid]; exact hst) hk
    exact ⟨D, u', t, hD, hsD, by omega, le_rfl, hu'⟩
  refine ⟨t, ht1, hmaxA, hmaxl, r', a, Dk, hlay, ?_⟩
  have hc := lem_calibration_of_chart_source_marks_nofree (t := t) S hl hwp hst h1 hωK hω hωKp hωp hp2 hR hTc
    hD' hspR hTs hspD hRrow (by omega) (by omega) htM htM hcellsF hocc₁ hocc₂ S.O₂.r_pos hextp hextm
    hspP₂ hstart hlT (fun k hk => sT k (by omega))
    (fun m hm hnot => by rw [hst]; exact hlow m hm hnot)
  exact ⟨hc.1, hc.2, hextp, hextm⟩

/-- **`lem:calibration` and `lem:extension` for a chart source and any Schur mate with a noncell large
component, with `hIH` as the only hypothesis on the layout.**  The legal mark of `K` is the mark of the
chart of a noncell component (`exists_mark_of_noncell`). -/
theorem lem_calibration_extension_chart_source_noncell {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hnc : ∃ a l, LargeComp P₂ p w a l ∧ 2 ≤ l) :
    ∃ (ωK : MarkedInner) (t : ℕ), ωK.IsLegal ∧ ωK.period = p ∧ 1 ≤ t ∧
      (∃ a, LargeComp P₂ p w a t) ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
        GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        ExtendsThrough p w (LargeComp P₂.rotate p w)
          (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  obtain ⟨ωK, hωK, hperK, hKspan, hKwin⟩ :=
    exists_mark_of_noncell hS hχ hch hper hwid hspD hIH hnc
  obtain ⟨-, -, ⟨A', B', h0', hl', -, -⟩, -⟩ := hnc
  obtain ⟨t, rest⟩ := lem_calibration_extension_chart_source_nofree hS hχ hch hper hwid hspD
    ⟨A', B', h0', hl'⟩ hIH hωK hperK hKspan hKwin
  exact ⟨ωK, t, hωK, hperK, rest⟩

end SkewRestorationClock.Grid
