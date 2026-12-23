/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadColsAbs.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.SpanHeadDich
import SkewRestorationClock.Operators.WindowRegular

/-!
# `lem:span-head`, column inclusion for abstract boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "a spanning member on the mate has support contained in its initial
support pair".

`span_head_cols_abs` is the column part of `lem_span_head_main_src_dich` for two abstract boards
`LF`, `LH` (padded inverses omitting column `0` and the last row, with the same common `𝒦`-sum, cut
at both ends of the windows `0` and `a`), with no chart and no hypothesis on the other reading of
the mate.  The plus head at the window `a` is `fullPaddedInverse P`.  The corner of the minus head
of the window is `0` or the minus head is `fullPaddedInverse P'` (`window_corner_dichotomy`), so the
other reading is regular at the pole when its corner is `0` (`paddedInv_regular_of_corner_zero`),
or has another color (`fullPadded_regular_foreign`), or the same one (two occurrences,
`two_reading_poles`).  The source residue is derived from the inclusions `hsrcIncl` of the source
selections at the window and at its reflection in both readings (`source_residue_of_corner`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **A window block with nonzero corner is the full padded inverse of a profile**, with the window
selection of that profile. -/
theorem window_profile_of_corner {m a w : ℕ} (hw0 : 0 < w) (hw : a + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hc1 : IsCut L a)
    (hc2 : IsCut L (a + (w + 1))) (hcor : blk L a a (w + 1) 0 (Fin.last w) ≠ 0) :
    ∃ (n : ℕ) (P : Profile n) (hs : Prof.span P = w),
      blk L a a (w + 1) = hs ▸ Prof.fullPaddedInverse P ∧
      (Finset.univ.filter fun j => winEmb a w hw j ∈ C) = insert 0 (Prof.selC P w) ∧
      (Finset.univ.filter fun j => winEmb a w hw j ∈ I) =
        insert (Fin.last w) (Prof.selI P w) := by
  rcases window_corner_dichotomy hw0 (isPaddedInverse_blk hL hw hc1 hc2) with h | ⟨n, P, hs, hhead⟩
  · exact absurd h hcor
  · exact ⟨n, P, hs, hhead, window_sel_of_full P hs hw hL hc1 hc2 hhead⟩

/-- **The columns of a spanning plus head are columns of the initial window** (`lem:span-head`),
for abstract boards. -/
theorem span_head_cols_abs {m a a' w : ℕ} (hw0 : 0 < w) (ha : a + (w + 1) + a' = m + 1)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : kOp LF (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
        kOp (antiT LF) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries))
    (cF : IsCut LF a) (cF' : IsCut LF (a + (w + 1))) (cFa : IsCut (antiT LF) a)
    (cFa' : IsCut (antiT LF) (a + (w + 1)))
    (cH : IsCut LH a) (cH' : IsCut LH (a + (w + 1))) (cHa : IsCut (antiT LH) a)
    (cHa' : IsCut (antiT LH) (a + (w + 1)))
    (f0' : IsCut LF (w + 1)) (f0a' : IsCut (antiT LF) (w + 1))
    (c0' : IsCut LH (w + 1)) (c0a' : IsCut (antiT LH) (w + 1))
    {n : ℕ} (P : Profile n) (hs : Prof.span P = w)
    (hhead : blk LH a a (w + 1) = hs ▸ Prof.fullPaddedInverse P)
    (hsrcIncl : Incl w a (by omega) (by omega) CF IF ∧ Incl w a' (by omega) (by omega) CF IF ∧
      Incl w a (by omega) (by omega) (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w a' (by omega) (by omega) (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding)) :
    ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel a w (by omega) CH → winEmb 0 w (by omega) x ∈ CH := by
  subst hs
  have hw : a + (Prof.span P + 1) ≤ m + 1 := by omega
  have hw0' : 0 + (Prof.span P + 1) ≤ m + 1 := by omega
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hCs, hIs⟩ := window_sel_of_full P rfl hw hH cH cH' hhead
  have hC : ∀ CH₂ IH₂ : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) LH CH₂ IH₂ →
      (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ CH₂) =
      insert 0 (Finset.univ.image (Prof.properCol P)) := fun CH₂ IH₂ h₂ => by
    rw [(padded_sel_unique h₂ hH).1, ← Prof.selC_self P]; exact hCs
  have hI : ∀ CH₂ IH₂ : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) LH CH₂ IH₂ →
      (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ IH₂) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)) :=
    fun CH₂ IH₂ h₂ => by
    rw [(padded_sel_unique h₂ hH).2, ← Prof.selI_self P]; exact hIs
  obtain ⟨c, ι, hι, hχ', hfor⟩ := exists_pole_expansion_foreign_any P
  have hι' : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) =
      expandHom ⟨Prof.span P, hw0⟩ c q := hι
  have hχ : ι (coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P)
      jtSeries)) = HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK) :=
        by
    rw [← borderChi_eq_coeff]; exact hχ'
  -- the common sum of the principal `𝒦`-blocks, at the corner
  have hsum := head_common_sum hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  have hUF : constantCoeff (unitU m LF jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)
  have hUF' : constantCoeff (unitU m (antiT LF) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hF2.row_eq_zero 0 h0F2)
  have hUH : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUH' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')
  have hcorner : blk LF a a (Prof.span P + 1) 0 (Fin.last (Prof.span P)) +
      blk (antiT LF) a a (Prof.span P + 1) 0 (Fin.last (Prof.span P)) =
      blk LH a a (Prof.span P + 1) 0 (Fin.last (Prof.span P)) +
      blk (antiT LH) a a (Prof.span P + 1) 0 (Fin.last (Prof.span P)) := by
    have := congrFun (congrFun hsum 0) (Fin.last (Prof.span P))
    simp only [Matrix.add_apply] at this
    rw [kOp_corner _ _ _ hUF hUF', kOp_corner _ _ _ hUF' hUF, kOp_corner _ _ _ hUH hUH',
      kOp_corner _ _ _ hUH' hUH] at this
    exact this
  have hcP := corner_of_spanning (P := P) (hs := rfl) hhead
  have hIn := hsrcIncl
  have hBlk' := isPaddedInverse_blk hH' hw cHa cHa'
  -- the source residue from the source corners
  have hsrcRes : ∀ k : KK, (∃ φ : PowerSeries KK,
      ι (blk LF a a (Prof.span P + 1) 0 (Fin.last (Prof.span P)) +
        blk (antiT LF) a a (Prof.span P + 1) 0 (Fin.last (Prof.span P))) =
      ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) *
        ofPowerSeries ℤ KK (PowerSeries.C k)) →
      ∀ i j : Fin (Prof.span P + 1), ∃ φ : PowerSeries KK,
        ι ((kOp (blk LF a a (Prof.span P + 1)) (unitU m LF jtSeries)
            (unitU m (antiT LF) jtSeries) +
          kOp (blk (antiT LF) a a (Prof.span P + 1)) (unitU m (antiT LF) jtSeries)
            (unitU m LF jtSeries)) i j) =
        ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
          (PowerSeries.C (k * (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0))) :=
    fun k hk => source_residue_of_corner hw0 ha hF hF2 h0F h0F2 cF cF' f0' cFa cFa' f0a' ι c hι'
      hIn.1.1 hIn.1.2 hIn.2.1.1 hIn.2.1.2 hIn.2.2.1.1 hIn.2.2.1.2 hIn.2.2.2.1 hIn.2.2.2.2 k hk
  -- one occurrence: conclude from the regularity of the other reading and the residue `1`
  have finish : (∀ i j : Fin (Prof.span P + 1),
      Regular (ι (blk (antiT LH) a a (Prof.span P + 1) i j))) →
      (∃ φ : PowerSeries KK,
        ι (blk LF a a (Prof.span P + 1) 0 (Fin.last (Prof.span P)) +
          blk (antiT LF) a a (Prof.span P + 1) 0 (Fin.last (Prof.span P))) =
        ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (PowerSeries.C (1 : KK))) →
      ∀ x : Fin (Prof.span P + 1), x ≠ 0 → x ∈ winSel a (Prof.span P) hw CH →
        winEmb 0 (Prof.span P) hw0' x ∈ CH := by
    intro hBreg hcor x hx0 hx
    have hZ0 := hsrcRes 1 hcor
    obtain ⟨CH₂, IH₂, hH₂, hp⟩ : ∃ CH₂ IH₂ : Finset (Fin (m + 1)),
        IsPaddedInverse (mulMat m jtSeries) LH CH₂ IH₂ ∧
        ∀ j : Fin n, ∃ h : Prof.span P + 1 ≤ m + 1,
          winEmb 0 (Prof.span P) (by omega) (Prof.properCol P j) ∈ CH₂ :=
      lem_span_head_abs_reg (m := m) (a := a) (LF := LF) (LH := LH)
        hF hH h0F h0H hlF hlH hK P ι c hι hw cF cF' cFa cFa' cH cH' cHa cHa' c0' c0a' hhead
        hC hI 1 hχ' (by simp) hBreg
        (by
          intro i j
          obtain ⟨φ, hφ⟩ := hZ0 i j
          exact ⟨φ, by rw [hφ, one_mul]⟩)
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
    have hx'' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P)) := by
      rw [← Prof.selC_self P, ← hCs]; exact hx
    rcases Finset.mem_insert.mp hx'' with h | h
    · exact absurd h hx0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      exact (hp j).choose_spec
  rcases window_corner_dichotomy hw0 hBlk' with hz | ⟨n', P', hs', hhm⟩
  · -- the other reading has corner `0`: regular at the pole, one occurrence
    refine finish (fun i j => ?_) ?_
    · exact paddedInv_regular_of_corner_zero hw0 ι c hι' hBlk' hz i j
    · refine ⟨0, ?_⟩
      rw [hcorner, hcP, hz, add_zero, iota_inv_of_chi ι hχ, map_zero, zero_add]
  · have hd := corner_of_spanning (P := P') (hs := hs') hhm
    by_cases hass : Associated P.schur P'.schur
    · -- the same color: two occurrences
      have hχeq := chi_eq_of_associated P P' rfl hs' hw0 hass
      have hcor2 : ∃ φ : PowerSeries KK,
          ι (blk LF a a (Prof.span P + 1) 0 (Fin.last (Prof.span P)) +
            blk (antiT LF) a a (Prof.span P + 1) 0 (Fin.last (Prof.span P))) =
          ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) *
            ofPowerSeries ℤ KK (PowerSeries.C (2 : KK)) := by
        refine ⟨0, ?_⟩
        rw [hcorner, hcP, hd, ← hχeq, map_add, iota_inv_of_chi ι hχ, map_zero, zero_add,
          ← mul_add, ← map_add, ← map_add]
        congr 3
        norm_num
      have hZ2 := hsrcRes 2 hcor2
      have hwpos : 0 < Prof.span P := hw0
      have hcut0 : IsCut LH (0 + (Prof.span P + 1)) := by rw [zero_add]; exact c0'
      have hcut0a : IsCut (antiT LH) (0 + (Prof.span P + 1)) := by rw [zero_add]; exact c0a'
      have hL₀ := isPaddedInverse_blk hH (a := 0) (w := Prof.span P) hw0'
        (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0
      have hL₀a := isPaddedInverse_blk hH' (a := 0) (w := Prof.span P) hw0'
        (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0a
      have hagree := unitU_blk_agree (H := jtSeries) LH (w := Prof.span P) (by omega) c0'
      have hagreea := unitU_blk_agree (H := jtSeries) (antiT LH) (w := Prof.span P) (by omega) c0a'
      have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
      have h0₀ : (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.filter fun j =>
          winEmb 0 (Prof.span P) hw0' j ∈ CH) := by
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        exact h0H (by simpa [winEmb] using this)
      have h0₀a : (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.filter fun j =>
          winEmb 0 (Prof.span P) hw0' j ∈ IH.map Fin.revPerm.toEmbedding) := by
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        exact h0H' (by simpa [winEmb] using this)
      have hLreg := paddedInv_regular_window hwpos ι c hι hL₀ h0₀
      have hLrega := paddedInv_regular_window hwpos ι c hι hL₀a h0₀a
      have hUloc : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU m LH jtSeries))) := by
        intro k hk
        rw [hagree k hk]
        exact regular_unitU ι _ jtSeries hLreg (fun j => hjt j) k (by omega)
      have hUloca : ∀ k ≤ Prof.span P,
          Regular (ι (coeff k (unitU m (antiT LH) jtSeries))) := by
        intro k hk
        rw [hagreea k hk]
        exact regular_unitU ι _ jtSeries hLrega (fun j => hjt j) k (by omega)
      have hLp := Prof.isPaddedInverse_properPaddedInverse P
      obtain ⟨hLm, h0m, hlm⟩ := Prof.window_data P' hs'
      have hχm : ι (borderChi (mulMat (Prof.span P) jtSeries) (hs' ▸ Prof.properPaddedInverse P')
          0 (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
            ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
        rw [borderChi_eq_coeff, ← hχeq, ← borderChi_eq_coeff]
        exact hχ'
      obtain ⟨hCm, hIm⟩ := window_sel_of_full P' hs' hw hH' cHa cHa' hhm
      have hcore := two_reading_poles (m := m) (a := a) hwpos hw hH hH' h0H h0H'
        cH cH' cHa cHa' hLp (Prof.properPadded_zero_notMem P) (Prof.properPadded_last_notMem P)
        hLm h0m hlm (hC CH IH hH) (hI CH IH hH) hCm hIm ι c hι hχ' hχm hχeq
        hUloc hUloca hsum.symm hZ2
      intro x hx0 hx
      have hx'' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P)) := by
        rw [← Prof.selC_self P, ← hCs]; exact hx
      rcases Finset.mem_insert.mp hx'' with h | h
      · exact absurd h hx0
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        have hmem := Prof.profile_support_inclusion P ι c hι hL₀ (fun j => by
          have h1 : coeff (Prof.properCol P j : ℕ)
              (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
              borderU (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
                (Prof.properCol P j) := by
            rw [borderU_eq_unitU]; rfl
          rw [h1, hcore.1 (Prof.properCol P j),
            ← hagree _ (Nat.lt_succ_iff.mp (Prof.properCol P j).2)]) j
        exact (Finset.mem_filter.mp hmem).2
    · -- another color: the other reading is regular at the pole
      have hnz := hfor P'.schur (irreducible_schur _ P') hass
      have hy := chi_inv_regular_foreign P' hw0 hs' ι c hι' hnz
      refine finish (fun i j => ?_) ?_
      · rw [hhm]
        exact fullPadded_regular_foreign P' hw0 hs' ι c hι' hnz i j
      · obtain ⟨φ, hφ⟩ := pole_corner_pair ι hχ hy (Or.inl ⟨hcP, hd⟩)
        exact ⟨φ, by rw [hcorner]; exact hφ⟩

end SkewRestorationClock.Operators
