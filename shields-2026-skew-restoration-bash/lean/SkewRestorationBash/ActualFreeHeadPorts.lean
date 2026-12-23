/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SharedNativeHeadWords
import SkewRestorationBash.PureCellFreeGrid
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewRestorationBash.TerminalNativeAssembly
import SkewGluing.FoldSupplied.Basics

/-!
# The actual source bit and its two native head reads

The two square cuts of the actual free head sample consecutive singleton
heights of the original outer. Its actual closed flags are therefore `00`
or `11`. Compare that bit with a genuine two-cell probe on the admitted
child, not with an assumed outer of the specified mate parent.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private theorem height_word_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {k : ℤ} (hk : 0 ≤ k) (hkN : k < (span D : ℤ)) :
    hwd (SkewGluing.translate v D) k = hwd D k := by
  have hN := span_eq_of_isConnectedSkew hD
  have hmem : minContent D + k ∈ contents D :=
    (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨by omega, by omega⟩
  rw [hwd_eq_height (isConnectedSkew_translate v hD) hk (by rwa [span_translate]),
    hwd_eq_height hD hk hkN, minContent_translate hD.2.1,
    show minContent D + content v + k = (minContent D + k) + content v by ring]
  unfold height
  rw [diagHi_translate v _ hmem, diagLo_translate v _ hmem]
  ring

/-- The two true cuts of the original actual free grid return its actual
coarse bit. No assertion about the outer of a mate enters this step. -/
theorem actual_source_free_grid_bit {F : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) {j S : ℕ}
    (hj : 0 < j) (hjN : j < span χ.D)
    (hfree : IsFreeGridHead F ((j - 1) * χ.period.toNat) χ.period.toNat S)
    (hleft : GridBoundaryReturn F ((j - 1) * χ.period.toNat) S χ.period.toNat)
    (hright : GridBoundaryReturn F ((j - 1) * χ.period.toNat + χ.period.toNat) S (χ.ω.width + 1)) :
    ∃ b : Bool, Xw χ.D (j : ℤ) = (if b then 1 else 0) ∧
      Yw χ.D (j : ℤ) = (if b then 1 else 0) := by
  let ω := χ.ω
  let p := χ.period.toNat
  let k := j * p
  let w := ω.width
  have hω : ω.IsLegal := hχ.2.2.2
  have hA := hχ.1
  have hcast : (p : ℤ) = ω.period := hχ.period_toNat
  have hp₂ : 2 ≤ p := hχ.two_le_period
  have hp : 0 < p := by omega
  have hf₂ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp₂
  rw [hcast] at hf₂
  have hk : 0 < k := Nat.mul_pos hj hp
  have hkl : (j - 1) * p + p = k := by
    change (j - 1) * p + p = j * p
    rw [← Nat.succ_mul]
    change (j - 1 + 1) * p = j * p
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hj)]
  obtain ⟨hl, hr, _⟩ := free_head_both_true_cuts hfree hleft hright
  change HasPhysicalSquareCutBefore F ((j - 1) * p + p) at hl
  change HasPhysicalSquareCutBefore F ((j - 1) * p + p + w + 1) at hr
  rw [hkl] at hl hr
  obtain ⟨v, hv⟩ := hF
  have hF' : F = SkewGluing.translate v (ω.compose χ.D) := hv
  have hC := hω.isConnectedSkew_compose hA
  have hFC : IsConnectedSkew F := hF' ▸ isConnectedSkew_translate v hC
  have hNF : (span F : ℤ) = (span χ.D : ℤ) * ω.period + w := by
    rw [hF', span_translate]
    exact MarkedInner.span_compose hA hω
  have hkZ : (k : ℤ) = (j : ℤ) * ω.period := by
    change ((j * p : ℕ) : ℤ) = _
    rw [Nat.cast_mul, hcast]
  have hjZ : (j : ℤ) < (span χ.D : ℤ) := by exact_mod_cast hjN
  have hLZ : 0 < (k : ℤ) := by exact_mod_cast hk
  have hkN : k + w < span F := by
    have h := mul_lt_mul_of_pos_right hjZ hω.period_pos
    exact_mod_cast (show (k : ℤ) + (w : ℤ) < (span F : ℤ) by rw [hkZ, hNF]; omega)
  have hprec : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hk)
  have hL : hwd F ((j : ℤ) * ω.period - 1) = 1 := by
    have h := (physical_square_cut_after_iff_word_height hFC
      (w := k - 1) (by omega)).mp (hprec.symm ▸ hl)
    rw [Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one, hkZ] at h
    exact h
  have hR : hwd F ((j : ℤ) * ω.period + ω.widthZ) = 1 := by
    have h := (physical_square_cut_after_iff_word_height hFC hkN).mp hr
    rw [Nat.cast_add, hkZ] at h
    exact h
  have hNC : (span (ω.compose χ.D) : ℤ) = (span F : ℤ) := by rw [hF', span_translate]
  have hRbound : (j : ℤ) * ω.period + ω.widthZ < (span (ω.compose χ.D) : ℤ) := by
    rw [hNC, ← hkZ]
    change (k : ℤ) + (w : ℤ) < (span F : ℤ)
    exact_mod_cast hkN
  have hW : 0 ≤ ω.widthZ := Int.natCast_nonneg _
  have hL₀ : 0 ≤ (j : ℤ) * ω.period - 1 := by rw [← hkZ]; omega
  have hLbound : (j : ℤ) * ω.period - 1 < (span (ω.compose χ.D) : ℤ) := by omega
  have hR₀ : 0 ≤ (j : ℤ) * ω.period + ω.widthZ := by rw [← hkZ]; omega
  rw [hF', height_word_translate hC v hL₀ hLbound] at hL
  rw [hF', height_word_translate hC v hR₀ hRbound] at hR
  have hsampleL := (hω.hwd_compose_private hf₂ hA (j := (j : ℤ) - 1)
    (by omega) (by omega)).2
  have hsampleR := (hω.hwd_compose_private hf₂ hA (j := (j : ℤ)) (by omega) hjZ).1
  rw [show ((j : ℤ) - 1) * ω.period + ω.period - 1 = (j : ℤ) * ω.period - 1 by ring,
    hL] at hsampleL
  rw [hR] at hsampleR
  exact terminal_native_bit_of_pin_pair hA (by omega) hjZ hsampleL.symm hsampleR.symm

/-- The genuine two-cell line used to read either native choice on the
admitted child. Its middle port is the prescribed binary pair. -/
def freeHeadBitProbe (b : Bool) : Diagram :=
  FoldSupplied.lineOuter 2 (if b then 1 else 0)

private theorem free_head_probe_bit_data (b : Bool) :
    IsBitData 2 (fun _ => if b then 1 else 0) (fun _ => if b then 1 else 0) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro _ _ _
    cases b <;> simp
  · intro _ _
    simp [heightWord]
  · simp [heightWord]

/-- The reference diagram has its true two-cell span and both of its actual
closed flags at its only internal grid are the requested bit. -/
theorem free_head_probe_facts (b : Bool) :
    IsConnectedSkew (freeHeadBitProbe b) ∧ span (freeHeadBitProbe b) = 2 ∧
      Xw (freeHeadBitProbe b) 1 = (if b then 1 else 0) ∧
      Yw (freeHeadBitProbe b) 1 = (if b then 1 else 0) := by
  let f : ℕ → ℤ := fun _ => if b then 1 else 0
  let D := fromBits 2 f f
  change IsConnectedSkew D ∧ span D = 2 ∧ Xw D 1 = f 1 ∧ Yw D 1 = f 1
  have h : IsBitData 2 f f := free_head_probe_bit_data b
  have hC : IsConnectedSkew D := isConnectedSkew_fromBits h
  have hN : span D = 2 := span_fromBits h
  have hA : wordA D 1 = f 1 := by
    change bitA (fromBits 2 f f) (minContent (fromBits 2 f f) + ((1 : ℕ) : ℤ)) = f 1
    exact bitA_fromBits h (k := 1) (Nat.le_refl 1) (Nat.lt_succ_self 1)
  have hB : wordB D 1 = f 1 := by
    change bitB (fromBits 2 f f) (minContent (fromBits 2 f f) + ((1 : ℕ) : ℤ)) = f 1
    exact bitB_fromBits h (k := 1) (Nat.le_refl 1) (Nat.lt_succ_self 1)
  have hh : (1 : ℤ) < (span D : ℤ) := by rw [hN]; norm_num
  exact ⟨hC, hN, (Xw_of_mem le_rfl hh).trans hB, (Yw_of_mem le_rfl hh).trans hA⟩

private theorem translated_grid_words {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {k : ℤ} (hk₀ : 0 ≤ k) (hk₁ : k < (span D : ℤ)) :
    Xw (SkewGluing.translate v D) k = Xw D k ∧
      Yw (SkewGluing.translate v D) k = Yw D k := by
  by_cases he : k = 0
  · simp [he, Xw_zero, Yw_zero]
  have hk : 1 ≤ k := by omega
  rw [Xw_of_mem hk (by rwa [span_translate]), Xw_of_mem hk hk₁,
    Yw_of_mem hk (by rwa [span_translate]), Yw_of_mem hk hk₁]
  exact ⟨wordB_translate hD v hk hk₁, wordA_translate hD v hk hk₁⟩

/-- The real source board at a free grid and its true reflected board match
the literal finite head lists of the corresponding native probe on the
admitted child. The specified equal-whole parent is not assumed charted:
`B` is solely the reference obtained by composing the admitted mark with
the probe for the bit already read from the original outer. -/
theorem actual_source_free_grid_matches_child_probe {F Z : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) {j S : ℕ}
    (hj : 0 < j) (hjN : j < span χ.D)
    (hfree : IsFreeGridHead F ((j - 1) * χ.period.toNat) χ.period.toNat S)
    (hleft : GridBoundaryReturn F ((j - 1) * χ.period.toNat) S χ.period.toNat)
    (hright : GridBoundaryReturn F ((j - 1) * χ.period.toNat + χ.period.toNat) S (χ.ω.width + 1))
    (hNative :
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ SameNativeMarkBands α β) :
    let p := χ.period
    let w := χ.ω.widthZ
    let q := (j : ℤ) * p
    let u := ((span χ.D : ℤ) - j) * p
    let α := χ.ω.translate (-(sw χ.ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
    ∃ b : Bool, Xw χ.D (j : ℤ) = (if b then 1 else 0) ∧
      Yw χ.D (j : ℤ) = (if b then 1 else 0) ∧
      let B := β.compose (freeHeadBitProbe b)
      terminalClosedRows F q w = terminalClosedRows B p w ∧
      terminalClosedCols F q w = terminalClosedCols B p w ∧
      terminalClosedRows (SkewGluing.rotate F) u w =
        terminalClosedRows (SkewGluing.rotate B) p w ∧
      terminalClosedCols (SkewGluing.rotate F) u w =
        terminalClosedCols (SkewGluing.rotate B) p w := by
  intro p w q u α β
  have hω := hχ.2.2.2
  have hα : α.IsLegal := isLegal_translate _ hω
  have hβ : β.IsLegal := by
    have hγ : (β.translate (sw Z)).IsLegal := hNative.1
    have ha := isLegal_translate (-(sw Z)) hγ
    rwa [MarkedInner.translate_translate, neg_add_cancel, MarkedInner.translate_zero] at ha
  have hBnd : SameNativeMarkBands α β := hNative.2
  have hαp : α.period = p := rfl
  have hβp : β.period = p := rfl
  have hαw : α.widthZ = w := by
    change (((χ.ω.translate (-(sw χ.ω.E))).width : ℕ) : ℤ) = (χ.ω.width : ℤ)
    rw [width_translate]
  have hβw : β.widthZ = w := hαw
  have hp : 0 < p := hω.period_pos
  have hw : 0 ≤ w := Int.natCast_nonneg _
  have hj₀ : 0 < (j : ℤ) := by exact_mod_cast hj
  have hj₁ : (j : ℤ) < (span χ.D : ℤ) := by exact_mod_cast hjN
  obtain ⟨b, hX, hY⟩ := actual_source_free_grid_bit hχ hF hj hjN hfree hleft hright
  let A := α.compose χ.D
  let B := β.compose (freeHeadBitProbe b)
  obtain ⟨hP, hPspan, hPX, hPY⟩ := free_head_probe_facts b
  have hP₁ : (1 : ℤ) ≤ (span (freeHeadBitProbe b) : ℤ) := by rw [hPspan]; norm_num
  have hA := hα.isConnectedSkew_compose hχ.1
  have hB := hβ.isConnectedSkew_compose hP
  have hNativeLists := hBnd.flags (hαw.trans hβw.symm) hχ.1 hP (i := (j : ℤ)) (j := 1)
    hj₀.le hj₁.le (by decide) hP₁ ⟨hX.trans hPX.symm, hY.trans hPY.symm⟩
  have hList : terminalClosedRows A q w = terminalClosedRows B p w ∧
      terminalClosedCols A q w = terminalClosedCols B p w := by
    simpa only [hαp, hβp, hαw, hβw, one_mul] using hNativeLists
  obtain ⟨v, hv⟩ := hF
  have hE : F = SkewGluing.translate (v + sw χ.ω.E) A := by
    change F = SkewGluing.translate (v + sw χ.ω.E)
      ((χ.ω.translate (-(sw χ.ω.E))).compose χ.D)
    rw [MarkedInner.compose_translate, SkewGluing.translate_translate,
      show v + sw χ.ω.E + -sw χ.ω.E = v by abel]
    exact hv
  have hFC : IsConnectedSkew F := hE ▸ isConnectedSkew_translate _ hA
  have hN : (span F : ℤ) = (span χ.D : ℤ) * p + w := by
    rw [hE, span_translate]
    change (span (α.compose χ.D) : ℤ) = _
    rw [MarkedInner.span_compose_Z hα hχ.1, hαp, hαw]
  have hN' : (span B : ℤ) = 2 * p + w := by
    change (span (β.compose (freeHeadBitProbe b)) : ℤ) = _
    rw [MarkedInner.span_compose_Z hβ hP, hβp, hβw, hPspan] <;> norm_num
  have hq : 0 ≤ q := mul_nonneg hj₀.le hp.le
  have hqN : q + w < (span F : ℤ) := by
    have hh := mul_lt_mul_of_pos_right hj₁ hp
    change (j : ℤ) * p + w < (span F : ℤ)
    omega
  have hAspan : (span A : ℤ) = (span F : ℤ) := by rw [hE, span_translate]
  have transWords (x : ℤ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ w) :
      Xw F (q + x) = Xw A (q + x) ∧ Yw F (q + x) = Yw A (q + x) := by
    rw [hE]
    have hbound : q + x < (span A : ℤ) := by rw [hAspan]; omega
    exact translated_grid_words (D := A) hA _ (add_nonneg hq hx₀) hbound
  have hRF : terminalClosedRows F q w = terminalClosedRows A q w := by
    ext x
    simp only [terminalClosedRows, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
    by_cases h : 0 ≤ x ∧ x ≤ w
    · rw [(transWords x h.1 h.2).1]
    · simp [h]
  have hCF : terminalClosedCols F q w = terminalClosedCols A q w := by
    ext x
    simp only [terminalClosedCols, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
    by_cases h : 0 ≤ x ∧ x ≤ w
    · rw [(transWords x h.1 h.2).2]
    · simp [h]
  have hR := hRF.trans hList.1
  have hC := hCF.trans hList.2
  have fturn := terminal_closed_flags_rotate hFC hq hw hqN.le
  have bturn := terminal_closed_flags_rotate hB hp.le hw (by rw [hN']; omega)
  dsimp only at fturn bturn
  have hfPos : (span F : ℤ) - q - w = u := by
    change (span F : ℤ) - (j : ℤ) * p - w = ((span χ.D : ℤ) - j) * p
    rw [hN]
    ring
  have hbPos : (span B : ℤ) - p - w = p := by rw [hN']; ring
  rw [hfPos, hR, hC] at fturn
  rw [hbPos] at bturn
  exact ⟨b, hX, hY, hR, hC, fturn.1.trans bturn.1.symm, fturn.2.trans bturn.2.symm⟩

end SkewRestorationBash
