/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ActualFreeHeadPorts

/-!
# The two actual source bits at the double-free first entrance

The first forward and reflected grids read different coarse positions of
the same source. Their two bits are recovered separately. The reflected
native reference is the turn of the admitted-child probe for the second
bit, not the turn of the probe already chosen for the first bit.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private theorem translated_interior_closed_words {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {k : ℤ} (h₀ : 1 ≤ k) (h₁ : k < (span D : ℤ)) :
    Xw (SkewGluing.translate v D) k = Xw D k ∧ Yw (SkewGluing.translate v D) k = Yw D k := by
  have ht : k < (span (SkewGluing.translate v D) : ℤ) := by rwa [span_translate]
  rw [Xw_of_mem h₀ ht, Yw_of_mem h₀ ht, Xw_of_mem h₀ h₁, Yw_of_mem h₀ h₁]
  exact ⟨wordB_translate hD v h₀ h₁, wordA_translate hD v h₀ h₁⟩

/-- At the actual double-free first entrance the two native probes on one
admitted child reproduce the two original directed closed head lists. The
bits can differ. No board, outer, or chart of an equal-whole mate is used. -/
theorem actual_double_free_first_probe_lists {F Z : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) {S : ℕ}
    (hfree : IsFreeGridHead F 0 χ.period.toNat S ∧
      IsFreeGridHead (SkewGluing.rotate F) 0 χ.period.toNat S)
    (hleft : GridBoundaryReturn F 0 S χ.period.toNat ∧
      GridBoundaryReturn (SkewGluing.rotate F) 0 S χ.period.toNat)
    (hright : GridBoundaryReturn F χ.period.toNat S (χ.ω.width + 1) ∧
      GridBoundaryReturn (SkewGluing.rotate F) χ.period.toNat S (χ.ω.width + 1))
    (hNative :
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ SameNativeMarkBands α β) :
    let p := χ.period
    let w := χ.ω.widthZ
    let α := χ.ω.translate (-(sw χ.ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
    ∃ bF bR : Bool,
      (Xw χ.D 1 = (if bF then 1 else 0) ∧ Yw χ.D 1 = (if bF then 1 else 0)) ∧
      (Xw (SkewGluing.rotate χ.D) 1 = (if bR then 1 else 0) ∧
        Yw (SkewGluing.rotate χ.D) 1 = (if bR then 1 else 0)) ∧
      let BF := β.compose (freeHeadBitProbe bF)
      let BR := SkewGluing.rotate (β.compose (freeHeadBitProbe bR))
      terminalClosedRows F p w = terminalClosedRows BF p w ∧
      terminalClosedCols F p w = terminalClosedCols BF p w ∧
      terminalClosedRows (SkewGluing.rotate F) p w = terminalClosedRows BR p w ∧
      terminalClosedCols (SkewGluing.rotate F) p w = terminalClosedCols BR p w := by
  intro p w α β
  have hω := hχ.2.2.2
  have hp : 0 < p := hω.period_pos
  have hw₀ : 0 ≤ w := Int.natCast_nonneg _
  have hA := hχ.1
  have hM : 1 < span χ.D := two_le_span_of_two_le_card hA hχ.2.1
  have hMZ : (1 : ℤ) < (span χ.D : ℤ) := by exact_mod_cast hM
  obtain ⟨bF, hFX, hFY, hFR, hFC, _, _⟩ :=
    actual_source_free_grid_matches_child_probe hχ hF (j := 1) (by decide) hM
      (by simpa only [Nat.sub_self, Nat.zero_mul] using hfree.1)
      (by simpa only [Nat.sub_self, Nat.zero_mul] using hleft.1)
      (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.zero_add] using hright.1) hNative
  have hχr := hχ.rotate
  have hFr := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hF
  have hMr : 1 < span χ.rotate.D := by
    change 1 < span (SkewGluing.rotate χ.D)
    rwa [span_rotate]
  have hpr : χ.rotate.period.toNat = χ.period.toNat := rfl
  have hwr : χ.rotate.ω.width = χ.ω.width := width_rotate _
  obtain ⟨bR, hRX, hRY⟩ := actual_source_free_grid_bit hχr hFr (j := 1) (by decide) hMr
    (by simpa only [Nat.sub_self, Nat.zero_mul, hpr] using hfree.2)
    (by simpa only [Nat.sub_self, Nat.zero_mul, hpr] using hleft.2)
    (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.zero_add, hpr, hwr] using hright.2)
  change Xw (SkewGluing.rotate χ.D) 1 = _ at hRX
  change Yw (SkewGluing.rotate χ.D) 1 = _ at hRY
  let P := freeHeadBitProbe bR
  obtain ⟨hP, hPN, hPX, hPY⟩ := free_head_probe_facts bR
  have hPM : (1 : ℤ) ≤ (span P : ℤ) := by
    change (1 : ℤ) ≤ (span (freeHeadBitProbe bR) : ℤ)
    rw [hPN] <;> norm_num
  have hPseat : (span P : ℤ) - 1 = 1 := by
    change (span (freeHeadBitProbe bR) : ℤ) - 1 = 1
    rw [hPN] <;> norm_num
  have hTurn := terminal_closed_words_rotate hA (x := (span χ.D : ℤ) - 1) (by omega) (by omega)
  rw [sub_sub_cancel] at hTurn
  have hbit : Xw χ.D ((span χ.D : ℤ) - 1) = Xw P ((span P : ℤ) - 1) ∧
      Yw χ.D ((span χ.D : ℤ) - 1) = Yw P ((span P : ℤ) - 1) := by
    rw [hPseat]
    exact ⟨hTurn.2.symm.trans (hRY.trans hPX.symm), hTurn.1.symm.trans (hRX.trans hPY.symm)⟩
  have hα : α.IsLegal := isLegal_translate _ hω
  have hβ : β.IsLegal := by
    have hγ : (β.translate (sw Z)).IsLegal := hNative.1
    have h := isLegal_translate (-(sw Z)) hγ
    rwa [MarkedInner.translate_translate, neg_add_cancel, MarkedInner.translate_zero] at h
  have hn : SameNativeMarkBands α β := hNative.2
  have hαp : α.period = p := rfl
  have hβp : β.period = p := rfl
  have hαw : α.widthZ = w := by
    change (((χ.ω.translate (-(sw χ.ω.E))).width : ℕ) : ℤ) = (χ.ω.width : ℤ)
    rw [width_translate]
  let K := SkewGluing.rotate (α.compose χ.D)
  let BR := SkewGluing.rotate (β.compose P)
  have hK : IsConnectedSkew K := isConnectedSkew_rotate (hα.isConnectedSkew_compose hA)
  have hKspan : (span K : ℤ) = (span χ.D : ℤ) * p + w := by
    change (span (SkewGluing.rotate (α.compose χ.D)) : ℤ) = _
    rw [span_rotate, MarkedInner.span_compose_Z hα hA, hαp, hαw]
  obtain ⟨v, hv⟩ := hF
  have hF' : F = SkewGluing.translate (v + sw χ.ω.E) (α.compose χ.D) := by
    change F = SkewGluing.translate (v + sw χ.ω.E)
      ((χ.ω.translate (-(sw χ.ω.E))).compose χ.D)
    rw [MarkedInner.compose_translate, SkewGluing.translate_translate,
      show v + sw χ.ω.E + -sw χ.ω.E = v by abel]
    exact hv
  have hFr' : SkewGluing.rotate F = SkewGluing.translate (-(v + sw χ.ω.E)) K := by
    rw [hF', rotate_translate_eq]
  have hbitWord (x : ℤ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ w) :
      Xw (SkewGluing.rotate F) (p + x) = Xw BR (p + x) ∧
      Yw (SkewGluing.rotate F) (p + x) = Yw BR (p + x) := by
    have hx : x ≤ α.widthZ := by rwa [hαw]
    have hKword : Xw K (p + x) = Xw BR (p + x) ∧ Yw K (p + x) = Yw BR (p + x) := by
      have he := hn.rotated hα hβ rfl hA hP (i := 1) (j := 1)
        (by decide) hMZ.le (by decide) hPM hx₀ hx hbit
      simpa only [one_mul, hαp, hβp] using he
    have hKw : (span K : ℤ) = (span χ.D : ℤ) * p + w := hKspan
    have hpK : p + x < (span K : ℤ) := by
      have hm := mul_lt_mul_of_pos_right hMZ hp
      rw [one_mul] at hm
      omega
    rw [hFr']
    obtain ⟨hX, hY⟩ := translated_interior_closed_words (D := K) hK _ (by omega) hpK
    exact ⟨hX.trans hKword.1, hY.trans hKword.2⟩
  have hRr : terminalClosedRows (SkewGluing.rotate F) p w = terminalClosedRows BR p w := by
    ext x
    simp only [terminalClosedRows, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
    by_cases hx : 0 ≤ x ∧ x ≤ w
    · rw [(hbitWord x hx.1 hx.2).1]
    · simp [hx]
  have hCr : terminalClosedCols (SkewGluing.rotate F) p w = terminalClosedCols BR p w := by
    ext x
    simp only [terminalClosedCols, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
    by_cases hx : 0 ≤ x ∧ x ≤ w
    · rw [(hbitWord x hx.1 hx.2).2]
    · simp [hx]
  exact ⟨bF, bR, ⟨hFX, hFY⟩, ⟨hRX, hRY⟩,
    by simpa only [Nat.cast_one, one_mul] using hFR,
    by simpa only [Nat.cast_one, one_mul] using hFC, hRr, hCr⟩

end SkewRestorationBash
