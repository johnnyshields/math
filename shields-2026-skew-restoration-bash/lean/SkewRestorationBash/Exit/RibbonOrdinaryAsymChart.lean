/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailBootstrap
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailCase

open scoped Matrix Polynomial

/-!
# Chart assembly in the ordinary asymmetric branch from cap words, heads and private words

The cap-calibration producer returns the full overlap \(U\), the two slots \(x,y\) and the
words of the specified mate at both ends.  The grid cuts return from the original.  What the
chart still needs is the word at every interior pin (each pin reads \(U\), or \(U\) with the
slot pair deleted) and the stationarity of the private residues.  Those two statements are the
only inputs below, so the assembly is conditional on exactly them.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

private theorem asym_chart_XY_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {k : ℤ} (hk : 0 ≤ k) (hkw : k ≤ (span D : ℤ)) :
    Xw (translate v D) k = Xw D k ∧ Yw (translate v D) k = Yw D k := by
  by_cases h0 : k = 0
  · subst k
    simp only [Xw_zero, Yw_zero, and_self]
  by_cases he : k = (span D : ℤ)
  · subst k
    have hsp := span_pos hD
    have htr := span_pos (isConnectedSkew_translate v hD)
    have hx := Xw_span htr
    have hy := Yw_span htr
    rw [span_translate] at hx hy
    exact ⟨hx.trans (Xw_span hsp).symm, hy.trans (Yw_span hsp).symm⟩
  have h1 : 1 ≤ k := by omega
  have hlt : k < (span D : ℤ) := by omega
  have hlt' : k < (span (translate v D) : ℤ) := by rwa [span_translate]
  rw [Xw_of_mem h1 hlt', Xw_of_mem h1 hlt, Yw_of_mem h1 hlt', Yw_of_mem h1 hlt]
  exact ⟨wordB_translate hD v h1 hlt, wordA_translate hD v h1 hlt⟩

private theorem asym_chart_diagLo_sw {D : Diagram} (hD : IsConnectedSkew D) :
    diagLo D (minContent D) = (sw D).1 := by
  have hc : (sw D).2 - (sw D).1 = minContent D := content_sw hD.2.1
  have hl : diagLo D (minContent D) ≤ (sw D).1 := diagLo_le (sw_mem hD.2.1) hc
  have hu : (sw D).1 ≤ diagHi D (minContent D) := le_diagHi (sw_mem hD.2.1) hc
  exact le_antisymm hl (hu.trans_eq (MarkedInner.diagLo_eq_diagHi_minContent hD).symm)

private theorem asym_chart_singleton_of_pin {H : Diagram} (hH : IsConnectedSkew H)
    {k : ℕ} (hk : k < span H) (hc : HasPhysicalSquareCutBefore H (k + 1)) :
    diagLo H (minContent H + k) = diagHi H (minContent H + k) := by
  have h := (physical_square_cut_after_iff_word_height hH hk).mp hc
  rw [hwd_eq_height hH (by omega) (by exact_mod_cast hk)] at h
  change diagHi H (minContent H + k) - diagLo H (minContent H + k) + 1 = 1 at h
  omega


/-- The proper legal chart of the specified mate from the cap words, the interior pin words and
the private stationarity.  No fiber statement is derived. -/
theorem ordinary_chart_of_cap_head_private_words
    {H U : Diagram}
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    {M p w : ℕ} (hM : 2 ≤ M) (hw : 0 < w) (hp : w < p)
    (hN : span H = M * p + w) (hUw : span U = w)
    (hc : OrdinaryRibbonGridCuts H M p w)
    {s t : ℤ} (hs₀ : 0 < s) (hsw : s ≤ w) (ht₀ : 0 ≤ t) (htw : t < w)
    (hlo : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      Xw H c = Xw U c - (if c = s then 1 else 0) ∧ Yw H c = Yw U c)
    (hhi : ∀ c : ℤ, 0 ≤ c → c ≤ w →
      Xw H ((M : ℤ) * p + c) = Xw U c ∧
        Yw H ((M : ℤ) * p + c) = Yw U c - (if c = t then 1 else 0))
    (hheads : ∀ j : ℤ, 0 < j → j < M → ∀ c : ℤ, 0 ≤ c → c ≤ w →
      (Xw H (j * p + c) = Xw U c ∧ Yw H (j * p + c) = Yw U c) ∨
      (Xw H (j * p + c) = Xw U c - (if c = s then 1 else 0) ∧
        Yw H (j * p + c) = Yw U c - (if c = t then 1 else 0)))
    (hprivate : ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) → (w : ℤ) < k % p →
      Xw H k = Xw H (k % p) ∧ Yw H k = Yw H (k % p)) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H ∧ η.period = (p : ℤ) ∧
      η.ω.W = translate (sw H - sw U) U ∧ η.ω.case = .a ∧ η.ω.HasPhases s t ∧
      η.ω.E = livePinSplice H (minContent H + p - 1) (minContent H + (M : ℤ) * p - 1) ∧
      span η.D = M ∧ η.D.card = span η.D := by
  let v := sw H - sw U
  let V := translate v U
  have hV : IsConnectedSkew V := isConnectedSkew_translate v hU
  have hVw : (span V : ℤ) = w := by
    change (span (translate v U) : ℤ) = _
    rw [span_translate, hUw]
  have hv : sw V = sw H := by
    change sw (translate v U) = _
    rw [sw_translate hU.2.1]
    dsimp only [v]
    abel
  have hVm : minContent V = minContent H := by
    rw [← content_sw hV.2.1, hv, content_sw hH.2.1]
  have hstart : diagLo H (minContent H) = diagLo V (minContent V) := by
    rw [asym_chart_diagLo_sw hH, asym_chart_diagLo_sw hV, hv]
  have hword (k : ℤ) (h₀ : 0 ≤ k) (h₁ : k ≤ (w : ℤ)) :
      Xw V k = Xw U k ∧ Yw V k = Yw U k :=
    asym_chart_XY_translate hU v h₀ (by rwa [hUw])
  have hNZ : (span H : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hN
  have hwZ : 0 < (w : ℤ) := by exact_mod_cast hw
  have hpZ : (w : ℤ) < p := by exact_mod_cast hp
  have hpa : diagLo H (minContent H + p - 1) = diagHi H (minContent H + p - 1) := by
    have h₀ : 0 < p := by omega
    have h₁ : p ≤ M * p := by
      simpa only [one_mul] using Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    have he : (p - 1) + 1 = p := Nat.sub_add_cancel h₀
    have hg := hc.1 1 (by decide) (by omega)
    rw [Nat.one_mul] at hg
    have h := asym_chart_singleton_of_pin hH (k := p - 1) (by omega) (by rwa [he])
    rw [Nat.cast_sub h₀, Nat.cast_one] at h
    simpa only [← add_sub_assoc] using h
  have hpb : diagLo H (minContent H + (M : ℤ) * p - 1) =
      diagHi H (minContent H + (M : ℤ) * p - 1) := by
    have h₀ : 0 < M * p := Nat.mul_pos (by omega) (by omega)
    have he : (M * p - 1) + 1 = M * p := Nat.sub_add_cancel h₀
    have h := asym_chart_singleton_of_pin hH (k := M * p - 1) (by omega)
      (by rw [he]; exact hc.1 M (by omega) le_rfl)
    rw [Nat.cast_sub h₀, Nat.cast_one, Nat.cast_mul] at h
    simpa only [← add_sub_assoc] using h
  have hpins (j : ℤ) (hj : 0 ≤ j) (hjM : j < M) : hwd H (j * p + w) = 1 := by
    let i := j.toNat
    have he : (i : ℤ) = j := Int.toNat_of_nonneg hj
    have hi : i < M := by omega
    have hmul := Nat.mul_le_mul_right p (show i + 1 ≤ M by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hb : i * p + w < span H := by omega
    have hc' : HasPhysicalSquareCutBefore H (i * p + w + 1) := hc.2 i hi
    have h := (physical_square_cut_after_iff_word_height hH hb).mp hc'
    simpa only [Nat.cast_add, Nat.cast_mul, he] using h
  have lo (c : ℤ) (h₀ : 0 ≤ c) (h₁ : c ≤ (w : ℤ)) :
      Xw H c = Xw V c - (if c = s then 1 else 0) ∧ Yw H c = Yw V c := by
    rw [(hword c h₀ h₁).1, (hword c h₀ h₁).2]
    exact hlo c h₀ h₁
  have up (c : ℤ) (h₀ : 0 ≤ c) (h₁ : c ≤ (w : ℤ)) :
      Xw H ((M : ℤ) * p + c) = Xw V c ∧
        Yw H ((M : ℤ) * p + c) = Yw V c - (if c = t then 1 else 0) := by
    rw [(hword c h₀ h₁).1, (hword c h₀ h₁).2]
    exact hhi c h₀ h₁
  have heads (j : ℤ) (hj : 0 < j) (hj' : j < M) (c : ℤ)
      (h₀ : 0 ≤ c) (h₁ : c ≤ (w : ℤ)) :
      (Xw H (j * p + c) = Xw V c ∧ Yw H (j * p + c) = Yw V c) ∨
      (Xw H (j * p + c) = Xw V c - (if c = s then 1 else 0) ∧
        Yw H (j * p + c) = Yw V c - (if c = t then 1 else 0)) := by
    rw [(hword c h₀ h₁).1, (hword c h₀ h₁).2]
    exact hheads j hj hj' c h₀ h₁
  have hfixed := ordinary_live_pinned_words_of_heads (by omega : 1 ≤ M) hpZ hwZ hNZ
    lo up heads hprivate
  obtain ⟨η, hη, hηH, hperiod, hW, hcase, hphase, hE, houter, hrib, -, -⟩ :=
    ordinary_live_pinned_chart hH hV hM hwZ hpZ hVw hNZ hs₀ hsw ht₀ htw
      hVm hstart hpa hpb lo up hpins hfixed
  exact ⟨η, hη, hηH, hperiod, hW, hcase, hphase, hE, houter, hrib⟩

end SkewRestorationBash
