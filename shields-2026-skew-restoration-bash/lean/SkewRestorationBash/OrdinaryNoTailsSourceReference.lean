/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsLiveWindow
import SkewRestorationBash.OrdinaryNoTailsMarkedClass

/-!
# The native full source residue in the actual composed parent

The reference panel uses the full native closed words at the original grid.
The live scalar is the real source port, and the zero alternative is regular
in the full matrix, not only at the observed top corner.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "PS" => PowerSeries Low
local notation "Mat" K => Matrix (Fin (w + 1)) (Fin (w + 1)) K

/-- A live source bit returns the whole closed mark, including the actual
first input and last output that are absent at an ordinary zero site. -/
theorem ordinary_no_tail_source_live_words {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    (he : Xw D (j : ℤ) ≠ 0) :
    ∀ k : ℕ, k ≤ ω.width →
      Xw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Xw ω.W k ∧
      Yw (ω.compose D) ((j * ω.period.toNat + k : ℕ) : ℤ) = Yw ω.W k := by
  let p := ω.period.toNat
  let w := ω.width
  let a := j * p
  have hW := hω.nonemptyMark.2.1
  have hpZ : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwZ : (w : ℤ) = ω.widthZ := rfl
  have hWw : span ω.W = w := rfl
  have hjoin : (a : ℤ) = (j : ℤ) * ω.period := by
    change ((j * p : ℕ) : ℤ) = _
    rw [Nat.cast_mul, hpZ]
  have hf := ordinary_no_tail_source_panel_words hω ha hp hph hD hI
    (j := (j : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM)
  dsimp only at hf
  simp only [← hjoin, ← hwZ] at hf
  have hz : Xw D (j : ℤ) = 1 := hf.1.resolve_left he
  intro k hk
  change Xw (ω.compose D) ((a + k : ℕ) : ℤ) = Xw ω.W k ∧
    Yw (ω.compose D) ((a + k : ℕ) : ℤ) = Yw ω.W k
  by_cases h0 : k = 0
  · subst k
    simp only [Nat.add_zero, Nat.cast_zero, Xw_zero, Yw_zero]
    exact ⟨hf.2.1, hf.2.2.1.trans hz⟩
  by_cases h1 : k = w
  · subst k
    have hX : Xw ω.W (w : ℤ) = 1 := by rw [← hWw]; exact Xw_span (span_pos hW)
    have hY : Yw ω.W (w : ℤ) = 0 := by rw [← hWw]; exact Yw_span (span_pos hW)
    rw [Nat.cast_add, hX, hY]
    exact ⟨hf.2.2.2.1.trans hz, hf.2.2.2.2.1⟩
  have hpos : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hlt : (k : ℤ) < w := by exact_mod_cast lt_of_le_of_ne hk h1
  rw [Nat.cast_add]
  exact hf.2.2.2.2.2 (k : ℤ) hpos hlt

/-- An actual native live panel supplies its full normalized residue at any
reference panel of the same intrinsic monic. This retains the source's own
true cap rather than substituting a different complete parent. -/
theorem ordinary_no_tail_source_native_panel_residue {N a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hw : 0 < w)
    (h : a + (w + 1) ≤ N + 1) (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (hCap : HasPhysicalSquareCutBefore D.diagram (w + 1)) (hVac : NoTailVacant D.diagram w)
    {W V : Diagram} (hW : IsConnectedSkew W) (hWw : span W = w)
    (hV : IsConnectedSkew V) (hVw : span V = w)
    (hc : directedMarkedCap D.diagram w = cellPhysicalCoframe W)
    (hWord : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw W k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw W k)
    {α : Low} {g : PSˣ} {A : Mat Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile V).2) g α A)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hMono : noTailPanelMonic (cellProfile W).2 = noTailPanelMonic (cellProfile V).2) :
    HasClearedLiveMatrix (noTailTopEval w) α (D.Q.submatrix (strideWindow h) (strideWindow h))
      (-coframeTensor w 1 (P.right * P.left)) := by
  obtain ⟨β, h₀, B, ⟨Q⟩, hB, hβ⟩ := ordinary_no_tail_actual_connected_pole D hD ha hw
    h c₀ c₁ hCap hVac hW hWw hWord
  have hinj : Function.Injective (noTailTopEval w) :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have he := hinj (hβ.trans hα.symm)
  have hroot : β = α := by
    have hh := congrArg (fun f : Low[X] => f.eval β) he
    simp only [eval_sub, eval_X, eval_C, sub_self] at hh
    exact sub_eq_zero.mp hh.symm
  subst β
  have h := ordinary_no_tail_native_live_residue hW hVac hc h₀ Q _
    (ordinary_no_tail_live_intrinsic_products hW hV hw hWw hVw Q P hMono)
  rwa [hB] at h

private theorem no_tail_source_band_read {N p j : ℕ} (D : NoTailRead N)
    (h : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

/-- The full original forward source window supplies its exact live or zero
residue with the original coframe. This is the source half of the live-pair
calibration, at every genuine internal grid and not just the chosen first
live marker. -/
theorem ordinary_no_tail_forward_source_reference {ω : MarkedInner} {D : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hTop : (cellProfile (ω.compose D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {j : ℕ} (hj : 0 < j) (hjM : j < span D)
    {V : Diagram} (hV : IsConnectedSkew V) (hVw : span V = ω.width)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile V).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2)
    (hMono : noTailPanelMonic (cellProfile ω.W).2 = noTailPanelMonic (cellProfile V).2) :
    let R : NoTailRead N := ⟨ω.compose D, hTop⟩
    let live := Xw D (j : ℤ) ≠ 0
    HasClearedLiveMatrix (noTailTopEval ω.width) α (oneTailBand R ω.period.toNat ω.width j)
      (if live then -coframeTensor ω.width 1 (P.right * P.left) else 0) := by
  classical
  intro R live
  let w := ω.width
  let p := ω.period.toNat
  let F := ω.compose D
  have hF := hω.1.isConnectedSkew_compose hD
  have hW := hω.nonemptyMark.2.1
  have hpZ : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwZ : (w : ℤ) = ω.widthZ := rfl
  have hw : 0 < w := by exact_mod_cast (show (0 : ℤ) < w by rw [hwZ]; exact hω.width_pos)
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < p by rw [hwZ, hpZ]; exact hω.width_lt_period)
  have ha₀ : 0 < j * p := Nat.mul_pos hj (by omega)
  have h : j * p + (w + 1) ≤ N + 1 := by
    have hs := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hjM)
    rw [Nat.succ_mul] at hs
    change N + 1 = span D * p + w at hN
    omega
  obtain ⟨_, cf, _⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hL : HasPhysicalSquareCutBefore F (j * p) := cf.1 j hj hjM.le
  have hR : HasPhysicalSquareCutBefore F (j * p + (w + 1)) := by
    simpa only [Nat.add_assoc] using cf.2 j hjM
  obtain ⟨hCap, _⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hF rfl
  obtain ⟨hCapNative, _⟩ := ordinary_no_tail_source_cap_pair hω ha hp hph hD
  by_cases he : Xw D (j : ℤ) = 0
  · rw [ite_eq_right (show ¬ live from fun h' => h' he)]
    apply ordinary_no_tail_zero_window_cleared R hN hw hwp cf hj hjM α
    rw [no_tail_source_band_read R h]
    change emptyRibbonPhysicalQ (ω.compose D) hTop (strideWindow h 0)
      (strideWindow h (Fin.last w)) = 0
    simpa only [ite_eq_left he] using
      ordinary_no_tail_source_panel_top hω ha hp hph hD hI hj hjM hTop h
  · rw [ite_eq_left (show live from he), no_tail_source_band_read R h]
    exact ordinary_no_tail_source_native_panel_residue R hF ha₀ hw h hL hR hCap.2.2 hCap.1 hW rfl
      hV hVw hCapNative (ordinary_no_tail_source_live_words hω ha hp hph hD hI hj hjM he) P hα hMono

end SkewRestorationBash
