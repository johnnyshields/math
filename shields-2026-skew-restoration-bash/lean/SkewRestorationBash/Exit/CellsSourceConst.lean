/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFreeRegular
import SkewRestorationBash.Exit.CellsEntranceFinal

/-!
# The source head window at a zero/zero grid is the native zero model

At a grid `g` of the source `η.compose C` where both coarse words vanish (`X_C(g) = Y_C(g) = 0`, the
double-free source zero/zero pair) and the source read is free, the head window is the native zero
model `N.zeroModel`, independent of `g`: the source windows are constant along the grids where the
pair is zero/zero.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem source_head_window_zero {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp2 : 2 ≤ η.period) {C F : Diagram} (hC : IsConnectedSkew C)
    (hFe : F = η.compose C) {w : ℕ} (hwη : η.width = w)
    {n g : ℕ} (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hg1 : 1 ≤ g) (hgC : g ≤ span C)
    (hw : g * η.period.toNat + 0 + (w + 1) ≤ n + 1)
    (N : H8NativeRead w) (tN : NativeZeroTable η s t N)
    (hGauge : ∀ k ≤ w,
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hX : Xw C (g : ℤ) = 0) (hY : Yw C (g : ℤ) = 0)
    (hfree : FreeAt F η.period.toNat w g) :
    headWin hFT η.period.toNat w g = N.zeroModel := by
  subst hFe
  subst hwη
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.1.period_pos.le
  have hp : 0 < η.period.toNat := by omega
  obtain ⟨hf0, h₀, h₁⟩ := hfree
  refine headWin_eq_zeroModel hg1 hp hF hFT hw N hGauge hf0 h₀ h₁ ?_
  intro i
  have hxw : (i.val : ℤ) ≤ η.widthZ := by
    have := Nat.le_of_lt_succ i.isLt
    change (i.val : ℤ) ≤ (η.width : ℤ)
    exact_mod_cast this
  have hw' := native_grid_all_closed_words hη hph hp2 hC (j := (g : ℤ)) (x := (i.val : ℤ))
    (by positivity) (by exact_mod_cast hgC) (by positivity) hxw
  have e : (((g * η.period.toNat + 0 + i.val : ℕ)) : ℤ) = (g : ℤ) * η.period + (i.val : ℤ) := by
    push_cast; rw [hpz]; ring
  rw [e, hw'.1, hw'.2, hX, hY]
  exact ⟨(tN i).1, (tN i).2⟩

/-- The half-turn of the source at a zero/zero grid of the half-turned outer. -/
theorem source_head_window_zero_rotate {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp2 : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C)
    {n g : ℕ} (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hg1 : 1 ≤ g) (hgC : g ≤ span C)
    (hw : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (O : H8NativeRead η.width)
    (tO : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O)
    (hGauge : ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 hFrT).coefficients k =
        PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (hX : Xw (rotate C) (g : ℤ) = 0) (hY : Yw (rotate C) (g : ℤ) = 0)
    (hfree : FreeAt (rotate (η.compose C)) η.period.toNat η.width g) :
    headWin hFrT η.period.toNat η.width g = O.zeroModel := by
  have hηr : η.rotate.IsLegalNonempty := hη.rotate
  have hphr : η.rotate.IsPhases (η.widthZ - t) (η.widthZ - s) := hη.isPhases_rotate hph
  have hwr : η.rotate.width = η.width := MarkedInner.width_rotate η
  have hCr : IsConnectedSkew (rotate C) := isConnectedSkew_rotate hC
  have hFe : rotate (η.compose C) = η.rotate.compose (rotate C) :=
    (MarkedInner.rotate_compose hC.2.1 η).symm
  exact source_head_window_zero (η := η.rotate) hηr hphr (by exact hp2) hCr hFe hwr (n := n) (g := g)
    hFrT hg1 (by rw [span_rotate]; exact hgC) hw O tO hGauge hX hY hfree

end SkewRestorationBash
