/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricPrivateGeometry
import SkewRestorationBash.OrdinaryBalancedPrivate

/-!
# The original source of the balanced private observations

On each original directed source the compiler repeats the two private words.
The cut-window comparison therefore repeats the whole normalized private
square, not only its support or its characteristic polynomial.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner

/-- The literal private windows at the original source all equal the first
window in their own original reading, with the original whole gauges. -/
theorem ordinary_balanced_source_private_windows
    {ω : MarkedInner} {D : Diagram} {s t : ℤ} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cF : OrdinaryRibbonGridCuts (ω.compose D) (span D) ω.period.toNat ω.width)
    (cFr : OrdinaryRibbonGridCuts (rotate (ω.compose D)) (span D) ω.period.toNat ω.width) :
    let F := ω.compose D
    let f := oneTailOriginalRead F (hω.1.isConnectedSkew_compose hD) hNF
    let w := ω.width
    let p := ω.period.toNat
    ∀ σ j, j < span D →
      noTailWindow (f σ) (w + 1 + j * p) (p - w - 1) = noTailWindow (f σ) (w + 1) (p - w - 1) := by
  intro F f w p σ j hj
  let a := w + 1
  let d := p - w - 1
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < (p : ℤ) by
      change ω.widthZ < (ω.period.toNat : ℤ)
      rw [hω.1.period_toNat_cast]
      exact hω.width_lt_period)
  have hRight (k : ℕ) : a + k * p + d = (k + 1) * p := by
    rw [Nat.add_mul, one_mul]
    dsimp only [a, d]
    omega
  have hBound (k : ℕ) (hk : k < span D) : a + k * p + d ≤ N + 1 := by
    rw [hRight, hN]
    exact (Nat.mul_le_mul_right p (Nat.succ_le_of_lt hk)).trans (Nat.le_add_right _ _)
  have hc : IsConnectedSkew (f σ).diagram := by
    cases σ
    · exact hω.1.isConnectedSkew_compose hD
    · exact isConnectedSkew_rotate (hω.1.isConnectedSkew_compose hD)
  have cg : OrdinaryRibbonGridCuts (f σ).diagram (span D) p w := by
    cases σ
    · exact cF
    · exact cFr
  have hCuts (k : ℕ) (hk : k < span D) :
      HasPhysicalSquareCutBefore (f σ).diagram (a + k * p) ∧
        HasPhysicalSquareCutBefore (f σ).diagram (a + k * p + d) := by
    constructor
    · rw [show a + k * p = k * p + w + 1 by dsimp only [a]; omega]
      exact cg.2 k hk
    · rw [hRight]
      exact cg.1 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_le_of_lt hk)
  have hWord (i : Fin d) :
      Xw (f σ).diagram ((a + j * p + i.val : ℕ) : ℤ) = Xw (f σ).diagram ((a + i.val : ℕ) : ℤ) ∧
      Yw (f σ).diagram ((a + j * p + i.val : ℕ) : ℤ) = Yw (f σ).diagram ((a + i.val : ℕ) : ℤ) := by
    cases σ
    · exact private_source_words hω hp hph hD hj i
    · let i' : Fin (ω.rotate.period.toNat - ω.rotate.width - 1) :=
        ⟨i.val, by simpa only [MarkedInner.period_rotate, MarkedInner.width_rotate] using i.isLt⟩
      have hr := private_source_words hω.rotate (by simpa only [MarkedInner.period_rotate] using hp)
        (hω.isPhases_rotate hph) (isConnectedSkew_rotate hD)
        (by simpa only [span_rotate] using hj) i'
      dsimp only at hr
      rw [MarkedInner.rotate_compose hD.2.1 ω] at hr
      change Xw (rotate (ω.compose D)) ((ω.width + 1 + j * ω.period.toNat + i.val : ℕ) : ℤ) =
          Xw (rotate (ω.compose D)) ((ω.width + 1 + i.val : ℕ) : ℤ) ∧
        Yw (rotate (ω.compose D)) ((ω.width + 1 + j * ω.period.toNat + i.val : ℕ) : ℤ) =
          Yw (rotate (ω.compose D)) ((ω.width + 1 + i.val : ℕ) : ℤ)
      simpa only [i', MarkedInner.period_rotate, MarkedInner.width_rotate] using hr
  have hPos : 0 < span D := lt_of_le_of_lt (Nat.zero_le j) hj
  have hBase : a + d ≤ N + 1 := by simpa only [zero_mul, add_zero] using hBound 0 hPos
  have cut₀ := hCuts 0 hPos
  simp only [zero_mul, add_zero] at cut₀
  have cutⱼ := hCuts j hj
  have he := no_tail_word_window_eq (f σ).diagram hc (f σ).top (hBound j hj) hBase
    (by dsimp only [a]; omega) (by dsimp only [a]; omega) cutⱼ.1 cutⱼ.2 cut₀.1 cut₀.2 hWord
  change noTailWindow (f σ) (a + j * p) d = noTailWindow (f σ) a d
  simpa only [noTailWindow, dite_eq_left (hBound j hj), dite_eq_left hBase, NoTailRead.Q] using he

/-- The actual source compiler supplies both private trace paths of the unchanged
mate at the original period. No separate repeat or asymmetric observation is required. -/
theorem ordinary_balanced_private_traces_of_compiler
    {ω : MarkedInner} {D H : Diagram} {s t : ℤ} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hM : 2 ≤ span D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1) :
    let w := ω.width
    let p := ω.period.toNat
    let h := oneTailOriginalRead H hH hNH
    let A := fun j => noTailWindow (h false) (w + 1 + j * p) (p - w - 1)
    let c := fun u q => noTailConnection (h false) (u * p) q 0 -
      noTailConnection (h true) (u * p) q 0
    BalancedPrivateTraces A c (span D) w := by
  intro w p h A c
  have hF := hω.1.isConnectedSkew_compose hD
  obtain ⟨hg, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < (p : ℤ) by
      change ω.widthZ < (ω.period.toNat : ℤ)
      rw [hω.1.period_toNat_cast]
      exact hω.width_lt_period)
  have hN : N + 1 = span D * p + w := hNF.symm.trans hg
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hwhole hg hwp cf cfr
  exact ordinary_balanced_private_traces_at_grid hF hH hwhole hNF hNH hN hwp hM cf cfr ch chr
    (ordinary_balanced_source_private_windows hω hp hph hD hNF hN cf cfr)

end SkewRestorationBash
