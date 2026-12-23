/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFrames

/-!
# Reflection of the source bits

For a ribbon outer diagram the turned reading at a coarse step is the forward reading at the
reflected step.  Hence the signed source allocation is odd under \(t \mapsto M - t\).
-/

namespace SkewRestorationBash

open SkewGluing

/-- The closed row word of the turned ribbon at \(k\) is that of the forward ribbon at \(M - k\). -/
theorem ribbon_Xw_rotate {D : Diagram} (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {k : ℤ} (h1 : 1 ≤ k) (h2 : k < span D) :
    Xw (rotate D) k = Xw D ((span D : ℤ) - k) := by
  have hr : (span (rotate D) : ℤ) = span D := by rw [span_rotate]
  rw [Xw_of_mem (P := rotate D) h1 (by omega), Xw_of_mem (P := D) (by omega) (by omega),
    wordB_rotate hD,
    ← SkewRibbonPeriod.words_eq_of_ribbon hD hI (k := (span D : ℤ) - k) (by omega) (by omega)]

/-- The turned source bit at a coarse step is the forward bit at the reflected step. -/
theorem ordinary_source_live_bit_reflect {D : Diagram} (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {k : ℕ} (hk : 0 < k) (hkM : k < span D) :
    ordinarySourceLiveBit (rotate D) k = ordinarySourceLiveBit D ((span D : ℤ) - k) := by
  unfold ordinarySourceLiveBit
  rw [ribbon_Xw_rotate hD hI (by exact_mod_cast hk) (by exact_mod_cast hkM)]

/-- The signed source allocation of a ribbon outer is odd under the stride reflection. -/
theorem ordinary_signed_source_bit_odd {D : Diagram} (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {t : ℕ} (ht : 0 < t) (htM : t < span D) :
    eloopSignedBit (fun σ j => ordinarySourceLiveBit (if σ then rotate D else D) j)
        (span D - t) =
      -eloopSignedBit (fun σ j => ordinarySourceLiveBit (if σ then rotate D else D) j) t := by
  have h1 := ordinary_source_live_bit_reflect hD hI ht htM
  have h2 := ordinary_source_live_bit_reflect hD hI (k := span D - t) (by omega) (by omega)
  have e1 : ((span D : ℤ) - ((span D - t : ℕ) : ℤ)) = (t : ℤ) := by omega
  rw [e1] at h2
  have e2 : ((span D : ℤ) - t) = ((span D - t : ℕ) : ℤ) := by omega
  rw [e2] at h1
  unfold eloopSignedBit
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [h1, h2]
  ring

end SkewRestorationBash
