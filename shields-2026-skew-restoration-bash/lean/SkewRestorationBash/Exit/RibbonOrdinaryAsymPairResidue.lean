/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly

/-!
# The source's pair residue at a pin

At a pin each reading of the source has its live band or its zero band.  Both live bands have
the residue `-coframeTensor w 1 S₀` for the same series `S₀`, and the zero bands have none, so the
sum has the residue `-c` times that tensor, `c` the number of live readings.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

/-- The sum of two source bands at a pin, each live or zero, has the residue `-c • tensor`. -/
theorem source_pair_residue_at_pin (e : L[X] →+* K) (α : L) (S₀ : PowerSeries L)
    (Lf Lt Zf Zt : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hLf : HasClearedLiveMatrix e α Lf (-coframeTensor w 1 S₀))
    (hLt : HasClearedLiveMatrix e α Lt (-coframeTensor w 1 S₀))
    (hZf : HasClearedLiveMatrix e α Zf 0) (hZt : HasClearedLiveMatrix e α Zt 0)
    (b₀ b₁ : Bool) :
    HasClearedLiveMatrix e α ((if b₀ then Lf else Zf) + (if b₁ then Lt else Zt))
      ((-(((if b₀ then 1 else 0) + (if b₁ then 1 else 0) : ℕ) : L)) • coframeTensor w 1 S₀) := by
  have hadd := cleared_live_matrix_add e α (Q₁ := if b₀ then Lf else Zf)
    (Q₂ := if b₁ then Lt else Zt)
    (V₁ := if b₀ then -coframeTensor w 1 S₀ else 0)
    (V₂ := if b₁ then -coframeTensor w 1 S₀ else 0)
    (by cases b₀ <;> simp [hLf, hZf]) (by cases b₁ <;> simp [hLt, hZt])
  convert hadd using 1
  cases b₀ <;> cases b₁ <;> ext i j <;> simp <;> ring

end SkewRestorationBash
