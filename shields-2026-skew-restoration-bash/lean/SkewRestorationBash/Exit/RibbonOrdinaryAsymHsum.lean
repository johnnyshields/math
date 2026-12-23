/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairResidue
import SkewRestorationBash.Exit.MatchingHeadResidue

/-!
# The sum of the two head residues at a pin

The mate's two bands at a pin sum to the source's two bands.  The source's bands are each live
(residue `-T(1, S₀)`) or zero, so by uniqueness of the cleared residue the two heads' residues
sum to `-c • T(1, S₀)`, with `c` the number of live source readings.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

/-- The residues of the mate's two heads sum to the source's pair residue. -/
theorem hsum_of_bands (e : L[X] →+* K) (he : Function.Injective e) (α : L) (S₀ : PowerSeries L)
    (Lf Lt Zf Zt Qf Qt : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hLf : HasClearedLiveMatrix e α Lf (-coframeTensor w 1 S₀))
    (hLt : HasClearedLiveMatrix e α Lt (-coframeTensor w 1 S₀))
    (hZf : HasClearedLiveMatrix e α Zf 0) (hZt : HasClearedLiveMatrix e α Zt 0)
    (b₀ b₁ : Bool)
    (hpair : Qf + Qt = (if b₀ then Lf else Zf) + (if b₁ then Lt else Zt))
    (Vf Vt : Matrix (Fin (w + 1)) (Fin (w + 1)) L)
    (hclf : HasClearedLiveMatrix e α Qf Vf) (hclt : HasClearedLiveMatrix e α Qt Vt) :
    Vf + Vt = (-(((if b₀ then 1 else 0) + (if b₁ then 1 else 0) : ℕ) : L)) •
      coframeTensor w 1 S₀ := by
  have hF := source_pair_residue_at_pin e α S₀ Lf Lt Zf Zt hLf hLt hZf hZt b₀ b₁
  have hadd := cleared_live_matrix_add e α hclf hclt
  rw [hpair] at hadd
  exact cleared_live_matrix_unique e he α hadd hF

open Classical in
/-- The number of nonzero head residues at a pin is the number of live source readings. -/
theorem head_count_at_pin [CharZero L] (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (S₀ : PowerSeries L) (hS : PowerSeries.constantCoeff S₀ = 1)
    (Lf Lt Zf Zt Qf Qt : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hLf : HasClearedLiveMatrix e α Lf (-coframeTensor w 1 S₀))
    (hLt : HasClearedLiveMatrix e α Lt (-coframeTensor w 1 S₀))
    (hZf : HasClearedLiveMatrix e α Zf 0) (hZt : HasClearedLiveMatrix e α Zt 0)
    (b₀ b₁ : Bool)
    (hpair : Qf + Qt = (if b₀ then Lf else Zf) + (if b₁ then Lt else Zt))
    (Vf Vt : Matrix (Fin (w + 1)) (Fin (w + 1)) L)
    (hclf : HasClearedLiveMatrix e α Qf Vf) (hclt : HasClearedLiveMatrix e α Qt Vt)
    (hformf : Vf = 0 ∨ ∃ u v : PowerSeries L, PowerSeries.constantCoeff u = 1 ∧
      PowerSeries.constantCoeff v = 1 ∧ Vf = -coframeTensor w u v)
    (hformt : Vt = 0 ∨ ∃ u v : PowerSeries L, PowerSeries.constantCoeff u = 1 ∧
      PowerSeries.constantCoeff v = 1 ∧ Vt = -coframeTensor w u v) :
    (Finset.univ.filter fun σ : Bool => (if σ then Vt else Vf) ≠ 0).card =
      ((if b₀ then 1 else 0) + (if b₁ then 1 else 0) : ℕ) := by
  have hF := source_pair_residue_at_pin e α S₀ Lf Lt Zf Zt hLf hLt hZf hZt b₀ b₁
  have hsum := hsum_of_bands e he α S₀ Lf Lt Zf Zt Qf Qt hLf hLt hZf hZt b₀ b₁ hpair Vf Vt hclf hclt
  have hadd := cleared_live_matrix_add e α hclf hclt
  rw [hsum] at hadd
  refine matching_head_count e he α _ (Qf + Qt) (fun σ : Bool => if σ then Qt else Qf)
    (fun σ : Bool => if σ then Vt else Vf) S₀ hS hadd (fun σ => by cases σ; exact hclf; exact hclt) ?_
    (fun σ => by cases σ; exact hformf; exact hformt)
  rw [Fintype.sum_bool]
  simp [add_comm]

end SkewRestorationBash
