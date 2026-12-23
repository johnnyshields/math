-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedPointCoface.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedPointCoface.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedPointCoface.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedResidualsOff
import SkewRibbonRecognition.Cofaces.ActiveSplit
import SkewRibbonRecognition.Cofaces.BaseSupport
import SkewRibbonRecognition.Endpoints.EndpointIncidence
import SkewRibbonPeriod.Empty.SeamWindows

/-!
# The private mixed coface at the two-copy point

In `ph:two-copy-equation` the initial height-one cut of the two-copy diagram
makes the high row and column blocks square. The inverse has no entry across
the cut, so the coface vanishes. The neutral remainder also evaluates to zero
because its numerator vanishes and its denominator survives evaluation.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison SkewCoframeRigidity Matrix
attribute [local instance] Classical.propDecidable

private theorem cofaceZ_zero_of_square_cut {n : ℕ} (P : Profile n) (v : ℕ) (t d : ℤ)
    (ht : t ≤ v) (hd : (v : ℤ) < d)
    (hcard : (Finset.univ.filter fun i => (v : ℤ) + 1 ≤ properRows P i).card =
      (Finset.univ.filter fun i => (v : ℤ) + 1 ≤ properCols P i).card) :
    LamPort.cofaceZΛ P t d = 0 := by
  classical
  unfold LamPort.cofaceZΛ
  split_ifs with h <;> try rfl
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : (v : ℤ) + 1 ≤ properRows P i
  · let T := jtG hΛ (properRows P) (properCols P)
    have hz : T⁻¹ h.choose i = 0 :=
      inv_entry_eq_zero_of_block T (LamPort.proper_det_ne_zeroΛ P)
        (fun i => (v : ℤ) + 1 ≤ properRows P i) (fun j => (v : ℤ) + 1 ≤ properCols P j)
        (by simpa only [Fintype.card_subtype] using hcard)
        (fun b j hb hj => by
          change hΛ (properRows P b - properCols P j) = 0
          exact hΛ_of_neg (by omega)) (by rw [h.choose_spec]; omega) hi
    exact mul_eq_zero.mpr (Or.inl hz)
  · exact mul_eq_zero.mpr (Or.inr (hΛ_of_neg (by omega)))

private theorem twoCopy_cofaceZ_zero {μ : MarkedInner} (hl : μ.IsLegal) {t d : ℤ}
    (ht : t ≤ μ.width) (hd : (μ.width : ℤ) < d) :
    LamPort.cofaceZΛ (cellProfile (twoCopy μ)).2 t d = 0 := by
  have hZ : IsConnectedSkew (twoCopy μ) := hl.isConnectedSkew_compose row2_connected
  obtain ⟨hr, hJ⟩ := period_span hl
  have hv := hl.2.2.1.2
  have hw : (μ.width : ℤ) < μ.period := hv
  have hZspan : (span (twoCopy μ) : ℤ) = 2 * μ.period + μ.width := by
    change (span (μ.compose row2) : ℤ) = _
    rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hwJ : (μ.width : ℤ) < span μ.E := by omega
  have hwZ : μ.width < span (twoCopy μ) := by omega
  have hheight := Endpoints.height_compose_first hl row2_connected
    (j := μ.width) (by positivity) (by omega)
  have hs : heightWord (fun k : ℕ => wordA (twoCopy μ) k)
      (fun k : ℕ => wordB (twoCopy μ) k) μ.width = 1 := by
    rw [SkewRibbonPeriod.heightWord_words hZ hwZ]
    change height (μ.compose row2) (minContent (μ.compose row2) + μ.width) = 1
    rw [hheight, ← hwd_eq_height hl.1.1 (by positivity) hwJ]
    exact (mixed_heights hl).1
  apply cofaceZ_zero_of_square_cut _ μ.width t d ht hd
  simpa only [Nat.cast_add, Nat.cast_one] using
    card_high_eq_of_height hZ (θ := μ.width + 1) (by omega) (by omega) (by simpa using hs)

/-- The private coface remainder vanishes at the amplified point. -/
theorem mixedPointCofaceIdentityOff : MixedPointCofaceIdentityOff := by
  intro n F H χ ψ L s t σ go hb hmf hc hHT hph hσ hpr1 hpr2 hg1 hg2 hz2 hi1
    hM2 p₂ q₂ c0 ev hev hG0 hlet hevq hrem
  obtain ⟨_, hts, hsv, _⟩ := mixed_phases L.legal hc hph
  have hZ := twoCopy_cofaceZ_zero L.legal (t := t) (d := (go.val : ℤ) - L.δ) (by omega) hpr1
  rw [hz2, hi1, map_zero, zero_mul, sub_zero] at hrem
  have hp : p₂ = 0 := by
    have hdiv := div_eq_zero_iff.mp hrem.symm
    rcases hdiv with hp | hq
    · exact (map_eq_zero_iff _ (IsFractionRing.injective (CoordPoly L) _)).mp hp
    · have hq' := (map_eq_zero_iff _ (IsFractionRing.injective (CoordPoly L) _)).mp hq
      exact (hevq (by rw [hq', map_zero])).elim
  unfold MixedRemainderVanishes
  rw [hZ, mul_zero, hp, map_zero, zero_div]

end SkewRibbonRecognition
