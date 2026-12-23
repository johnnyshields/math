/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.DivisorSampling

/-!
# The last residue copy

The graph assertion following `cor:short-test`, `sec:residues` of
`shields-2026-skew-ribbon-cuts.tex`. A residue with fewer vertices than the zero
residue uses the sampled graph at its own total.
-/
namespace SkewRibbonCuts
open Finset

lemma reach_copy_inv {d r t x y : ℕ} {A : Finset ℕ} (hd : 0 < d) (hr : r < d)
    (path : Reach (A.image (d * ·)) t (r + d * x) y) :
    ∃ b, y = r + d*b ∧ Reach A ((t-r)/d) x b := by
  have bound (b : ℕ) (h : r + d*b ≤ t) : b ≤ (t-r)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm]; omega
  induction path with
  | refl => exact ⟨x,rfl,.refl⟩
  | @tail z y _ h ih =>
    obtain ⟨b,rfl,p⟩ := ih
    obtain ⟨hz,hy,w,hw,eq⟩ := h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hw
    rcases eq with eq | eq
    · have he : y = r + d*(b+s) := by rw [Nat.mul_add]; omega
      exact ⟨b+s,he,p.tail ⟨bound _ hz,bound _ (he ▸ hy),s,hs,.inl rfl⟩⟩
    · have hsb : s ≤ b := by
        by_contra! hlt
        have ht := Nat.mul_le_mul_left d hlt
        rw [Nat.mul_succ] at ht
        omega
      have he : y = r + d*(b-s) := by
        have hmul := congrArg (d * ·) (Nat.sub_add_cancel hsb)
        rw [Nat.mul_add] at hmul
        omega
      exact ⟨b-s,he,p.tail ⟨bound _ hz,bound _ (he ▸ hy),s,hs,.inr (Nat.sub_add_cancel hsb)⟩⟩

/-- On residue `r` the total is `(t-r)/d`, not `t/d`. -/
theorem finest_residue_copy {d n t r : ℕ} {P Q : Finset ℕ} (hd : 0 < d)
    (h : PositionHyp (d * n) P Q) (hD : d ∣ commonInnerWeight (d * n) P Q)
    (ht : t < d * n) (hr : r < d) (hrt : r ≤ t) (x y : ℕ) :
    finest P Q t (r + d*x) (r + d*y) ↔
      finest (sampleCuts d n P) (sampleCuts d n Q) ((t-r)/d) x y := by
  unfold finest
  rw [births_sample_of_dvd hd h hD ht,
    ← reach_births_restrict (Nat.div_le_div_right (Nat.sub_le t r) : (t-r)/d ≤ t/d)]
  constructor
  · intro hp
    obtain ⟨b,he,hb⟩ := reach_copy_inv hd hr hp
    rwa [Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)]
  · intro hp
    apply reach_lift_affine _ hp
    have := Nat.mul_div_le (t-r) d
    omega

end SkewRibbonCuts
