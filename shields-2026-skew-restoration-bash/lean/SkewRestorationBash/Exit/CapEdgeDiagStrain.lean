/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.WindowEntryForm
import SkewRestorationBash.Exit.PoleOfEntries
import SkewRestorationBash.Exit.CapEdgeEnergy

/-!
# A diagonal strain with no pole vanishes, on one edge

For two windows `a` and `b` of a read with the change `A_b - A_a` having upper support at most
`B > 0`, and the energy identity `∑ x² = cc ∑ x` on the offset-`B` diagonal for a coefficient `cc`
that is the image of an element `ccA` of the original rational field: if at every selected prime of
a connected diagram either `ccA` is regular or every offset-`B` entry is regular, then every
offset-`B` entry of the change is zero.  This is `window_diag_strain_zero` for a single edge with
the energy identity supplied directly, so that the edge from the cap window to the first marked band
is covered: "The residue at \(\pi\) was already zero.  The remaining polynomial has homogeneous raw
weight \(-d\), hence is zero" (`subsec:private-suffix-e31`).

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
  SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **A diagonal strain on one edge with no pole vanishes.** -/
theorem edge_diag_strain_zero {N w' a b B : ℕ} (R : NoTailRead N)
    (ha : a + (w' + 1) ≤ N + 1) (hb : b + (w' + 1) ≤ N + 1)
    (a₀ : HasPhysicalSquareCutBefore R.diagram a)
    (a₁ : HasPhysicalSquareCutBefore R.diagram (a + (w' + 1)))
    (b₀ : HasPhysicalSquareCutBefore R.diagram b)
    (b₁ : HasPhysicalSquareCutBefore R.diagram (b + (w' + 1)))
    (hB0 : 0 < B) (hBd : B < w' + 1)
    (hUpper : BalancedPrivateUpperCut B (noTailWindow R b (w' + 1) - noTailWindow R a (w' + 1)))
    (cc : CohField) (ccA : actualField) (hccA : positiveRawEmbedding ccA = cc)
    (hid : ∑ i : Fin (w' + 1),
        ((ordinaryStrideShift CohField (w' + 1) B *
          (noTailWindow R b (w' + 1) - noTailWindow R a (w' + 1))) i i) ^ 2 =
      cc * ∑ i : Fin (w' + 1), (ordinaryStrideShift CohField (w' + 1) B *
          (noTailWindow R b (w' + 1) - noTailWindow R a (w' + 1))) i i)
    (hreg : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (c : SelectedCoordinate P hP),
      (∃ z, c.regularEmbedding z = ccA) ∨
        ∀ i k : Fin (w' + 1), k.val = i.val + B →
          ∃ z, positiveRawEmbedding (c.regularEmbedding z) =
            (noTailWindow R b (w' + 1) - noTailWindow R a (w' + 1)) i k) :
    ∀ i k : Fin (w' + 1), k.val = i.val + B →
      (noTailWindow R b (w' + 1) - noTailWindow R a (w' + 1)) i k = 0 := by
  classical
  set T := ordinaryStrideShift CohField (w' + 1) B with hT
  set Δ := noTailWindow R b (w' + 1) - noTailWindow R a (w' + 1) with hΔ
  let det := (properJT R).det
  have hent : ∀ j : Fin (w' + 1), ∃ Num : Lambda,
      (T * Δ) j j = positiveRawEmbedding (originalMap Num / originalMap det) ∧
      (∀ d : ℕ, (d : ℤ) = properWeight R - B → IsWeightedHomogeneous rawWeight Num d) ∧
      (properWeight R - B < 0 → Num = 0) := by
    intro j
    by_cases hj : B ≤ j.val
    · have hisz : j.val - B < w' + 1 := by have := j.isLt; omega
      obtain ⟨Num, h1, h2, h3⟩ := window_entry_form R ha hb a₀ a₁ b₀ b₁ hUpper
        ⟨j.val - B, hisz⟩ j (by simp only; omega)
      refine ⟨Num, ?_, h2, h3⟩
      rw [capShift_mul_apply B Δ j ⟨j.val - B, hisz⟩ j (by simp only; omega)]
      exact h1
    · refine ⟨0, ?_, fun d _ => isWeightedHomogeneous_zero _ _ _, fun _ => rfl⟩
      rw [capShift_mul_apply_lt B Δ j j (by omega)]
      simp
  choose Xn hXe hXh hXneg using hent
  let x : Fin (w' + 1) → actualField := fun j => originalMap (Xn j) / originalMap det
  have hid' : ∑ j : Fin (w' + 1), x j ^ 2 = ccA * ∑ j, x j := by
    apply positiveRawEmbedding.injective
    have hq : ∀ j : Fin (w' + 1), positiveRawEmbedding (x j) = (T * Δ) j j :=
      fun j => (hXe j).symm
    simp only [map_sum, map_pow, map_mul, hccA, hq]
    exact hid
  have hX0 : ∀ j : Fin (w' + 1), Xn j = 0 := by
    by_cases hneg : properWeight R - B < 0
    · exact fun j => hXneg j hneg
    push Not at hneg
    obtain ⟨comps, p, hdetp, hprime, hsel, hdet0⟩ := properDet_factor R
    have hpw : 0 ≤ properWeight R := by omega
    have hn : (((properWeight R - B).toNat : ℕ) : ℤ) = properWeight R - B :=
      Int.toNat_of_nonneg hneg
    have hm : (((properWeight R).toNat : ℕ) : ℤ) = properWeight R := Int.toNat_of_nonneg hpw
    have hnm : (properWeight R - B).toNat < (properWeight R).toNat := by omega
    have hdetW : IsWeightedHomogeneous rawWeight det (properWeight R).toNat :=
      det_hh_weighted (wholeProperRowFlags (cellProfile R.diagram).2)
        (wholeProperColFlags (cellProfile R.diagram).2) _ hm
    have hX : ∀ j ∈ (Finset.univ : Finset (Fin (w' + 1))),
        IsWeightedHomogeneous rawWeight (Xn j) (properWeight R - B).toNat :=
      fun j _ => hXh j _ hn
    have key := strain_vanishes Finset.univ (fun j : Fin (w' + 1) => Xn j) det
      hdetW hX hnm comps p hprime hdetp hsel ccA hid' (by
        intro C hC D hD c hcD
        rcases hreg D hD c with h | h
        · exact Or.inl h
        · right
          intro j _
          by_cases hk : B ≤ j.val
          · have hisz : j.val - B < w' + 1 := by have := j.isLt; omega
            obtain ⟨z, hz⟩ := h ⟨j.val - B, hisz⟩ j (by simp only; omega)
            refine ⟨z, ?_⟩
            apply positiveRawEmbedding.injective
            rw [hz]
            have := hXe j
            rw [capShift_mul_apply B Δ j ⟨j.val - B, hisz⟩ j (by simp only; omega)] at this
            exact this
          · refine ⟨0, ?_⟩
            apply positiveRawEmbedding.injective
            have := hXe j
            rw [capShift_mul_apply_lt B Δ j j (by omega)] at this
            rw [map_zero, map_zero]
            exact this)
    exact fun j => key j (Finset.mem_univ j)
  intro i k hik
  have h1 := hXe k
  rw [hX0 k, map_zero, zero_div, map_zero, capShift_mul_apply B Δ k i k hik] at h1
  exact h1

end SkewRestorationBash
