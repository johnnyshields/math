/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPairWeight
import SkewRestorationBash.Exit.MixedSourceCapFlags
import SkewRestorationBash.Exit.MixedHeadReflect
import SkewRestorationBash.BalancedCapRank

/-!
# The paired raw weight identity of the mixed (c) mate

`subsec:two-mixed-tails-e51`: "The determinants' paired raw weights give \(t'+w-s'=t+w-s\), by the
two literal cap moves just proved."  The mate's two caps have the paired weight of the source's
(`actual_cap_weight_sum_eq`), and the source's two first caps weigh
\(2\,\mathrm{wt}(X,Y)-s+t-w\) in terms of the flags \((X,Y)\) of the mark.  With the mate heads of
the same weight as the source zero board, this is `hweight` of
`mixed_mark_flags_of_cap_moves`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

private theorem weight_reflect_sum (S : Finset ℤ) (w : ℤ) :
    ∑ i ∈ mixedReflectFlags w S, i = w * S.card - ∑ i ∈ S, i := by
  have hInj : Function.Injective (fun i : ℤ => w - i) := fun a b h => by
    change w - a = w - b at h; omega
  unfold mixedReflectFlags
  rw [Finset.sum_image (fun a _ b _ h => hInj h), Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_comm]

/-- The common reflection of equal-rank flag lists preserves the weight. -/
theorem mixedFlagWeight_reflect {X Y : Finset ℤ} (h : X.card = Y.card) (w : ℤ) :
    mixedFlagWeight (mixedReflectFlags w Y) (mixedReflectFlags w X) = mixedFlagWeight X Y := by
  unfold mixedFlagWeight
  rw [weight_reflect_sum, weight_reflect_sum, h]
  ring

/-- The weight of integer flags is the weight of the Fin-flags they come from. -/
theorem mixedFlagWeight_cast {w : ℕ} (R C : Finset (Fin (w + 1))) :
    mixedFlagWeight (R.image fun i => (i.val : ℤ)) (C.image fun i => (i.val : ℤ)) =
      (∑ i ∈ R, (i.val : ℤ)) - ∑ i ∈ C, (i.val : ℤ) := by
  have hinj : Function.Injective (fun i : Fin (w + 1) => (i.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  unfold mixedFlagWeight
  rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_image (fun a _ b _ h => hinj h)]

/-- **The weight of the first two caps of the mixed (c) source.** -/
theorem mixed_c_source_cap_weights {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {N : ℕ}
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwN : χ.ω.width < N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    ((∑ i ∈ (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).rows, (i.val : ℤ)) -
          ∑ i ∈ (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).cols, (i.val : ℤ)) +
        ((∑ i ∈ (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).rows,
            (i.val : ℤ)) -
          ∑ i ∈ (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).cols,
            (i.val : ℤ)) =
      2 * mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) - s + t - (χ.ω.width : ℤ) := by
  classical
  obtain ⟨e1, e2, e3, e4⟩ := mixed_c_source_cap_flags hχ hW hc hph hF hNF hFTop hwN hcut hcutr
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hw : span χ.ω.W = χ.ω.width := rfl
  have hwz : χ.ω.widthZ = (span χ.ω.W : ℤ) := rfl
  have hwc : (χ.ω.width : ℤ) = (span χ.ω.W : ℤ) := rfl
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hcard := card_betaX_eq_card_betaY χ.ω.W
  have hspW := span_pos hWc
  have hph1 := hph.1
  have hph2 := hph.2.1
  have hph3 := hph.2.2.1
  have hph4 := hph.2.2.2.1
  have hsX : s ∈ betaX χ.ω.W := (native_beta_words hWc (by omega) (by omega)).1.mpr hXs
  have htX : t ∉ betaX χ.ω.W := fun h => by
    have := (native_beta_words hWc hph3 (by omega)).1.mp h
    omega
  have hwX : (χ.ω.width : ℤ) ∈ betaX χ.ω.W := by
    refine (native_beta_words hWc (by omega) (by omega)).1.mpr ?_
    have := Xw_span (P := χ.ω.W) hspW
    rwa [hw] at this
  have h0Y : (0 : ℤ) ∈ betaY χ.ω.W :=
    (native_beta_words hWc le_rfl (by omega)).2.mpr (Yw_zero _)
  have c1 := mixedFlagWeight_cast (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).rows
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).cols
  have c2 := mixedFlagWeight_cast
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).rows
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).cols
  beta_reduce at e1 e2 e3 e4
  rw [e1, e2] at c1
  rw [e3, e4] at c2
  rw [← c1, ← c2]
  have a1 : mixedFlagWeight ((betaX χ.ω.W).erase s) ((betaY χ.ω.W).erase 0) =
      mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) - s := by
    have hx := Finset.sum_erase_add (betaX χ.ω.W) (fun i : ℤ => i) hsX
    have hy := Finset.sum_erase_add (betaY χ.ω.W) (fun i : ℤ => i) h0Y
    unfold mixedFlagWeight
    omega
  have hZ : ((insert t (betaX χ.ω.W)).erase (χ.ω.width : ℤ)).card = (betaX χ.ω.W).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hwX), Finset.card_insert_of_notMem htX]
    omega
  have hZs : ∑ i ∈ (insert t (betaX χ.ω.W)).erase (χ.ω.width : ℤ), i =
      ∑ i ∈ betaX χ.ω.W, i + t - χ.ω.width := by
    have h1 := Finset.sum_erase_add (insert t (betaX χ.ω.W)) (fun i : ℤ => i)
      (Finset.mem_insert_of_mem hwX)
    rw [Finset.sum_insert htX] at h1
    omega
  rw [a1]
  unfold mixedFlagWeight
  rw [weight_reflect_sum, weight_reflect_sum, hZ, hZs, ← hcard]
  ring

end SkewRestorationBash
