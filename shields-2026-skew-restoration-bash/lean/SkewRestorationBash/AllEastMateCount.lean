/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.AllEastSourceLists
import SkewRestorationBash.AllEastCapCount

/-!
# The mate's turned reading has at most as many starts below the terminal start as the source

For an all-east source `F = ω.compose D` with a terminal start `c` of the forward reading, at the
prime of span `w - c`, every connected `H` of the same cell function has, in its turned reading, at
most as many starts at or below `c - 1` as the forward reading of `F` has below `c`.  With the
mate's total from the paired cap product this pins the cap counts of the mate to `(n+1, n)`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

theorem all_east_mate_turned_starts_le {N : ℕ} {ω : MarkedInner} {D H : Diagram} {s : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s 0)
    (hcase : ω.case = .a) (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hX1 : Xw D 1 = 0) (hF : IsConnectedSkew (ω.compose D)) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (ω.compose D) = cellSchur H)
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (cB : SelectedCoordinate B hB) (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cW : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (cH : HasPhysicalSquareCutBefore (ω.compose D) (ω.period.toNat + ω.width + 1))
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat))
    {c : ℕ} (hc0 : 0 < c) (hcB : c + CornerGluing.span B = ω.width)
    (hB0 : 0 < CornerGluing.span B)
    (hcL : (c : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)) :
    ((selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate H)).2)).filter
        fun x => decide (x ≤ (c : ℤ) - 1)).length ≤
      ((selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)).filter
          fun x => decide (x < (c : ℤ))).length := by
  classical
  obtain ⟨A, T₁, T₂, hA, hT₁, hT₂, hMinus, hPlus⟩ :=
    all_east_source_lists hω hp2 hph hcase hD hMD hX1 hF hNF hN cp cW cH cM hc0 hcB hB0 hcL
  have hAeq : A = (selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)).filter
        (fun x => decide (x < (c : ℤ))) := by
    have hsortL := selectedNativeBirthStarts_pairwise (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)
    rw [hPlus] at hsortL ⊢
    have hAlt : ∀ a ∈ A, a < (c : ℤ) := fun a ha =>
      (List.pairwise_append.mp hsortL).2.2 a ha c (List.mem_cons_self ..)
    have hT2gt : ∀ a ∈ T₂, (c : ℤ) < a := fun a ha =>
      (List.pairwise_cons.mp (List.pairwise_append.mp hsortL).2.1).1 a ha
    rw [List.filter_append, List.filter_cons]
    have h1 : A.filter (fun x => decide (x < (c : ℤ))) = A :=
      List.filter_eq_self.mpr fun a ha => by simpa using hAlt a ha
    have h2 : T₂.filter (fun x => decide (x < (c : ℤ))) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by simpa using (hT2gt a ha).le
    rw [h1, h2]
    simp
  rw [← hAeq]
  have hsp : (c : ℤ) ≤ (span (ω.compose D) : ℤ) := by
    have : ((N + 1 : ℕ) : ℤ) = ((span D * ω.period.toNat + ω.width : ℕ) : ℤ) := by rw [hN]
    have h2 : (span (ω.compose D) : ℤ) = ((N + 1 : ℕ) : ℤ) := by rw [hNF]
    omega
  exact all_east_mate_turned_filter_le cB hF hH hwhole hA hT₁ hT₂ hMinus hPlus (by exact_mod_cast hc0)
    hsp

end SkewRestorationBash
