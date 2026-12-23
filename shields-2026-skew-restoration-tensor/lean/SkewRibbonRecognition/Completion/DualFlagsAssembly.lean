-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/DualFlagsAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/DualFlagsAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/DualFlagsAssembly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.DualNullVector
import SkewRibbonRecognition.Completion.NatRowsImage
import SkewRibbonRecognition.Comparison.OrdPinDualRows

/-!
# Assembling the dual left-record flags

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`.  The
row partition `X† = A ∪ r + (A ∩ [0, v]) ∪ {r + t}` of the antitranspose
(`dual_rows_partition`) with `A` the native rows becomes the two sum identities of
`DualLeftRecordFlags` for the mark set `W = {t} ∪ (A ∩ [0, v])`.

* `partition_sums`: `hsum` and `hX` from a row partition, for an injective listing `B₀`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

section Sums

variable {K : Type*} [AddCommMonoid K] {k : ℕ}

theorem partition_sums (B₀ : Fin k → ℤ) (hB : Function.Injective B₀) (r v t : ℤ)
    (A Bs X : Finset ℤ) (hA : A = Finset.univ.image B₀)
    (hBs : Bs = (A.filter fun w => w ≤ v).image (fun w => r + w))
    (hd1 : Disjoint A Bs) (hd2 : Disjoint (A ∪ Bs) {r + t})
    (hX : X = (A ∪ Bs) ∪ {r + t}) (htA : t ∉ A) (f : ℤ → K) :
    (∑ x ∈ X, f x = ∑ b, f (B₀ b) + ∑ w ∈ insert t (A.filter fun w => w ≤ v), f (r + w)) ∧
      (∑ w ∈ insert t (A.filter fun w => w ≤ v), f w =
        f t + ∑ b, if B₀ b ≤ v then f (B₀ b) else 0) := by
  classical
  have hnt : t ∉ A.filter fun w => w ≤ v := fun h => htA (Finset.mem_filter.mp h).1
  have hrt : r + t ∉ A ∪ Bs := fun h => Finset.disjoint_left.mp hd2 h (Finset.mem_singleton_self _)
  have hAsum : ∑ x ∈ A, f x = ∑ b, f (B₀ b) := by
    rw [hA, Finset.sum_image (fun a _ b _ h => hB h)]
  have hBsum : ∑ x ∈ Bs, f x = ∑ w ∈ A.filter (fun w => w ≤ v), f (r + w) := by
    rw [hBs, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  have hfilt : ∑ w ∈ A.filter (fun w => w ≤ v), f w = ∑ b, if B₀ b ≤ v then f (B₀ b) else 0 := by
    rw [Finset.sum_filter, hA, Finset.sum_image (fun a _ b _ h => hB h)]
  refine ⟨?_, ?_⟩
  · rw [hX, Finset.sum_union (by simpa using hrt), Finset.sum_union hd1, Finset.sum_singleton,
      hAsum, hBsum, Finset.sum_insert hnt]
    abel
  · rw [Finset.sum_insert hnt, hfilt]

end Sums

end SkewRibbonRecognition.Comparison
