/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewParityWord.SignedLastEven.Defs
import SkewParityWord.SignedLastEven.Cast
import SkewParityWord.SignedLastEven.Linear
import SkewParityWord.SignedLastEven.Dictionary

/-!
# The index family of `eq:signed-last-even`

Support for `prop:signed-last-even` in «Cutting at the last even letter» (`sec:reduction`): the
pairs `(S, j)` with `S ⊆ 𝒱`, `|S| = k` and the conditions of the reverse even hop form a finite
index set `FlagPair.resIdx`; the residual flags `D_{j,S}` of the index set all have native row
count `r + k - 1` (`FlagPair.dres`), and both `L_k(B)` and the sum of residual characters are
sums over this index set.  The per-`k` form of `prop:signed-last-even` is
`signedLastEven_eq_iff`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

open Classical in
/-- The index pairs `(S, j)` of `eq:signed-last-even`. -/
noncomputable def FlagPair.resIdx (F : FlagPair N r) (k : ℕ) : Finset (Finset ℕ × ℕ) :=
  (F.vac.powersetCard k ×ˢ range N).filter fun p ↦ F.RevEven p.1 p.2

theorem FlagPair.mem_resIdx {F : FlagPair N r} {k : ℕ} {p : Finset ℕ × ℕ} :
    p ∈ F.resIdx k ↔ (p.1 ⊆ F.vac ∧ p.1.card = k) ∧ p.2 < N ∧ F.RevEven p.1 p.2 := by
  classical
  unfold FlagPair.resIdx
  simp only [mem_filter, mem_product, mem_powersetCard, mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

open Classical in
theorem sum_dite_resIdx {M : Type*} [AddCommMonoid M] (F : FlagPair N r) (k : ℕ)
    (u : ∀ (S : Finset ℕ) (j : ℕ), S ⊆ F.vac → F.RevEven S j → M) :
    (∑ S ∈ F.vac.powersetCard k, ∑ j ∈ range N,
      if h : S ⊆ F.vac ∧ F.RevEven S j then u S j h.1 h.2 else 0) =
    ∑ p : F.resIdx k, u p.1.1 p.1.2 (F.mem_resIdx.1 p.2).1.1 (F.mem_resIdx.1 p.2).2.2 := by
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter_of_ne (p := fun p : Finset ℕ × ℕ ↦ F.RevEven p.1 p.2)]
  · rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp := F.mem_resIdx.1 p.2
    simp only [hp.1.1, hp.2.2, and_self, dite_true]
  · intro p hp hne
    by_contra hc
    apply hne
    simp only [hc, and_false, dite_false]

/-- The residual flags of an index pair, with native row count `r + k - 1`. -/
noncomputable def FlagPair.dres (F : FlagPair N r) (k : ℕ) (p : F.resIdx k) :
    FlagPair N (r + k - 1) :=
  (F.residual p.1.1 (F.mem_resIdx.1 p.2).1.1 p.1.2 (F.mem_resIdx.1 p.2).2.2).castRow
    (by rw [(F.mem_resIdx.1 p.2).1.2])

theorem FlagPair.signedLastEven_eq (F : FlagPair N r) (k : ℕ) :
    F.signedLastEven k = ∑ p : F.resIdx k, F.relSign p.1.1 p.1.2 • (F.dres k p).s := by
  unfold FlagPair.signedLastEven
  rw [sum_dite_resIdx F k (fun S j hS h ↦ F.relSign S j • (F.residual S hS j h).s)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [FlagPair.dres, FlagPair.castRow_s]

theorem FlagPair.residualCount_eq (F : FlagPair N r) (k : ℕ) (v : List Letter) :
    F.residualCount k v = ∑ p : F.resIdx k, histCount v (ground N) (F.dres k p).target := by
  unfold FlagPair.residualCount
  rw [sum_dite_resIdx F k (fun S j hS h ↦ histCount v (ground N) (F.residual S hS j h).target)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [FlagPair.dres, FlagPair.castRow_target]

theorem FlagPair.eps_mul_dres (F : FlagPair N r) (k : ℕ) (p : F.resIdx k) :
    F.eps * (F.dres k p).eps = F.relSign p.1.1 p.1.2 := by
  unfold FlagPair.dres
  rw [FlagPair.castRow_eps, FlagPair.eps_eq_sign, FlagPair.eps_eq_sign,
    FlagPair.sign_residual, ← mul_assoc, F.sign_mul_sign, one_mul]
  rfl

/-- The criterion for one `k`: `L_k(B) = L_k(B')` if and only if the signed word counts agree
for every word ending in `E O^k`. -/
theorem signedLastEven_eq_iff (F F' : FlagPair N r) (k : ℕ) :
    F.signedLastEven k = F'.signedLastEven k ↔ ∀ v : List Letter,
      F.eps * (F.C (v ++ Letter.E :: List.replicate k Letter.O) : ℤ) =
        F'.eps * (F'.C (v ++ Letter.E :: List.replicate k Letter.O) : ℤ) := by
  let D : F.resIdx k ⊕ F'.resIdx k → FlagPair N (r + k - 1) :=
    Sum.elim (F.dres k) (F'.dres k)
  let a : F.resIdx k ⊕ F'.resIdx k → ℤ := Sum.elim (fun _ ↦ F.eps) (fun _ ↦ -F'.eps)
  have hs : ∑ i, (a i * (D i).eps) • (D i).s = F.signedLastEven k - F'.signedLastEven k := by
    rw [Fintype.sum_sum_type, F.signedLastEven_eq, F'.signedLastEven_eq, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [D, a, Sum.elim_inl, F.eps_mul_dres]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [D, a, Sum.elim_inr, neg_mul, neg_smul, F'.eps_mul_dres]
  have hc : ∀ v : List Letter, ∑ i, a i * (((D i).C v : ℕ) : ℤ) =
      F.eps * (F.residualCount k v : ℤ) - F'.eps * (F'.residualCount k v : ℤ) := by
    intro v
    rw [Fintype.sum_sum_type, F.residualCount_eq, F'.residualCount_eq]
    simp only [D, a, Sum.elim_inl, Sum.elim_inr, FlagPair.C, ← Finset.mul_sum, Nat.cast_sum]
    ring
  have hk : ∀ v : List Letter, ∀ G : FlagPair N r,
      (G.C (v ++ Letter.E :: List.replicate k Letter.O) : ℤ) =
        (k.factorial : ℤ) * (G.residualCount k v : ℤ) := by
    intro v G
    rw [G.last_even, G.lastEvenSum_eq_residualCount]
    push_cast; rfl
  have hk0 : (k.factorial : ℤ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  constructor
  · intro h v
    have h0 : F.signedLastEven k - F'.signedLastEven k = 0 := sub_eq_zero.2 h
    rw [← hs] at h0
    have := linear_forward (r + k - 1) D a h0 v
    rw [hc] at this
    rw [hk v F, hk v F']
    have : F.eps * (F.residualCount k v : ℤ) = F'.eps * (F'.residualCount k v : ℤ) :=
      sub_eq_zero.1 this
    linear_combination (k.factorial : ℤ) * this
  · intro h
    apply sub_eq_zero.1
    rw [← hs]
    apply linear_converse
    intro v
    rw [hc]
    have := h v
    rw [hk v F, hk v F'] at this
    have : (k.factorial : ℤ) * (F.eps * (F.residualCount k v : ℤ) -
        F'.eps * (F'.residualCount k v : ℤ)) = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left hk0
end SkewParityWord
