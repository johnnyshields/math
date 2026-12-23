/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Layers
import SkewParityWord.Layers.MaxSum

/-!
# Maximizing deletions for the character of a flag pair

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), `eq:max-sum`: with `a` the color of the first reverse block, `T_a` the initially
maximal `a`-intervals, `M(S) = t_b + ∑_{i ∈ S} w_i + e(S)` and `m(k) = max_{|S| = k} M(S)`,
`C_B(v b^{m(k)} a^k) = k! m(k)! ∑_{|S| = k, M(S) = m(k)} C_{D_S}(v)`.

In the Lean statement `T_a` is `maxOf F.ideal a`, `M` is `mVal`, `m` is `mMax`, the residual ideal
`D_S` is `resid F.ideal a S`, and `C_D(v)` is `histCount v (ground N) (stateOfIdeal N D)`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

theorem FrameIdeal.resid {N : ℕ} {J : Finset Ivl} (hJ : FrameIdeal N J) (a : Letter)
    {S : Finset Ivl} (hS : S ⊆ maxOf J a) : FrameIdeal N (resid J a S) := by
  have hI : IsIvlIdeal J := ⟨hJ.1, fun x hx ↦ (hJ.2 x hx).1⟩
  exact ⟨(isIvlIdeal_resid hI hS).1, fun x hx ↦ hJ.2 x (Finset.mem_sdiff.1 hx).1⟩

/-- `eq:max-sum`: for every word `v`,
`C_B(v b^{m(k)} a^k) = k! m(k)! ∑_{|S| = k, M(S) = m(k)} C_{D_S}(v)`, the sum over the `k`-subsets
`S` of the maximal `a`-intervals with `M(S) = m(k)`.  The paper takes `0 ≤ k ≤ |T_a|`; for larger
`k` both sides are zero. -/
theorem FlagPair.max_sum (F : FlagPair N r) (a : Letter) (k : ℕ) (v : List Letter) :
    F.C (v ++ List.replicate (mMax F.ideal a k) a.swap ++ List.replicate k a) =
      k.factorial * (mMax F.ideal a k).factorial *
        ∑ S ∈ maximizers F.ideal a k,
          histCount v (ground N) (stateOfIdeal N (resid F.ideal a S)) := by
  rw [F.C_eq_card_linExts, card_filter_linExts_maxSum F.ideal_isIvlIdeal a k v]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  unfold maximizers at hS
  have hSsub : S ⊆ maxOf F.ideal a := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).1
  rw [histCount_stateOfIdeal_ground (F.frameIdeal.resid a hSsub)]

/-- `m(k)` is the largest `m` with some complete word ending in `b^m a^k`. -/
theorem FlagPair.exists_suffix_iff (F : FlagPair N r) (a : Letter) {k : ℕ}
    (hk : k ≤ (maxOf F.ideal a).card) (m : ℕ) :
    (∃ u : List Letter, F.C (u ++ List.replicate m a.swap ++ List.replicate k a) ≠ 0) ↔
      m ≤ mMax F.ideal a k := by
  rw [← exists_suffix_iff_le_mMax F.ideal_isIvlIdeal a hk m]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨L, hL, hw⟩ := (F.C_ne_zero_iff _).1 hu
    exact ⟨u, L, hL, hw⟩
  · rintro ⟨u, L, hL, hw⟩
    exact ⟨u, (F.C_ne_zero_iff _).2 ⟨L, hL, hw⟩⟩

/-- The number of available `b`-intervals after removing `S ⊆ T_a` is `M(S)`. -/
theorem FlagPair.card_avail_eq_mVal (F : FlagPair N r) (a : Letter) {S : Finset Ivl}
    (hS : S ⊆ maxOf F.ideal a) : (avail F.ideal a.swap S).card = mVal F.ideal a S :=
  _root_.SkewParityWord.card_avail_eq_mVal F.ideal_isIvlIdeal hS


/-- Equal characters have equal `m(k)`: it is the largest `m` with a word ending `b^m a^k` in the
support. -/
theorem FlagPair.mMax_eq_of_C_eq (F F' : FlagPair N r) (hC : ∀ w, F.C w = F'.C w) (a : Letter)
    {k : ℕ} (hk : k ≤ (maxOf F.ideal a).card) (hk' : k ≤ (maxOf F'.ideal a).card) :
    mMax F.ideal a k = mMax F'.ideal a k := by
  have key : ∀ m, m ≤ mMax F.ideal a k ↔ m ≤ mMax F'.ideal a k := by
    intro m
    rw [← F.exists_suffix_iff a hk m, ← F'.exists_suffix_iff a hk' m]
    simp only [hC]
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-- `eq:max-sum`, the unique-maximizer corollary: if two original characters agree and each has a
unique maximizing `k`-set, the residual characters agree individually. -/
theorem FlagPair.max_sum_unique (F F' : FlagPair N r) (hC : ∀ w, F.C w = F'.C w) (a : Letter)
    (k : ℕ) {S S' : Finset Ivl}
    (hS : maximizers F.ideal a k = {S}) (hS' : maximizers F'.ideal a k = {S'}) (v : List Letter) :
    histCount v (ground N) (stateOfIdeal N (resid F.ideal a S)) =
      histCount v (ground N) (stateOfIdeal N (resid F'.ideal a S')) := by
  have hkS : ∀ {G : FlagPair N r} {T : Finset Ivl},
      maximizers G.ideal a k = {T} → k ≤ (maxOf G.ideal a).card := by
    intro G T hT
    have hmem : T ∈ maximizers G.ideal a k := by
      rw [hT]
      exact Finset.mem_singleton_self T
    have := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hmem).1
    rw [← this.2]
    exact Finset.card_le_card this.1
  have hm := F.mMax_eq_of_C_eq F' hC a (hkS (G := F) (T := S) hS) (hkS (G := F') (T := S') hS')
  have e1 := F.max_sum a k v
  have e2 := F'.max_sum a k v
  rw [hS, Finset.sum_singleton] at e1
  rw [hS', Finset.sum_singleton, ← hm] at e2
  rw [hC] at e1
  have e3 : k.factorial * (mMax F.ideal a k).factorial *
        histCount v (ground N) (stateOfIdeal N (resid F.ideal a S)) =
      k.factorial * (mMax F.ideal a k).factorial *
        histCount v (ground N) (stateOfIdeal N (resid F'.ideal a S')) := e1.symm.trans e2
  have hpos : 0 < k.factorial * (mMax F.ideal a k).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  exact Nat.eq_of_mul_eq_mul_left hpos e3

end SkewParityWord
