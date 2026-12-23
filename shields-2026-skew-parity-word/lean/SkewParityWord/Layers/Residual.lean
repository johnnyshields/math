/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Criterion
import SkewParityWord.Layers.Deletions

/-!
# Residuals of maximizing deletions are ordinarily equal

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), the last sentences following `eq:max-sum`: a fixed suffix changes the common row
count by the number of odd deletions minus the number of even deletions, so `thm:parity` applies to
the residuals with their original padding.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-- The sign of a letter: `O ↦ 1`, `E ↦ -1`. -/
def Letter.sgn : Letter → ℤ
  | Letter.O => 1
  | Letter.E => -1

/-- The signed count `#odd - #even` of the intervals of `J`, by the color of each. -/
def sgnSum (J : Finset Ivl) : ℤ := ∑ x ∈ J, x.color.sgn

theorem sgnSum_eq (J : Finset Ivl) : sgnSum J = (oCount J : ℤ) - eCount J := by
  classical
  unfold sgnSum oCount eCount
  have h1 : ∀ x : Ivl, x.color.sgn = if x.2 % 2 = 1 then (1 : ℤ) else -1 := by
    intro x
    unfold Ivl.color
    split_ifs <;> rfl
  simp_rw [h1]
  rw [Finset.sum_ite]
  have : J.filter (fun x ↦ ¬ x.2 % 2 = 1) = J.filter (fun x ↦ x.2 % 2 = 0) :=
    Finset.filter_congr fun x _ ↦ by omega
  rw [this]
  simp
  ring

theorem FlagPair.sgnSum_ideal (F : FlagPair N r) : sgnSum F.ideal = ((N + 1 : ℕ) : ℤ) - r := by
  have h1 := F.oCount_ideal
  have h2 := F.eCount_ideal
  have hr : r ≤ N + 1 := by
    have := Finset.card_le_card F.hYI
    rwa [F.hY, Finset.card_range] at this
  rw [sgnSum_eq, h1, ← h2]
  push_cast [Nat.cast_sub hr]
  ring

theorem sgnSum_resid {J : Finset Ivl} (a : Letter) {S : Finset Ivl} (hS : S ⊆ maxOf J a) :
    sgnSum J = sgnSum (resid J a S) + S.card * a.sgn + (avail J a.swap S).card * a.swap.sgn := by
  classical
  have hsub : S ∪ avail J a.swap S ⊆ J := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (mem_maxOf.1 (hS h)).1
    · exact (mem_avail.1 h).1
  have hdisj : Disjoint S (avail J a.swap S) := by
    rw [Finset.disjoint_left]
    intro x hxS hxA
    exact Letter.swap_ne a ((mem_avail.1 hxA).2.1.symm.trans (mem_maxOf.1 (hS hxS)).2.1)
  unfold sgnSum
  rw [← Finset.sum_sdiff hsub, Finset.sum_union hdisj]
  have h1 : ∑ x ∈ S, x.color.sgn = S.card * a.sgn := by
    rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(mem_maxOf.1 (hS hx)).2.1]), Finset.sum_const]
    simp
  have h2 : ∑ x ∈ avail J a.swap S, x.color.sgn = (avail J a.swap S).card * a.swap.sgn := by
    rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(mem_avail.1 hx).2.1]), Finset.sum_const]
    simp
  rw [h1, h2]
  unfold resid
  ring

/-- `eq:max-sum`, the unique-maximizer corollary with `thm:parity`: the residual states are weak
flag pairs in the original frame with a common native row count and equal ordinary skew Schur
functions. -/
theorem FlagPair.max_sum_unique_s (F F' : FlagPair N r) (hC : ∀ w, F.C w = F'.C w) (a : Letter)
    (k : ℕ) {S S' : Finset Ivl}
    (hS : maximizers F.ideal a k = {S}) (hS' : maximizers F'.ideal a k = {S'}) :
    ∃ (r₁ : ℕ) (G G' : FlagPair N r₁),
      G.target = stateOfIdeal N (resid F.ideal a S) ∧
      G'.target = stateOfIdeal N (resid F'.ideal a S') ∧ G.s = G'.s := by
  have hmem : ∀ {G : FlagPair N r} {T : Finset Ivl},
      maximizers G.ideal a k = {T} →
      T ⊆ maxOf G.ideal a ∧ T.card = k ∧ mVal G.ideal a T = mMax G.ideal a k := by
    intro G T hT
    have : T ∈ maximizers G.ideal a k := by
      rw [hT]
      exact Finset.mem_singleton_self T
    rw [maximizers, Finset.mem_filter, Finset.mem_powersetCard] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  obtain ⟨hSsub, hSc, hSM⟩ := hmem (G := F) (T := S) hS
  obtain ⟨hSsub', hSc', hSM'⟩ := hmem (G := F') (T := S') hS'
  have hm := F.mMax_eq_of_C_eq F' hC a (hSc ▸ Finset.card_le_card hSsub)
    (hSc' ▸ Finset.card_le_card hSsub')
  obtain ⟨r₁, G, hGt, hGi⟩ := exists_flagPair_of_frameIdeal (F.frameIdeal.resid a hSsub)
  obtain ⟨r₂, G', hGt', hGi'⟩ := exists_flagPair_of_frameIdeal (F'.frameIdeal.resid a hSsub')
  have e1 := sgnSum_resid a hSsub
  have e2 := sgnSum_resid a hSsub'
  rw [F.sgnSum_ideal] at e1
  rw [F'.sgnSum_ideal] at e2
  rw [← hGi, G.sgnSum_ideal, hSc, F.card_avail_eq_mVal a hSsub, hSM] at e1
  rw [← hGi', G'.sgnSum_ideal, hSc', F'.card_avail_eq_mVal a hSsub', hSM', ← hm] at e2
  have hr : r₁ = r₂ := by
    have : (r₁ : ℤ) = r₂ := by linarith
    exact_mod_cast this
  subst hr
  refine ⟨r₁, G, G', hGt, hGt', (parity_criterion G G').2 fun w ↦ ?_⟩
  have h1 : G.C w = histCount w (ground N) (stateOfIdeal N (resid F.ideal a S)) := by
    rw [FlagPair.C, hGt]
  have h2 : G'.C w = histCount w (ground N) (stateOfIdeal N (resid F'.ideal a S')) := by
    rw [FlagPair.C, hGt']
  rw [h1, h2]
  exact F.max_sum_unique F' hC a k hS hS' w

end SkewParityWord
