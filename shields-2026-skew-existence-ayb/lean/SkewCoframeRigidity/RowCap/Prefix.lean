/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/RowCap/Prefix.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.RowCap.Step

/-!
# Exact prefix residuals

Formalizes the prefix initial form in «Cap rigidity and coframe comparison»
(`sec:fixed-caps`, `sc:row-cap-prefix`, `sc:row-cap-prefix-initial`).
-/

namespace SkewCoframeRigidity.RowCap.Flags

open SkewCofactorIndependence

variable {n : ℕ} (J : Flags n)

theorem stepCost_mono (c : ℤ) :
    StrictMono (fun i : Fin n => (J.prefix (i.val + 1) (by omega)).stepCost c) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := (J.prefix (i.val + 2) (by omega)).stepCost_lt_append c
    change (J.prefix (i.val + 1) (by omega)).stepCost c <
      (J.prefix (i.val + 2) (by omega)).stepCost c
    simpa only [prefix_prefix] using h

theorem prefix_adjacent_cost {c : ℤ} (hc : 0 < c) (b : ℕ) (hb : b + 1 ≤ n) :
    fracVal ((J.prefix (b + 1) hb).ratio c - (J.prefix b (by omega)).ratio c) =
      ((J.prefix (b + 1) hb).stepCost c : WithTop ℝ) := by
  simpa only [prefix_prefix] using (J.prefix (b + 1) hb).fracVal_step hc

theorem prefix_leading {c : ℤ} (hc : 0 < c) (b : ℕ) (hb : b ≤ n) :
    ∀ a : ℕ, ∀ ha : a < b,
      fracVal ((J.prefix b hb).ratio c - (J.prefix a (by omega)).ratio c) =
        ((J.prefix (a + 1) (by omega)).stepCost c : WithTop ℝ) ∧
      fracInitial ((J.prefix b hb).ratio c - (J.prefix a (by omega)).ratio c) =
        fracInitial ((J.prefix (a + 1) (by omega)).ratio c - (J.prefix a (by omega)).ratio c) := by
  induction b with
  | zero => omega
  | succ b ih =>
    intro a ha
    by_cases e : a = b
    · subst a
      exact ⟨J.prefix_adjacent_cost hc b hb, rfl⟩
    · have hab : a < b := by omega
      have hprev := ih (by omega) a hab
      have hnext := J.prefix_adjacent_cost hc b hb
      have hlt : fracVal ((J.prefix b (by omega)).ratio c - (J.prefix a (by omega)).ratio c) <
          fracVal ((J.prefix (b + 1) hb).ratio c - (J.prefix b (by omega)).ratio c) := by
        rw [hprev.1, hnext, WithTop.coe_lt_coe]
        exact J.stepCost_mono c (show (⟨a, by omega⟩ : Fin n) < ⟨b, by omega⟩ from hab)
      have hl := frac_leading_add_of_lt hlt
      rw [sub_add_sub_cancel' _ _ _] at hl
      exact ⟨hl.1.trans hprev.1, hl.2.trans hprev.2⟩

/-- The initial form of a nonterminal prefix residual gives its next overlap, diagonal,
and cross index (`sc:row-cap-prefix`).

**Differs from the paper's route.** Desnanot--Jacobi gives adjacent-prefix increments;
the strict squared Monge gap orders their costs in the telescoping sum.
-/
theorem prefix_residual {c : ℤ} (hc : 0 < c) {k : ℕ} (hk : k < n) :
    J.ratio c - (J.prefix k hk.le).ratio c ≠ 0 ∧
      fracInitial (J.ratio c - (J.prefix k hk.le).ratio c) = J.prefixFactor c k hk.le *
        (toFrac (complete (J.x ⟨k, by omega⟩ - J.y ⟨k + 1, by omega⟩)) *
         toFrac (complete (J.x ⟨k + 1, by omega⟩ - J.y ⟨k, by omega⟩)) /
         toFrac (complete (J.x ⟨k + 1, by omega⟩ - J.y ⟨k + 1, by omega⟩))) := by
  have h := J.prefix_leading hc n le_rfl k hk
  simp only [prefix_self] at h
  constructor
  · intro hz
    rw [hz, fracVal_zero] at h
    exact WithTop.coe_ne_top h.1.symm
  · rw [h.2]
    have hs := (J.prefix (k + 1) hk).fracInitial_step hc
    simp only [prefixFactor, prefix_prefix] at hs
    exact hs

/-- At the complete prefix the residual is exactly zero. -/
@[simp] theorem prefix_residual_self (c : ℤ) :
    J.ratio c - (J.prefix n le_rfl).ratio c = 0 := by simp

end SkewCoframeRigidity.RowCap.Flags
