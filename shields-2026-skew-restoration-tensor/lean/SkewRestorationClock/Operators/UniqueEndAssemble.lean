/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndAssemble.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.UniqueEndTop
import SkewRestorationClock.Operators.HeadsUniqueEnd

/-!
# The sign path along all edges

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:sign-path`): "Reflection reverses the edge as well as the
positions, so the last-edge change at `l < c` is `-z^-_{c-l} = z^+_{c-l}` by opposition off the first
row.  At `c` the change is `-z^-_0 = -(1 - u_1)`, which itself satisfies `eq:sign-path`."

* `last_edge_sign_path`: the changes `y` of the last edge, `y_l = z_{c-l}` for `l < c` and
  `y_c = u - 1`, satisfy `eq:sign-path` with the sign `2u - 1` of the first edge `z`.
* `sign_const`: an edge with `eq:sign-path` of sign `2u - 1` keeps the indicator at `0` (indicators
  being `0` or `1`).
* `unique_end_loss`: the sign path on the first, the interior and the last edge (with the sign
  `2 n_1(0) - 1` on the interior edges obtained from the indicator at the start of each edge), and
  the loss and retention inputs of `unique_loss`, leave exactly one loss.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset

theorem last_edge_sign_path (c w : ℕ) (hc : c < w + 1) (z y : ℕ → ℤ) (σ u : ℤ)
    (hu : u = 0 ∨ u = 1) (hσ : σ = 2 * u - 1)
    (hz : SignPath (range (c + 1)) z σ) (hz0 : z 0 ^ 2 = σ * z 0)
    (hy : ∀ l < c, y l = z (c - l)) (hyc : y c = u - 1) (hyz : ∀ l, c < l → l ≤ w → y l = 0) :
    SignPath (range (w + 1)) y σ := by
  unfold SignPath at *
  have hsub : range (c + 1) ⊆ range (w + 1) := Finset.range_subset_range.mpr (by omega)
  have hzero : ∀ l ∈ range (w + 1), l ∉ range (c + 1) → y l = 0 := fun l hlw hl => by
    exact hyz l (by simp at hl; omega) (by simp at hlw; omega)
  rw [← Finset.sum_subset hsub (fun l hl hn => by rw [hzero l hl hn]; norm_num),
    ← Finset.sum_subset hsub (fun l hl hn => by rw [hzero l hl hn])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun l => y l), hyc]
  have hrefl : ∀ f : ℤ → ℤ, ∑ l ∈ range c, f (z (c - l)) = ∑ l ∈ range c, f (z (l + 1)) := by
    intro f
    rw [← Finset.sum_range_reflect (fun l => f (z (l + 1))) c]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_range.mp hl
    show f (z (c - l)) = f (z (c - 1 - l + 1))
    congr 2
    omega
  have e1 : ∑ l ∈ range c, y l ^ 2 = ∑ l ∈ range c, z (l + 1) ^ 2 := by
    rw [Finset.sum_congr rfl fun l hl => by rw [hy l (Finset.mem_range.mp hl)]]
    exact hrefl (fun t => t ^ 2)
  have e2 : ∑ l ∈ range c, y l = ∑ l ∈ range c, z (l + 1) := by
    rw [Finset.sum_congr rfl fun l hl => by rw [hy l (Finset.mem_range.mp hl)]]
    exact hrefl (fun t => t)
  rw [e1, e2]
  rw [Finset.sum_range_succ' (fun l => z l ^ 2), Finset.sum_range_succ' (fun l => z l)] at hz
  have hu2 : (u - 1) ^ 2 = σ * (u - 1) := by
    rcases hu with rfl | rfl <;> subst hσ <;> ring
  linear_combination hz - hz0 + hu2

theorem sign_const (S : Finset ℕ) (h0 : 0 ∈ S) (n n' : ℕ → ℤ) (hn : n 0 = 0 ∨ n 0 = 1)
    (hn' : n' 0 = 0 ∨ n' 0 = 1) (hp : SignPath S (fun x => n' x - n x) (2 * n 0 - 1)) :
    n' 0 = n 0 := by
  have := sign_path_values S _ (2 * n 0 - 1) (by omega) hp 0 h0
  omega

/-- **The sign path along all edges leaves one loss.**  Indicators `n i l ∈ {0, 1}` of the heads
`0 ≤ i ≤ M`, `2 ≤ M`.  The first edge and the last edge satisfy `eq:sign-path` with the sign
`2 n_1(0) - 1`, every interior edge likewise (the moving constant of an edge is that of the head `1`); the terminal copy at `c` is
lost, retained on the internal heads, and the total drops by one.  Then every indicator is constant
along every edge except at `c` on the last edge. -/
theorem unique_end_loss (S : Finset ℕ) (n : ℕ → ℕ → ℤ) (M : ℕ) (hM : 2 ≤ M) (h0 : 0 ∈ S) {c : ℕ}
    (hc : c ∈ S) (hind : ∀ i l, n i l = 0 ∨ n i l = 1)
    (hfirst : SignPath S (fun l => n 1 l - n 0 l) (2 * n 1 0 - 1))
    (hint : ∀ i, 1 ≤ i → i + 1 < M →
      SignPath S (fun l => n (i + 1) l - n i l) (2 * n 1 0 - 1))
    (hlast : SignPath S (fun l => n M l - n (M - 1) l) (2 * n 1 0 - 1))
    (hn00 : n 0 0 = 0) (hlost : n M c < n 0 c)
    (hret : (∀ i, 1 ≤ i → i < M → n i 0 = 0) → ∀ i, 1 ≤ i → i < M → n i c = 1)
    (htot : ∑ l ∈ S, n M l + 1 = ∑ l ∈ S, n 0 l) :
    ∀ i < M, ∀ l ∈ S, ¬ (i = M - 1 ∧ l = c) → n (i + 1) l = n i l := by
  have hconst : ∀ i, 1 ≤ i → i < M → n i 0 = n 1 0 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rfl
    | succ i hi ih =>
      intro hlt
      have := sign_const S h0 (n i) (n (i + 1)) (hind i 0) (hind (i + 1) 0)
        (by rw [ih (by omega)]; exact hint i hi hlt)
      rw [this]; exact ih (by omega)
  have hpath : ∀ i < M, SignPath S (fun l => n (i + 1) l - n i l) (2 * n 1 0 - 1) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hfirst
    · by_cases hlt : i + 1 < M
      · exact hint i hpos hlt
      · have hi' : i = M - 1 := by omega
        subst hi'
        have : M - 1 + 1 = M := by omega
        rw [this]; exact hlast
  have hσ : 2 * n 1 0 - 1 = 1 ∨ 2 * n 1 0 - 1 = -1 := by
    rcases hind 1 0 with h | h <;> omega
  exact unique_loss S n M (by omega) hc 0 h0 hn00 hσ hpath hind hlost hret htot

end SkewRestorationClock.Operators
