/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsUniqueEnd.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.HeadsSignPath
import Mathlib.Tactic.IntervalCases

/-!
# The loss path of a unique largest signature

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:sign-path`): "All nonzero changes have sign `2 u_1 - 1`.  The
terminal copy at `c` disappears by `M`, so every change is nonpositive.  ...  The total count
drops by one, from `m + 1` to `m`, so the only loss is at `c` on the last edge.  This proves
constancy."

`n i l ∈ {0, 1}` indicates the color at the local start `l` of the head `i`, for `0 ≤ i ≤ M`, and
`z_i = n_{i+1} - n_i` is the change on the edge `i`.  Given `eq:sign-path` on every edge
(`SignPath`, whose proof from the double pole coefficient of `eq:energy` on the boards is not part of
this module), the terminal copy `n_M c < n_0 c` forces the sign `-1`, every change is nonpositive,
and the drop of the total by one together with the retained copy at `c` on the internal heads
leaves exactly one loss, at `c` on the last edge (`unique_loss`).

The board inputs, named here and not derived: `eq:sign-path` on each edge, the disappearance of the
terminal copy, the retention of the copy on the internal heads (reflection), the total counts.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset

section Path

variable {ι : Type*} (S : Finset ι) (n : ℕ → ι → ℤ) (M : ℕ)

/-- **The loss path.**  Let `z_i = n_{i+1} - n_i` satisfy `eq:sign-path` with a common sign
`σ = ±1` on every edge `i < M`, the indicators be `0` or `1`, the terminal copy at `c` be lost
between `0` and `M`, the copy at `c` be retained on the heads `1 ≤ i < M`, and the total drop by one
from the head `0` to the head `M`.  Then every coordinate is constant on every edge except at `c` on
the last edge. -/
theorem unique_loss (hM : 1 ≤ M) {c : ι} (hc : c ∈ S) (h0 : ι) (h0S : h0 ∈ S) (hn00 : n 0 h0 = 0)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hpath : ∀ i < M, SignPath S (fun l => n (i + 1) l - n i l) σ)
    (hind : ∀ i l, n i l = 0 ∨ n i l = 1)
    (hlost : n M c < n 0 c)
    (hret : (∀ i, 1 ≤ i → i < M → n i h0 = 0) → ∀ i, 1 ≤ i → i < M → n i c = 1)
    (htot : ∑ l ∈ S, n M l + 1 = ∑ l ∈ S, n 0 l) :
    ∀ i < M, ∀ l ∈ S, ¬ (i = M - 1 ∧ l = c) → n (i + 1) l = n i l := by
  classical
  have hval : ∀ i < M, ∀ l ∈ S, n (i + 1) l - n i l = 0 ∨ n (i + 1) l - n i l = σ :=
    fun i hi => sign_path_values S _ σ hσ (hpath i hi)
  -- the sign is `-1`
  have htel : ∀ k ≤ M, n k c - n 0 c = ∑ i ∈ range k, (n (i + 1) c - n i c) := by
    intro k _
    rw [Finset.sum_range_sub (fun i => n i c)]
  have hneg : σ = -1 := by
    rcases hσ with rfl | h
    · exfalso
      have hnn : 0 ≤ ∑ i ∈ range M, (n (i + 1) c - n i c) :=
        Finset.sum_nonneg fun i hi => by
          rcases hval i (Finset.mem_range.mp hi) c hc with h | h <;> omega
      have := htel M le_rfl
      omega
    · exact h
  subst hneg
  have hle : ∀ i < M, ∀ l ∈ S, n (i + 1) l - n i l ≤ 0 := fun i hi l hl => by
    rcases hval i hi l hl with h | h <;> omega
  -- no head gains a start at the marked coordinate
  have hz0 : ∀ i ≤ M, n i h0 = 0 := by
    intro i
    induction i with
    | zero => intro _; exact hn00
    | succ i ih =>
      intro hi
      have := hle i (by omega) h0 h0S
      have := hind (i + 1) h0
      have := ih (by omega)
      omega
  have hret := hret (fun i _ hi => hz0 i hi.le)
  -- the total change is `-1`
  have hsum : ∑ i ∈ range M, ∑ l ∈ S, (n (i + 1) l - n i l) = -1 := by
    rw [Finset.sum_comm]
    have : ∀ l ∈ S, ∑ i ∈ range M, (n (i + 1) l - n i l) = n M l - n 0 l := fun l _ => by
      rw [Finset.sum_range_sub (fun i => n i l)]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    omega
  -- the loss at `c` on the last edge accounts for it
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hMc : n (M' + 1) c = 0 := by
    have := hind (M' + 1) c
    have := hind 0 c
    omega
  have hlast : n (M' + 1) c - n M' c = -1 := by
    rcases Nat.eq_zero_or_pos M' with h0 | h0
    · subst h0
      have := hind 0 c
      omega
    · have := hret M' h0 (by omega)
      omega
  intro i hi l hl hne
  by_contra hcon
  have hneg1 : n (i + 1) l - n i l < 0 := by
    have := hle i hi l hl
    omega
  have hsplit : ∑ j ∈ range (M' + 1), ∑ l' ∈ S, (n (j + 1) l' - n j l') ≤
      (n (M' + 1) c - n M' c) + (n (i + 1) l - n i l) := by
    -- the double sum of nonpositive terms is at most the sum of two of its terms
    have hnp : ∀ j ∈ range (M' + 1), ∀ l' ∈ S, n (j + 1) l' - n j l' ≤ 0 := fun j hj l' hl' =>
      hle j (Finset.mem_range.mp hj) l' hl'
    have hne2 : (M', c) ≠ (i, l) := fun h => hne ⟨by
      have := congrArg Prod.fst h
      simp only at this
      omega, (congrArg Prod.snd h).symm⟩
    have hpair : ∑ q ∈ (range (M' + 1)) ×ˢ S, (n (q.1 + 1) q.2 - n q.1 q.2) ≤
        ∑ q ∈ ({(M', c), (i, l)} : Finset (ℕ × ι)), (n (q.1 + 1) q.2 - n q.1 q.2) := by
      refine Finset.sum_le_sum_of_subset_of_nonpos ?_ ?_
      · intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩
      · intro q hq _
        exact hnp q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2
    rw [Finset.sum_pair hne2, Finset.sum_product] at hpair
    exact hpair
  rw [hsum] at hsplit
  omega

end Path

/-! ### Non-vacuity

Two local starts `c = 0`, `1`; the copy at `0` is kept on the heads `0, 1` and lost on the last edge
of `M = 2`. -/

example :
    let n : ℕ → Fin 2 → ℤ := fun i l => if l = 0 ∧ i ≤ 1 then 1 else 0
    (∀ i < 2, SignPath (Finset.univ : Finset (Fin 2)) (fun l => n (i + 1) l - n i l) (-1)) ∧
      (∀ i l, n i l = 0 ∨ n i l = 1) ∧ n 2 0 < n 0 0 ∧ (∀ i, 1 ≤ i → i < 2 → n i 0 = 1) ∧
      ∑ l ∈ (Finset.univ : Finset (Fin 2)), n 2 l + 1 =
        ∑ l ∈ (Finset.univ : Finset (Fin 2)), n 0 l := by
  intro n
  refine ⟨fun i hi => ?_, fun i l => ?_, ?_, fun i h1 h2 => ?_, ?_⟩
  · interval_cases i <;> simp [SignPath, n]
  · simp only [n]; split_ifs <;> simp
  · simp [n]
  · interval_cases i; simp [n]
  · simp [n]

end SkewRestorationClock.Operators
