/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LastCol.Arc

/-!
# `eq:post-split` on the column lists

The column sum `eq:column-sum` at `K = T + i`, `T` the first nonzero row past the closing column,
splits into the visible part `E_i` (the retained rows `A_l ≤ c`) and the post part `L_i` (the rows
`T, …, T + i`); and `E_i + L_i = 0` off the two excluded residues and the lost arc `h = -l`,
`e < l < n + i`.
-/

namespace SkewExistenceAyb.ForceInputs

open Finset SkewExistenceAyb.Slab SkewExistenceAyb.ClosingColumn

variable {K : Type*} [Field K] [CharZero K] {b : ℕ} (Q : ℕ → ZMod b → K) (w : ℕ → K)

/-- `Δ_y P_u(h) = P_u(h + y) - P_u(h)`. -/
def delta (y u : ℕ) (h : ZMod b) : K := Q u (h + y) - Q u h

/-- The visible part `E_i` of `eq:post-split`: `∑_{l ∈ J} (c_{A_l}/c_T) Δ_{A_l} P_{R_l+n+i}`. -/
def visiblePart (J : Finset ℕ) (A R : ℕ → ℕ) (T n i : ℕ) (h : ZMod b) : K :=
  ∑ l ∈ J, w (A l) / w T * delta Q (A l) (R l + n + i) h

/-- The post part `L_i` of `eq:post-split`: `∑_{u ≤ i} α_u Δ_{T+u} P_{i-u}`, `α_u = c_{T+u}/c_T`. -/
def postPart (T i : ℕ) (h : ZMod b) : K :=
  ∑ u ∈ range (i + 1), w (T + u) / w T * delta Q (T + u) (i - u) h

/-- The rows of a post site: `T = c + n` is the first nonzero row past the closing column `c`, and
the nonzero rows through `c` are among the distinct positive rows `A_l = c - R_l`, `l ∈ J`. -/
structure PostSite (c n : ℕ) (J : Finset ℕ) (A R : ℕ → ℕ) : Prop where
  n_pos : 0 < n
  row : ∀ l ∈ J, A l + R l = c
  positive : ∀ l ∈ J, 0 < A l
  distinct : Set.InjOn A J
  visible : ∀ y, 0 < y → y ≤ c → w y ≠ 0 → ∃ l ∈ J, A l = y
  quiet : ∀ y, c < y → y < c + n → w y = 0
  nonzero : w (c + n) ≠ 0

variable {Q w} {c n i : ℕ} {J : Finset ℕ} {A R : ℕ → ℕ}

omit [CharZero K] in
/-- **`eq:post-split`**: `Z_{T+i}(h) = c_T (E_i(h) + L_i(h))`. -/
theorem closingSum_post_split (S : PostSite w c n J A R) (h : ZMod b) :
    closingSum Q w (c + n + i) h
      = w (c + n) * (visiblePart Q w J A R (c + n) n i h + postPart Q w (c + n) i h) := by
  classical
  have below : ∑ y ∈ Ioo 0 (c + n), w y * delta Q y (c + n + i - y) h
      = ∑ l ∈ J, w (A l) * delta Q (A l) (R l + n + i) h := by
    have sub : J.image A ⊆ Ioo 0 (c + n) := fun y hy => by
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
      have := S.row l hl
      have := S.n_pos
      exact mem_Ioo.2 ⟨S.positive l hl, by omega⟩
    rw [← sum_subset sub, sum_image S.distinct]
    · refine sum_congr rfl fun l hl => ?_
      have := S.row l hl
      rw [show c + n + i - A l = R l + n + i by omega]
    · intro y hy out
      have hy' := mem_Ioo.1 hy
      have zero : w y = 0 := by
        by_contra ne
        rcases le_or_gt y c with le | gt
        · obtain ⟨l, hl, rfl⟩ := S.visible y hy'.1 le ne
          exact out (mem_image_of_mem A hl)
        · exact ne (S.quiet y gt hy'.2)
      rw [zero, zero_mul]
  have above : ∑ y ∈ Ico (c + n) (c + n + i + 1), w y * delta Q y (c + n + i - y) h
      = ∑ u ∈ range (i + 1), w (c + n + u) * delta Q (c + n + u) (i - u) h := by
    rw [sum_Ico_eq_sum_range, show c + n + i + 1 - (c + n) = i + 1 by omega]
    exact sum_congr rfl fun u _ => by rw [show c + n + i - (c + n + u) = i - u by omega]
  have split : Ioc 0 (c + n + i) = Ioo 0 (c + n) ∪ Ico (c + n) (c + n + i + 1) := by
    have := S.n_pos
    ext y
    simp only [mem_Ioc, mem_union, mem_Ioo, mem_Ico]
    omega
  have disj : Disjoint (Ioo 0 (c + n)) (Ico (c + n) (c + n + i + 1)) :=
    disjoint_left.2 fun y h1 h2 => by
      have := (mem_Ioo.1 h1).2
      have := (mem_Ico.1 h2).1
      omega
  change ∑ y ∈ Ioc 0 (c + n + i), w y * delta Q y (c + n + i - y) h = _
  rw [split, sum_union disj, below, above]
  unfold visiblePart postPart
  rw [mul_add, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun _ _ => ?_
  all_goals rw [← mul_assoc, mul_div_cancel₀ _ S.nonzero]

omit [CharZero K] in
/-- **`eq:post-split` with its vanishing.**  `x = A_{l₀}` with `R = c mod z`, `i' = R + n + i < z`,
so that `T + i = x + i'`.  Under `eq:column-sum` on `eq:column-direction` at these sums and the end
sum at `h = -e`, `E_i(h) + L_i(h) = 0` for every `h` other than `r = c - e`, `-(T+i)` and the lost
arc `h = -l`, `e < l < n + i`. -/
theorem visible_add_post_eq_zero [NeZero b] {d e z x : ℕ} (S : PostSite w c n J A R)
    (hQ : SlabLists b d c e Q) (hec : e ≤ c) (hex : e < x) (hxc : c = x + c % z)
    (below : c % z + n + i < z) (hN : c + n + i < b) (hie : e + (c % z + n + i) < b)
    (H : ColumnDirections b c e z x Q w)
    (ends : closingSum Q w (c + n + i) (-(e : ZMod b)) = 0) {s : ZMod b}
    (center : s ≠ ((c - e : ℕ) : ZMod b)) (output : s + ((c + n + i : ℕ) : ZMod b) ≠ 0)
    (arc : ∀ l : ℕ, e < l → l < n + i → s ≠ -(l : ZMod b)) :
    visiblePart Q w J A R (c + n) n i s + postPart Q w (c + n) i s = 0 := by
  have sum : c + n + i = x + (c % z + n + i) := by omega
  rw [sum] at ends output hN
  have zero := LastCol.closingSum_eq_zero_off_arc hQ hec hex hxc below hN hie H ends center output
    (s := s) fun l el hl => arc l el (by omega)
  rw [← sum, closingSum_post_split S] at zero
  exact (mul_eq_zero.1 zero).resolve_left S.nonzero

/-! ### A witness for the rows -/

/-- `c = 2`, one retained row `A = 1` with `R = 1`, first post row `T = 3`. -/
example : PostSite (fun y => if y = 1 ∨ y = 3 then (1 : ℚ) else 0) 2 1 {0} (fun _ => 1)
    (fun _ => 1) where
  n_pos := by decide
  row _ _ := rfl
  positive _ _ := by decide
  distinct a ha b hb _ := by
    rw [mem_coe, mem_singleton] at ha hb
    rw [ha, hb]
  visible y y0 yc ne := ⟨0, mem_singleton_self _, by
    by_contra h
    exact ne (ite_eq_right (by omega))⟩
  quiet y h1 h2 := by omega
  nonzero := by norm_num

end SkewExistenceAyb.ForceInputs
