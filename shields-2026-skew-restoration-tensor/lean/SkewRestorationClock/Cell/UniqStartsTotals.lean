/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqStartsTotals.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.UniqStartsOff

/-!
# The first head and the initial head start a color equally often off the first row, from totals

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Reflection sends them to the `m` starts of the owning terminal cap before `c`. Thus
the owning first head has these `m` starts and the copy at `c`. Only the total `m + 1` need agree with the
owning initial cap at this point. Neither list contains zero, so the changes off the first row sum to zero."

`startsOff_sum_of_totals`: for a color `s` of span `σ` (`c = w - σ`), the first head `HP`, the terminal
head `HT`, the initial head `H0P` of the plus reading of the mate and the initial head `H0M` of the minus
reading, the starts of `HP` and `H0P` at the local positions `1, …, w` have the same total once the plain
and the turned initial heads start the color equally often strictly between `0` and `c`.  No comparison of
the mate's initial heads with the source enters: the first head agrees with the terminal head before `c`
(`eq:free-first`), the terminal head is the reflection of the turned initial head, and the first head
agrees with the plain initial head at `c`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix
  Finset

/-- **The totals of the starts off the first row, from the starts position by position.**  If the
first head starts at `l` as the reflection of `h` at `c - l` for `l < c` and as `g` for `c ≤ l ≤ w`, the
totals of the first head and of `g` over `1, …, w` agree once `g` and `h` have the same total on
`(0, c)`. -/
theorem sum_off_of_pointwise {w c : ℕ} (hcw : c ≤ w) (f g h : ℕ → ℤ)
    (hpt : ∀ l, 1 ≤ l → l ≤ w → f l = if l < c then h (c - l) else g l)
    (hTot : ∑ x ∈ Ioo 0 c, g x = ∑ x ∈ Ioo 0 c, h x) :
    ∑ k ∈ range w, f (k + 1) = ∑ k ∈ range w, g (k + 1) := by
  have hdiff : ∑ k ∈ range w, f (k + 1) - ∑ k ∈ range w, g (k + 1) =
      ∑ k ∈ range w, (if k + 1 < c then h (c - (k + 1)) - g (k + 1) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [hpt (k + 1) (by omega) (by omega)]
    split_ifs <;> ring
  have hfilt : ∑ k ∈ range w, (if k + 1 < c then h (c - (k + 1)) - g (k + 1) else 0) =
      ∑ k ∈ range (c - 1), (h (c - (k + 1)) - g (k + 1)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hrefl : ∑ k ∈ range (c - 1), h (c - (k + 1)) = ∑ k ∈ range (c - 1), h (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => h (k + 1)) (c - 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    congr 1
    omega
  have hIoo : ∀ f : ℕ → ℤ, ∑ x ∈ Ioo 0 c, f x = ∑ k ∈ range (c - 1), f (k + 1) := by
    intro f
    have h : Ioo 0 c = Ico (0 + 1) (c - 1 + 1) := by
      ext x
      simp only [Finset.mem_Ioo, Finset.mem_Ico]
      omega
    rw [h, ← Finset.sum_Ico_add' f 0 (c - 1) 1, ← Finset.range_eq_Ico]
  rw [hIoo, hIoo] at hTot
  have h3 : ∑ k ∈ range (c - 1), (h (c - (k + 1)) - g (k + 1)) = 0 := by
    rw [Finset.sum_sub_distrib, hrefl, hTot, sub_self]
  linarith

/-- **The totals of the starts off the first row from the totals on the open interval `(0, c)`.** -/
theorem startsOff_sum_of_totals {w σ c : ℕ} (HP HT H0P H0M : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (E : PoleExp)
    (hb : (E.b : ℕ) = σ) (hσc : σ + c = w)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (col : Fin (w + 1) → LambdaField)
    (hBT : mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v =
      Matrix.vecMulVec col (rhoRow w W))
    (hlast : ∀ x : Fin (w + 1), (x : ℕ) + σ < w →
      (mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v) x (Fin.last w) = 0)
    (hturn : ∀ x, x ≤ c → (HT.start E.s x = 1 ↔ H0M.start E.s (c - x) = 1))
    (hvanA : ∀ a c' : Fin (w + 1), (a : ℕ) + σ < (c' : ℕ) →
      (mulMat w u * (HP.L - H0P.L) * mulMat w v) a c' = 0)
    (hdiagA : dDiag (mulMat w u * (HP.L - H0P.L) * mulMat w v) σ c = 0)
    (hTot : ∑ x ∈ Ioo 0 c, H0P.start E.s x = ∑ x ∈ Ioo 0 c, H0M.start E.s x) :
    ∑ k ∈ range w, HP.start E.s (k + 1) = ∑ k ∈ range w, H0P.start E.s (k + 1) := by
  have z : ∀ H : HeadBoard w, ∀ l, c < l → H.start E.s l = 0 := by
    intro H l hl
    classical
    unfold HeadBoard.start
    split_ifs with hcs
    · have := colorStart_lt H E.hs hcs
      omega
    · rfl
  refine sum_off_of_pointwise (by omega) _ _ _ (fun l hl1 hlw => ?_) hTot
  split_ifs with hlt
  · have h1 := starts_first_terminal_of_free HP HT u v hu hv E σ hb hW col hBT hlast l (by omega)
    have h2 := hturn l hlt.le
    have c4 := headBoard_start_cases HT E.s l
    have c5 := headBoard_start_cases H0M E.s (c - l)
    rw [h1]
    omega
  · rcases Nat.eq_or_lt_of_le (not_lt.mp hlt) with hl | hl
    · subst hl
      exact start_first_eq_terminal HP H0P u v hu hv E σ hb hvanA c hdiagA
    · rw [z HP l hl, z H0P l hl]

/-- **The total of the start indicators of a head on `(0, c)` is a count of starts.** -/
theorem sum_start_Ioo {w c : ℕ} (H : HeadBoard w) (s : Lambda) {S : Finset ℕ}
    (hH : ∀ x, H.start s x = 1 ↔ (x ∈ S ∧ x < w + 1)) (hc : c ≤ w + 1) :
    ∑ x ∈ Ioo 0 c, H.start s x = (((Ioo 0 c).filter (· ∈ S)).card : ℤ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_Ioo.mp hx
  have h01 := headBoard_start_cases H s x
  by_cases hS : x ∈ S
  · have := (hH x).mpr ⟨hS, by omega⟩
    simp [hS, this]
  · have : H.start s x ≠ 1 := fun h => hS ((hH x).mp h).1
    simp [hS]
    omega

end SkewRestorationClock.Cell
