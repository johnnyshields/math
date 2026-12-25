/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.GapSolve

/-!
# The common negative input of two placements

The gap load and the earlier term of `entry_on_gap` depend on the solution before the gap only
through its values read backwards from the gap.  So two placements with the same backward values,
and columns at the same distance before their gaps, have equal loads and equal earlier terms.  The
backward values agree when the two gaps are preceded, between cuts, by windows with the same
boundary sets which contain the column.
-/

namespace SkewExistenceAyb.History

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)

/-- The value of the solution of the column `y` at distance `m` before the position `s`. -/
noncomputable def backInput (s : ℕ) (y : Fin (N + 1)) (m : ℕ) : HField :=
  if h : m ≤ s ∧ s - m < N + 1 then (lM hA hN *ᵥ kernelLoad hA y) ⟨s - m, h.2⟩ else 0

theorem kernelLoad_apply (y q : Fin (N + 1)) : kernelLoad hA y q
    = if y.val ≤ q.val then coeff (q.val - y.val) (uS (isConnectedSkew_rotate hA))⁻¹ else 0 := rfl

/-- A sum over the positions before `s`, read backwards. -/
theorem sum_before {s M : ℕ} (sN : s ≤ N) (sM : s ≤ M) (y : Fin (N + 1)) (f : ℕ → HField) :
    ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
        f (s - z.val) * (lM hA hN *ᵥ kernelLoad hA y) z
      = ∑ m ∈ Icc 1 M, f m * backInput hA hN s y m := by
  refine Finset.sum_of_injOn (fun z : Fin (N + 1) => s - z.val) (fun a ha b hb h => ?_)
    (fun z hz => ?_) (fun m hm hm' => ?_) (fun z hz => ?_)
  · have ha' : a.val < s := (mem_filter.1 ha).2
    have hb' : b.val < s := (mem_filter.1 hb).2
    have h' : s - a.val = s - b.val := h
    exact Fin.ext (by omega)
  · have : z.val < s := (mem_filter.1 hz).2
    refine mem_coe.2 (mem_Icc.2 ⟨?_, ?_⟩) <;> dsimp only <;> omega
  · have m1 := (mem_Icc.1 hm).1
    have ms : ¬m ≤ s := fun c => by
      refine hm' ⟨⟨s - m, by omega⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), ?_⟩
      · change s - m < s
        omega
      · change s - (s - m) = m
        omega
    rw [backInput, dite_eq_right (fun c => ms c.1), mul_zero]
  · have zs : z.val < s := (mem_filter.1 hz).2
    have h : s - z.val ≤ s ∧ s - (s - z.val) < N + 1 := ⟨by omega, by omega⟩
    rw [backInput, dite_eq_left h]
    congr 2
    exact Fin.ext (by change z.val = s - (s - z.val); omega)

/-- **Equal loads and earlier terms** for two placements with a common negative input. -/
theorem load_eq_of_backInput {s₁ s₂ n p : ℕ} (h₁ : s₁ + n < N) (h₂ : s₂ + n < N)
    (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = s₁) (p₂ : y₂.val + p = s₂)
    (back : ∀ m, 1 ≤ m → backInput hA hN s₁ y₁ m = backInput hA hN s₂ y₂ m) :
    gapLoad hA hN s₁ n h₁ (kernelLoad hA y₁) = gapLoad hA hN s₂ n h₂ (kernelLoad hA y₂) ∧
      ∀ x, earlierTerm hA hN s₁ y₁ x = earlierTerm hA hN s₂ y₂ x := by
  have same : ∀ f : ℕ → HField,
      ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s₁),
          f (s₁ - z.val) * (lM hA hN *ᵥ kernelLoad hA y₁) z
        = ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s₂),
          f (s₂ - z.val) * (lM hA hN *ᵥ kernelLoad hA y₂) z := by
    intro f
    rw [sum_before hA hN (M := max s₁ s₂) (by omega) (le_max_left _ _),
      sum_before hA hN (M := max s₁ s₂) (by omega) (le_max_right _ _)]
    exact Finset.sum_congr rfl fun m hm => by rw [back m (mem_Icc.1 hm).1]
  refine ⟨funext fun k => ?_, fun x => ?_⟩
  · have heat : ∀ (s : ℕ) (hs : s + n < N) (y : Fin (N + 1)),
        ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
            toep N hS ⟨s + k.val, by have := k.isLt; omega⟩ z
              * (lM hA hN *ᵥ kernelLoad hA y) z
          = ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
            coeff (k.val + (s - z.val)) hS * (lM hA hN *ᵥ kernelLoad hA y) z := by
      intro s hs y
      refine Finset.sum_congr rfl fun z hz => ?_
      have zs : z.val < s := (mem_filter.1 hz).2
      have le : z ≤ (⟨s + k.val, by have := k.isLt; omega⟩ : Fin (N + 1)) :=
        Fin.le_def.2 (by change z.val ≤ s + k.val; omega)
      simp only [toep, of_apply]
      rw [ite_eq_left le]
      change coeff (s + k.val - z.val) hS * _ = _
      rw [show s + k.val - z.val = k.val + (s - z.val) by omega]
    have load : ∀ (s : ℕ) (hs : s + n < N) (y : Fin (N + 1)), y.val + p = s →
        kernelLoad hA y ⟨s + k.val, by have := k.isLt; omega⟩
          = coeff (k.val + p) (uS (isConnectedSkew_rotate hA))⁻¹ := by
      intro s hs y hy
      have le : y.val ≤ s + k.val := by omega
      rw [kernelLoad_apply]
      change (if y.val ≤ s + k.val then coeff (s + k.val - y.val) _ else 0) = _
      rw [ite_eq_left le]
      congr 2
      omega
    unfold gapLoad
    rw [load s₁ h₁ y₁ p₁, load s₂ h₂ y₂ p₂, heat s₁ h₁ y₁, heat s₂ h₂ y₂,
      same fun m => coeff (k.val + m) hS]
  · have term : ∀ (s : ℕ) (y : Fin (N + 1)), earlierTerm hA hN s y x
        = -∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
          coeff (x + (s - z.val)) (uS hA)⁻¹ * (lM hA hN *ᵥ kernelLoad hA y) z := by
      intro s y
      unfold earlierTerm
      congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      have zs : z.val < s := (mem_filter.1 hz).2
      rw [show s + x - z.val = x + (s - z.val) by omega]
    rw [term, term, same fun m => coeff (x + m) (uS hA)⁻¹]

/-- A load vanishing up to a cut has a solution vanishing up to the cut. -/
theorem solution_zero_to_cut {c : ℕ} (cut : IsCut A c) (cN : c < N) (v : Fin (N + 1) → HField)
    (hv : ∀ q : Fin (N + 1), q.val ≤ c → v q = 0) (z : Fin (N + 1)) (hz : z.val ≤ c) :
    (lM hA hN *ᵥ v) z = 0 := by
  have first : ∀ w : Fin (N + 1), w.val = 0 → (lM hA hN *ᵥ v) w = 0 := by
    intro w hw
    unfold mulVec dotProduct
    refine Finset.sum_eq_zero fun q _ => ?_
    change lM hA hN w q * v q = 0
    rw [(isProperInv_lM hA hN).row_eq_zero (fun h => h.2 hw), zero_mul]
  rcases Nat.eq_zero_or_pos z.val with h | h
  · exact first z h
  have cut0 : IsCut A 0 := ⟨by have := cut.1; omega, (closedWord_wordX_wordY hA).height_first⟩
  have cut1 : IsCut A (1 + (c - 1)) := by rwa [show 1 + (c - 1) = c by omega]
  have sol := gap_solve hA hN (s := 1) (n := c - 1) one_pos cut0 cut1 (by omega) v
    ⟨z.val - 1, by omega⟩
  have load : gapLoad hA hN 1 (c - 1) (by omega) v = 0 := by
    funext k
    have klt := k.isLt
    have e1 : v ⟨1 + k.val, by omega⟩ = 0 := hv _ (show 1 + k.val ≤ c by omega)
    unfold gapLoad
    rw [e1, Finset.sum_eq_zero fun w hw => ?_, sub_zero, Pi.zero_apply]
    have w1 : w.val < 1 := (mem_filter.1 hw).2
    rw [first w (by omega), mul_zero]
  rw [load, mulVec_zero] at sol
  have e : (⟨1 + (z.val - 1), by omega⟩ : Fin (N + 1)) = z := Fin.ext (by
    change 1 + (z.val - 1) = z.val
    omega)
  rwa [e] at sol

/-- **The common negative input of equal preceding windows.**  The windows `[r, r + n]`, each
between cuts, have the same boundary sets, and the columns lie in them at the same distance `p`
before their ends `r + n + 1`. -/
theorem backInput_eq_of_windows {r₁ r₂ n p : ℕ} (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (cut₁₀ : IsCut A (r₁ - 1)) (cut₁₁ : IsCut A (r₁ + n)) (cut₂₀ : IsCut A (r₂ - 1))
    (cut₂₁ : IsCut A (r₂ + n)) (h₁ : r₁ + n < N) (h₂ : r₂ + n < N)
    (inputs : gapS A r₁ n = gapS A r₂ n) (tests : gapP A r₁ n = gapP A r₂ n)
    (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = r₁ + n + 1) (p₂ : y₂.val + p = r₂ + n + 1)
    (pn : p ≤ n + 1) (m : ℕ) (m1 : 1 ≤ m) :
    backInput hA hN (r₁ + n + 1) y₁ m = backInput hA hN (r₂ + n + 1) y₂ m := by
  -- below the window the solution vanishes
  have below : ∀ (r : ℕ), 0 < r → IsCut A (r - 1) → r + n < N → ∀ y : Fin (N + 1),
      y.val + p = r + n + 1 → ∀ z : Fin (N + 1), z.val < r →
        (lM hA hN *ᵥ kernelLoad hA y) z = 0 := by
    intro r r0 cut hr y hy z hz
    refine solution_zero_to_cut hA hN cut (by omega) _ (fun q hq => ?_) z (by omega)
    rw [kernelLoad_apply, ite_eq_right (by omega)]
  have window : ∀ (r : ℕ) (r0 : 0 < r) (c₀ : IsCut A (r - 1)) (c₁ : IsCut A (r + n))
      (hr : r + n < N) (y : Fin (N + 1)), y.val + p = r + n + 1 → ∀ k : Fin (n + 1),
        (lM hA hN *ᵥ kernelLoad hA y) ⟨r + k.val, by have := k.isLt; omega⟩
          = ((gapMask hA r0 c₀ c₁).inverse *ᵥ fun j : Fin (n + 1) =>
              if n + 1 - p ≤ j.val then
                coeff (j.val - (n + 1 - p)) (uS (isConnectedSkew_rotate hA))⁻¹ else 0) k := by
    intro r r0 c₀ c₁ hr y hy k
    rw [gap_solve hA hN r0 c₀ c₁ hr]
    congr 2
    funext j
    have jlt := j.isLt
    unfold gapLoad
    rw [Finset.sum_eq_zero fun z hz => ?_, sub_zero, kernelLoad_apply]
    · change (if y.val ≤ r + j.val then coeff (r + j.val - y.val) _ else 0) = _
      refine if_congr (by omega) ?_ rfl
      congr 2
      omega
    · rw [below r r0 c₀ hr y hy z (mem_filter.1 hz).2, mul_zero]
  have masks : gapMask hA r₁0 cut₁₀ cut₁₁ = gapMask hA r₂0 cut₂₀ cut₂₁ := by
    unfold gapMask
    simp only [inputs, tests]
  unfold backInput
  by_cases hm : m ≤ n + 1
  · have a₁ : m ≤ r₁ + n + 1 ∧ r₁ + n + 1 - m < N + 1 := ⟨by omega, by omega⟩
    have a₂ : m ≤ r₂ + n + 1 ∧ r₂ + n + 1 - m < N + 1 := ⟨by omega, by omega⟩
    rw [dite_eq_left a₁, dite_eq_left a₂]
    have e : ∀ r, (hr : r + n + 1 - m < N + 1) → (⟨r + n + 1 - m, hr⟩ : Fin (N + 1))
        = ⟨r + (n + 1 - m), by omega⟩ := fun r hr => Fin.ext (by
          change r + n + 1 - m = r + (n + 1 - m)
          omega)
    rw [e r₁ a₁.2, e r₂ a₂.2,
      window r₁ r₁0 cut₁₀ cut₁₁ h₁ y₁ p₁ ⟨n + 1 - m, by omega⟩,
      window r₂ r₂0 cut₂₀ cut₂₁ h₂ y₂ p₂ ⟨n + 1 - m, by omega⟩, masks]
  · have zero : ∀ (r : ℕ), 0 < r → IsCut A (r - 1) → r + n < N → ∀ y : Fin (N + 1),
        y.val + p = r + n + 1 →
        (if h : m ≤ r + n + 1 ∧ r + n + 1 - m < N + 1 then
          (lM hA hN *ᵥ kernelLoad hA y) ⟨r + n + 1 - m, h.2⟩ else 0) = 0 := by
      intro r r0 cut hr y hy
      split_ifs with h
      · exact below r r0 cut hr y hy _ (show r + n + 1 - m < r by omega)
      · rfl
    rw [zero r₁ r₁0 cut₁₀ h₁ y₁ p₁, zero r₂ r₂0 cut₂₀ h₂ y₂ p₂]

/-- **Equal loads and earlier terms from equal preceding windows.** -/
theorem load_eq_of_windows {r₁ r₂ n p m : ℕ} (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (cut₁₀ : IsCut A (r₁ - 1)) (cut₁₁ : IsCut A (r₁ + n)) (cut₂₀ : IsCut A (r₂ - 1))
    (cut₂₁ : IsCut A (r₂ + n)) (h₁ : r₁ + n + 1 + m < N) (h₂ : r₂ + n + 1 + m < N)
    (inputs : gapS A r₁ n = gapS A r₂ n) (tests : gapP A r₁ n = gapP A r₂ n)
    (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = r₁ + n + 1) (p₂ : y₂.val + p = r₂ + n + 1)
    (pn : p ≤ n + 1) :
    gapLoad hA hN (r₁ + n + 1) m h₁ (kernelLoad hA y₁)
        = gapLoad hA hN (r₂ + n + 1) m h₂ (kernelLoad hA y₂) ∧
      ∀ x, earlierTerm hA hN (r₁ + n + 1) y₁ x = earlierTerm hA hN (r₂ + n + 1) y₂ x :=
  load_eq_of_backInput hA hN h₁ h₂ y₁ y₂ p₁ p₂ fun k k1 =>
    backInput_eq_of_windows hA hN r₁0 r₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ (by omega) (by omega)
      inputs tests y₁ y₂ p₁ p₂ pn k k1

/-- **`lem:short-window-row` on a word with equal preceding windows**, conditional on the
reflection, the incoming comparison, the cuts which end the touched wholes before `τ` and the
scalar equations.  Each gap starts at `rᵢ + L + 1`, after a window `[rᵢ, rᵢ + L]`. -/
theorem short_window_row_of_windows (C : ℤ → ℤ → HField) (b c d e t R i : ℤ) {r₁ r₂ L n τ : ℕ}
    (r₁0 : 0 < r₁) (r₂0 : 0 < r₂) (w₁₀ : IsCut A (r₁ - 1)) (w₁₁ : IsCut A (r₁ + L))
    (w₂₀ : IsCut A (r₂ - 1)) (w₂₁ : IsCut A (r₂ + L))
    (cut₁₀ : IsCut A (r₁ + L + 1 - 1)) (cut₁₁ : IsCut A (r₁ + L + 1 + n))
    (cut₂₀ : IsCut A (r₂ + L + 1 - 1)) (cut₂₁ : IsCut A (r₂ + L + 1 + n))
    (h₁ : r₁ + L + 1 + n < N) (h₂ : r₂ + L + 1 + n < N)
    (inputs : gapS A r₁ L = gapS A r₂ L) (tests : gapP A r₁ L = gapP A r₂ L)
    (reflected : ∀ j, e < j → j < t - R + i →
      C (c - R - (t - R + i + e - j) + (t + i)) (c - R - (t - R + i + e - j) + e)
          - C (b - (t - R + i + e - j) + (t + i)) (b - (t - R + i + e - j) + e)
        = C (c - R - j + (t + i)) (c - R - j + e) - C (b - j + (t + i)) (b - j + e))
    (incoming : ∀ x p, R < x → x < t → 0 < p → p < t - R → placementDiff C (c - R) b x p = 0)
    (after : ∀ w : Fin (n + 1), 0 < (w.val : ℤ) → (w.val : ℤ) < i → e < i - w.val →
      i - w.val ≠ t - R + e → ∃ (p : ℕ) (y₁ y₂ : Fin (N + 1)), p ≤ L + 1 ∧
        y₁.val + p = r₁ + L + 1 ∧ y₂.val + p = r₂ + L + 1 ∧
        C (c - R + (t + w.val)) (c - R - (i - w.val - e))
          = kernelEntry hA hN (r₁ + L + 1 + w.val) y₁.val ∧
        C (b + (t + w.val)) (b - (i - w.val - e))
          = kernelEntry hA hN (r₂ + L + 1 + w.val) y₂.val)
    (τ0 : 0 < τ) (hu : ∀ k < τ, coeff k (uS hA) ∈ lettersBefore τ) (u0 : coeff 0 (uS hA) = 1)
    (iτ : i ≤ τ) (iN : i ≤ n + 1)
    (cuts : ∀ w : Fin (n + 1), (w.val : ℤ) < i →
      (∃ k : Fin (n + 1), w ≤ k ∧ k.val < τ ∧ IsCut A (r₁ + L + 1 + k.val)) ∧
        ∃ k : Fin (n + 1), w ≤ k ∧ k.val < τ ∧ IsCut A (r₂ + L + 1 + k.val))
    (scalar : ∀ w : Fin (n + 1), 0 < w.val → (w.val : ℤ) < i →
      ∑ l, ((gapMask hA (s := r₁ + L + 1) (by omega) cut₁₀ cut₁₁).stopPostRow (uS hA) w 0 l
          - (gapMask hA (s := r₂ + L + 1) (by omega) cut₂₀ cut₂₁).stopPostRow (uS hA) w 0 l)
          * postForce (uS hA) τ l.val = 0)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) :
    C (c - R - j + (t + i)) (c - R - j + e) = C (b - j + (t + i)) (b - j + e) := by
  refine short_window_row_of_word hA hN C b c d e t R i (by omega) (by omega) cut₁₀ cut₁₁ cut₂₀
    cut₂₁ h₁ h₂ reflected incoming (fun w w0 wi hew hwn => ?_) τ0 hu u0 iτ iN cuts scalar he
    lower upper off center
  obtain ⟨p, y₁, y₂, pL, p₁, p₂, e₁, e₂⟩ := after w w0 wi hew hwn
  have eq := load_eq_of_windows hA hN r₁0 r₂0 w₁₀ w₁₁ w₂₀ w₂₁ h₁ h₂ inputs tests y₁ y₂ p₁ p₂ pL
  exact ⟨y₁, y₂, e₁, e₂, eq.1, eq.2 _⟩

end SkewExistenceAyb.History
