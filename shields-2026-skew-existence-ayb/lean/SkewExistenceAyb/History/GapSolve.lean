/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Gap
import SkewExistenceAyb.History.Incoming

/-!
# The load before a gap, on the kernels of a word

For a connected word `A` with cuts at `s - 1` and `s + n`, the proper solution `L_A v` restricted
to `[s, s + n]` is the weak solution on the gap mask of the load `v - H τ`, where `τ` is the part of
the solution before `s`.  Hence the individual entries `[C_A]` on the gap rows are
`-M_{1/U_A} L_gap g` plus a term which uses only the solution before the gap.  This is the form
required of the placement entries in `lem:short-window-row` after the fresh date.
-/

namespace SkewExistenceAyb.History

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N s n : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)

/-- The load on the gap `[s, s + n]`: the load `v` less the heat of the solution before `s`. -/
noncomputable def gapLoad (s n : ℕ) (h : s + n < N) (v : Fin (N + 1) → HField) :
    Fin (n + 1) → HField := fun k =>
  v ⟨s + k.val, by have := k.isLt; omega⟩
    - ∑ y ∈ univ.filter (fun y : Fin (N + 1) => y.val < s),
        toep N hS ⟨s + k.val, by have := k.isLt; omega⟩ y * (lM hA hN *ᵥ v) y

/-- **The load before a gap.** -/
theorem gap_solve (s0 : 0 < s) (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n))
    (h : s + n < N) (v : Fin (N + 1) → HField) (x : Fin (n + 1)) :
    (lM hA hN *ᵥ v) ⟨s + x.val, by have := x.isLt; omega⟩
      = ((gapMask hA s0 cut₀ cut₁).inverse *ᵥ gapLoad hA hN s n h v) x := by
  set W := gapMask hA s0 cut₀ cut₁ with hW
  set e : Fin (n + 1) → Fin (N + 1) := fun k => ⟨s + k.val, by have := k.isLt; omega⟩ with he
  set τ := lM hA hN *ᵥ v with hτ
  have hL := isProperInv_lM hA hN
  have einj : Function.Injective e := fun a b c => by
    have c' : s + a.val = s + b.val := congrArg Fin.val c
    exact Fin.ext (by omega)
  have supp : ∀ k, k ∉ W.S → τ (e k) = 0 := by
    intro k hk
    rw [hτ]
    unfold mulVec dotProduct
    refine Finset.sum_eq_zero fun q _ => ?_
    change lM hA hN (e k) q * v q = 0
    rw [hL.row_eq_zero, zero_mul]
    rintro ⟨c, -⟩
    exact hk (mem_filter.2 ⟨mem_univ _, c⟩)
  have test : ∀ p ∈ W.P, (toep N hS *ᵥ τ) (e p) = v (e p) := by
    intro p hp
    have hp' : (e p).val ∈ boundaryX A ∧ (e p).val ≠ N :=
      ⟨(mem_filter.1 hp).2, by change s + p.val ≠ N; have := p.isLt; omega⟩
    have row : ∀ q, (toep N hS * lM hA hN) (e p) q * v q
        = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (e p) q * v q := by
      intro q
      by_cases hq : q.val ∈ boundaryX A ∧ q.val ≠ N
      · rw [hL.right _ _ hp'.1 hp'.2 hq.1 hq.2]
      · have z : (toep N hS * lM hA hN) (e p) q = 0 := by
          rw [mul_apply]
          exact Finset.sum_eq_zero fun y _ => by rw [hL.col_eq_zero hq, mul_zero]
        have ne : e p ≠ q := fun c => hq (c ▸ hp')
        rw [z, one_apply_ne ne]
    rw [hτ, mulVec_mulVec]
    change ∑ q, (toep N hS * lM hA hN) (e p) q * v q = v (e p)
    rw [Finset.sum_congr rfl fun q _ => row q]
    change ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) *ᵥ v) (e p) = v (e p)
    rw [one_mulVec]
  have split : ∀ p : Fin (n + 1), (toep N hS *ᵥ τ) (e p)
      = (heatSquare n *ᵥ fun k => τ (e k)) p
        + ∑ y ∈ univ.filter (fun y : Fin (N + 1) => y.val < s), toep N hS (e p) y * τ y := by
    intro p
    unfold mulVec dotProduct
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun y : Fin (N + 1) => y.val < s),
      add_comm]
    congr 1
    symm
    refine Finset.sum_of_injOn e einj.injOn (fun k _ => ?_) (fun y hy hy' => ?_) (fun k _ => ?_)
    · exact mem_filter.2 ⟨mem_univ _, by change ¬s + k.val < s; omega⟩
    · have ys : ¬y.val < s := (mem_filter.1 hy).2
      have big : (e p).val < y.val := by
        by_contra c
        have c' : y.val ≤ s + p.val := not_lt.1 c
        have := p.isLt
        exact hy' ⟨⟨y.val - s, by omega⟩, mem_coe.2 (mem_univ _),
          Fin.ext (by change s + (y.val - s) = y.val; omega)⟩
      have z : toep N hS (e p) y = 0 := by
        simp only [toep, of_apply]
        exact ite_eq_right (not_le.2 (Fin.lt_def.2 big))
      change toep N hS (e p) y * τ y = 0
      rw [z, zero_mul]
    · change heatSquare n p k * τ (e k) = toep N hS (e p) (e k) * τ (e k)
      congr 1
      rw [heatSquare_eq_toep]
      simp only [toep, of_apply, Fin.le_def]
      change _ = if s + k.val ≤ s + p.val then coeff (s + p.val - (s + k.val)) hS else 0
      exact if_congr (by omega) (by rw [Nat.add_sub_add_left]) rfl
  have zero := eq_zero_of_paddedInverse W.isPaddedInverse
    ((fun k => τ (e k)) - W.inverse *ᵥ gapLoad hA hN s n h v) (fun k hk => by
      have l0 : (W.inverse *ᵥ gapLoad hA hN s n h v) k = 0 := by
        unfold mulVec dotProduct
        exact Finset.sum_eq_zero fun q _ => by
          have : W.inverse k q = 0 := by_contra fun c => hk (W.isPaddedInverse.support _ _ c).1
          change W.inverse k q * gapLoad hA hN s n h v q = 0
          rw [this, zero_mul]
      rw [Pi.sub_apply, supp k hk, l0, sub_zero]) (fun p hp => by
      have r : (heatSquare n *ᵥ (W.inverse *ᵥ gapLoad hA hN s n h v)) p
          = gapLoad hA hN s n h v p := by
        rw [mulVec_mulVec]
        change ∑ q, (heatSquare n * W.inverse) p q * gapLoad hA hN s n h v q = _
        rw [Finset.sum_eq_single p]
        · rw [W.isPaddedInverse.right p hp p hp, ite_eq_left rfl, one_mul]
        · intro q _ qp
          by_cases hq : q ∈ W.P
          · rw [W.isPaddedInverse.right p hp q hq, ite_eq_right (Ne.symm qp), zero_mul]
          · have z : (heatSquare n * W.inverse) p q = 0 := by
              rw [mul_apply]
              refine Finset.sum_eq_zero fun y _ => ?_
              have : W.inverse y q = 0 :=
                by_contra fun c => hq (W.isPaddedInverse.support _ _ c).2
              rw [this, mul_zero]
            rw [z, zero_mul]
        · exact fun c => absurd (mem_univ _) c
      rw [mulVec_sub, Pi.sub_apply, r, gapLoad, ← test p hp, split p, add_sub_cancel_right,
        sub_self])
  exact sub_eq_zero.1 (congrFun zero x)

/-- The column of `M_{1/U_{A*}}` at the exponent `y`: the load of the entries `[C_A]_{x,y}`. -/
noncomputable def kernelLoad (y : Fin (N + 1)) : Fin (N + 1) → HField := fun i =>
  toep N (uS (isConnectedSkew_rotate hA))⁻¹ i y

/-- The part of `[C_A]_{s+x, y}` which uses the solution before the gap only. -/
noncomputable def earlierTerm (s : ℕ) (y : Fin (N + 1)) (x : ℕ) : HField :=
  -∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
    coeff (s + x - z.val) (uS hA)⁻¹ * (lM hA hN *ᵥ kernelLoad hA y) z

/-- **The entries on a gap.** -/
theorem entry_on_gap (s0 : 0 < s) (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n))
    (h : s + n < N) (y : Fin (N + 1)) (x : Fin (n + 1)) :
    kernelEntry hA hN (s + x.val) y.val
      = (toep n (uS hA)⁻¹ *ᵥ -((gapMask hA s0 cut₀ cut₁).inverse
          *ᵥ gapLoad hA hN s n h (kernelLoad hA y))) x + earlierTerm hA hN s y x.val := by
  have xlt := x.isLt
  have xN : s + x.val < N + 1 := by omega
  set τ := lM hA hN *ᵥ kernelLoad hA y with hτ
  have entry : kernelEntry hA hN (s + x.val) y.val
      = -∑ z, toep N (uS hA)⁻¹ ⟨s + x.val, xN⟩ z * τ z := by
    have rv : Fin.rev (⟨N - y.val, by omega⟩ : Fin (N + 1)) = y := by
      have := y.isLt
      exact Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [kernelEntry, ent_of_lt _ xN (by omega), cM_eq, neg_apply, submatrix_apply, id_eq, rv,
      Matrix.mul_assoc, mul_apply]
    rfl
  set e : Fin (n + 1) → Fin (N + 1) := fun k => ⟨s + k.val, by have := k.isLt; omega⟩ with he
  have einj : Function.Injective e := fun a b c => by
    have c' : s + a.val = s + b.val := congrArg Fin.val c
    exact Fin.ext (by omega)
  have gap : ∑ z ∈ univ.filter (fun z : Fin (N + 1) => ¬z.val < s),
        toep N (uS hA)⁻¹ ⟨s + x.val, xN⟩ z * τ z
      = ∑ k, toep n (uS hA)⁻¹ x k * τ (e k) := by
    symm
    refine Finset.sum_of_injOn e einj.injOn (fun k _ => ?_) (fun z hz hz' => ?_) (fun k _ => ?_)
    · exact mem_filter.2 ⟨mem_univ _, by change ¬s + k.val < s; omega⟩
    · have zs : ¬z.val < s := (mem_filter.1 hz).2
      have big : s + x.val < z.val := by
        by_contra c
        exact hz' ⟨⟨z.val - s, by omega⟩, mem_coe.2 (mem_univ _),
          Fin.ext (by change s + (z.val - s) = z.val; omega)⟩
      have zz : toep N (uS hA)⁻¹ ⟨s + x.val, xN⟩ z = 0 := by
        simp only [toep, of_apply]
        exact ite_eq_right (not_le.2 (Fin.lt_def.2 big))
      rw [zz, zero_mul]
    · congr 1
      simp only [toep, of_apply, Fin.le_def]
      change _ = if s + k.val ≤ s + x.val then coeff (s + x.val - (s + k.val)) (uS hA)⁻¹ else 0
      exact if_congr (by omega) (by rw [Nat.add_sub_add_left]) rfl
  have before : ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
        toep N (uS hA)⁻¹ ⟨s + x.val, xN⟩ z * τ z
      = ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
        coeff (s + x.val - z.val) (uS hA)⁻¹ * τ z := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have zs : z.val < s := (mem_filter.1 hz).2
    have : z ≤ (⟨s + x.val, xN⟩ : Fin (N + 1)) := Fin.le_def.2 (by change z.val ≤ s + x.val; omega)
    simp only [toep, of_apply]
    rw [ite_eq_left this]
  have sol : (fun k => τ (e k)) = (gapMask hA s0 cut₀ cut₁).inverse
      *ᵥ gapLoad hA hN s n h (kernelLoad hA y) :=
    funext fun k => gap_solve hA hN s0 cut₀ cut₁ h _ k
  rw [entry, ← Finset.sum_filter_add_sum_filter_not univ (fun z : Fin (N + 1) => z.val < s),
    gap, before, earlierTerm, ← sol, mulVec_neg, Pi.neg_apply, neg_add, add_comm]
  rfl

/-- **`lem:short-window-row` on a word**, conditional on the reflection, the incoming comparison,
equal gap loads and equal earlier terms after the fresh date, the cuts which end the touched
wholes before `τ`, and the scalar equations.  The gaps are those of `A` from `s₁` and `s₂`, the
fresh positions of the two placements; the increment is read on the entries of `A`. -/
theorem short_window_row_of_word (C : ℤ → ℤ → HField) (b c d e t R i : ℤ) {s₁ s₂ τ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂) (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n)) (h₁ : s₁ + n < N) (h₂ : s₂ + n < N)
    (reflected : ∀ j, e < j → j < t - R + i →
      C (c - R - (t - R + i + e - j) + (t + i)) (c - R - (t - R + i + e - j) + e)
          - C (b - (t - R + i + e - j) + (t + i)) (b - (t - R + i + e - j) + e)
        = C (c - R - j + (t + i)) (c - R - j + e) - C (b - j + (t + i)) (b - j + e))
    (incoming : ∀ x p, R < x → x < t → 0 < p → p < t - R → placementDiff C (c - R) b x p = 0)
    (after : ∀ w : Fin (n + 1), 0 < (w.val : ℤ) → (w.val : ℤ) < i → e < i - w.val →
      i - w.val ≠ t - R + e → ∃ y₁ y₂ : Fin (N + 1),
        C (c - R + (t + w.val)) (c - R - (i - w.val - e))
          = kernelEntry hA hN (s₁ + w.val) y₁.val ∧
        C (b + (t + w.val)) (b - (i - w.val - e)) = kernelEntry hA hN (s₂ + w.val) y₂.val ∧
        gapLoad hA hN s₁ n h₁ (kernelLoad hA y₁) = gapLoad hA hN s₂ n h₂ (kernelLoad hA y₂) ∧
        earlierTerm hA hN s₁ y₁ w.val = earlierTerm hA hN s₂ y₂ w.val)
    (τ0 : 0 < τ) (hu : ∀ k < τ, coeff k (uS hA) ∈ lettersBefore τ) (u0 : coeff 0 (uS hA) = 1)
    (iτ : i ≤ τ) (iN : i ≤ n + 1)
    (cuts : ∀ w : Fin (n + 1), (w.val : ℤ) < i →
      (∃ k : Fin (n + 1), w ≤ k ∧ k.val < τ ∧ IsCut A (s₁ + k.val)) ∧
        ∃ k : Fin (n + 1), w ≤ k ∧ k.val < τ ∧ IsCut A (s₂ + k.val))
    (scalar : ∀ w : Fin (n + 1), 0 < w.val → (w.val : ℤ) < i →
      ∑ l, ((gapMask hA s₁0 cut₁₀ cut₁₁).stopPostRow (uS hA) w 0 l
          - (gapMask hA s₂0 cut₂₀ cut₂₁).stopPostRow (uS hA) w 0 l) * postForce (uS hA) τ l.val
        = 0)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) :
    C (c - R - j + (t + i)) (c - R - j + e) = C (b - j + (t + i)) (b - j + e) := by
  refine sub_eq_zero.1 (short_window_row_of_forward C (c - R) b d e t R i
    (fun k => C (c - R - k + (t + i)) (c - R - k + e) - C (b - k + (t + i)) (b - k + e))
    (fun _ => rfl) reflected incoming ?_ he lower upper off center)
  intro w w0 wi hew hwn
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, w = v := ⟨w.toNat, (Int.toNat_of_nonneg w0.le).symm⟩
  have vn : v < n + 1 := by omega
  obtain ⟨y₁, y₂, e₁, e₂, load, early⟩ := after ⟨v, vn⟩ w0 wi hew hwn
  obtain ⟨⟨k₁, wk₁, kτ₁, c₁⟩, k₂, wk₂, kτ₂, c₂⟩ := cuts ⟨v, vn⟩ wi
  have hT := gapMask_stopFrom_lt hA s₁0 cut₁₀ cut₁₁ ⟨v, vn⟩ k₁ wk₁ kτ₁ c₁
  have hS' := gapMask_stopFrom_lt hA s₂0 cut₂₀ cut₂₁ ⟨v, vn⟩ k₂ wk₂ kτ₂ c₂
  have r := forward_of_rows _ _ τ0 (uS hA) u0 hu ⟨v, vn⟩ (show v < τ by omega) hT hS'
    (scalar ⟨v, vn⟩ (show 0 < v by omega) wi)
    (gapLoad hA hN s₂ n h₂ (kernelLoad hA y₂))
  rw [placementDiff, e₁, e₂, entry_on_gap hA hN s₁0 cut₁₀ cut₁₁ h₁ y₁ ⟨v, vn⟩,
    entry_on_gap hA hN s₂0 cut₂₀ cut₂₁ h₂ y₂ ⟨v, vn⟩, load, early, r, sub_self]

end SkewExistenceAyb.History
