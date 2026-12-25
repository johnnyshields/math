/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.CommonInput

/-!
# The head adjustment at two placements

Before the fresh date the two placements continue a common negative input on windows whose
boundary sets may differ, as when one ending is the other less one label.  If both windows have
their inputs in a mask of total excess one, and their tests contain its tests, the two solutions
differ by a multiple of the initial unit, and left division removes that multiple from the positive
rows.  This is the incoming comparison of `lem:short-window-row`.
-/

namespace SkewExistenceAyb.History

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)

/-- The solution of the column `y` on the window `[s, s + m]`. -/
noncomputable def windowSol (s m : ℕ) (h : s + m < N) (y : Fin (N + 1)) : Fin (m + 1) → HField :=
  fun k => (lM hA hN *ᵥ kernelLoad hA y) ⟨s + k.val, by have := k.isLt; omega⟩

/-- At a test of the word the window solution has the gap load as heat output. -/
theorem heat_windowSol {s m : ℕ} (h : s + m < N) (y : Fin (N + 1)) (p : Fin (m + 1))
    (hp : p ∈ gapP A s m) :
    (heatSquare m *ᵥ windowSol hA hN s m h y) p
      = gapLoad hA hN s m h (kernelLoad hA y) p := by
  set e : Fin (m + 1) → Fin (N + 1) := fun k => ⟨s + k.val, by have := k.isLt; omega⟩ with he
  set v := kernelLoad hA y with hv
  set τ := lM hA hN *ᵥ v with hτ
  have hL := isProperInv_lM hA hN
  have einj : Function.Injective e := fun a b c => by
    have c' : s + a.val = s + b.val := congrArg Fin.val c
    exact Fin.ext (by omega)
  have hp' : (e p).val ∈ boundaryX A ∧ (e p).val ≠ N :=
    ⟨(mem_filter.1 hp).2, by change s + p.val ≠ N; have := p.isLt; omega⟩
  have test : (toep N hS *ᵥ τ) (e p) = v (e p) := by
    have row : ∀ q, (toep N hS * lM hA hN) (e p) q * v q
        = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) (e p) q * v q := by
      intro q
      by_cases hq : q.val ∈ boundaryX A ∧ q.val ≠ N
      · rw [hL.right _ _ hp'.1 hp'.2 hq.1 hq.2]
      · have z : (toep N hS * lM hA hN) (e p) q = 0 := by
          rw [mul_apply]
          exact Finset.sum_eq_zero fun w _ => by rw [hL.col_eq_zero hq, mul_zero]
        have ne : e p ≠ q := fun c => hq (c ▸ hp')
        rw [z, one_apply_ne ne]
    rw [hτ, mulVec_mulVec]
    change ∑ q, (toep N hS * lM hA hN) (e p) q * v q = v (e p)
    rw [Finset.sum_congr rfl fun q _ => row q]
    change ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) *ᵥ v) (e p) = v (e p)
    rw [one_mulVec]
  have split : (toep N hS *ᵥ τ) (e p)
      = (heatSquare m *ᵥ windowSol hA hN s m h y) p
        + ∑ w ∈ univ.filter (fun w : Fin (N + 1) => w.val < s), toep N hS (e p) w * τ w := by
    unfold mulVec dotProduct
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun w : Fin (N + 1) => w.val < s),
      add_comm]
    congr 1
    symm
    refine Finset.sum_of_injOn e einj.injOn (fun k _ => ?_) (fun w hw hw' => ?_) (fun k _ => ?_)
    · exact mem_filter.2 ⟨mem_univ _, by change ¬s + k.val < s; omega⟩
    · have ws : ¬w.val < s := (mem_filter.1 hw).2
      have big : (e p).val < w.val := by
        by_contra c
        have c' : w.val ≤ s + p.val := not_lt.1 c
        have := p.isLt
        exact hw' ⟨⟨w.val - s, by omega⟩, mem_coe.2 (mem_univ _),
          Fin.ext (by change s + (w.val - s) = w.val; omega)⟩
      have z : toep N hS (e p) w = 0 := by
        simp only [toep, of_apply]
        exact ite_eq_right (not_le.2 (Fin.lt_def.2 big))
      change toep N hS (e p) w * τ w = 0
      rw [z, zero_mul]
    · change heatSquare m p k * τ (e k) = toep N hS (e p) (e k) * τ (e k)
      congr 1
      rw [heatSquare_eq_toep]
      simp only [toep, of_apply, Fin.le_def]
      change _ = if s + k.val ≤ s + p.val then coeff (s + p.val - (s + k.val)) hS else 0
      exact if_congr (by omega) (by rw [Nat.add_sub_add_left]) rfl
  change _ = v (e p) - _
  rw [← test, split, add_sub_cancel_right]

/-- An entry on a window: the earlier term less the left quotient of the window solution. -/
theorem entry_on_window {s m : ℕ} (h : s + m < N) (y : Fin (N + 1)) (x : Fin (m + 1)) :
    kernelEntry hA hN (s + x.val) y.val
      = earlierTerm hA hN s y x.val
        - (toep m (uS hA)⁻¹ *ᵥ windowSol hA hN s m h y) x := by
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
  set e : Fin (m + 1) → Fin (N + 1) := fun k => ⟨s + k.val, by have := k.isLt; omega⟩ with he
  have einj : Function.Injective e := fun a b c => by
    have c' : s + a.val = s + b.val := congrArg Fin.val c
    exact Fin.ext (by omega)
  have here : ∑ z ∈ univ.filter (fun z : Fin (N + 1) => ¬z.val < s),
        toep N (uS hA)⁻¹ ⟨s + x.val, xN⟩ z * τ z
      = (toep m (uS hA)⁻¹ *ᵥ windowSol hA hN s m h y) x := by
    unfold mulVec dotProduct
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
    · change toep m (uS hA)⁻¹ x k * τ (e k) = _
      congr 1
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
  rw [entry, ← Finset.sum_filter_add_sum_filter_not univ (fun z : Fin (N + 1) => z.val < s),
    here, before, earlierTerm, neg_add, ← sub_eq_add_neg]

/-- **The head adjustment.**  Two placements with a common negative input, on windows whose inputs
lie in a mask `(S, P)` of total excess one and whose tests contain `P`, have equal entries at the
positive rows. -/
theorem entry_eq_of_head_adjustment {s₁ s₂ m p : ℕ} (h₁ : s₁ + m < N) (h₂ : s₂ + m < N)
    (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = s₁) (p₂ : y₂.val + p = s₂)
    (back : ∀ k, 1 ≤ k → backInput hA hN s₁ y₁ k = backInput hA hN s₂ y₂ k)
    {S P : Finset (Fin (m + 1))} (total : S.card = P.card + 1)
    (weak : ∀ k, (P.filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card)
    (unit : vec m (uS hA) ∈ homog S P)
    (inputs₁ : gapS A s₁ m ⊆ S) (inputs₂ : gapS A s₂ m ⊆ S)
    (tests₁ : P ⊆ gapP A s₁ m) (tests₂ : P ⊆ gapP A s₂ m)
    (x : Fin (m + 1)) (hx : x ≠ 0) :
    kernelEntry hA hN (s₁ + x.val) y₁.val = kernelEntry hA hN (s₂ + x.val) y₂.val := by
  have eq := load_eq_of_backInput hA hN h₁ h₂ y₁ y₂ p₁ p₂ back
  have supp : ∀ (s : ℕ) (hs : s + m < N) (y : Fin (N + 1)), gapS A s m ⊆ S →
      ∀ k, k ∉ S → windowSol hA hN s m hs y k = 0 := by
    intro s hs y sub k hk
    unfold windowSol mulVec dotProduct
    refine Finset.sum_eq_zero fun q _ => ?_
    change lM hA hN _ q * _ = 0
    rw [(isProperInv_lM hA hN).row_eq_zero, zero_mul]
    rintro ⟨c, -⟩
    exact hk (sub (mem_filter.2 ⟨mem_univ _, c⟩))
  have u0 : coeff 0 (uS hA) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have adj := incoming_of_same_load total weak (uS hA) u0 unit
    (windowSol hA hN s₁ m h₁ y₁) (windowSol hA hN s₂ m h₂ y₂)
    (supp s₁ h₁ y₁ inputs₁) (supp s₂ h₂ y₂ inputs₂) (fun q hq => by
      rw [heat_windowSol hA hN h₁ y₁ q (tests₁ hq), heat_windowSol hA hN h₂ y₂ q (tests₂ hq),
        eq.1]) x hx
  rw [entry_on_window hA hN h₁ y₁ x, entry_on_window hA hN h₂ y₂ x, eq.2, adj]

/-- The initial unit of the word is homogeneous on an initial segment. -/
theorem unit_mem_homog {m : ℕ} (hN : span A = N) (h : m < N) :
    vec m (uS hA) ∈ homog (gapS A 0 m) (gapP A 0 m) := by
  refine mem_homog.2 ⟨fun x hx => ?_, fun p hp => ?_⟩
  · rw [vec, uS, PowerSeries.coeff_mk]
    exact (isInput_uA hA).support _ fun c =>
      hx (mem_filter.2 ⟨mem_univ _, by rwa [zero_add]⟩)
  · rw [heatSquare_eq_toep, toep_mulVec_vec, vec, coeff_hS_mul_uS]
    have := (mem_filter.1 hp).2
    rw [zero_add] at this
    have := p.isLt
    exact vA_test hA ‹p.val ∈ boundaryX A› (by omega)

include hA in
/-- The initial segment up to a cut is a weak mask of total excess one. -/
theorem initial_excess {m : ℕ} (cut : IsCut A m) :
    (gapS A 0 m).card = (gapP A 0 m).card + 1 ∧
      ∀ k, ((gapP A 0 m).filter (· ≤ k)).card ≤ ((gapS A 0 m).filter (· ≤ k)).card := by
  have count : ∀ (B : Finset ℕ) (k : Fin (m + 1)),
      ((univ.filter fun j : Fin (m + 1) => 0 + j.val ∈ B).filter (· ≤ k)).card
        = (B.filter (· ≤ k.val)).card := by
    intro B k
    refine card_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ c => Fin.ext c)
      (fun z hz => ?_)
    · simp only [mem_filter, mem_univ, true_and, zero_add] at hj
      exact mem_filter.2 ⟨hj.1, hj.2⟩
    · obtain ⟨zB, zk⟩ := mem_filter.1 hz
      have := k.isLt
      refine ⟨⟨z, by omega⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, zero_add]
      exact ⟨zB, zk⟩
  have height : ∀ k : Fin (m + 1), heightB A k.val
      = (((gapS A 0 m).filter (· ≤ k)).card : ℤ) - ((gapP A 0 m).filter (· ≤ k)).card := by
    intro k
    have := cut.1
    have := k.isLt
    rw [heightB_eq_card hA (show k.val ≤ span A by omega)]
    unfold gapS gapP
    rw [count, count]
  constructor
  · have e := height (Fin.last m)
    rw [Fin.val_last, cut.2, filter_true_of_mem fun x _ => Fin.le_last x,
      filter_true_of_mem fun x _ => Fin.le_last x] at e
    omega
  · intro k
    have lt : k.val < span A := by
      have := cut.1
      have := k.isLt
      omega
    have pos := (closedWord_wordX_wordY hA).height_pos k.val lt
    change 0 < heightB A k.val at pos
    have := height k
    omega

/-- **The incoming comparison of `lem:short-window-row` from the words.**  The windows after the two
origins have their inputs among those of the initial segment up to a cut and contain its tests, the
negative input is common, and the columns are at the same distance `p` before the origins. -/
theorem incoming_of_words {s₁ s₂ m p : ℕ} (cut : IsCut A m) (h₁ : s₁ + m < N) (h₂ : s₂ + m < N)
    (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = s₁) (p₂ : y₂.val + p = s₂)
    (back : ∀ k, 1 ≤ k → backInput hA hN s₁ y₁ k = backInput hA hN s₂ y₂ k)
    (inputs₁ : gapS A s₁ m ⊆ gapS A 0 m) (inputs₂ : gapS A s₂ m ⊆ gapS A 0 m)
    (tests₁ : gapP A 0 m ⊆ gapP A s₁ m) (tests₂ : gapP A 0 m ⊆ gapP A s₂ m)
    {x : ℕ} (x0 : 0 < x) (xm : x ≤ m) :
    kernelEntry hA hN (s₁ + x) y₁.val = kernelEntry hA hN (s₂ + x) y₂.val :=
  entry_eq_of_head_adjustment hA hN h₁ h₂ y₁ y₂ p₁ p₂ back (initial_excess hA cut).1
    (initial_excess hA cut).2 (unit_mem_homog hA hN (by omega)) inputs₁ inputs₂ tests₁ tests₂
    ⟨x, by omega⟩ (fun c => by
      have := congrArg Fin.val c
      simp at this
      omega)

end SkewExistenceAyb.History
