-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyHook.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyHook.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyHook.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyConv
import SkewRibbonRecognition.Completion.SelfEmptyRestore
import SkewRibbonRecognition.Completion.SourceReductionEndInverse
import SkewRibbonRecognition.Completion.BorderedAdjugate

/-!
# The restoration kernel of the labeled native system

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer"
(`rt:self-empty-kernel`).  The native rows and columns of `E = V ∘ J` are the label sets
`{i + jr : i ∈ I, j < M}` and `{c + lr : c ∈ C, l < M}`; the ports are the rows `r x` and columns
`r y`.  For the Jacobi--Trudi matrix `N` of the sorted labels, the restoration kernel entry
`ℓ_x K_Q u_y` with `K_Q = (h_{Q + row - col})` is the coefficient `[z^E] H P_x P_{M-y}`,
`E = Q + r x - r y` (`restore_ports`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset PowerSeries Matrix

variable {F : Type} [Field F] [Algebra ℚ F]

/-- `coeff_expand` with the letters extended by zero. -/
theorem coeff_expand_Hl (r : ℕ) (C : Finset ℕ) (g : ℕ → ℕ → F) (h : ℕ → F) (n m E : ℕ) :
    coeff E (hSeries h * chPs r C g n * chPs r C g m) =
      Hl h (E : ℤ) - (∑ c ∈ C, ∑ j ∈ range n, g c j * Hl h ((E : ℤ) - (c + j * r))) -
        (∑ c ∈ C, ∑ l ∈ range m, g c l * Hl h ((E : ℤ) - (c + l * r))) +
        ∑ c' ∈ C, ∑ l ∈ range m, ∑ c ∈ C, ∑ j ∈ range n,
          g c' l * g c j * Hl h ((E : ℤ) - (c' + l * r) - (c + j * r)) := by
  rw [coeff_expand]
  have e1 : ∀ k : ℕ, ∀ a : F, (if k ≤ E then a * h (E - k) else 0) = a * Hl h ((E : ℤ) - k) := by
    intro k a
    by_cases hk : k ≤ E
    · rw [if_pos hk]; simp only [Hl]; rw [if_neg (by omega)]; congr 2; omega
    · rw [if_neg hk]; simp only [Hl]; rw [if_pos (by omega), mul_zero]
  have e2 : ∀ k : ℕ, Hl h (E : ℤ) = h E := fun _ => by simp [Hl]
  have hz : Hl h (E : ℤ) = h E := by simp [Hl]
  rw [hz]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
      rw [e1]; push_cast; rfl
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
      rw [e1]; push_cast; rfl
  · refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hk : c' + l * r ≤ E
    · rw [if_pos hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hk2 : c + j * r ≤ E - (c' + l * r)
      · rw [if_pos hk2]
        simp only [Hl]; rw [if_neg (by omega)]
        have : (((E - (c' + l * r) - (c + j * r) : ℕ)) : ℤ) =
            (E : ℤ) - (c' + l * r) - (c + j * r) := by omega
        rw [show (((E : ℤ) - (c' + l * r) - (c + j * r)).toNat) = E - (c' + l * r) - (c + j * r) by omega]
        ring
      · rw [if_neg hk2]
        simp only [Hl]; rw [if_pos (by omega)]; ring
    · rw [if_neg hk]
      refine (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_).symm
      have hjr : (0 : ℤ) ≤ (j : ℤ) * r := by positivity
      simp only [Hl]; rw [if_pos (by omega)]; ring

/-- A sorted-`Fin` sum is the sum over the set. -/
theorem sum_orderEmb {M' : Type*} [AddCommMonoid M'] (S : Finset ℤ) {k : ℕ} (hS : S.card = k)
    (f : ℤ → M') : ∑ b : Fin k, f (S.orderEmbOfFin hS b) = ∑ e ∈ S, f e := by
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S hS]
  rw [Finset.sum_image (fun a _ b _ hab => (S.orderEmbOfFin hS).injective hab)]

/-- A label set `{c + l r : c ∈ C, l < M}` sums as a double sum. -/
theorem sum_labels {M' : Type*} [AddCommMonoid M'] {r M : ℕ} {C : Finset ℕ} {S : Finset ℤ}
    (hC : ∀ c ∈ C, c < r) (hS : ∀ k, k ∈ S ↔ ∃ l < M, ∃ c ∈ C, k = (c : ℤ) + l * r) (f : ℤ → M') :
    ∑ e ∈ S, f e = ∑ c ∈ C, ∑ l ∈ range M, f ((c : ℤ) + l * r) := by
  rw [Finset.sum_comm, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => ((p.2 : ℤ) + p.1 * r)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    exact (hS _).mpr ⟨p.1, Finset.mem_range.mp hp.1, p.2, hp.2, rfl⟩
  · intro p hp q hq hpq
    rw [Finset.mem_product] at hp hq
    have h1 := hC _ hp.2
    have h2 := hC _ hq.2
    have h3 : (p.2 : ℤ) + p.1 * r = q.2 + q.1 * r := hpq
    have hp1 : p.2 = q.2 := by
      have := congrArg (fun z : ℤ => z % r) h3
      rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h1),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h2)] at this
      exact_mod_cast this
    have hp2 : p.1 = q.1 := by
      have hr : (0 : ℤ) < r := by
        rcases Nat.eq_zero_or_pos r with rfl | h
        · omega
        · exact_mod_cast h
      rw [hp1] at h3
      have : (p.1 : ℤ) * r = q.1 * r := by linarith
      exact_mod_cast mul_right_cancel₀ hr.ne' this
    exact Prod.ext hp2 hp1
  · intro k hk
    obtain ⟨l, hl, c, hc, rfl⟩ := (hS k).mp hk
    exact ⟨(l, c), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hl, hc⟩, rfl⟩
  · intro p _; rfl

theorem sum_swap4 {α β γ δ M' : Type*} [AddCommMonoid M'] (A : Finset α) (B : Finset β)
    (A' : Finset γ) (B' : Finset δ) (f : α → β → γ → δ → M') :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A', ∑ d ∈ B', f a b c d =
      ∑ c ∈ A', ∑ d ∈ B', ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  have h1 : ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ A', ∑ d ∈ B', f a b c d =
      ∑ p ∈ A ×ˢ B, ∑ q ∈ A' ×ˢ B', f p.1 p.2 q.1 q.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_product]
  have h2 : ∑ c ∈ A', ∑ d ∈ B', ∑ a ∈ A, ∑ b ∈ B, f a b c d =
      ∑ q ∈ A' ×ˢ B', ∑ p ∈ A ×ˢ B, f p.1 p.2 q.1 q.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_product]
  rw [h1, h2, Finset.sum_comm]

/-- **Reindexing of the left solution.**  `ℓ(i, j) = g_{r - i, x - 1 - j}` against any function of
the label `i + jr` is a sum over `c = r - i` and the reversed level. -/
theorem left_reindex {r M x : ℕ} {I C : Finset ℕ} (hx : x ≤ M) (hI : ∀ i ∈ I, 0 < i ∧ i < r)
    (hC : ∀ c ∈ C, 0 < c ∧ c < r) (hCI : ∀ c ∈ C, r - c ∈ I) (hIC : ∀ i ∈ I, r - i ∈ C)
    (g : ℕ → ℕ → F) (Φ : ℤ → F) :
    ∑ i ∈ I, ∑ j ∈ range M, (if j < x then g (r - i) (x - 1 - j) else 0) * Φ ((i : ℤ) + j * r) =
      ∑ c ∈ C, ∑ j' ∈ range x, g c j' * Φ ((r : ℤ) * (x - j') - c) := by
  have hA : ∑ i ∈ I, ∑ j ∈ range M, (if j < x then g (r - i) (x - 1 - j) else 0) *
        Φ ((i : ℤ) + j * r) =
      ∑ c ∈ C, ∑ j ∈ range M, (if j < x then g c (x - 1 - j) else 0) *
        Φ (((r - c : ℕ) : ℤ) + j * r) := by
    refine Finset.sum_nbij' (fun i => r - i) (fun c => r - c) ?_ ?_ ?_ ?_ ?_
    · exact fun i hi => hIC i hi
    · exact fun c hc => hCI c hc
    · intro i hi; have := hI i hi; omega
    · intro c hc; have := hC c hc; omega
    · intro i hi
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hI i hi
      rw [show r - (r - i) = i by omega]
  rw [hA]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcr := hC c hc
  have hM : M = x + (M - x) := by omega
  rw [hM, Finset.sum_range_add]
  have hz : ∑ j ∈ range (M - x), (if x + j < x then g c (x - 1 - (x + j)) else 0) *
      Φ (((r - c : ℕ) : ℤ) + ((x + j : ℕ) : ℤ) * r) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), zero_mul]
  rw [hz, add_zero, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j' hj' => ?_
  have hj'x := Finset.mem_range.mp hj'
  rw [if_pos (by omega), show x - 1 - (x - 1 - j') = j' by omega]
  congr 2
  have h1 : ((x - 1 - j' : ℕ) : ℤ) = (x : ℤ) - 1 - j' := by omega
  have h2 : ((r - c : ℕ) : ℤ) = (r : ℤ) - c := by omega
  rw [h1, h2]; ring

/-- **Reindexing of the right solution.** -/
theorem right_reindex {M y : ℕ} (hy : y ≤ M) (f : ℕ → F) (Ψ : ℕ → F) :
    ∑ l ∈ range M, (if y ≤ l then f (l - y) else 0) * Ψ l =
      ∑ l' ∈ range (M - y), f l' * Ψ (y + l') := by
  have hM : M = y + (M - y) := by omega
  rw [hM, Finset.sum_range_add]
  have hz : ∑ l ∈ range y, (if y ≤ l then f (l - y) else 0) * Ψ l = 0 :=
    Finset.sum_eq_zero fun l hl => by
      rw [if_neg (by have := Finset.mem_range.mp hl; omega), zero_mul]
  rw [hz, zero_add, show y + (M - y) - y = M - y by omega]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [if_pos (by omega), show y + l' - y = l' by omega]

theorem decode_label {r : ℕ} (hr : 0 < r) {c : ℕ} (hc : c < r) (l : ℕ) :
    ((c : ℤ) + l * r).toNat % r = c ∧ ((c : ℤ) + l * r).toNat / r = l := by
  have : ((c : ℤ) + l * r).toNat = c + l * r := by omega
  rw [this]
  exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc],
    by rw [Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hc]; ring⟩

/-- **The restoration kernel of the labeled native system** as the double convolution. -/
theorem restore_ports {r M k : ℕ} (hr : 0 < r) {I C : Finset ℕ} (hI : ∀ i ∈ I, 0 < i ∧ i < r)
    (hC : ∀ c ∈ C, 0 < c ∧ c < r) (hCI : ∀ c ∈ C, r - c ∈ I) (hIC : ∀ i ∈ I, r - i ∈ C)
    {R Cl : Finset ℤ} (hR : ∀ e, e ∈ R ↔ ∃ j < M, ∃ i ∈ I, e = (i : ℤ) + j * r)
    (hCl : ∀ e, e ∈ Cl ↔ ∃ l < M, ∃ c ∈ C, e = (c : ℤ) + l * r) (hRk : R.card = k)
    (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m] (xv yv : m → ℕ)
    {h : ℕ → F} {g : ℕ → ℕ → F}
    (hrow : ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0)
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (Q : ℤ) (x y : m) (hx : xv x ≤ M)
    (hy : yv y ≤ M) :
    restoreKernel (jtMat (Hl h) R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - r * yv y))
      (Matrix.of fun (x : m) (b : Fin k) => Hl h (r * xv x - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (a b : Fin k ⊕ m) => Hl h (Q +
        Sum.elim (R.orderEmbOfFin hRk) (fun x => (r : ℤ) * xv x) a -
        Sum.elim (Cl.orderEmbOfFin hCk) (fun y => (r : ℤ) * yv y) b)) x y =
      Hl h (Q + r * xv x - r * yv y) -
        (∑ c ∈ C, ∑ j ∈ range (xv x), g c j * Hl h (Q + r * xv x - r * yv y - (c + j * r))) -
        (∑ c ∈ C, ∑ l ∈ range (M - yv y),
          g c l * Hl h (Q + r * xv x - r * yv y - (c + l * r))) +
        ∑ c' ∈ C, ∑ l ∈ range (M - yv y), ∑ c ∈ C, ∑ j ∈ range (xv x),
          g c' l * g c j * Hl h (Q + r * xv x - r * yv y - (c' + l * r) - (c + j * r)) := by
  classical
  set Gy : ℤ → F := fun e => if yv y ≤ e.toNat / r then g (e.toNat % r) (e.toNat / r - yv y)
    else 0 with hGydef
  set Lx : ℤ → F := fun e => if e.toNat / r < xv x then
    g (r - e.toNat % r) (xv x - 1 - e.toNat / r) else 0 with hLxdef
  have hGy : ∀ c ∈ C, ∀ l : ℕ, Gy ((c : ℤ) + l * r) = if yv y ≤ l then g c (l - yv y) else 0 := by
    intro c hc l
    obtain ⟨h1, h2⟩ := decode_label hr (hC c hc).2 l
    simp only [hGydef, h1, h2]
  have hLx : ∀ i ∈ I, ∀ j : ℕ, Lx ((i : ℤ) + j * r) =
      if j < xv x then g (r - i) (xv x - 1 - j) else 0 := by
    intro i hi j
    obtain ⟨h1, h2⟩ := decode_label hr (hI i hi).2 j
    simp only [hLxdef, h1, h2]
  have hu : (jtMat (Hl h) R Cl hRk hCk) *ᵥ (fun b => Gy (Cl.orderEmbOfFin hCk b)) =
      fun a => (Matrix.of fun (a : Fin k) (y : m) =>
        Hl h (R.orderEmbOfFin hRk a - r * yv y)) a y := by
    funext a
    simp only [Matrix.mulVec, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb Cl hCk (fun e => Hl h (R.orderEmbOfFin hRk a - e) * Gy e),
      sum_labels (fun c hc => (hC c hc).2) hCl]
    obtain ⟨j, hj, i, hi, hai⟩ := (hR _).mp (Finset.orderEmbOfFin_mem R hRk a)
    rw [hai]
    have := native_right hr (fun i hi => (hI i hi).2) hrow (yv y) hi hj
    rw [← this]
    refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun l _ => ?_
    rw [hGy c hc l, mul_comm]
  have hℓ : (fun a => Lx (R.orderEmbOfFin hRk a)) ᵥ* (jtMat (Hl h) R Cl hRk hCk) =
      fun b => (Matrix.of fun (x : m) (b : Fin k) =>
        Hl h (r * xv x - Cl.orderEmbOfFin hCk b)) x b := by
    funext b
    simp only [Matrix.vecMul, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb R hRk (fun e => Lx e * Hl h (e - Cl.orderEmbOfFin hCk b))]
    obtain ⟨l, hl, c₀, hc₀, hbc⟩ := (hCl _).mp (Finset.orderEmbOfFin_mem Cl hCk b)
    rw [hbc]
    have hset : ∀ f : ℤ → F, ∑ e ∈ R, f e = ∑ i ∈ I, ∑ j ∈ range M, f ((i : ℤ) + j * r) := by
      intro f
      exact sum_labels (fun i hi => (hI i hi).2) hR f
    rw [hset]
    have := native_left hr hI hC hCI hIC hrow hx hc₀ hl
    rw [← this]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [hLx i hi j]
  have hset : ∀ f : ℤ → F, ∑ e ∈ R, f e = ∑ i ∈ I, ∑ j ∈ range M, f ((i : ℤ) + j * r) :=
    fun f => sum_labels (fun i hi => (hI i hi).2) hR f
  have hsetC : ∀ f : ℤ → F, ∑ e ∈ Cl, f e = ∑ c ∈ C, ∑ l ∈ range M, f ((c : ℤ) + l * r) :=
    fun f => sum_labels (fun c hc => (hC c hc).2) hCl f
  rw [restoreKernel_entry _ _ _ _ hN x y (fun b => Gy (Cl.orderEmbOfFin hCk b))
    (fun a => Lx (R.orderEmbOfFin hRk a)) hu hℓ]
  simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  -- the right solution against a function of the label
  have hRight : ∀ Ψ : ℤ → F, ∑ b : Fin k, Ψ (Cl.orderEmbOfFin hCk b) * Gy (Cl.orderEmbOfFin hCk b) =
      ∑ c ∈ C, ∑ l ∈ range (M - yv y), g c l * Ψ ((c : ℤ) + ((yv y + l : ℕ) : ℤ) * r) := by
    intro Ψ
    rw [sum_orderEmb Cl hCk (fun e => Ψ e * Gy e), hsetC]
    refine Finset.sum_congr rfl fun c hc => ?_
    have : ∀ l ∈ range M, Ψ ((c : ℤ) + l * r) * Gy ((c : ℤ) + l * r) =
        (if yv y ≤ l then g c (l - yv y) else 0) * Ψ ((c : ℤ) + l * r) := by
      intro l _; rw [hGy c hc l, mul_comm]
    rw [Finset.sum_congr rfl this]
    exact right_reindex (f := g c) (Ψ := fun l => Ψ ((c : ℤ) + l * r)) hy
  -- the left solution against a function of the label
  have hLeft : ∀ Φ : ℤ → F, ∑ a : Fin k, Lx (R.orderEmbOfFin hRk a) * Φ (R.orderEmbOfFin hRk a) =
      ∑ c ∈ C, ∑ j ∈ range (xv x), g c j * Φ ((r : ℤ) * (xv x - j) - c) := by
    intro Φ
    rw [sum_orderEmb R hRk (fun e => Lx e * Φ e), hset]
    rw [← left_reindex hx hI hC hCI hIC g Φ]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [hLx i hi j]
  have hA1 : ∑ a : Fin k, Lx (R.orderEmbOfFin hRk a) *
      Hl h (Q + (R.orderEmbOfFin hRk a) - r * yv y) =
      ∑ c ∈ C, ∑ j ∈ range (xv x), g c j * Hl h (Q + r * xv x - r * yv y - (c + j * r)) := by
    rw [hLeft (fun e => Hl h (Q + e - r * yv y))]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2; ring
  have hA2 : ∑ b : Fin k, Hl h (Q + r * xv x - Cl.orderEmbOfFin hCk b) *
      Gy (Cl.orderEmbOfFin hCk b) =
      ∑ c ∈ C, ∑ l ∈ range (M - yv y), g c l *
        Hl h (Q + r * xv x - r * yv y - (c + l * r)) := by
    rw [hRight (fun e => Hl h (Q + r * xv x - e))]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    congr 2; push_cast; ring
  have hA3 : ∑ a : Fin k, ∑ b : Fin k, Lx (R.orderEmbOfFin hRk a) *
      Hl h (Q + R.orderEmbOfFin hRk a - Cl.orderEmbOfFin hCk b) * Gy (Cl.orderEmbOfFin hCk b) =
      ∑ c' ∈ C, ∑ l ∈ range (M - yv y), ∑ c ∈ C, ∑ j ∈ range (xv x),
          g c' l * g c j * Hl h (Q + r * xv x - r * yv y - (c' + l * r) - (c + j * r)) := by
    have h1 : ∀ a : Fin k, ∑ b : Fin k, Lx (R.orderEmbOfFin hRk a) *
        Hl h (Q + R.orderEmbOfFin hRk a - Cl.orderEmbOfFin hCk b) * Gy (Cl.orderEmbOfFin hCk b) =
        Lx (R.orderEmbOfFin hRk a) * ∑ c ∈ C, ∑ l ∈ range (M - yv y), g c l *
          Hl h (Q + R.orderEmbOfFin hRk a - ((c : ℤ) + ((yv y + l : ℕ) : ℤ) * r)) := by
      intro a
      rw [← hRight (fun e => Hl h (Q + R.orderEmbOfFin hRk a - e)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [Finset.sum_congr rfl fun a _ => h1 a]
    rw [hLeft (fun e => ∑ c ∈ C, ∑ l ∈ range (M - yv y), g c l *
      Hl h (Q + e - ((c : ℤ) + ((yv y + l : ℕ) : ℤ) * r)))]
    simp only [Finset.mul_sum]
    rw [sum_swap4]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    have : Hl h (Q + ((r : ℤ) * (xv x - j) - c) - ((c' : ℤ) + ((yv y + l : ℕ) : ℤ) * r)) =
        Hl h (Q + r * xv x - r * yv y - (c' + l * r) - (c + j * r)) := by
      congr 1; push_cast; ring
    rw [this]; ring
  rw [hA1, hA2, hA3]

/-- **The restoration kernel entry is `C_{x, M - y}` of the chart.** -/
theorem restore_ports_kerC {r M k L w : ℕ} (hr : 0 < r) (hw0 : 0 < w) (hw : w < r)
    {I C D : Finset ℕ} (hI : ∀ i ∈ I, 0 < i ∧ i < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r)
    (hD : ∀ d ∈ D, 0 < d ∧ d < r) (hCI : ∀ c ∈ C, r - c ∈ I) (hIC : ∀ i ∈ I, r - i ∈ C)
    {R Cl : Finset ℤ} (hR : ∀ e, e ∈ R ↔ ∃ j < M, ∃ i ∈ I, e = (i : ℤ) + j * r)
    (hCl : ∀ e, e ∈ Cl ↔ ∃ l < M, ∃ c ∈ C, e = (c : ℤ) + l * r) (hRk : R.card = k)
    (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m] (xv yv : m → ℕ)
    {h φ : ℕ → F} {g q : ℕ → ℕ → F} (hrec : ChartRecurrence r L C D h φ g q) (h0 : h 0 = 1)
    (hrow : ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0)
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (x y : m) (hx1 : 1 ≤ xv x) (hx : xv x ≤ M)
    (hy1 : yv y < M) (hnm : xv x + (M - yv y) ≤ L + 1) :
    restoreKernel (jtMat (Hl h) R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - r * yv y))
      (Matrix.of fun (x : m) (b : Fin k) => Hl h (r * xv x - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (a b : Fin k ⊕ m) => Hl h ((M : ℤ) * r - w +
        Sum.elim (R.orderEmbOfFin hRk) (fun x => (r : ℤ) * xv x) a -
        Sum.elim (Cl.orderEmbOfFin hCk) (fun y => (r : ℤ) * yv y) b)) x y =
      kerC r w D C (chartPhi φ) q g (xv x) (M - yv y) := by
  rw [restore_ports hr hI hC hCI hIC hR hCl hRk hCk xv yv hrow hN _ x y hx hy1.le,
    ← coeff_eq_kerC hr hw0 hw (fun c hc => (hC c hc).1) hD hrec h0 hnm hx1 (by omega),
    coeff_expand_Hl]
  have hE : (((xv x + (M - yv y)) * r - w : ℕ) : ℤ) =
      (M : ℤ) * r - w + r * xv x - r * yv y := by
    have h2 : (xv x + (M - yv y)) * r ≥ r := by
      have : 1 ≤ xv x + (M - yv y) := by omega
      exact Nat.le_mul_of_pos_left r this
    have h3 : (((xv x + (M - yv y) : ℕ) : ℤ)) = (xv x : ℤ) + M - yv y := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_mul, h3]; ring
  rw [hE]

theorem sum_range_eq_of_vanish {M' : Type*} [AddCommMonoid M'] (f : ℕ → M') {d n : ℕ}
    (hd : d ≤ n) (hz : ∀ j, d ≤ j → f j = 0) : ∑ j ∈ range n, f j = ∑ j ∈ range d, f j := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr hd) fun j hj hj' => hz j ?_
  have := Finset.mem_range.mp hj
  have : ¬ j < d := fun h => hj' (Finset.mem_range.mpr h)
  omega

theorem chartPhi_eq_chartR {r L : ℕ} (hr : 0 < r) {C D : Finset ℕ} (hC : ∀ c ∈ C, 0 < c)
    {h φ : ℕ → F} {g q : ℕ → ℕ → F} (hrec : ChartRecurrence r L C D h φ g q) (h0 : h 0 = 1)
    {d : ℕ} (hd : d ≤ L) : chartPhi φ d = chartR r C h g (d * r) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp only [chartPhi, if_true, zero_mul]
    unfold chartR
    rw [h0, Nat.zero_div]
    have : ∑ c ∈ C, ∑ j ∈ range (0 + 1), (if c + j * r ≤ 0 then g c j * h (0 - (c + j * r)) else 0)
        = 0 :=
      Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun j _ => by
        rw [if_neg]; have := hC c hc; omega
    rw [this]; ring
  · have hb : d * r ≤ r * (L + 1) - 1 := by
      have : d * r + r ≤ r * (L + 1) := by nlinarith
      have : 1 ≤ r := hr
      omega
    have := hrec (d * r) (by nlinarith) hb
    have hq : chartQ r D φ q (d * r) = φ d := by
      unfold chartQ
      rw [if_pos (Dvd.intro_left d rfl), Nat.mul_div_cancel _ hr]
    rw [hq] at this
    unfold chartR
    simp only [chartPhi, if_neg hd0.ne']
    linear_combination (-1 : F) * this

/-- **The Schur complement entry over the coarse ports** is the chart alphabet: `Z_{xy} = φ_{x - y}`. -/
theorem schurZ_entry {r M k L : ℕ} (hr : 0 < r) {I C D : Finset ℕ}
    (hI : ∀ i ∈ I, 0 < i ∧ i < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r) (hCI : ∀ c ∈ C, r - c ∈ I)
    (hIC : ∀ i ∈ I, r - i ∈ C) {R Cl : Finset ℤ}
    (hR : ∀ e, e ∈ R ↔ ∃ j < M, ∃ i ∈ I, e = (i : ℤ) + j * r)
    (hCl : ∀ e, e ∈ Cl ↔ ∃ l < M, ∃ c ∈ C, e = (c : ℤ) + l * r) (hRk : R.card = k)
    (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m] (xv yv : m → ℕ)
    {h φ : ℕ → F} {g q : ℕ → ℕ → F} (hrec : ChartRecurrence r L C D h φ g q) (h0 : h 0 = 1)
    (hrow : ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0)
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (x y : m) (hx : xv x ≤ M) (hxL : xv x ≤ L)
    (hyx : yv y ≤ xv x) :
    schurZ (jtMat (Hl h) R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - r * yv y))
      (Matrix.of fun (x : m) (b : Fin k) => Hl h (r * xv x - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (x y : m) => Hl h (r * xv x - r * yv y)) x y =
      chartPhi φ (xv x - yv y) := by
  classical
  set Lx : ℤ → F := fun e => if e.toNat / r < xv x then
    g (r - e.toNat % r) (xv x - 1 - e.toNat / r) else 0 with hLxdef
  have hLx : ∀ i ∈ I, ∀ j : ℕ, Lx ((i : ℤ) + j * r) =
      if j < xv x then g (r - i) (xv x - 1 - j) else 0 := by
    intro i hi j
    obtain ⟨h1, h2⟩ := decode_label hr (hI i hi).2 j
    simp only [hLxdef, h1, h2]
  have hset : ∀ f : ℤ → F, ∑ e ∈ R, f e = ∑ i ∈ I, ∑ j ∈ range M, f ((i : ℤ) + j * r) :=
    fun f => sum_labels (fun i hi => (hI i hi).2) hR f
  have hℓ : (fun a => Lx (R.orderEmbOfFin hRk a)) ᵥ* (jtMat (Hl h) R Cl hRk hCk) =
      fun b => (Matrix.of fun (x : m) (b : Fin k) =>
        Hl h (r * xv x - Cl.orderEmbOfFin hCk b)) x b := by
    funext b
    simp only [Matrix.vecMul, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb R hRk (fun e => Lx e * Hl h (e - Cl.orderEmbOfFin hCk b))]
    obtain ⟨l, hl, c₀, hc₀, hbc⟩ := (hCl _).mp (Finset.orderEmbOfFin_mem Cl hCk b)
    rw [hbc, hset]
    have := native_left hr hI hC hCI hIC hrow hx hc₀ hl
    rw [← this]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [hLx i hi j]
  have hℓ' : (fun b => (Matrix.of fun (x : m) (b : Fin k) =>
      Hl h (r * xv x - Cl.orderEmbOfFin hCk b)) x b) ᵥ* (jtMat (Hl h) R Cl hRk hCk)⁻¹ =
      fun a => Lx (R.orderEmbOfFin hRk a) := by
    rw [← hℓ, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hN, Matrix.vecMul_one]
  have hLeft : ∀ Φ : ℤ → F, ∑ a : Fin k, Lx (R.orderEmbOfFin hRk a) * Φ (R.orderEmbOfFin hRk a) =
      ∑ c ∈ C, ∑ j ∈ range (xv x), g c j * Φ ((r : ℤ) * (xv x - j) - c) := by
    intro Φ
    rw [sum_orderEmb R hRk (fun e => Lx e * Φ e), hset]
    rw [← left_reindex hx hI hC hCI hIC g Φ]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [hLx i hi j]
  unfold schurZ
  rw [Matrix.sub_apply, Matrix.of_apply]
  have hPN : ((Matrix.of fun (x : m) (b : Fin k) =>
        Hl h (r * xv x - Cl.orderEmbOfFin hCk b)) * (jtMat (Hl h) R Cl hRk hCk)⁻¹ *
      (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - r * yv y))) x y =
      ∑ c ∈ C, ∑ j ∈ range (xv x), g c j *
        Hl h ((r : ℤ) * (xv x - j) - c - r * yv y) := by
    have hA : ∀ a : Fin k, ((Matrix.of fun (x : m) (b : Fin k) =>
        Hl h (r * xv x - Cl.orderEmbOfFin hCk b)) * (jtMat (Hl h) R Cl hRk hCk)⁻¹) x a =
        Lx (R.orderEmbOfFin hRk a) := by
      intro a
      have := congrFun hℓ' a
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using this
    rw [Matrix.mul_apply]
    simp only [hA, Matrix.of_apply]
    rw [hLeft (fun e => Hl h (e - r * yv y))]
  rw [hPN]
  -- the series coefficient
  have hd : xv x - yv y ≤ L := by omega
  rw [chartPhi_eq_chartR hr (fun c hc => (hC c hc).1) hrec h0 hd, show (xv x - yv y) * r =
    0 + (xv x - yv y) * r by ring, chartR_eq hr hr]
  have hdc : (((xv x - yv y : ℕ)) : ℤ) = (xv x : ℤ) - yv y := by omega
  congr 1
  · congr 1; push_cast [hdc]; ring
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hc0 := (hC c hc).1
    have hz1 : ∀ j, xv x - yv y ≤ j →
        g c j * Hl h ((r : ℤ) * (xv x - j) - c - r * yv y) = 0 := by
      intro j hj
      have : Hl h ((r : ℤ) * (xv x - j) - c - r * yv y) = 0 := by
        simp only [Hl]; rw [if_pos]
        have h1 : (r : ℤ) * ((xv x : ℤ) - j - yv y) ≤ 0 := by
          have : (xv x : ℤ) - j - yv y ≤ 0 := by omega
          nlinarith
        nlinarith [(by exact_mod_cast hc0 : (0 : ℤ) < c)]
      rw [this, mul_zero]
    have hz2 : ∀ j, xv x - yv y ≤ j →
        g c j * Hl h (((0 : ℕ) : ℤ) + ((xv x - yv y : ℕ) : ℤ) * r - (c + j * r)) = 0 := by
      intro j hj
      have : Hl h (((0 : ℕ) : ℤ) + ((xv x - yv y : ℕ) : ℤ) * r - (c + j * r)) = 0 := by
        simp only [Hl]; rw [if_pos]
        rw [hdc]
        have h1 : (r : ℤ) * ((xv x : ℤ) - yv y - j) ≤ 0 := by
          have : (xv x : ℤ) - yv y - j ≤ 0 := by omega
          nlinarith
        push_cast
        nlinarith [(by exact_mod_cast hc0 : (0 : ℤ) < c)]
      rw [this, mul_zero]
    rw [sum_range_eq_of_vanish _ (by omega : xv x - yv y ≤ xv x) hz1,
      sum_range_eq_of_vanish _ (by omega : xv x - yv y ≤ xv x - yv y + 1) hz2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; rw [hdc]; push_cast; ring

/-- `restore_ports_kerC` with the letters and the period as parameters. -/
theorem restore_ports_kerC_gen {r M k L w : ℕ} (hr : 0 < r) (hw0 : 0 < w) (hw : w < r)
    {I C D : Finset ℕ} (hI : ∀ i ∈ I, 0 < i ∧ i < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r)
    (hD : ∀ d ∈ D, 0 < d ∧ d < r) (hCI : ∀ c ∈ C, r - c ∈ I) (hIC : ∀ i ∈ I, r - i ∈ C)
    {R Cl : Finset ℤ} (hR : ∀ e, e ∈ R ↔ ∃ j < M, ∃ i ∈ I, e = (i : ℤ) + j * r)
    (hCl : ∀ e, e ∈ Cl ↔ ∃ l < M, ∃ c ∈ C, e = (c : ℤ) + l * r) (hRk : R.card = k)
    (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m] (xv yv : m → ℕ)
    {h φ : ℕ → F} {g q : ℕ → ℕ → F} (hrec : ChartRecurrence r L C D h φ g q) (h0 : h 0 = 1)
    (hrow : ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0) {H : ℤ → F} (hH : H = Hl h)
    {ρ Q : ℤ} (hρ : ρ = r) (hQ : Q = M * ρ - w)
    (hN : IsUnit (jtMat H R Cl hRk hCk).det) (x y : m) (hx1 : 1 ≤ xv x) (hx : xv x ≤ M)
    (hy1 : yv y < M) (hnm : xv x + (M - yv y) ≤ L + 1) :
    restoreKernel (jtMat H R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => H (R.orderEmbOfFin hRk a - ρ * yv y))
      (Matrix.of fun (x : m) (b : Fin k) => H (ρ * xv x - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (a b : Fin k ⊕ m) => H (Q +
        Sum.elim (R.orderEmbOfFin hRk) (fun x => ρ * xv x) a -
        Sum.elim (Cl.orderEmbOfFin hCk) (fun y => ρ * yv y) b)) x y =
      kerC r w D C (chartPhi φ) q g (xv x) (M - yv y) := by
  subst hH hρ hQ
  exact restore_ports_kerC hr hw0 hw hI hC hD hCI hIC hR hCl hRk hCk xv yv hrec h0 hrow hN x y
    hx1 hx hy1 hnm

/-- **The Schur complement entry below the diagonal vanishes**: `Z_{xy} = 0` for `x < y`. -/
theorem schurZ_entry_neg {r M k : ℕ} (hr : 0 < r) {I C : Finset ℕ}
    (hI : ∀ i ∈ I, 0 < i ∧ i < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r) (hCI : ∀ c ∈ C, r - c ∈ I)
    (hIC : ∀ i ∈ I, r - i ∈ C) {R Cl : Finset ℤ}
    (hR : ∀ e, e ∈ R ↔ ∃ j < M, ∃ i ∈ I, e = (i : ℤ) + j * r)
    (hCl : ∀ e, e ∈ Cl ↔ ∃ l < M, ∃ c ∈ C, e = (c : ℤ) + l * r) (hRk : R.card = k)
    (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m] (xv yv : m → ℕ)
    {h : ℕ → F} {g : ℕ → ℕ → F}
    (hrow : ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0)
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (x y : m) (hx : xv x ≤ M)
    (hyx : xv x < yv y) :
    schurZ (jtMat (Hl h) R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - r * yv y))
      (Matrix.of fun (x : m) (b : Fin k) => Hl h (r * xv x - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (x y : m) => Hl h (r * xv x - r * yv y)) x y = 0 := by
  classical
  set Lx : ℤ → F := fun e => if e.toNat / r < xv x then
    g (r - e.toNat % r) (xv x - 1 - e.toNat / r) else 0 with hLxdef
  have hLx : ∀ i ∈ I, ∀ j : ℕ, Lx ((i : ℤ) + j * r) =
      if j < xv x then g (r - i) (xv x - 1 - j) else 0 := by
    intro i hi j
    obtain ⟨h1, h2⟩ := decode_label hr (hI i hi).2 j
    simp only [hLxdef, h1, h2]
  have hset : ∀ f : ℤ → F, ∑ e ∈ R, f e = ∑ i ∈ I, ∑ j ∈ range M, f ((i : ℤ) + j * r) :=
    fun f => sum_labels (fun i hi => (hI i hi).2) hR f
  have hℓ : (fun a => Lx (R.orderEmbOfFin hRk a)) ᵥ* (jtMat (Hl h) R Cl hRk hCk) =
      fun b => (Matrix.of fun (x : m) (b : Fin k) =>
        Hl h (r * xv x - Cl.orderEmbOfFin hCk b)) x b := by
    funext b
    simp only [Matrix.vecMul, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb R hRk (fun e => Lx e * Hl h (e - Cl.orderEmbOfFin hCk b))]
    obtain ⟨l, hl, c₀, hc₀, hbc⟩ := (hCl _).mp (Finset.orderEmbOfFin_mem Cl hCk b)
    rw [hbc, hset]
    have := native_left hr hI hC hCI hIC hrow hx hc₀ hl
    rw [← this]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [hLx i hi j]
  have hℓ' : (fun b => (Matrix.of fun (x : m) (b : Fin k) =>
      Hl h (r * xv x - Cl.orderEmbOfFin hCk b)) x b) ᵥ* (jtMat (Hl h) R Cl hRk hCk)⁻¹ =
      fun a => Lx (R.orderEmbOfFin hRk a) := by
    rw [← hℓ, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hN, Matrix.vecMul_one]
  have hLeft : ∀ Φ : ℤ → F, ∑ a : Fin k, Lx (R.orderEmbOfFin hRk a) * Φ (R.orderEmbOfFin hRk a) =
      ∑ c ∈ C, ∑ j ∈ range (xv x), g c j * Φ ((r : ℤ) * (xv x - j) - c) := by
    intro Φ
    rw [sum_orderEmb R hRk (fun e => Lx e * Φ e), hset]
    rw [← left_reindex hx hI hC hCI hIC g Φ]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [hLx i hi j]
  unfold schurZ
  rw [Matrix.sub_apply, Matrix.of_apply]
  have hA : ∀ a : Fin k, ((Matrix.of fun (x : m) (b : Fin k) =>
        Hl h (r * xv x - Cl.orderEmbOfFin hCk b)) * (jtMat (Hl h) R Cl hRk hCk)⁻¹) x a =
        Lx (R.orderEmbOfFin hRk a) := by
    intro a
    have := congrFun hℓ' a
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using this
  rw [Matrix.mul_apply]
  simp only [hA, Matrix.of_apply]
  rw [hLeft (fun e => Hl h (e - r * yv y))]
  have h1 : Hl h ((r : ℤ) * xv x - r * yv y) = 0 := by
    simp only [Hl]; rw [if_pos]
    have : (r : ℤ) * ((xv x : ℤ) - yv y) < 0 := by
      have : (xv x : ℤ) - yv y < 0 := by omega
      nlinarith [(by exact_mod_cast hr : (0 : ℤ) < r)]
    nlinarith
  rw [h1, sub_eq_zero]
  refine (Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun j hj => ?_).symm
  have : Hl h ((r : ℤ) * (xv x - j) - c - r * yv y) = 0 := by
    simp only [Hl]; rw [if_pos]
    have hj' := Finset.mem_range.mp hj
    have : (r : ℤ) * ((xv x : ℤ) - j - yv y) ≤ 0 := by
      have : (xv x : ℤ) - j - yv y ≤ 0 := by omega
      nlinarith
    nlinarith [(by exact_mod_cast (hC c hc).1 : (0 : ℤ) < c)]
  rw [this, mul_zero]

/-- `schurZ_entry` with the letters and the period as parameters. -/
theorem schurZ_entry_gen {r M k L : ℕ} (hr : 0 < r) {I C D : Finset ℕ}
    (hI : ∀ i ∈ I, 0 < i ∧ i < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r) (hCI : ∀ c ∈ C, r - c ∈ I)
    (hIC : ∀ i ∈ I, r - i ∈ C) {R Cl : Finset ℤ}
    (hR : ∀ e, e ∈ R ↔ ∃ j < M, ∃ i ∈ I, e = (i : ℤ) + j * r)
    (hCl : ∀ e, e ∈ Cl ↔ ∃ l < M, ∃ c ∈ C, e = (c : ℤ) + l * r) (hRk : R.card = k)
    (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m] (xv yv : m → ℕ)
    {h φ : ℕ → F} {g q : ℕ → ℕ → F} (hrec : ChartRecurrence r L C D h φ g q) (h0 : h 0 = 1)
    (hrow : ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0) {H : ℤ → F} (hH : H = Hl h)
    {ρ : ℤ} (hρ : ρ = r) (hN : IsUnit (jtMat H R Cl hRk hCk).det) (x y : m)
    (hx : xv x ≤ M) (hxL : xv x ≤ L) (hyx : yv y ≤ xv x) :
    schurZ (jtMat H R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => H (R.orderEmbOfFin hRk a - ρ * yv y))
      (Matrix.of fun (x : m) (b : Fin k) => H (ρ * xv x - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (x y : m) => H (ρ * xv x - ρ * yv y)) x y =
      chartPhi φ (xv x - yv y) := by
  subst hH hρ
  exact schurZ_entry hr hI hC hCI hIC hR hCl hRk hCk xv yv hrec h0 hrow hN x y hx hxL hyx

/-- `schurZ_entry_neg` with the letters and the period as parameters. -/
theorem schurZ_entry_neg_gen {r M k : ℕ} (hr : 0 < r) {I C : Finset ℕ}
    (hI : ∀ i ∈ I, 0 < i ∧ i < r) (hC : ∀ c ∈ C, 0 < c ∧ c < r) (hCI : ∀ c ∈ C, r - c ∈ I)
    (hIC : ∀ i ∈ I, r - i ∈ C) {R Cl : Finset ℤ}
    (hR : ∀ e, e ∈ R ↔ ∃ j < M, ∃ i ∈ I, e = (i : ℤ) + j * r)
    (hCl : ∀ e, e ∈ Cl ↔ ∃ l < M, ∃ c ∈ C, e = (c : ℤ) + l * r) (hRk : R.card = k)
    (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m] (xv yv : m → ℕ)
    {h : ℕ → F} {g : ℕ → ℕ → F}
    (hrow : ∀ j < M, ∀ i ∈ I, chartR r C h g (i + j * r) = 0) {H : ℤ → F} (hH : H = Hl h)
    {ρ : ℤ} (hρ : ρ = r) (hN : IsUnit (jtMat H R Cl hRk hCk).det) (x y : m)
    (hx : xv x ≤ M) (hyx : xv x < yv y) :
    schurZ (jtMat H R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => H (R.orderEmbOfFin hRk a - ρ * yv y))
      (Matrix.of fun (x : m) (b : Fin k) => H (ρ * xv x - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (x y : m) => H (ρ * xv x - ρ * yv y)) x y = 0 := by
  subst hH hρ
  exact schurZ_entry_neg hr hI hC hCI hIC hR hCl hRk hCk xv yv hrow hN x y hx hyx

end SkewRibbonRecognition
