-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRestore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRestore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRestore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosNative

/-!
# The restoration kernel of the native system of a positive finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": for the native rows `{ρ ≤ M r + v : ρ mod r ∈ B₀}`, the native columns
`{κ ≤ M r + v : κ mod r ∈ C₀}`, the row ports `r x + s` and the column ports `r y + t`
(`s + t = v`), the restoration kernel `(V₀ K_Q U₀)(x, y)` of `K_Q = (h_{Q + row - col})` is the
double convolution of the chart `g` with the cuts `P_x`, `P_{M-y}` (`pos_restore_ports`): the
coefficient `[z^E] H P_x P_{M-y}`, `E = Q + r x + v - r y`, `P_n = z^t - ∑ [c + l r ≤ n r + v] g_{c,l}
z^{c+lr}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Matrix

section posRestore

variable {F : Type} [Field F] [Algebra ℚ F]

/-- The double convolution `[z^E] H P_n P_m` with `P_n = z^t - ∑ [c + l r ≤ n r + v] g_{c,l} z^{c+lr}`,
as a sum of letters `h`, for `E ∈ ℤ`. -/
def posCV (r v t : ℕ) (C0 : Finset ℕ) (h : ℕ → F) (g : ℕ → ℕ → F) (K : ℕ) (E : ℤ) (n m : ℕ) : F :=
  Hl h (E - 2 * t) -
    (∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * n + v then
      g c l * Hl h (E - t - c - l * r) else 0) -
    (∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * m + v then
      g c l * Hl h (E - t - c - l * r) else 0) +
    ∑ c ∈ C0, ∑ l ∈ range K, ∑ c' ∈ C0, ∑ l' ∈ range K,
      if (c : ℤ) + l * r ≤ (r : ℤ) * n + v ∧ (c' : ℤ) + l' * r ≤ (r : ℤ) * m + v then
        g c l * g c' l' * Hl h (E - (c + l * r) - (c' + l' * r)) else 0

/-- **The restoration kernel of the native system of a positive finer** is the double convolution
`[z^E] H P_x P_{M - y}`. -/
theorem pos_restore_ports {r M k v s t : ℕ} (hr : 0 < r) (hv : v < r) (hst : s + t = v)
    {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) (hB : ∀ b ∈ B0, b < r)
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v)
    {R Cl : Finset ℤ} (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ B0)
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    (hRk : R.card = k) (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m]
    (xv yv : m → ℕ) {h : ℕ → F} {g : ℕ → ℕ → F}
    (hrow : ∀ n : ℤ, 0 ≤ n → n ≤ ((r * M + v : ℕ) : ℤ) → (n % r).toNat ∈ B0 →
      posZ r t C0 h g (r * M + v + 1) n = 0)
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (Q : ℤ) (x y : m) (hx : xv x ≤ M)
    (hy : yv y ≤ M) {K : ℕ} (hK : M + 1 ≤ K) :
    restoreKernel (jtMat (Hl h) R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t)))
      (Matrix.of fun (x : m) (b : Fin k) => Hl h ((r : ℤ) * xv x + s - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (a b : Fin k ⊕ m) => Hl h (Q +
        Sum.elim (R.orderEmbOfFin hRk) (fun x => (r : ℤ) * xv x + s) a -
        Sum.elim (Cl.orderEmbOfFin hCk) (fun y => (r : ℤ) * yv y + t) b)) x y =
      posCV r v t C0 h g K (Q + r * xv x + v - r * yv y) (xv x) (M - yv y) := by
  classical
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hXn : M ≤ r * M + v := by nlinarith
  have hu : (jtMat (Hl h) R Cl hRk hCk) *ᵥ (fun b => posGy r g (yv y) (Cl.orderEmbOfFin hCk b)) =
      fun a => (Matrix.of fun (a : Fin k) (y : m) =>
        Hl h (R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t))) a y := by
    funext a
    simp only [Matrix.mulVec, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb Cl hCk (fun e => Hl h (R.orderEmbOfFin hRk a - e) * posGy r g (yv y) e)]
    obtain ⟨h0, h1, h2⟩ := (hR _).1 (Finset.orderEmbOfFin_mem R hRk a)
    have := pos_native_right hr hC hCl hrow (y := yv y) (by omega) h0 h1 h2
    rw [this]
    congr 1
    ring
  have hℓ : (fun a => posGc r g ((r : ℤ) * xv x + v - R.orderEmbOfFin hRk a)) ᵥ*
      (jtMat (Hl h) R Cl hRk hCk) =
      fun b => (Matrix.of fun (x : m) (b : Fin k) =>
        Hl h ((r : ℤ) * xv x + s - Cl.orderEmbOfFin hCk b)) x b := by
    funext b
    simp only [Matrix.vecMul, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb R hRk (fun e => posGc r g ((r : ℤ) * xv x + v - e) *
      Hl h (e - Cl.orderEmbOfFin hCk b))]
    obtain ⟨h0, h1, h2⟩ := (hCl _).1 (Finset.orderEmbOfFin_mem Cl hCk b)
    exact pos_native_left hr hC hB hst hBC hCB hR hrow (by nlinarith) h0 h2
  rw [restoreKernel_entry _ _ _ _ hN x y (fun b => posGy r g (yv y) (Cl.orderEmbOfFin hCk b))
    (fun a => posGc r g ((r : ℤ) * xv x + v - R.orderEmbOfFin hRk a)) hu hℓ]
  simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have hxM : xv x ≤ M := hx
  have hKx : (r * xv x + v) / r + 1 ≤ K := by
    have h1 : (r * xv x + v) / r = xv x := by
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hv, Nat.add_zero]
    omega
  have hKy : M - yv y + 1 ≤ K := by omega
  have hcastm : (((M - yv y : ℕ)) : ℤ) = (M : ℤ) - yv y := Nat.cast_sub hy
  have hsz : (s : ℤ) = v - t := by omega
  -- the three sums
  have A1 : ∑ a : Fin k, posGc r g ((r : ℤ) * xv x + v - R.orderEmbOfFin hRk a) *
      Hl h (Q + R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t)) =
      ∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * xv x + v then
        g c l * Hl h ((Q + r * xv x + v - r * yv y) - t - c - l * r) else 0 := by
    rw [sum_orderEmb R hRk (fun e => posGc r g ((r : ℤ) * xv x + v - e) *
      Hl h (Q + e - ((r : ℤ) * yv y + t))),
      pos_row_sum hr hC hB hBC hCB hR (x := xv x) (by nlinarith) hKx
        (fun ρ => Hl h (Q + ρ - ((r : ℤ) * yv y + t)))]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    refine if_congr Iff.rfl ?_ rfl
    congr 2; ring
  have A2 : ∑ b : Fin k, Hl h (Q + ((r : ℤ) * xv x + s) - Cl.orderEmbOfFin hCk b) *
      posGy r g (yv y) (Cl.orderEmbOfFin hCk b) =
      ∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * ((M - yv y : ℕ) : ℤ) + v then
        g c l * Hl h ((Q + r * xv x + v - r * yv y) - t - c - l * r) else 0 := by
    rw [sum_orderEmb Cl hCk (fun e => Hl h (Q + ((r : ℤ) * xv x + s) - e) * posGy r g (yv y) e),
      pos_col_sum hr hC hv hCl hy hKy (fun κ => Hl h (Q + ((r : ℤ) * xv x + s) - κ))]
    rw [hcastm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    refine if_congr Iff.rfl ?_ rfl
    congr 2
    push_cast
    rw [hsz]; ring
  have A3 : ∑ a : Fin k, ∑ b : Fin k,
      posGc r g ((r : ℤ) * xv x + v - R.orderEmbOfFin hRk a) *
        Hl h (Q + R.orderEmbOfFin hRk a - Cl.orderEmbOfFin hCk b) *
        posGy r g (yv y) (Cl.orderEmbOfFin hCk b) =
      ∑ c ∈ C0, ∑ l ∈ range K, ∑ c' ∈ C0, ∑ l' ∈ range K,
        if (c : ℤ) + l * r ≤ (r : ℤ) * xv x + v ∧
            (c' : ℤ) + l' * r ≤ (r : ℤ) * ((M - yv y : ℕ) : ℤ) + v then
          g c l * g c' l' * Hl h ((Q + r * xv x + v - r * yv y) - (c + l * r) - (c' + l' * r))
        else 0 := by
    have hcol : ∀ ρ : ℤ, ∑ b : Fin k, Hl h (Q + ρ - Cl.orderEmbOfFin hCk b) *
        posGy r g (yv y) (Cl.orderEmbOfFin hCk b) =
        ∑ c' ∈ C0, ∑ l' ∈ range K, if (c' : ℤ) + l' * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
          g c' l' * Hl h (Q + ρ - ((c' : ℤ) + ((yv y + l' : ℕ) : ℤ) * r)) else 0 := by
      intro ρ
      rw [sum_orderEmb Cl hCk (fun e => Hl h (Q + ρ - e) * posGy r g (yv y) e)]
      exact pos_col_sum hr hC hv hCl hy hKy (fun κ => Hl h (Q + ρ - κ))
    have e1 : ∀ a : Fin k, ∑ b : Fin k,
        posGc r g ((r : ℤ) * xv x + v - R.orderEmbOfFin hRk a) *
          Hl h (Q + R.orderEmbOfFin hRk a - Cl.orderEmbOfFin hCk b) *
          posGy r g (yv y) (Cl.orderEmbOfFin hCk b) =
        posGc r g ((r : ℤ) * xv x + v - R.orderEmbOfFin hRk a) *
          ∑ c' ∈ C0, ∑ l' ∈ range K, if (c' : ℤ) + l' * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
            g c' l' * Hl h (Q + R.orderEmbOfFin hRk a - ((c' : ℤ) + ((yv y + l' : ℕ) : ℤ) * r))
            else 0 := by
      intro a
      rw [← hcol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [Finset.sum_congr rfl fun a _ => e1 a]
    rw [sum_orderEmb R hRk (fun e => posGc r g ((r : ℤ) * xv x + v - e) *
      ∑ c' ∈ C0, ∑ l' ∈ range K, if (c' : ℤ) + l' * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
        g c' l' * Hl h (Q + e - ((c' : ℤ) + ((yv y + l' : ℕ) : ℤ) * r)) else 0),
      pos_row_sum hr hC hB hBC hCB hR (x := xv x) (by nlinarith) hKx
        (fun ρ => ∑ c' ∈ C0, ∑ l' ∈ range K,
          if (c' : ℤ) + l' * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
            g c' l' * Hl h (Q + ρ - ((c' : ℤ) + ((yv y + l' : ℕ) : ℤ) * r)) else 0)]
    rw [hcastm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hcn : (c : ℤ) + l * r ≤ (r : ℤ) * xv x + v
    · rw [if_pos hcn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      by_cases hcm : (c' : ℤ) + l' * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v
      · rw [if_pos hcm, if_pos ⟨hcn, hcm⟩]
        have : Q + ((r : ℤ) * xv x + v - ((c : ℤ) + l * r)) - ((c' : ℤ) + ((yv y + l' : ℕ) : ℤ) * r) =
            (Q + r * xv x + v - r * yv y) - (c + l * r) - (c' + l' * r) := by push_cast; ring
        rw [this]; ring
      · rw [if_neg hcm, if_neg (fun hh => hcm hh.2)]; simp
    · rw [if_neg hcn]
      refine (Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun l' _ => ?_).symm
      rw [if_neg (fun hh => hcn hh.1)]
  have e0 : Hl h (Q + ((r : ℤ) * xv x + s) - ((r : ℤ) * yv y + t)) =
      Hl h ((Q + r * xv x + v - r * yv y) - 2 * t) := by
    congr 1; rw [hsz]; ring
  rw [A1, A2, A3, e0]
  unfold posCV
  ring

end posRestore

end SkewRibbonRecognition
