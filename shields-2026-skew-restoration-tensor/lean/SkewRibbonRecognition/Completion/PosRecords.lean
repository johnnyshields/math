-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRecords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRecords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRecords.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosCoeff

/-!
# The restoration kernel of a positive finer is the kernel `C_{nm}`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": with `Q = M r + τ - v`, `τ < v`, the entry `(V₀ K_Q U₀)(x, y)` of the
restoration kernel of the native system equals `C_{x, M-y} = [z^{(x+M-y) r + τ}] Q (P_x + P_{M-y} - P)`
(`pos_restore_kerCP`), the kernel `kerCP` read by the extractions of `PosExtract`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Matrix

section posRecords

variable {F : Type} [Field F] [Algebra ℚ F]

theorem posZ_indep {r t : ℕ} (hr : 0 < r) {C0 : Finset ℕ} {h : ℕ → F} {g : ℕ → ℕ → F}
    {K0 K : ℕ} (hK : K0 ≤ K) {n : ℤ} (hn : n < K0) :
    posZ r t C0 h g K n = posZ r t C0 h g K0 n := by
  unfold posZ
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  refine sum_range_eq_of_vanish (fun l => g c l * Hl h (n - c - l * r)) hK (fun l hl => ?_)
  have h1 : (K0 : ℤ) ≤ l := by exact_mod_cast hl
  have h2 : (l : ℤ) ≤ l * r := by nlinarith [(by exact_mod_cast hr : (1 : ℤ) ≤ r)]
  have h3 : (0 : ℤ) ≤ c := by positivity
  rw [Hl_neg h (by omega), mul_zero]

theorem qSz_eq_zero_of_mem {r : ℕ} {B0 : Finset ℕ} (q : ℕ → ℕ → F) {N : ℤ}
    (hN : (N % r).toNat ∈ B0) (hr : 0 < r) : qSz r B0 q N = 0 := by
  unfold qSz
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [if_neg]
  rintro ⟨hdB, -, k, hk⟩
  apply hdB
  have := toNat_emod_eq (r := r) (a := N) (c := d) (Finset.mem_range.1 hd) k (by linarith)
  rw [← this]; exact hN

/-- **The restoration kernel of the native system of a positive finer is `C_{x, M - y}`.** -/
theorem pos_restore_kerCP {r M k v s t : ℕ} {τ : ℤ} (hr : 0 < r) (hv : v < r) (hst : s + t = v)
    (hτ : τ < v) {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) (hB : ∀ b ∈ B0, 0 < b ∧ b < r)
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v)
    {R Cl : Finset ℤ} (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ B0)
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    (hRk : R.card = k) (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m]
    (xv yv : m → ℕ) {h : ℕ → F} {g q : ℕ → ℕ → F} {K : ℕ} (hK1 : r * M + v + 1 ≤ K)
    (hK2 : 2 * M + 2 ≤ K) {Ntop : ℕ} (hN1 : r * M + v ≤ Ntop)
    (hN2 : 2 * (M : ℤ) * r + τ ≤ Ntop)
    (hchart : ∀ N : ℕ, N ≤ Ntop → posZ r t C0 h g K (N : ℤ) = qSz r B0 q (N : ℤ))
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (Q : ℤ) (hQ : Q = (M : ℤ) * r + τ - v)
    (x y : m) (hx : xv x ≤ M) (hy : yv y ≤ M) :
    restoreKernel (jtMat (Hl h) R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t)))
      (Matrix.of fun (x : m) (b : Fin k) => Hl h ((r : ℤ) * xv x + s - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (a b : Fin k ⊕ m) => Hl h (Q +
        Sum.elim (R.orderEmbOfFin hRk) (fun x => (r : ℤ) * xv x + s) a -
        Sum.elim (Cl.orderEmbOfFin hCk) (fun y => (r : ℤ) * yv y + t) b)) x y =
      kerCP r v t τ B0 C0 q g (xv x) (M - yv y) := by
  have hvC : v ∉ C0 := by
    intro hvC
    obtain ⟨b, hb, d, hd⟩ := hCB v hvC
    have h1 := hB b hb
    have : (b : ℤ) = r * d := by linarith
    have h2 : (0 : ℤ) < b := by exact_mod_cast h1.1
    have h3 : (b : ℤ) < r := by exact_mod_cast h1.2
    have hr' : (0 : ℤ) < r := by exact_mod_cast hr
    rcases le_or_gt d 0 with hd0 | hd0 <;> nlinarith
  have hrow : ∀ n : ℤ, 0 ≤ n → n ≤ ((r * M + v : ℕ) : ℤ) → (n % r).toNat ∈ B0 →
      posZ r t C0 h g (r * M + v + 1) n = 0 := by
    intro n hn0 hnX hnB
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    have hNn : N ≤ r * M + v := by exact_mod_cast hnX
    rw [← posZ_indep hr hK1 (by push_cast at hnX ⊢; omega), hchart N (by omega),
      qSz_eq_zero_of_mem q hnB hr]
  rw [pos_restore_ports hr hv hst hC (fun b hb => (hB b hb).2) hBC hCB hR hCl hRk hCk xv yv hrow hN
    Q x y hx hy (by omega : M + 1 ≤ K)]
  have hEq : Q + r * xv x + v - r * yv y = ((xv x + (M - yv y) : ℕ) : ℤ) * r + τ := by
    rw [hQ]; push_cast [Nat.cast_sub hy]; ring
  rw [hEq]
  by_cases hE : 0 ≤ ((xv x + (M - yv y) : ℕ) : ℤ) * r + τ
  swap
  · push_neg at hE
    rw [posCV_neg _ _ _ _ _ _ _ hE, kerCP_neg hE]
  have hn : xv x + (M - yv y) ≤ 2 * M := by omega
  refine posCV_eq_kerCP hr hv hτ hC hvC (by omega) hE (fun N hNle => hchart N ?_)
  have : ((xv x + (M - yv y) : ℕ) : ℤ) * r ≤ 2 * M * r := by
    have : (xv x + (M - yv y) : ℕ) ≤ 2 * M := hn
    have : (((xv x + (M - yv y) : ℕ)) : ℤ) ≤ 2 * M := by exact_mod_cast this
    nlinarith [(by exact_mod_cast hr : (1 : ℤ) ≤ r)]
  exact_mod_cast (by omega : (N : ℤ) ≤ Ntop)

end posRecords

end SkewRibbonRecognition
