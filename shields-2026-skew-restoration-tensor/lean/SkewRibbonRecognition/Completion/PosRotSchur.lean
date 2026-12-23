-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRotSchur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRotSchur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRotSchur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosRecords

/-!
# The Schur complement of the native block of a positive finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": for the native rows `R`, native columns `Cl`, row ports `r x + s` and column
ports `r y + t` (`s + t = v`), the Schur complement of the native block over the ports,
`Z = H - P N⁻¹ Q₀` with `H_{xy} = h_{(r x + s) - (r y + t)}`, has entries
`Z_{xy} = [z^{r x + s - r y}] H P` (`pos_schur_entry`), the literal chart row coefficient `posZ`.
Through the chart this is `q_{s, x - y}` for `y ≤ x` and `0` for `x < y`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Matrix

section posSchur

variable {F : Type} [Field F] [Algebra ℚ F]

theorem pos_schur_entry {r M k v s t : ℕ} (hr : 0 < r) (hv : v < r) (hst : s + t = v)
    {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) (hB : ∀ b ∈ B0, b < r)
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v)
    {R Cl : Finset ℤ} (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ B0)
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    (hRk : R.card = k) (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m]
    (xv yv : m → ℕ) {h : ℕ → F} {g : ℕ → ℕ → F}
    (hrow : ∀ n : ℤ, 0 ≤ n → n ≤ ((r * M + v : ℕ) : ℤ) → (n % r).toNat ∈ B0 →
      posZ r t C0 h g (r * M + v + 1) n = 0)
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (x y : m) (hx : xv x ≤ M)
    {K : ℕ} (hK : M + 1 ≤ K) :
    schurZ (jtMat (Hl h) R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t)))
      (Matrix.of fun (x : m) (b : Fin k) => Hl h ((r : ℤ) * xv x + s - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (x y : m) => Hl h (((r : ℤ) * xv x + s) - ((r : ℤ) * yv y + t))) x y =
      posZ r t C0 h g K ((r : ℤ) * xv x + s - (r : ℤ) * yv y) := by
  classical
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hsz : (s : ℤ) = v - t := by omega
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
  have hℓ' : (fun b => (Matrix.of fun (x : m) (b : Fin k) =>
      Hl h ((r : ℤ) * xv x + s - Cl.orderEmbOfFin hCk b)) x b) ᵥ*
        (jtMat (Hl h) R Cl hRk hCk)⁻¹ =
      fun a => posGc r g ((r : ℤ) * xv x + v - R.orderEmbOfFin hRk a) := by
    rw [← hℓ, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hN, Matrix.vecMul_one]
  have hA : ∀ a : Fin k, ((Matrix.of fun (x : m) (b : Fin k) =>
      Hl h ((r : ℤ) * xv x + s - Cl.orderEmbOfFin hCk b)) * (jtMat (Hl h) R Cl hRk hCk)⁻¹) x a =
      posGc r g ((r : ℤ) * xv x + v - R.orderEmbOfFin hRk a) := by
    intro a
    have := congrFun hℓ' a
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using this
  have hKx : (r * xv x + v) / r + 1 ≤ K := by
    have h1 : (r * xv x + v) / r = xv x := by
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hv, Nat.add_zero]
    omega
  unfold schurZ
  rw [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply]
  simp only [hA, Matrix.of_apply]
  rw [sum_orderEmb R hRk (fun e => posGc r g ((r : ℤ) * xv x + v - e) *
      Hl h (e - ((r : ℤ) * yv y + t))),
    pos_row_sum hr hC hB hBC hCB hR (x := xv x) (by nlinarith) hKx
      (fun ρ => Hl h (ρ - ((r : ℤ) * yv y + t)))]
  unfold posZ
  have e0 : Hl h (((r : ℤ) * xv x + s) - ((r : ℤ) * yv y + t)) =
      Hl h (((r : ℤ) * xv x + s - (r : ℤ) * yv y) - t) := by congr 1; ring
  rw [e0]
  congr 1
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun l _ => ?_
  by_cases hle : (c : ℤ) + l * r ≤ (r : ℤ) * xv x + v
  · rw [if_pos hle]
    congr 2; rw [hsz]; ring
  · rw [if_neg hle]
    have : Hl h ((r : ℤ) * xv x + s - (r : ℤ) * yv y - c - l * r) = 0 := by
      apply Hl_neg
      have : (0 : ℤ) ≤ (yv y : ℤ) * r := by positivity
      nlinarith
    rw [this, mul_zero]

theorem qSz_lattice {r : ℕ} (hr : 0 < r) {B0 : Finset ℕ} (q : ℕ → ℕ → F) {d : ℕ} (hd : d < r)
    (hB : d ∉ B0) (ℓ : ℕ) : qSz r B0 q ((d : ℤ) + ℓ * r) = q d ℓ := by
  classical
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  unfold qSz
  rw [Finset.sum_eq_single d]
  · have h1 : ((d : ℤ) + ℓ * r - d) = ℓ * r := by ring
    have h2 : ((ℓ : ℤ) * r) / r = ℓ := Int.mul_ediv_cancel _ hr'.ne'
    have h3 : (0 : ℤ) ≤ (ℓ : ℤ) * r := by positivity
    rw [if_pos ⟨hB, by rw [h1]; exact h3, ⟨ℓ, by rw [h1]; ring⟩⟩, h1, h2, Int.toNat_natCast]
  · intro d' hd' hne
    rw [if_neg]
    rintro ⟨-, h0, k, hk⟩
    apply hne
    have hdr := Finset.mem_range.1 hd'
    have hk0 : 0 ≤ k := by
      by_contra hn; push_neg at hn
      nlinarith
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have hmk : (d : ℤ) + ℓ * r = d' + r * k' := by linarith
    have hmk' : d + ℓ * r = d' + r * k' := by exact_mod_cast hmk
    have := congrArg (· % r) hmk'
    simp only [Nat.add_mul_mod_self_right, Nat.mul_comm r k', Nat.add_mul_mod_self_left] at this
    rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hdr] at this
    exact this.symm
  · intro hn; exact absurd (Finset.mem_range.2 hd) hn

/-- **The Schur complement is the coarse alphabet.**  `Z_{xy} = q_{s, x - y}` for `y ≤ x`, `0` else. -/
theorem pos_schur_chart {r M k v s t : ℕ} (hr : 0 < r) (hv : v < r) (hst : s + t = v)
    {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) (hB : ∀ b ∈ B0, b < r)
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v)
    {R Cl : Finset ℤ} (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ B0)
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    (hRk : R.card = k) (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m]
    (xv yv : m → ℕ) {h : ℕ → F} {g q : ℕ → ℕ → F} {K : ℕ} (hK1 : r * M + v + 1 ≤ K)
    {Ntop : ℕ} (hN1 : r * M + v ≤ Ntop)
    (hchart : ∀ N : ℕ, N ≤ Ntop → posZ r t C0 h g K (N : ℤ) = qSz r B0 q (N : ℤ))
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (x y : m) (hx : xv x ≤ M)
    (hsr : s < r) (hsB : s ∉ B0) :
    schurZ (jtMat (Hl h) R Cl hRk hCk)
      (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t)))
      (Matrix.of fun (x : m) (b : Fin k) => Hl h ((r : ℤ) * xv x + s - Cl.orderEmbOfFin hCk b))
      (Matrix.of fun (x y : m) => Hl h (((r : ℤ) * xv x + s) - ((r : ℤ) * yv y + t))) x y =
      if yv y ≤ xv x then q s (xv x - yv y) else 0 := by
  have hrow : ∀ n : ℤ, 0 ≤ n → n ≤ ((r * M + v : ℕ) : ℤ) → (n % r).toNat ∈ B0 →
      posZ r t C0 h g (r * M + v + 1) n = 0 := by
    intro n hn0 hnX hnB
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    have hNn : N ≤ r * M + v := by exact_mod_cast hnX
    rw [← posZ_indep hr hK1 (by push_cast at hnX ⊢; omega), hchart N (by omega),
      qSz_eq_zero_of_mem q hnB hr]
  rw [pos_schur_entry hr hv hst hC hB hBC hCB hR hCl hRk hCk xv yv hrow hN x y hx
    (by have := Nat.le_mul_of_pos_left M hr; omega : M + 1 ≤ K)]
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  by_cases hyx : yv y ≤ xv x
  · rw [if_pos hyx]
    have hn : (r : ℤ) * xv x + s - (r : ℤ) * yv y = ((r * (xv x - yv y) + s : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hyx]; ring
    have hle : r * (xv x - yv y) + s ≤ Ntop := by
      have : r * (xv x - yv y) ≤ r * M := Nat.mul_le_mul_left r (by omega)
      omega
    rw [hn, hchart _ hle]
    have hq : ((r * (xv x - yv y) + s : ℕ) : ℤ) = (s : ℤ) + ((xv x - yv y : ℕ) : ℤ) * r := by
      push_cast; ring
    rw [hq, qSz_lattice hr q hsr hsB]
  · rw [if_neg hyx]
    have hlt : (r : ℤ) * xv x + s - (r : ℤ) * yv y < 0 := by
      have : (xv x : ℤ) + 1 ≤ yv y := by exact_mod_cast (by omega : xv x + 1 ≤ yv y)
      have : (r : ℤ) * (xv x + 1) ≤ r * yv y := by nlinarith
      have : (s : ℤ) < r := by exact_mod_cast hsr
      nlinarith
    exact posZ_neg hlt

end posSchur

end SkewRibbonRecognition
