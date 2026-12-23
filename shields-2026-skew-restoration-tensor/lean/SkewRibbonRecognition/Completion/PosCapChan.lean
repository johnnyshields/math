-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosCapChan.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosCapChan.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosCapChan.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosRecords
import SkewRibbonRecognition.Completion.PosBilinear

/-!
# The native/port channels of a positive finer through the cap column

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the cap column `Z = ∑_{k < v} Z_k z^k`, placed at the columns `M r + k`,
solves the native system `N z = e_q` at the flag row `M r + v`; its reflection `ρ ↦ Z_{v - ρ}`
solves `λ N = e_p` at the flag column `0`; and the two native/port channels of the adjugate sandwich
are the cap terms `[z^{n r + τ}] H Z P_n = [z^{n r + τ}] Q Z` (`capCV`, `capCV_eq_capP`,
`pos_crossL`, `pos_crossR`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Matrix

section posCap

variable {F : Type} [Field F] [Algebra ℚ F]

/-- The residue reflection `B₀ ↔ v - C₀ (mod r)` at the level of labels. -/
theorem pos_refl_iff {r : ℕ} (hr : 0 < r) {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r)
    (hB : ∀ b ∈ B0, b < r) {v : ℕ}
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v) (x : ℕ) {ρ : ℤ} :
    (ρ % r).toNat ∈ B0 ↔ ((((r : ℤ) * x + v - ρ) % r).toNat ∈ C0) := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  constructor
  · intro hρB
    obtain ⟨c, hc, m, hm⟩ := hBC _ hρB
    have hb : ((ρ % r).toNat : ℤ) = ρ % r := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hq := Int.emod_add_mul_ediv ρ r
    have := toNat_emod_eq (r := r) (a := (r : ℤ) * x + v - ρ) (c := c) (hC c hc)
      (x - m - ρ / r) (by
        have e1 : (ρ % r : ℤ) = ((ρ % r).toNat : ℤ) := hb.symm
        nlinarith)
    rw [this]; exact hc
  · intro hκ'
    obtain ⟨b, hb, m, hm⟩ := hCB _ hκ'
    set κ' : ℤ := (r : ℤ) * x + v - ρ with hκ'def
    have hc : ((κ' % r).toNat : ℤ) = κ' % r := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hq := Int.emod_add_mul_ediv κ' r
    have := toNat_emod_eq (r := r) (a := ρ) (c := b) (hB b hb) (x - m - κ' / r) (by
      have e1 : (κ' % r : ℤ) = ((κ' % r).toNat : ℤ) := hc.symm
      nlinarith)
    rw [this]; exact hb

/-- **The native rows are the reflection of the native columns**, `ρ = M r + v - κ`. -/
theorem sum_reflect {r M v : ℕ} (hr : 0 < r) {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r)
    (hB : ∀ b ∈ B0, b < r) (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v) {R Cl : Finset ℤ}
    (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ B0)
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    {M' : Type*} [AddCommMonoid M'] (f : ℤ → M') :
    ∑ ρ ∈ R, f ρ = ∑ κ ∈ Cl, f (((r * M + v : ℕ) : ℤ) - κ) := by
  refine Finset.sum_nbij' (fun ρ => ((r * M + v : ℕ) : ℤ) - ρ)
    (fun κ => ((r * M + v : ℕ) : ℤ) - κ) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    obtain ⟨h0, h1, h2⟩ := (hR ρ).1 hρ
    rw [hCl]
    refine ⟨by omega, by omega, ?_⟩
    have := (pos_refl_iff hr hC hB hBC hCB M (ρ := ρ)).1 h2
    push_cast at this ⊢
    exact this
  · intro κ hκ
    obtain ⟨h0, h1, h2⟩ := (hCl κ).1 hκ
    rw [hR]
    refine ⟨by omega, by omega, ?_⟩
    have := (pos_refl_iff hr hC hB hBC hCB M (ρ := ((r * M + v : ℕ) : ℤ) - κ)).2
    push_cast at this ⊢
    apply this
    rw [show (r : ℤ) * M + v - ((r : ℤ) * M + v - κ) = κ by ring]
    exact h2
  · intro ρ _; ring
  · intro κ _; ring
  · intro ρ _
    congr 1; ring

/-- The cap column placed at the columns `M r + k`. -/
def posZs (r M v : ℕ) (Zc : ℕ → F) (κ : ℤ) : F :=
  ∑ k ∈ range v, if κ = (M : ℤ) * r + k then Zc k else 0

/-- A sum over the native columns against the cap column is a sum over the cap. -/
theorem sum_posZs {r M v : ℕ} {C0 : Finset ℕ} {Cl : Finset ℤ}
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    (hr : 0 < r) (hv : v < r) {Zc : ℕ → F} (hZ : ∀ k ∈ range v, Zc k ≠ 0 → k ∈ C0)
    (ψ : ℤ → F) :
    ∑ κ ∈ Cl, ψ κ * posZs r M v Zc κ = ∑ k ∈ range v, Zc k * ψ ((M : ℤ) * r + k) := by
  unfold posZs
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkv := Finset.mem_range.1 hk
  by_cases hZk : Zc k = 0
  · simp [hZk]
  · have hkC := hZ k hk hZk
    have hmem : (M : ℤ) * r + k ∈ Cl := by
      rw [hCl]
      refine ⟨by positivity, by push_cast; nlinarith, ?_⟩
      have : (((M : ℤ) * r + k) % r).toNat = k := by
        have := toNat_emod_eq (r := r) (a := (M : ℤ) * r + k) (c := k) (by omega) (M : ℤ)
          (by ring)
        exact this
      rw [this]; exact hkC
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Cl, if_pos hmem]
    ring

/-- The cap term `[z^{n r + τ}] H Z P_n` as a sum of letters. -/
def capCV (r v t : ℕ) (C0 : Finset ℕ) (h : ℕ → F) (g : ℕ → ℕ → F) (K : ℕ) (Zc : ℕ → F) (τ : ℤ)
    (n : ℕ) : F :=
  ∑ k ∈ range v, Zc k * (Hl h (((n : ℤ) * r + τ) - k - t) -
    ∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * n + v then
      g c l * Hl h (((n : ℤ) * r + τ) - k - c - l * r) else 0)

/-- **The cap term is `[z^{n r + τ}] Q Z`.** -/
theorem capCV_eq_capP {r v t : ℕ} {τ : ℤ} (hr : 0 < r) (hτ : τ < v) {B0 C0 : Finset ℕ}
    {h : ℕ → F} {g q : ℕ → ℕ → F} {K : ℕ} (Zc : ℕ → F) {n : ℕ}
    (hchart : ∀ N : ℕ, (N : ℤ) ≤ (n : ℤ) * r + τ → posZ r t C0 h g K (N : ℤ) = qSz r B0 q (N : ℤ)) :
    capCV r v t C0 h g K Zc τ n = capP r v τ B0 Zc q n := by
  unfold capCV capP
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkv := Finset.mem_range.1 hk
  congr 1
  set N : ℤ := (n : ℤ) * r + τ - k with hN
  have hcut : ∑ c ∈ C0, ∑ l ∈ range K, (if (c : ℤ) + l * r ≤ (r : ℤ) * n + v then
      g c l * Hl h (N - c - l * r) else 0) = ∑ c ∈ C0, ∑ l ∈ range K, g c l * Hl h (N - c - l * r) := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hc : (c : ℤ) + l * r ≤ (r : ℤ) * n + v
    · rw [if_pos hc]
    · rw [if_neg hc, Hl_neg h (by push_neg at hc; have := mul_comm (n : ℤ) r; omega), mul_zero]
  rw [hcut]
  have : Hl h (N - t) - ∑ c ∈ C0, ∑ l ∈ range K, g c l * Hl h (N - c - l * r) =
      posZ r t C0 h g K N := rfl
  rw [this]
  by_cases hN0 : 0 ≤ N
  · obtain ⟨N', hN'⟩ := Int.eq_ofNat_of_zero_le hN0
    rw [hN']
    exact hchart N' (by rw [← hN']; omega)
  · rw [posZ_neg (by omega), qSz_neg (by omega)]

/-- **The native/port channel on the left is the cap term** `[z^{x r + τ}] H Z P_x`. -/
theorem pos_crossL {r M k v s t : ℕ} {τ : ℤ} (hr : 0 < r) (hv : v < r) (hst : s + t = v)
    {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) (hB : ∀ b ∈ B0, b < r)
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v)
    {R Cl : Finset ℤ} (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ B0)
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    (hRk : R.card = k) (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m]
    (xv yv : m → ℕ) {h : ℕ → F} {g : ℕ → ℕ → F}
    (hrow : ∀ n : ℤ, 0 ≤ n → n ≤ ((r * M + v : ℕ) : ℤ) → (n % r).toNat ∈ B0 →
      posZ r t C0 h g (r * M + v + 1) n = 0)
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (Q : ℤ) (hQ : Q = (M : ℤ) * r + τ - v)
    (x : m) (hx : xv x ≤ M) {K : ℕ} (hK : M + 1 ≤ K) {Zc : ℕ → F}
    (hZ : ∀ k ∈ range v, Zc k ≠ 0 → k ∈ C0)
    (hZN : ∀ ρ ∈ R, ∑ κ ∈ Cl, Hl h (ρ - κ) * posZs r M v Zc κ =
      if ρ = ((r * M + v : ℕ) : ℤ) then 1 else 0) (qi : Fin k)
    (hqi : R.orderEmbOfFin hRk qi = ((r * M + v : ℕ) : ℤ)) :
    (borderV (jtMat (Hl h) R Cl hRk hCk)
        (Matrix.of fun (x : m) (b : Fin k) => Hl h ((r : ℤ) * xv x + s - Cl.orderEmbOfFin hCk b)) *
      (Matrix.of fun (a b : Fin k ⊕ m) => Hl h (Q +
        Sum.elim (R.orderEmbOfFin hRk) (fun x => (r : ℤ) * xv x + s) a -
        Sum.elim (Cl.orderEmbOfFin hCk) (fun y => (r : ℤ) * yv y + t) b)) *
      borderE (jtMat (Hl h) R Cl hRk hCk) m) x (Sum.inl qi) =
      capCV r v t C0 h g K Zc τ (xv x) := by
  classical
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hz : (jtMat (Hl h) R Cl hRk hCk) *ᵥ (fun b => posZs r M v Zc (Cl.orderEmbOfFin hCk b)) =
      Pi.single qi 1 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb Cl hCk (fun e => Hl h (R.orderEmbOfFin hRk a - e) * posZs r M v Zc e)]
    rw [hZN _ (Finset.orderEmbOfFin_mem R hRk a), Pi.single_apply, ← hqi]
    by_cases haq : a = qi
    · subst haq; simp
    · rw [if_neg haq, if_neg]
      intro hh
      exact haq ((R.orderEmbOfFin hRk).injective hh)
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
  rw [crossL_entry _ _ hN _ x qi _ _ hz hℓ]
  simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have hKx : (r * xv x + v) / r + 1 ≤ K := by
    have h1 : (r * xv x + v) / r = xv x := by
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hv, Nat.add_zero]
    omega
  have hsz : (s : ℤ) = v - t := by omega
  have B1 : ∑ b : Fin k, Hl h (Q + ((r : ℤ) * xv x + s) - Cl.orderEmbOfFin hCk b) *
      posZs r M v Zc (Cl.orderEmbOfFin hCk b) =
      ∑ j ∈ range v, Zc j * Hl h (Q + ((r : ℤ) * xv x + s) - ((M : ℤ) * r + j)) := by
    rw [sum_orderEmb Cl hCk (fun e => Hl h (Q + ((r : ℤ) * xv x + s) - e) * posZs r M v Zc e)]
    exact sum_posZs hCl hr hv hZ (fun κ => Hl h (Q + ((r : ℤ) * xv x + s) - κ))
  have B2 : ∑ a : Fin k, posGc r g ((r : ℤ) * xv x + v - R.orderEmbOfFin hRk a) *
      ∑ b : Fin k, Hl h (Q + R.orderEmbOfFin hRk a - Cl.orderEmbOfFin hCk b) *
        posZs r M v Zc (Cl.orderEmbOfFin hCk b) =
      ∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * xv x + v then
        g c l * ∑ j ∈ range v, Zc j *
          Hl h (Q + ((r : ℤ) * xv x + v - ((c : ℤ) + l * r)) - ((M : ℤ) * r + j)) else 0 := by
    have e1 : ∀ a : Fin k, ∑ b : Fin k, Hl h (Q + R.orderEmbOfFin hRk a - Cl.orderEmbOfFin hCk b) *
        posZs r M v Zc (Cl.orderEmbOfFin hCk b) =
        ∑ j ∈ range v, Zc j * Hl h (Q + R.orderEmbOfFin hRk a - ((M : ℤ) * r + j)) := by
      intro a
      rw [sum_orderEmb Cl hCk (fun e => Hl h (Q + R.orderEmbOfFin hRk a - e) *
        posZs r M v Zc e)]
      exact sum_posZs hCl hr hv hZ (fun κ => Hl h (Q + R.orderEmbOfFin hRk a - κ))
    rw [Finset.sum_congr rfl fun a _ => by rw [e1 a]]
    rw [sum_orderEmb R hRk (fun e => posGc r g ((r : ℤ) * xv x + v - e) *
      ∑ j ∈ range v, Zc j * Hl h (Q + e - ((M : ℤ) * r + j)))]
    exact pos_row_sum hr hC hB hBC hCB hR (x := xv x) (by nlinarith) hKx
      (fun ρ => ∑ j ∈ range v, Zc j * Hl h (Q + ρ - ((M : ℤ) * r + j)))
  rw [B1, B2]
  unfold capCV
  have hH : ∀ (c l j : ℕ), Hl h (Q + ((r : ℤ) * xv x + v - ((c : ℤ) + l * r)) - ((M : ℤ) * r + j)) =
      Hl h ((((xv x : ℕ) : ℤ) * r + τ) - j - c - l * r) := by
    intro c l j; congr 1; rw [hQ]; ring
  have hH1 : ∀ j : ℕ, Hl h (Q + ((r : ℤ) * xv x + s) - ((M : ℤ) * r + j)) =
      Hl h ((((xv x : ℕ) : ℤ) * r + τ) - j - t) := by
    intro j; congr 1; rw [hQ, hsz]; ring
  simp only [hH, hH1, mul_sub, Finset.sum_sub_distrib]
  congr 1
  have hsw : ∀ c l : ℕ, (if (c : ℤ) + l * r ≤ (r : ℤ) * xv x + v then
      g c l * ∑ j ∈ range v, Zc j * Hl h ((((xv x : ℕ) : ℤ) * r + τ) - j - c - l * r) else 0) =
      ∑ j ∈ range v, Zc j * (if (c : ℤ) + l * r ≤ (r : ℤ) * xv x + v then
        g c l * Hl h ((((xv x : ℕ) : ℤ) * r + τ) - j - c - l * r) else 0) := by
    intro c l
    by_cases hc : (c : ℤ) + l * r ≤ (r : ℤ) * xv x + v
    · simp only [if_pos hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp [hc]
  simp only [hsw]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := range v)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- **The native/port channel on the right is the cap term** `[z^{(M-y) r + τ}] H Z P_{M-y}`. -/
theorem pos_crossR {r M k v s t : ℕ} {τ : ℤ} (hr : 0 < r) (hv : v < r) (hst : s + t = v)
    {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) (hB : ∀ b ∈ B0, b < r)
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v)
    {R Cl : Finset ℤ} (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ B0)
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    (hRk : R.card = k) (hCk : Cl.card = k) {m : Type} [Fintype m] [DecidableEq m]
    (xv yv : m → ℕ) {h : ℕ → F} {g : ℕ → ℕ → F}
    (hrow : ∀ n : ℤ, 0 ≤ n → n ≤ ((r * M + v : ℕ) : ℤ) → (n % r).toNat ∈ B0 →
      posZ r t C0 h g (r * M + v + 1) n = 0)
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (Q : ℤ) (hQ : Q = (M : ℤ) * r + τ - v)
    (y : m) (hy : yv y ≤ M) {K : ℕ} (hK : M + 1 ≤ K) {Zc : ℕ → F}
    (hZ : ∀ k ∈ range v, Zc k ≠ 0 → k ∈ C0)
    (hZN : ∀ ρ ∈ R, ∑ κ ∈ Cl, Hl h (ρ - κ) * posZs r M v Zc κ =
      if ρ = ((r * M + v : ℕ) : ℤ) then 1 else 0) (pi : Fin k)
    (hpi : Cl.orderEmbOfFin hCk pi = 0) :
    (borderE (jtMat (Hl h) R Cl hRk hCk) m *
      (Matrix.of fun (a b : Fin k ⊕ m) => Hl h (Q +
        Sum.elim (R.orderEmbOfFin hRk) (fun x => (r : ℤ) * xv x + s) a -
        Sum.elim (Cl.orderEmbOfFin hCk) (fun y => (r : ℤ) * yv y + t) b)) *
      borderU (jtMat (Hl h) R Cl hRk hCk)
        (Matrix.of fun (a : Fin k) (y : m) => Hl h (R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t)))
      ) (Sum.inl pi) y = capCV r v t C0 h g K Zc τ (M - yv y) := by
  classical
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hlv : (fun a => posZs r M v Zc ((((r * M + v : ℕ) : ℤ)) - R.orderEmbOfFin hRk a)) ᵥ*
      (jtMat (Hl h) R Cl hRk hCk) = Pi.single pi 1 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb R hRk (fun e => posZs r M v Zc ((((r * M + v : ℕ) : ℤ)) - e) *
      Hl h (e - Cl.orderEmbOfFin hCk b))]
    rw [sum_reflect hr hC hB hBC hCB hR hCl (M := M) (v := v)]
    have hb := Finset.orderEmbOfFin_mem Cl hCk b
    obtain ⟨h0, h1, h2⟩ := (hCl _).1 hb
    have hrefl : (((r * M + v : ℕ) : ℤ)) - Cl.orderEmbOfFin hCk b ∈ R := by
      rw [hR]
      refine ⟨by omega, by omega, ?_⟩
      have := (pos_refl_iff hr hC hB hBC hCB M (ρ := (((r * M + v : ℕ) : ℤ)) - Cl.orderEmbOfFin hCk b)).2
      push_cast at this ⊢
      apply this
      rw [show (r : ℤ) * M + v - ((r : ℤ) * M + v - Cl.orderEmbOfFin hCk b) =
        Cl.orderEmbOfFin hCk b by ring]
      exact h2
    have hZ1 := hZN _ hrefl
    rw [Pi.single_apply]
    have e1 : ∀ κ' ∈ Cl, posZs r M v Zc (((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ')) *
        Hl h (((r * M + v : ℕ) : ℤ) - κ' - Cl.orderEmbOfFin hCk b) =
        Hl h ((((r * M + v : ℕ) : ℤ) - Cl.orderEmbOfFin hCk b) - κ') *
        posZs r M v Zc κ' := by
      intro κ' _
      rw [show ((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ') = κ' by ring, mul_comm]
      congr 2; ring
    rw [Finset.sum_congr rfl e1, hZ1]
    by_cases hbp : b = pi
    · subst hbp; rw [if_pos rfl, if_pos (by rw [hpi]; ring)]
    · rw [if_neg hbp, if_neg]
      intro hh
      apply hbp
      apply (Cl.orderEmbOfFin hCk).injective
      rw [hpi]
      linarith
  have hu : (jtMat (Hl h) R Cl hRk hCk) *ᵥ (fun b => posGy r g (yv y) (Cl.orderEmbOfFin hCk b)) =
      fun a => (Matrix.of fun (a : Fin k) (y : m) =>
        Hl h (R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t))) a y := by
    funext a
    simp only [Matrix.mulVec, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb Cl hCk (fun e => Hl h (R.orderEmbOfFin hRk a - e) * posGy r g (yv y) e)]
    obtain ⟨h0, h1, h2⟩ := (hR _).1 (Finset.orderEmbOfFin_mem R hRk a)
    have hMr : M ≤ r * M := Nat.le_mul_of_pos_left M hr
    have := pos_native_right hr hC hCl hrow (y := yv y) (by omega) h0 h1 h2
    rw [this]
    congr 1
    ring
  rw [crossR_entry _ _ hN _ pi y _ _ hlv hu]
  simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have hKy : M - yv y + 1 ≤ K := by omega
  have hsz : (s : ℤ) = v - t := by omega
  have hcastm : (((M - yv y : ℕ)) : ℤ) = (M : ℤ) - yv y := Nat.cast_sub hy
  have C1 : ∑ a : Fin k, posZs r M v Zc (((r * M + v : ℕ) : ℤ) - R.orderEmbOfFin hRk a) *
      Hl h (Q + R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t)) =
      ∑ j ∈ range v, Zc j * Hl h (Q + v - j - ((r : ℤ) * yv y + t)) := by
    rw [sum_orderEmb R hRk (fun e => posZs r M v Zc (((r * M + v : ℕ) : ℤ) - e) *
      Hl h (Q + e - ((r : ℤ) * yv y + t))),
      sum_reflect hr hC hB hBC hCB hR hCl (M := M) (v := v)]
    have e1 : ∀ κ' ∈ Cl, posZs r M v Zc (((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ')) *
        Hl h (Q + (((r * M + v : ℕ) : ℤ) - κ') - ((r : ℤ) * yv y + t)) =
        Hl h ((Q + (M : ℤ) * r + v - κ') - ((r : ℤ) * yv y + t)) * posZs r M v Zc κ' := by
      intro κ' _
      rw [show ((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ') = κ' by ring, mul_comm]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl e1,
      sum_posZs hCl hr hv hZ (fun κ => Hl h ((Q + (M : ℤ) * r + v - κ) - ((r : ℤ) * yv y + t)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; ring
  have C2 : ∑ a : Fin k, posZs r M v Zc (((r * M + v : ℕ) : ℤ) - R.orderEmbOfFin hRk a) *
      ∑ b : Fin k, Hl h (Q + R.orderEmbOfFin hRk a - Cl.orderEmbOfFin hCk b) *
        posGy r g (yv y) (Cl.orderEmbOfFin hCk b) =
      ∑ j ∈ range v, Zc j * ∑ c ∈ C0, ∑ l ∈ range K,
        if (c : ℤ) + l * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
          g c l * Hl h (Q + v - j - ((c : ℤ) + ((yv y + l : ℕ) : ℤ) * r)) else 0 := by
    have e1 : ∀ a : Fin k, ∑ b : Fin k, Hl h (Q + R.orderEmbOfFin hRk a - Cl.orderEmbOfFin hCk b) *
        posGy r g (yv y) (Cl.orderEmbOfFin hCk b) =
        ∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
          g c l * Hl h (Q + R.orderEmbOfFin hRk a - ((c : ℤ) + ((yv y + l : ℕ) : ℤ) * r))
          else 0 := by
      intro a
      rw [sum_orderEmb Cl hCk (fun e => Hl h (Q + R.orderEmbOfFin hRk a - e) *
        posGy r g (yv y) e)]
      exact pos_col_sum hr hC hv hCl hy hKy (fun κ => Hl h (Q + R.orderEmbOfFin hRk a - κ))
    rw [Finset.sum_congr rfl fun a _ => by rw [e1 a]]
    rw [sum_orderEmb R hRk (fun e => posZs r M v Zc (((r * M + v : ℕ) : ℤ) - e) *
      ∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
        g c l * Hl h (Q + e - ((c : ℤ) + ((yv y + l : ℕ) : ℤ) * r)) else 0),
      sum_reflect hr hC hB hBC hCB hR hCl (M := M) (v := v)]
    have e2 : ∀ κ' ∈ Cl, posZs r M v Zc (((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ')) *
        (∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
          g c l * Hl h (Q + (((r * M + v : ℕ) : ℤ) - κ') - ((c : ℤ) + ((yv y + l : ℕ) : ℤ) * r))
            else 0) =
        (∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
          g c l * Hl h (Q + (M : ℤ) * r + v - κ' - ((c : ℤ) + ((yv y + l : ℕ) : ℤ) * r))
            else 0) * posZs r M v Zc κ' := by
      intro κ' _
      rw [show ((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ') = κ' by ring, mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
      congr 3; push_cast; ring
    rw [Finset.sum_congr rfl e2,
      sum_posZs hCl hr hv hZ (fun κ => ∑ c ∈ C0, ∑ l ∈ range K,
        if (c : ℤ) + l * r ≤ (r : ℤ) * ((M : ℤ) - yv y) + v then
          g c l * Hl h (Q + (M : ℤ) * r + v - κ - ((c : ℤ) + ((yv y + l : ℕ) : ℤ) * r))
            else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    refine if_congr Iff.rfl ?_ rfl
    congr 3; ring
  rw [C1, C2]
  unfold capCV
  rw [hcastm]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; rw [hQ]; push_cast; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => ?_
    refine if_congr Iff.rfl ?_ rfl
    congr 2
    rw [hQ]; push_cast; ring

end posCap

end SkewRibbonRecognition
