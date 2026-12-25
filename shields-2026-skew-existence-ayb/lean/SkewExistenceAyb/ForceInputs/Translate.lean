/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ForceInputs.Incoming

/-!
# `eq:true-turned-ends` and the list half of `eq:opposite-node`

At two origins with a cut just below (or at `0`) and equal windows of total excess one, the columns
at nonnegative offsets have the same entries, since nothing is solved below the cut.  With the
rotation of the kernel this gives the two kernel identities of `eq:true-turned-ends`.  The first
line of `eq:true-turned-ends`, and of `eq:opposite-node`, is the skew reflection of the column
lists followed by their period.
-/

namespace SkewExistenceAyb.ForceInputs

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N : ℕ}

/-- **The bare solve restricted by a cut.**  For `ε = 1, 2` either `s_ε = 0` or `A` is cut at
`s_ε - 1`; the windows `[s_ε, s_ε + m]` carry the same boundary sets, of total excess one, and
`V` of the window contains the left unit.  Then `[C_A]_{s₁+k, s₁+q} = [C_A]_{s₂+k, s₂+q}` for
`0 < k ≤ m`. -/
theorem kernelEntry_translate (hA : IsConnectedSkew A) (hN : span A = N) {s₁ s₂ m q : ℕ}
    (cut₁ : s₁ = 0 ∨ IsCut A (s₁ - 1)) (cut₂ : s₂ = 0 ∨ IsCut A (s₂ - 1))
    (windowS : gapS A s₁ m = gapS A s₂ m) (windowP : gapP A s₁ m = gapP A s₂ m)
    (total : (gapS A s₁ m).card = (gapP A s₁ m).card + 1)
    (weak : ∀ k, ((gapP A s₁ m).filter (· ≤ k)).card ≤ ((gapS A s₁ m).filter (· ≤ k)).card)
    (unit : vec m (uS hA) ∈ homog (gapS A s₁ m) (gapP A s₁ m))
    (end₁ : s₁ + m < N) (end₂ : s₂ + m < N) (q₁ : s₁ + q ≤ N) (q₂ : s₂ + q ≤ N)
    (k : Fin (m + 1)) (k0 : k ≠ 0) :
    kernelEntry hA hN (s₁ + k.val) (s₁ + q) = kernelEntry hA hN (s₂ + k.val) (s₂ + q) := by
  have kl := k.isLt
  set z : ℕ → ℕ → HField := fun s r =>
    if h : r < N + 1 then colSol hA hN (s + q) ⟨r, h⟩ else 0 with hz
  have zv : ∀ s r (h : r < N + 1), colSol hA hN (s + q) ⟨r, h⟩ = z s r := fun s r h => by
    simp only [hz]
    rw [dite_eq_left h]
  have zf : ∀ s, colSol hA hN (s + q) = fun i : Fin (N + 1) => z s i.val :=
    fun s => funext fun i => zv s i.val i.isLt
  have past : ∀ (f : PowerSeries HField) (j s : ℕ), (s = 0 ∨ IsCut A (s - 1)) → s ≤ N →
      (∑ r ∈ Icc 1 s, coeff (j + r) f * z s (s - r)) = 0 := by
    intro f j s cut sN
    refine sum_eq_zero fun r hr => ?_
    rw [mem_Icc] at hr
    rcases cut with s0 | cut
    · omega
    rw [← zv s _ (by omega),
      colSol_eq_zero_of_cut hA hN cut (by omega) _ (show s - r ≤ s - 1 by omega), mul_zero]
  set w : ℕ → Fin (m + 1) → HField := fun s t => z s (s + t.val) with hw
  have supp : ∀ s, s + m < N → ∀ x, x ∉ gapS A s m → w s x = 0 := by
    intro s h x hx
    have := x.isLt
    simp only [hw]
    rw [← zv s _ (by omega)]
    exact colSol_support hA hN _ _ fun c => hx (mem_filter.2 ⟨mem_univ _, c⟩)
  have load : ∀ s, (s = 0 ∨ IsCut A (s - 1)) → s + m < N → ∀ t ∈ gapP A s m,
      (heatSquare m *ᵥ w s) t = coeff t.val ((rightUnit hA)⁻¹ * PowerSeries.X ^ q) := by
    intro s cut h t ht
    have tl := t.isLt
    have test := colSol_test hA hN (s + q) ⟨s + t.val, by omega⟩ (mem_filter.1 ht).2
      (show s + t.val ≠ N by omega)
    rw [zf s, toep_split _ _ (show s + m ≤ N by omega) t, ← heatSquare_eq_toep,
      past _ _ s cut (by omega), zero_add] at test
    refine test.trans ?_
    change coeff (s + t.val) ((rightUnit hA)⁻¹ * PowerSeries.X ^ (s + q)) = _
    rw [add_comm s q, pow_add, ← mul_assoc, add_comm s, PowerSeries.coeff_mul_X_pow]
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have key := History.incoming_of_same_load total weak (uS hA) u0 unit (w s₁) (w s₂)
    (supp s₁ end₁) (windowS ▸ supp s₂ end₂)
    (fun t ht => by rw [load s₁ cut₁ end₁ t ht, load s₂ cut₂ end₂ t (windowP ▸ ht)]) k k0
  rw [kernelEntry_eq hA hN (by omega) q₁, kernelEntry_eq hA hN (by omega) q₂, zf s₁, zf s₂,
    neg_inj, toep_split _ _ (show s₁ + m ≤ N by omega) k,
    toep_split _ _ (show s₂ + m ≤ N by omega) k, past _ _ s₁ cut₁ (by omega),
    past _ _ s₂ cut₂ (by omega), key]

/-- `[C_{A*}]_{i j} = [C_A]_{N-j, N-i}`. -/
theorem kernelEntry_rotate (hA : IsConnectedSkew A) (hN : span A = N)
    (hN' : span (rotate A) = N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    kernelEntry (isConnectedSkew_rotate hA) hN' i j = kernelEntry hA hN (N - j) (N - i) := by
  rw [kernelEntry, kernelEntry, cM_rotate hA hN hN', show N - (N - i) = i by omega,
    ent_of_lt _ (show i < N + 1 by omega) (show N - j < N + 1 by omega),
    ent_of_lt _ (show N - j < N + 1 by omega) (show i < N + 1 by omega), transpose_apply]

/-- **`eq:true-turned-ends`, the turned line**: `[C_B]_{s-w, s-l} = [C_{B*}]_{R+l, R+w}`.  `B*`
is the turned heading; its origins `N - s - R` and `0` carry equal windows. -/
theorem turned_end (hA : IsConnectedSkew A) (hN : span A = N) (hN' : span (rotate A) = N)
    {s R l w m : ℕ} (fit : s + R ≤ N) (ws : w ≤ s) (ls : l ≤ s)
    (cut : N - s - R = 0 ∨ IsCut (rotate A) (N - s - R - 1))
    (windowS : gapS (rotate A) (N - s - R) m = gapS (rotate A) 0 m)
    (windowP : gapP (rotate A) (N - s - R) m = gapP (rotate A) 0 m)
    (total : (gapS (rotate A) 0 m).card = (gapP (rotate A) 0 m).card + 1)
    (weak : ∀ k, ((gapP (rotate A) 0 m).filter (· ≤ k)).card
      ≤ ((gapS (rotate A) 0 m).filter (· ≤ k)).card)
    (end₁ : N - s - R + m < N) (q₁ : N - s - R + (R + w) ≤ N) (k : Fin (m + 1)) (k0 : k ≠ 0)
    (kl : k.val = R + l) :
    kernelEntry hA hN (s - w) (s - l)
      = kernelEntry (isConnectedSkew_rotate hA) hN' (R + l) (R + w) := by
  have unit := initial_mem_homog (isConnectedSkew_rotate hA) (s := 0) (m := m)
    (by rw [hN']; omega) rfl rfl
  have t := kernelEntry_translate (isConnectedSkew_rotate hA) hN' (s₁ := N - s - R) (s₂ := 0)
    (q := R + w) cut (Or.inl rfl) windowS windowP (by rw [windowS, windowP]; exact total)
    (by rw [windowS, windowP]; exact weak) (by rw [windowS, windowP]; exact unit) end₁
    (by omega) q₁ (by omega) k k0
  rw [zero_add, zero_add, kl] at t
  rw [← t, kernelEntry_rotate hA hN hN' (by omega) q₁,
    show N - (N - s - R + (R + w)) = s - w by omega,
    show N - (N - s - R + (R + l)) = s - l by omega]

/-- **The first line of `eq:opposite-node` and of `eq:true-turned-ends`.**  A list `P` which is
skew about `r = c - e` and `D`-periodic, at a row `R ≡ c (mod D)`:
`P_u(-v) = -P_u(R - e - b₀ + σ)` for `u = b₀ + v` and every multiple `σ` of `D`. -/
theorem list_node {K : Type*} [AddCommGroup K] {b : ℕ} (P : ZMod b → K) {c e R D b₀ v : ℕ}
    {σ : ℤ} (skew : ∀ s, P (((c : ℤ) - e : ℤ) - ((b₀ + v : ℕ) : ZMod b) - s) = -P s)
    (period : ∀ (s : ZMod b) (z : ℤ), (D : ℤ) ∣ z → P (s + (z : ZMod b)) = P s)
    (row : (D : ℤ) ∣ (c : ℤ) - R) (shift : (D : ℤ) ∣ σ) :
    P (-(v : ZMod b)) = -P (((R : ℤ) - e - b₀ + σ : ℤ) : ZMod b) := by
  rw [← skew (((R : ℤ) - e - b₀ + σ : ℤ) : ZMod b),
    ← period (((c : ℤ) - e : ℤ) - ((b₀ + v : ℕ) : ZMod b)
      - (((R : ℤ) - e - b₀ + σ : ℤ) : ZMod b)) (σ - ((c : ℤ) - R)) (dvd_sub shift row)]
  congr 1
  push_cast
  ring

end SkewExistenceAyb.ForceInputs
