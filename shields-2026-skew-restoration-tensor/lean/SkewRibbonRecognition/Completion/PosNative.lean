-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosNative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosNative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosNative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyHook
import SkewRibbonRecognition.Completion.PosChart

/-!
# The two solutions of the native system of a positive finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the native rows are the labels `ρ = b + j r`, `b ∈ B₀`, `ρ ≤ M r + v`, and the
native columns the labels `κ = c + l r`, `c ∈ C₀`, `κ ≤ M r + v` (the alternating marked and
private blocks of `nativeBlock`).  With the chart `g` of `H P = Q`, `P = z^t - ∑ g_{c,l} z^{c+lr}`,
`s + t = v`, and the reflection `(ρ mod r) ∈ B₀ ↔ ((v - ρ) mod r) ∈ C₀`, the native system is
solved by

* `u(κ) = g_{c, l - y}` (`κ = c + l r`, `l ≥ y`, else `0`) for the column `(h_{ρ - r y - t})`
  (`pos_native_right`), and
* `ℓ(ρ) = g_{κ'}`, `κ' = r x + v - ρ`, for the row `(h_{r x + s - κ})` (`pos_native_left`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section posNative

variable {F : Type} [Field F] [Algebra ℚ F]

theorem int_decode {r : ℕ} {d : ℕ} (hd : d < r) (l : ℕ) :
    (((d : ℤ) + l * r) % r).toNat = d ∧ (((d : ℤ) + l * r) / r).toNat = l := by
  have hr : (0 : ℤ) < r := by omega
  have h1 : ((d : ℤ) + l * r) % r = d := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hd)]
  have h2 : ((d : ℤ) + l * r) / r = l := by
    rw [Int.add_mul_ediv_right _ _ hr.ne', Int.ediv_eq_zero_of_lt (by positivity)
      (by exact_mod_cast hd)]
    simp
  rw [h1, h2]; simp

theorem toNat_ediv_nat (X : ℤ) (r : ℕ) (hX : 0 ≤ X) : X.toNat / r = (X / r).toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hX
  rw [Int.toNat_natCast]
  have : ((n : ℤ) / (r : ℤ)) = ((n / r : ℕ) : ℤ) := (Int.natCast_div n r).symm
  rw [this, Int.toNat_natCast]

/-- A set of labels `{e : 0 ≤ e ≤ X, (e mod r) ∈ D}` sums as a lattice sum. -/
theorem sum_lattice {M' : Type*} [AddCommMonoid M'] {r : ℕ} (hr : 0 < r) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d < r) {S : Finset ℤ} {X : ℤ}
    (hS : ∀ e, e ∈ S ↔ 0 ≤ e ∧ e ≤ X ∧ (e % r).toNat ∈ D) (f : ℤ → M') :
    ∑ e ∈ S, f e = ∑ d ∈ D, ∑ l ∈ range (X.toNat / r + 1),
      if (d : ℤ) + l * r ≤ X then f ((d : ℤ) + l * r) else 0 := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun e => ((e / r).toNat, (e % r).toNat))
    (fun p => ((p.2 : ℤ) + p.1 * r)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨h0, h1, h2⟩ := (hS e).1 he
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hdiv : e / r ≤ X / r := Int.ediv_le_ediv hr' h1
    have e1 : (e / r).toNat < X.toNat / r + 1 := by
      have : X.toNat / r = (X / r).toNat := toNat_ediv_nat X r (by omega)
      have hq : 0 ≤ e / r := Int.ediv_nonneg h0 hr'.le
      omega
    refine ⟨⟨e1, h2⟩, ?_⟩
    have hm : 0 ≤ e % r := Int.emod_nonneg _ hr'.ne'
    have hq : 0 ≤ e / r := Int.ediv_nonneg h0 hr'.le
    have : ((e % r).toNat : ℤ) + ((e / r).toNat : ℤ) * r = e := by
      rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hq]
      have := Int.emod_add_mul_ediv e r
      linarith
    rw [this]; exact h1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hl, hd⟩, hle⟩ := hp
    have hdr := hD _ hd
    obtain ⟨d1, d2⟩ := int_decode hdr p.1
    rw [hS]
    refine ⟨by positivity, hle, ?_⟩
    rw [d1]; exact hd
  · intro e he
    obtain ⟨h0, h1, h2⟩ := (hS e).1 he
    have hm : 0 ≤ e % r := Int.emod_nonneg _ hr'.ne'
    have hq : 0 ≤ e / r := Int.ediv_nonneg h0 hr'.le
    have := Int.emod_add_mul_ediv e r
    show ((((e % r).toNat : ℕ) : ℤ) + (((e / r).toNat : ℕ) : ℤ) * r) = e
    rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hq]
    linarith
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hl, hd⟩, hle⟩ := hp
    obtain ⟨d1, d2⟩ := int_decode (hD _ hd) p.1
    ext
    · exact d2
    · exact d1
  · intro e he
    obtain ⟨h0, h1, h2⟩ := (hS e).1 he
    have hm : 0 ≤ e % r := Int.emod_nonneg _ hr'.ne'
    have hq : 0 ≤ e / r := Int.ediv_nonneg h0 hr'.le
    have := Int.emod_add_mul_ediv e r
    congr 1
    rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hq]
    linarith

variable {F : Type} [Field F] [Algebra ℚ F]

/-- The chart row `[z^n] H P = H_{n-t} - ∑ g_{c,l} H_{n-c-lr}` of `P = z^t - ∑ g_{c,l} z^{c+lr}`
(`l < K`), for `n ∈ ℤ`. -/
def posZ (r t : ℕ) (C : Finset ℕ) (h : ℕ → F) (g : ℕ → ℕ → F) (K : ℕ) (n : ℤ) : F :=
  Hl h (n - t) - ∑ c ∈ C, ∑ l ∈ range K, g c l * Hl h (n - c - l * r)

/-- The column solution `u(κ) = g_{c, l - y}` (`κ = c + l r`, `l ≥ y`, else `0`). -/
def posGy (r : ℕ) (g : ℕ → ℕ → F) (y : ℕ) (κ : ℤ) : F :=
  if y ≤ (κ / r).toNat then g (κ % r).toNat ((κ / r).toNat - y) else 0

theorem Hl_neg (h : ℕ → F) {n : ℤ} (hn : n < 0) : Hl h n = 0 := by
  simp [Hl, hn]

theorem posZ_neg {r t : ℕ} {C : Finset ℕ} {h : ℕ → F} {g : ℕ → ℕ → F} {K : ℕ} {n : ℤ}
    (hn : n < 0) : posZ r t C h g K n = 0 := by
  unfold posZ
  rw [Hl_neg h (by omega), Finset.sum_eq_zero, sub_zero]
  intro c _
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Hl_neg h (by have : (0 : ℤ) ≤ c := by positivity
                   have : (0 : ℤ) ≤ (l : ℤ) * r := by positivity
                   omega), mul_zero]

theorem emod_sub_mul (ρ : ℤ) (r y : ℕ) : (ρ - (r : ℤ) * y) % r = ρ % r := by
  have := Int.add_mul_emod_self_left ρ (r : ℤ) (-(y : ℤ))
  rw [show ρ - (r : ℤ) * y = ρ + r * (-(y : ℤ)) by ring]
  exact this

/-- **The right solution of the native system.**  `u = g(·, · - y)` solves `N u = (h_{ρ - r y - t})`
on the native rows. -/
theorem pos_native_right {r : ℕ} (hr : 0 < r) {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) {Xn : ℕ}
    {Cl : Finset ℤ} (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ Xn ∧ (e % r).toNat ∈ C0) {h : ℕ → F}
    {g : ℕ → ℕ → F} {t : ℕ}
    (hrow : ∀ n : ℤ, 0 ≤ n → n ≤ Xn → (n % r).toNat ∈ B0 → posZ r t C0 h g (Xn + 1) n = 0)
    {y : ℕ} (hy : y ≤ Xn) {ρ : ℤ} (hρ0 : 0 ≤ ρ) (hρX : ρ ≤ Xn) (hρB : (ρ % r).toNat ∈ B0) :
    ∑ κ ∈ Cl, Hl h (ρ - κ) * posGy r g y κ = Hl h (ρ - r * y - t) := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  rw [sum_lattice hr hC hCl]
  simp only [Int.toNat_natCast]
  have h1 : ∀ c ∈ C0, ∑ l ∈ range (Xn / r + 1), (if (c : ℤ) + l * r ≤ Xn then
      Hl h (ρ - ((c : ℤ) + l * r)) * posGy r g y ((c : ℤ) + l * r) else 0) =
      ∑ l ∈ range (Xn + 1), (if y ≤ l then g c (l - y) else 0) * Hl h (ρ - ((c : ℤ) + l * r)) := by
    intro c hc
    have hcr := hC c hc
    have hle : Xn / r + 1 ≤ Xn + 1 := by
      have := Nat.div_le_self Xn r; omega
    have hvan := sum_range_eq_of_vanish (n := Xn + 1) (d := Xn / r + 1)
      (fun l => if (c : ℤ) + l * r ≤ Xn then
        Hl h (ρ - ((c : ℤ) + l * r)) * posGy r g y ((c : ℤ) + l * r) else 0) hle (by
        intro l hl
        have : Xn < r * (Xn / r + 1) := Nat.lt_mul_div_succ Xn hr
        have h2 : r * (Xn / r + 1) ≤ r * l := Nat.mul_le_mul_left r hl
        rw [if_neg]
        have : (Xn : ℤ) < (l : ℤ) * r := by
          have : Xn < l * r := by nlinarith
          exact_mod_cast this
        have : (0 : ℤ) ≤ c := by positivity
        omega)
    rw [← hvan]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hcut : (c : ℤ) + l * r ≤ Xn
    · rw [if_pos hcut]
      obtain ⟨d1, d2⟩ := int_decode hcr l
      simp only [posGy, d1, d2]
      ring
    · rw [if_neg hcut]
      have : ρ - ((c : ℤ) + l * r) < 0 := by omega
      rw [Hl_neg h this]
      by_cases hl : y ≤ l <;> simp [hl]
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ c ∈ C0, ∑ l ∈ range (Xn + 1), (if y ≤ l then g c (l - y) else 0) *
      Hl h (ρ - ((c : ℤ) + l * r)) = ∑ l ∈ range (Xn + 1), g c l * Hl h ((ρ - r * y) - c - l * r) := by
    intro c _
    rw [right_reindex (by omega : y ≤ Xn + 1) (fun l' => g c l')
      (fun l => Hl h (ρ - ((c : ℤ) + l * r)))]
    have hle : Xn + 1 - y ≤ Xn + 1 := by omega
    rw [← sum_range_eq_of_vanish (n := Xn + 1) (d := Xn + 1 - y)
      (fun l' => g c l' * Hl h (ρ - ((c : ℤ) + ((y + l' : ℕ) : ℤ) * r))) hle (by
        intro l hl
        have : (0 : ℤ) ≤ c := by positivity
        have h3 : ((Xn : ℤ) + 1 - y) ≤ l := by
          have : Xn + 1 - y ≤ l := hl
          omega
        have h4 : ((Xn : ℤ) + 1 - y) * r ≤ l * r := by nlinarith
        have h5 : (Xn : ℤ) < (Xn + 1 - y) * r + y * r := by
          have : (1 : ℤ) ≤ r := hr'
          nlinarith [(by positivity : (0 : ℤ) ≤ Xn)]
        rw [Hl_neg h (by push_cast; nlinarith), mul_zero])]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 2
    push_cast; ring
  rw [Finset.sum_congr rfl h2]
  have h3 : posZ r t C0 h g (Xn + 1) (ρ - r * y) = 0 := by
    by_cases hn : 0 ≤ ρ - r * y
    · exact hrow _ hn (by nlinarith [(by positivity : (0 : ℤ) ≤ r * y)])
        (by rw [emod_sub_mul]; exact hρB)
    · exact posZ_neg (by omega)
  unfold posZ at h3
  have := sub_eq_zero.1 h3
  rw [← this]

theorem toNat_emod_eq {r : ℕ} {a : ℤ} {c : ℕ} (hc : c < r) (k : ℤ) (h : a = c + r * k) :
    (a % r).toNat = c := by
  have : a % r = c := by
    rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hc)]
  rw [this]; simp

/-- The row solution `ℓ(ρ) = g_{κ'}`, `κ' = r x + v - ρ`. -/
def posGc (r : ℕ) (g : ℕ → ℕ → F) (κ : ℤ) : F :=
  if 0 ≤ κ then g (κ % r).toNat (κ / r).toNat else 0

/-- **The left solution of the native system.**  `ℓ(ρ) = g_{r x + v - ρ}` solves
`ℓ N = (h_{r x + s - κ})` on the native columns, `s + t = v`, using the reflection
`B₀ ↔ v - C₀ (mod r)`. -/
theorem pos_native_left {r : ℕ} (hr : 0 < r) {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r)
    (hB : ∀ b ∈ B0, b < r) {v s t : ℕ} (hst : s + t = v)
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v) {Xn : ℕ} {R : Finset ℤ}
    (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ Xn ∧ (e % r).toNat ∈ B0) {h : ℕ → F} {g : ℕ → ℕ → F}
    (hrow : ∀ n : ℤ, 0 ≤ n → n ≤ Xn → (n % r).toNat ∈ B0 → posZ r t C0 h g (Xn + 1) n = 0)
    {x : ℕ} (hx : r * x + v ≤ Xn) {κ : ℤ} (hκ0 : 0 ≤ κ) (hκC : (κ % r).toNat ∈ C0) :
    ∑ ρ ∈ R, posGc r g (r * x + v - ρ) * Hl h (ρ - κ) = Hl h (r * x + s - κ) := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hxX : ((r : ℤ) * x + v) ≤ Xn := by exact_mod_cast hx
  -- reflection on residues
  have M1 : ∀ ρ : ℤ, 0 ≤ ρ → (ρ % r).toNat ∈ B0 → (((r : ℤ) * x + v - ρ) % r).toNat ∈ C0 := by
    intro ρ hρ hρB
    obtain ⟨c, hc, m, hm⟩ := hBC _ hρB
    have hb : ((ρ % r).toNat : ℤ) = ρ % r := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hq := Int.emod_add_mul_ediv ρ r
    have := toNat_emod_eq (r := r) (a := (r : ℤ) * x + v - ρ) (c := c) (hC c hc)
      (x - m - ρ / r) (by
        have e1 : (ρ % r : ℤ) = ((ρ % r).toNat : ℤ) := hb.symm
        nlinarith)
    rw [this]; exact hc
  have M2 : ∀ κ' : ℤ, ((κ' % r).toNat ∈ C0) → ((((r : ℤ) * x + v - κ') % r).toNat ∈ B0) := by
    intro κ' hκ'
    obtain ⟨b, hb, m, hm⟩ := hCB _ hκ'
    have hc : ((κ' % r).toNat : ℤ) = κ' % r := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hq := Int.emod_add_mul_ediv κ' r
    exact (toNat_emod_eq (r := r) (a := (r : ℤ) * x + v - κ') (c := b) (hB b hb)
      (x - m - κ' / r) (by nlinarith)) ▸ hb
  -- reindex the rows by κ' = r x + v - ρ
  set S' : Finset ℤ := (Finset.Icc (0 : ℤ) ((r : ℤ) * x + v)).filter (fun e => (e % r).toNat ∈ C0)
    with hS'
  have hS'mem : ∀ e, e ∈ S' ↔ 0 ≤ e ∧ e ≤ (((r * x + v : ℕ) : ℤ)) ∧ (e % r).toNat ∈ C0 := by
    intro e
    simp only [hS', Finset.mem_filter, Finset.mem_Icc]
    push_cast
    tauto
  have hfil : ∑ ρ ∈ R, posGc r g (r * x + v - ρ) * Hl h (ρ - κ) =
      ∑ ρ ∈ R.filter (fun ρ => ρ ≤ (r : ℤ) * x + v),
        posGc r g (r * x + v - ρ) * Hl h (ρ - κ) := by
    symm
    refine Finset.sum_filter_of_ne fun ρ _ hne => ?_
    by_contra hcon
    apply hne
    have : ¬ (0 ≤ (r : ℤ) * x + v - ρ) := by omega
    rw [posGc, if_neg this, zero_mul]
  rw [hfil]
  have hbij : ∑ ρ ∈ R.filter (fun ρ => ρ ≤ (r : ℤ) * x + v),
        posGc r g (r * x + v - ρ) * Hl h (ρ - κ) =
      ∑ κ' ∈ S', posGc r g κ' * Hl h ((r : ℤ) * x + v - κ' - κ) := by
    refine Finset.sum_nbij' (fun ρ => (r : ℤ) * x + v - ρ) (fun κ' => (r : ℤ) * x + v - κ')
      ?_ ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [Finset.mem_filter] at hρ
      obtain ⟨h0, -, hB'⟩ := (hR ρ).1 hρ.1
      rw [hS'mem]
      refine ⟨by omega, by push_cast; omega, M1 ρ h0 hB'⟩
    · intro κ' hκ'
      rw [hS'mem] at hκ'
      simp only [Finset.mem_filter]
      refine ⟨(hR _).2 ⟨by push_cast at hκ'; omega, by push_cast at hκ'; omega, M2 κ' hκ'.2.2⟩,
        by omega⟩
    · intro ρ _; ring
    · intro κ' _; ring
    · intro ρ _
      congr 2
      ring
  rw [hbij, sum_lattice hr hC (X := (((r * x + v : ℕ)) : ℤ)) hS'mem]
  simp only [Int.toNat_natCast]
  have hXd : (r * x + v) / r + 1 ≤ Xn + 1 := by
    have := Nat.div_le_self (r * x + v) r; omega
  have h1 : ∀ c ∈ C0, ∑ l ∈ range ((r * x + v) / r + 1),
      (if (c : ℤ) + l * r ≤ (((r * x + v : ℕ)) : ℤ) then
        posGc r g ((c : ℤ) + l * r) * Hl h ((r : ℤ) * x + v - ((c : ℤ) + l * r) - κ) else 0) =
      ∑ l ∈ range (Xn + 1), g c l * Hl h (((r : ℤ) * x + v - κ) - c - l * r) := by
    intro c hc
    have hcr := hC c hc
    have hvan := sum_range_eq_of_vanish (n := Xn + 1) (d := (r * x + v) / r + 1)
      (fun l => if (c : ℤ) + l * r ≤ (((r * x + v : ℕ)) : ℤ) then
        posGc r g ((c : ℤ) + l * r) * Hl h ((r : ℤ) * x + v - ((c : ℤ) + l * r) - κ) else 0)
      hXd (by
        intro l hl
        have : r * x + v < r * ((r * x + v) / r + 1) := Nat.lt_mul_div_succ _ hr
        have h2 : r * ((r * x + v) / r + 1) ≤ r * l := Nat.mul_le_mul_left r hl
        rw [if_neg]
        have : r * x + v < l * r := by nlinarith
        have : ((r * x + v : ℕ) : ℤ) < (l : ℤ) * r := by exact_mod_cast this
        have : (0 : ℤ) ≤ c := by positivity
        omega)
    rw [← hvan]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hcut : (c : ℤ) + l * r ≤ (((r * x + v : ℕ)) : ℤ)
    · rw [if_pos hcut]
      obtain ⟨d1, d2⟩ := int_decode hcr l
      have hp : posGc r g ((c : ℤ) + l * r) = g c l := by
        have h0 : (0 : ℤ) ≤ (c : ℤ) + l * r := by positivity
        simp only [posGc, if_pos h0, d1, d2]
      rw [hp]
      congr 2
      ring
    · rw [if_neg hcut]
      have : ((r : ℤ) * x + v - κ) - c - l * r < 0 := by push_cast at hcut; omega
      rw [Hl_neg h this, mul_zero]
  rw [Finset.sum_congr rfl h1]
  have h3 : posZ r t C0 h g (Xn + 1) ((r : ℤ) * x + v - κ) = 0 := by
    by_cases hn : 0 ≤ (r : ℤ) * x + v - κ
    · refine hrow _ hn (by omega) ?_
      obtain ⟨b, hb, m, hm⟩ := hCB _ hκC
      have hc : ((κ % r).toNat : ℤ) = κ % r := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
      have hq := Int.emod_add_mul_ediv κ r
      exact (toNat_emod_eq (r := r) (a := (r : ℤ) * x + v - κ) (c := b) (hB b hb)
        (x - m - κ / r) (by nlinarith)) ▸ hb
    · exact posZ_neg (by omega)
  unfold posZ at h3
  have h4 := sub_eq_zero.1 h3
  rw [← h4]
  congr 1
  have : ((s : ℤ)) = v - t := by omega
  rw [this]; ring

/-- **A sum over the native rows weighted by the row solution**, as a lattice sum over the
columns of `P`: `∑_ρ ℓ(ρ) ψ(ρ) = ∑_{c,l} [c + l r ≤ r x + v] g_{c,l} ψ(r x + v - c - l r)`. -/
theorem pos_row_sum {r : ℕ} (hr : 0 < r) {B0 C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r)
    (hB : ∀ b ∈ B0, b < r) {v : ℕ}
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v) {Xn : ℕ} {R : Finset ℤ}
    (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ Xn ∧ (e % r).toNat ∈ B0) {g : ℕ → ℕ → F}
    {x : ℕ} (hx : r * x + v ≤ Xn) {K : ℕ} (hK : (r * x + v) / r + 1 ≤ K) (ψ : ℤ → F) :
    ∑ ρ ∈ R, posGc r g (r * x + v - ρ) * ψ ρ =
      ∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * x + v then
        g c l * ψ ((r : ℤ) * x + v - ((c : ℤ) + l * r)) else 0 := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hxX : ((r : ℤ) * x + v) ≤ Xn := by exact_mod_cast hx
  have M1 : ∀ ρ : ℤ, 0 ≤ ρ → (ρ % r).toNat ∈ B0 → (((r : ℤ) * x + v - ρ) % r).toNat ∈ C0 := by
    intro ρ hρ hρB
    obtain ⟨c, hc, m, hm⟩ := hBC _ hρB
    have hb : ((ρ % r).toNat : ℤ) = ρ % r := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hq := Int.emod_add_mul_ediv ρ r
    have := toNat_emod_eq (r := r) (a := (r : ℤ) * x + v - ρ) (c := c) (hC c hc)
      (x - m - ρ / r) (by
        have e1 : (ρ % r : ℤ) = ((ρ % r).toNat : ℤ) := hb.symm
        nlinarith)
    rw [this]; exact hc
  have M2 : ∀ κ' : ℤ, ((κ' % r).toNat ∈ C0) → ((((r : ℤ) * x + v - κ') % r).toNat ∈ B0) := by
    intro κ' hκ'
    obtain ⟨b, hb, m, hm⟩ := hCB _ hκ'
    have hc : ((κ' % r).toNat : ℤ) = κ' % r := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hq := Int.emod_add_mul_ediv κ' r
    exact (toNat_emod_eq (r := r) (a := (r : ℤ) * x + v - κ') (c := b) (hB b hb)
      (x - m - κ' / r) (by nlinarith)) ▸ hb
  set S' : Finset ℤ := (Finset.Icc (0 : ℤ) ((r : ℤ) * x + v)).filter (fun e => (e % r).toNat ∈ C0)
    with hS'
  have hS'mem : ∀ e, e ∈ S' ↔ 0 ≤ e ∧ e ≤ (((r * x + v : ℕ) : ℤ)) ∧ (e % r).toNat ∈ C0 := by
    intro e
    simp only [hS', Finset.mem_filter, Finset.mem_Icc]
    push_cast
    tauto
  have hfil : ∑ ρ ∈ R, posGc r g (r * x + v - ρ) * ψ ρ =
      ∑ ρ ∈ R.filter (fun ρ => ρ ≤ (r : ℤ) * x + v), posGc r g (r * x + v - ρ) * ψ ρ := by
    symm
    refine Finset.sum_filter_of_ne fun ρ _ hne => ?_
    by_contra hcon
    apply hne
    have : ¬ (0 ≤ (r : ℤ) * x + v - ρ) := by omega
    rw [posGc, if_neg this, zero_mul]
  rw [hfil]
  have hbij : ∑ ρ ∈ R.filter (fun ρ => ρ ≤ (r : ℤ) * x + v), posGc r g (r * x + v - ρ) * ψ ρ =
      ∑ κ' ∈ S', posGc r g κ' * ψ ((r : ℤ) * x + v - κ') := by
    refine Finset.sum_nbij' (fun ρ => (r : ℤ) * x + v - ρ) (fun κ' => (r : ℤ) * x + v - κ')
      ?_ ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [Finset.mem_filter] at hρ
      obtain ⟨h0, -, hB'⟩ := (hR ρ).1 hρ.1
      rw [hS'mem]
      refine ⟨by omega, by push_cast; omega, M1 ρ h0 hB'⟩
    · intro κ' hκ'
      rw [hS'mem] at hκ'
      simp only [Finset.mem_filter]
      refine ⟨(hR _).2 ⟨by push_cast at hκ'; omega, by push_cast at hκ'; omega, M2 κ' hκ'.2.2⟩,
        by omega⟩
    · intro ρ _; ring
    · intro κ' _; ring
    · intro ρ _
      congr 2
      ring
  rw [hbij, sum_lattice hr hC (X := (((r * x + v : ℕ)) : ℤ)) hS'mem]
  simp only [Int.toNat_natCast]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcr := hC c hc
  have hvan := sum_range_eq_of_vanish (n := K) (d := (r * x + v) / r + 1)
    (fun l => if (c : ℤ) + l * r ≤ (r : ℤ) * x + v then
        g c l * ψ ((r : ℤ) * x + v - ((c : ℤ) + l * r)) else 0) hK (by
      intro l hl
      have : r * x + v < r * ((r * x + v) / r + 1) := Nat.lt_mul_div_succ _ hr
      have h2 : r * ((r * x + v) / r + 1) ≤ r * l := Nat.mul_le_mul_left r hl
      rw [if_neg]
      have : r * x + v < l * r := by nlinarith
      have : ((r * x + v : ℕ) : ℤ) < (l : ℤ) * r := by exact_mod_cast this
      have : (0 : ℤ) ≤ c := by positivity
      push_cast at this
      omega)
  rw [hvan]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hcut : (c : ℤ) + l * r ≤ (r : ℤ) * x + v
  · rw [if_pos (by push_cast; exact hcut), if_pos hcut]
    obtain ⟨d1, d2⟩ := int_decode hcr l
    have hp : posGc r g ((c : ℤ) + l * r) = g c l := by
      have h0 : (0 : ℤ) ≤ (c : ℤ) + l * r := by positivity
      simp only [posGc, if_pos h0, d1, d2]
    rw [hp]
  · rw [if_neg (by push_cast; exact hcut), if_neg hcut]

/-- **A sum over the native columns weighted by the column solution**, as a lattice sum over the
rows of `P`: `∑_κ ψ(κ) u(κ) = ∑_{c,l} [c + l r ≤ r (M - y) + v] g_{c,l} ψ(c + (y + l) r)`. -/
theorem pos_col_sum {r : ℕ} (hr : 0 < r) {C0 : Finset ℕ} (hC : ∀ c ∈ C0, c < r) {v M : ℕ}
    (hv : v < r) {Cl : Finset ℤ}
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    {g : ℕ → ℕ → F} {y : ℕ} (hy : y ≤ M) {K : ℕ} (hK : M - y + 1 ≤ K) (ψ : ℤ → F) :
    ∑ κ ∈ Cl, ψ κ * posGy r g y κ =
      ∑ c ∈ C0, ∑ l ∈ range K, if (c : ℤ) + l * r ≤ (r : ℤ) * ((M : ℤ) - y) + v then
        g c l * ψ ((c : ℤ) + ((y + l : ℕ) : ℤ) * r) else 0 := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  rw [sum_lattice hr hC hCl]
  simp only [Int.toNat_natCast]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcr := hC c hc
  set Xn := r * M + v with hXn
  have hXM : M ≤ Xn := by nlinarith
  have e1 : ∑ l ∈ range (Xn / r + 1), (if (c : ℤ) + l * r ≤ ((Xn : ℕ) : ℤ) then
        ψ ((c : ℤ) + l * r) * posGy r g y ((c : ℤ) + l * r) else 0) =
      ∑ l ∈ range (Xn + 1), (if y ≤ l then g c (l - y) else 0) *
        (if (c : ℤ) + l * r ≤ ((Xn : ℕ) : ℤ) then ψ ((c : ℤ) + l * r) else 0) := by
    have hle : Xn / r + 1 ≤ Xn + 1 := by
      have := Nat.div_le_self Xn r; omega
    have hvan := sum_range_eq_of_vanish (n := Xn + 1) (d := Xn / r + 1)
      (fun l => if (c : ℤ) + l * r ≤ ((Xn : ℕ) : ℤ) then
        ψ ((c : ℤ) + l * r) * posGy r g y ((c : ℤ) + l * r) else 0) hle (by
        intro l hl
        have : Xn < r * (Xn / r + 1) := Nat.lt_mul_div_succ Xn hr
        have h2 : r * (Xn / r + 1) ≤ r * l := Nat.mul_le_mul_left r hl
        rw [if_neg]
        have : Xn < l * r := by nlinarith
        have : ((Xn : ℕ) : ℤ) < (l : ℤ) * r := by exact_mod_cast this
        have : (0 : ℤ) ≤ c := by positivity
        omega)
    rw [← hvan]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hcut : (c : ℤ) + l * r ≤ ((Xn : ℕ) : ℤ)
    · rw [if_pos hcut, if_pos hcut]
      obtain ⟨d1, d2⟩ := int_decode hcr l
      simp only [posGy, d1, d2]
      ring
    · rw [if_neg hcut, if_neg hcut]
      simp
  rw [e1, right_reindex (by omega : y ≤ Xn + 1) (fun l' => g c l')
    (fun l => if (c : ℤ) + l * r ≤ ((Xn : ℕ) : ℤ) then ψ ((c : ℤ) + l * r) else 0)]
  have e2 : ∀ l' : ℕ, g c l' * (if (c : ℤ) + ((y + l' : ℕ) : ℤ) * r ≤ ((Xn : ℕ) : ℤ) then
        ψ ((c : ℤ) + ((y + l' : ℕ) : ℤ) * r) else 0) =
      if (c : ℤ) + l' * r ≤ (r : ℤ) * ((M : ℤ) - y) + v then
        g c l' * ψ ((c : ℤ) + ((y + l' : ℕ) : ℤ) * r) else 0 := by
    intro l'
    have hiff : (c : ℤ) + ((y + l' : ℕ) : ℤ) * r ≤ ((Xn : ℕ) : ℤ) ↔
        (c : ℤ) + l' * r ≤ (r : ℤ) * ((M : ℤ) - y) + v := by
      rw [hXn]; push_cast; constructor <;> intro h <;> nlinarith
    by_cases hc' : (c : ℤ) + l' * r ≤ (r : ℤ) * ((M : ℤ) - y) + v
    · rw [if_pos (hiff.2 hc'), if_pos hc']
    · rw [if_neg (fun h => hc' (hiff.1 h)), if_neg hc']; simp
  simp only [e2]
  have hvanish : ∀ l' : ℕ, M - y + 1 ≤ l' →
      (if (c : ℤ) + l' * r ≤ (r : ℤ) * ((M : ℤ) - y) + v then
        g c l' * ψ ((c : ℤ) + ((y + l' : ℕ) : ℤ) * r) else 0) = 0 := by
    intro l' hl'
    rw [if_neg]
    have : ((M : ℤ) - y + 1) ≤ l' := by omega
    have : ((M : ℤ) - y + 1) * r ≤ l' * r := by nlinarith
    have : (0 : ℤ) ≤ c := by positivity
    have : (v : ℤ) < r := by exact_mod_cast hv
    nlinarith
  exact (sum_range_eq_of_vanish _ (by omega : M - y + 1 ≤ Xn + 1 - y) hvanish).trans
    (sum_range_eq_of_vanish _ hK hvanish).symm

end posNative

end SkewRibbonRecognition
