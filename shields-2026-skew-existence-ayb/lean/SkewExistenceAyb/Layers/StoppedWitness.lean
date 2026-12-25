/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.StoppedUnion

/-!
# Instances of the hypotheses of `lem:stopped-power`

Small connected words satisfying every hypothesis of `stopped_power` and of `stopped_rows` at
`s = 1`.  The two words compared need not be coequal: the theorems do not assume it.
-/

namespace SkewExistenceAyb.Layers.StoppedWitness

open SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff X)

/-- The vertical domino. -/
def col2 : Diagram := {(0, 0), (1, 0)}

/-- The vertical tromino. -/
def col3 : Diagram := {(0, 0), (1, 0), (2, 0)}

/-- The horizontal domino. -/
def row2 : Diagram := {(0, 0), (0, 1)}

/-- The horizontal tromino. -/
def row3 : Diagram := {(0, 0), (0, 1), (0, 2)}

/-- The tromino with two cells in its second row. -/
def hook : Diagram := {(0, 1), (1, 0), (1, 1)}

private theorem connected_of_key (D : Diagram) (r : ℤ × ℤ) (hr : r ∈ D) (key : ℤ × ℤ → ℕ)
    (step : ∀ x ∈ D, x ≠ r → ∃ y ∈ D, CellAdj x y ∧ key y < key x) : IsEdgeConnected D := by
  set R := fun a b : ℤ × ℤ => a ∈ D ∧ b ∈ D ∧ CellAdj a b with hR
  have sym : ∀ a b, R a b → R b a := fun a b h => ⟨h.2.1, h.1, by
    have := h.2.2
    unfold CellAdj at this ⊢
    rwa [abs_sub_comm a.1, abs_sub_comm a.2] at this⟩
  have up : ∀ n x, x ∈ D → key x = n →
      Relation.ReflTransGen R x r ∧ Relation.ReflTransGen R r x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x hx hn
    by_cases h : x = r
    · subst h; exact ⟨.refl, .refl⟩
    obtain ⟨y, hy, adj, lt⟩ := step x hx h
    obtain ⟨h1, h2⟩ := ih (key y) (hn ▸ lt) y hy rfl
    have xy : R x y := ⟨hx, hy, adj⟩
    exact ⟨h1.head xy, h2.tail (sym _ _ xy)⟩
  exact ⟨⟨r, hr⟩, fun x hx y hy => (up _ x hx rfl).1.trans (up _ y hy rfl).2⟩

private def key (x : ℤ × ℤ) : ℕ := (10 * x.1 - x.2 + 10).toNat

theorem conn_col2 : IsConnectedSkew col2 :=
  ⟨by decide, connected_of_key col2 (0, 0) (by decide) key (by decide)⟩

theorem conn_col3 : IsConnectedSkew col3 :=
  ⟨by decide, connected_of_key col3 (0, 0) (by decide) key (by decide)⟩

theorem conn_row2 : IsConnectedSkew row2 :=
  ⟨by decide, connected_of_key row2 (0, 1) (by decide) key (by decide)⟩

theorem conn_row3 : IsConnectedSkew row3 :=
  ⟨by decide, connected_of_key row3 (0, 2) (by decide) key (by decide)⟩

theorem conn_hook : IsConnectedSkew hook :=
  ⟨by decide, connected_of_key hook (0, 1) (by decide) key (by decide)⟩

/-- A list with three leading terms. -/
private noncomputable def three (p q : HField) (k : ℕ) : HField :=
  if k = 0 then 1 else if k = 1 then p else if k = 2 then q else 0

private theorem input_of {A : Diagram} (hA : IsConnectedSkew A) (n : ℕ) (X' Y' : Finset ℕ)
    (hs : span A = n) (hX : boundaryX A = X') (hY : boundaryY A = Y') (p q : HField)
    (supp : ∀ k, k ∉ Y' → three p q k = 0)
    (test : ∀ k ∈ X', k ≠ n → heat (three p q) k = 0) : uA hA = three p q :=
  (eq_uA hA ⟨hY ▸ supp, rfl, hX ▸ hs ▸ test⟩).symm

private theorem hK0 : hK 0 = 1 := by simp [hK]

private theorem uA_col2 : uA conn_col2 = three (-hK 1) 0 := by
  refine input_of conn_col2 2 {1, 2} {0, 1} (by decide) (by decide) (by decide) _ _
    (fun k hk => ?_) (fun k hk h2 => ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [three, hk.1, hk.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [heat, Finset.sum_range_succ, three, hK0]
    · exact absurd rfl h2

private theorem uA_col3 : uA conn_col3 = three (-hK 1) (hK 1 * hK 1 - hK 2) := by
  refine input_of conn_col3 3 {1, 2, 3} {0, 1, 2} (by decide) (by decide) (by decide) _ _
    (fun k hk => ?_) (fun k hk h3 => ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [three, hk.1, hk.2.1, hk.2.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · simp [heat, Finset.sum_range_succ, three, hK0]
    · simp [heat, Finset.sum_range_succ, three, hK0]
      ring
    · exact absurd rfl h3

private theorem uA_row2 : uA conn_row2 = three 0 0 := by
  refine input_of conn_row2 2 {2} {0} (by decide) (by decide) (by decide) _ _
    (fun k hk => ?_) (fun k hk h2 => absurd (Finset.mem_singleton.1 hk) h2)
  simp [three, Finset.mem_singleton.not.1 hk]

private theorem uA_row3 : uA conn_row3 = three 0 0 := by
  refine input_of conn_row3 3 {3} {0} (by decide) (by decide) (by decide) _ _
    (fun k hk => ?_) (fun k hk h3 => absurd (Finset.mem_singleton.1 hk) h3)
  simp [three, Finset.mem_singleton.not.1 hk]

private theorem uA_hook : uA conn_hook = three 0 (-hK 2) := by
  refine input_of conn_hook 3 {2, 3} {0, 2} (by decide) (by decide) (by decide) _ _
    (fun k hk => ?_) (fun k hk h3 => ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [three, hk.1, hk.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [heat, Finset.sum_range_succ, three, hK0]
    · exact absurd rfl h3

private theorem hK_one_sq_ne : hK 1 * hK 1 - hK 2 ≠ 0 := by
  intro h
  have h2 : dh 2 (hK 1 * hK 1 - hK 2) = -1 := by
    rw [sub_eq_add_neg, dh_add, dh_neg, dh_mul, dh_hK, dh_hK]
    norm_num
  rw [h, dh_zero] at h2
  exact one_ne_zero (neg_eq_zero.1 h2.symm)

private theorem stop (F G : Diagram) (hF : ∀ k < 2, 2 + k ∈ boundaryY F → k = 0)
    (hG : ∀ k < 2, 2 + k ∈ boundaryY G → k = 0) : Stopped F G row2 2 := by
  have hs : span row2 = 2 := by decide
  have hX : boundaryX row2 = {2} := by decide
  have hY : boundaryY row2 = {0} := by decide
  refine ⟨fun k hk h => ?_, fun k hk h => ?_⟩
  · rw [hX, Finset.mem_singleton] at hk
    exact absurd (hk.trans hs.symm) h
  · rw [hs] at hk
    rw [hY, Finset.mem_singleton]
    exact h.elim (hF k hk) (hG k hk)

/-- `stopped_power` at `D = a = 2`, `w = 0`, `s = 1`, with `B = 1`: every hypothesis holds. -/
example : ∃ T : PowerSeries HField, coeff 0 T = 1 ∧
    (∀ k < 2, uA conn_col2 k = uA conn_col3 k) ∧
    (∀ k < 2, coeff k (qS conn_col3 2) = 0) ∧
    (∀ k < 2, coeff k (qS conn_col2 2 - qS conn_col3 2) = 0) ∧
    (∀ i ≤ 1, coeff (2 + i) (qS conn_col2 2 - qS conn_col3 2) = 1 * coeff i T) ∧
    Stopped col3 col2 row2 2 ∧ 1 < span row2 ∧ span row2 ≤ 2 + 0 := by
  set Δ := qS conn_col2 2 - qS conn_col3 2 with hΔ
  have dh1 : dh 2 (hK 1) = 0 := by rw [dh_hK]; norm_num
  have d2 : dS 2 (uS conn_col2) = 0 := by
    ext n
    simp only [dS, uS, PowerSeries.coeff_mk, map_zero, uA_col2, three]
    split_ifs <;> simp [dh_one, dh_zero, dh_neg, dh1]
  have d3 : dS 2 (uS conn_col3) = -X ^ 2 := by
    ext n
    have e : dh 2 (hK 1 * hK 1 - hK 2) = -1 := by
      rw [sub_eq_add_neg, dh_add, dh_neg, dh_mul, dh_hK, dh_hK]
      norm_num
    simp only [dS, uS, PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_X_pow, uA_col3, three]
    split_ifs <;> first | omega | simp [dh_one, dh_zero, dh_neg, dh1, e]
  have q3 : qS conn_col3 2 = -X ^ 2 * (uS conn_col3)⁻¹ := by rw [qS, d3]
  have Δe : Δ = X ^ 2 * (uS conn_col3)⁻¹ := by
    rw [hΔ, q3, qS, d2, zero_mul, zero_sub, neg_mul, neg_neg]
  have c0 : PowerSeries.constantCoeff (uS conn_col3)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS,
      PowerSeries.coeff_mk, uA_zero, inv_one]
  refine ⟨(uS conn_col3)⁻¹, by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, c0],
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun i _ => ?_,
    stop col3 col2 (fun k hk h => ?_) (fun k hk h => ?_), by decide, by decide⟩
  · have : k = 0 ∨ k = 1 := by omega
    rw [uA_col2, uA_col3]
    rcases this with rfl | rfl <;> rfl
  · rw [q3, neg_mul, map_neg, PowerSeries.coeff_X_pow_mul', if_neg (by omega), neg_zero]
  · rw [Δe, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [Δe, one_mul, add_comm, PowerSeries.coeff_X_pow_mul]
  · rw [show boundaryY col3 = {0, 1, 2} by decide] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  · rw [show boundaryY col2 = {0, 1} by decide] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega

/-- The hypotheses of `stopped_power_union` on the stop, at `e = s = 1`: the common tests are
proper and the union has excess one. -/
example : (∀ m, 1 ≤ m → m ≤ 1 → 2 + m ∈ boundaryX col3 → 2 + m ∈ boundaryX col2 →
      2 + m ≠ span col3 ∧ 2 + m ≠ span col2) ∧
    (unionInputs col3 col2 2 1).card = (commonTests col3 col2 2 1).card + 1 := by
  have h3 : boundaryX col3 = {1, 2, 3} := by decide
  have h2 : boundaryX col2 = {1, 2} := by decide
  refine ⟨fun m hm0 hm a b => ?_, by decide⟩
  rw [h2] at b
  rw [show span col3 = 3 by decide, show span col2 = 2 by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton] at b
  omega

/-- `stopped_rows` at `D = 2`, `s = 1`: every hypothesis holds. -/
example : (∀ k < 2, uA conn_hook k = uA conn_row3 k) ∧ uA conn_hook 2 ≠ uA conn_row3 2 ∧
    Stopped row3 hook row2 2 ∧ 1 < span row2 ∧ ∀ k ≤ 1, uA conn_row2 k = uA conn_row3 k := by
  refine ⟨fun k hk => ?_, ?_, stop row3 hook (fun k hk h => ?_) (fun k hk h => ?_),
    by decide, fun k _ => by rw [uA_row2, uA_row3]⟩
  · have : k = 0 ∨ k = 1 := by omega
    rw [uA_hook, uA_row3]
    rcases this with rfl | rfl <;> rfl
  · rw [uA_hook, uA_row3]
    change -hK 2 ≠ 0
    rw [neg_ne_zero]
    intro h
    have : dh 2 (hK 2) = 1 := by rw [dh_hK]; norm_num
    rw [h, dh_zero] at this
    exact zero_ne_one this
  · rw [show boundaryY row3 = {0} by decide, Finset.mem_singleton] at h
    omega
  · rw [show boundaryY hook = {0, 2} by decide] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega

end SkewExistenceAyb.Layers.StoppedWitness
