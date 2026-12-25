/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Board
import SkewExistenceAyb.Boundary.Active
import SkewExistenceAyb.Boundary.Width

/-!
# The physical domains of a comparison

The domains of two diagrams with equal cell Schur functions (`Coequal.board`); the turned domain
and its individual entries; the derivatives of a common differentiated entry taken in domains of
different lengths (`lem:short-slab`); and the independence of the individual entry `c(x,j)` of the
domain containing the interval (`subsec:full-domains`).
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {F G : Diagram} {l e : ℕ}

/-- The domain of a coequal pair whose difference has reach at most `e`. -/
noncomputable def _root_.SkewExistenceAyb.Coequal.board (h : Coequal F G l) (e : ℕ)
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0) : Board HField where
  l := l
  e := e
  C := SkewExistenceAyb.ent (cM h.left h.span_left)
  X := SkewExistenceAyb.ent h.xM
  deriv a b k := ∑ n ∈ Finset.Ico 1 l,
    SkewExistenceAyb.ent (hankelInv l (wS h.left)) n k
      * dh n.toPNat' (SkewExistenceAyb.ent h.xM a b)
  skew := h.ent_skew
  reach := hreach
  X_supp i j hj := dite_eq_right (by omega)
  ordered a b k ha hb hk := by
    have H := h.ordered ha hb hk
    simp only at H
    rw [H]
    unfold linearPart quadPart
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

/-! ## The turned domain -/

variable {h : Coequal F G l} {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}

theorem reach_rot (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0) :
    ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.rot.xM i j = 0 := fun i j hij => by
  rw [h.ent_rot, hreach i j hij, neg_zero]

theorem ent_transpose (M : Matrix (Fin (l + 1)) (Fin (l + 1)) HField) (i j : ℕ) :
    SkewExistenceAyb.ent Mᵀ i j = SkewExistenceAyb.ent M j i := by
  unfold SkewExistenceAyb.ent
  by_cases hij : i < l + 1 ∧ j < l + 1
  · rw [dite_eq_left hij, dite_eq_left hij.symm]
    rfl
  · rw [dite_eq_right hij, dite_eq_right fun c => hij c.symm]

/-- The individual entry of the turned domain is that of the reflected interval. -/
theorem ent_board_rot (x j : ℤ) :
    (h.rot.board e (reach_rot hreach)).ent x j = (h.board e hreach).ent (l - j) (l - x) := by
  change cint (SkewExistenceAyb.ent (cM h.rot.left h.rot.span_left)) x (l - j)
    = cint (SkewExistenceAyb.ent (cM h.left h.span_left)) (l - j) (l - (l - x))
  rw [show cM h.rot.left h.rot.span_left = (cM h.left h.span_left)ᵀ from
    cM_rotate h.left h.span_left h.span_leftT, sub_sub_cancel]
  unfold cint
  by_cases hc : 0 ≤ x ∧ 0 ≤ (l : ℤ) - j
  · rw [ite_eq_left hc, ite_eq_left hc.symm, ent_transpose]
  · rw [ite_eq_right hc, ite_eq_right fun c => hc c.symm]

/-! ## The derivative of a common entry -/

theorem ent_hankelInv (w : PowerSeries HField) {n t : ℕ} (hn : n < l) (ht : t ≤ l) :
    SkewExistenceAyb.ent (hankelInv l w) n (l - t) = if t ≤ n then coeff (n - t) w⁻¹ else 0 := by
  rw [ent_of_lt _ (by omega) (by omega)]
  simp only [hankelInv, submatrix_apply, id_eq, toep, of_apply]
  have e1 : (Fin.rev (⟨l - t, by omega⟩ : Fin (l + 1))).val = t := by
    simp only [Fin.val_rev]; omega
  by_cases htn : t ≤ n
  · rw [ite_eq_left htn, ite_eq_left (show _ ≤ _ by rw [Fin.le_def, e1]; exact htn), e1]
  · rw [ite_eq_right htn, ite_eq_right fun c => htn (by rw [Fin.le_def, e1] at c; exact c)]

/-- The ordered derivative of a value using letters below `L`. -/
theorem board_deriv_eq (h : Coequal F G l)
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0) {a b t L : ℕ}
    (ht : t ≤ l) (hL : L ≤ l)
    (hV : ∀ n : ℕ, L ≤ n → dh n.toPNat' (SkewExistenceAyb.ent h.xM a b) = 0) :
    (h.board e hreach).deriv a b (l - t)
      = ∑ n ∈ Finset.Ico 1 L, if t ≤ n then
          coeff (n - t) (wS h.left)⁻¹ * dh n.toPNat' (SkewExistenceAyb.ent h.xM a b) else 0 := by
  change ∑ n ∈ Finset.Ico 1 l, SkewExistenceAyb.ent (hankelInv l (wS h.left)) n (l - t)
      * dh n.toPNat' (SkewExistenceAyb.ent h.xM a b) = _
  rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right hL)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Ico] at hn
    rw [ent_hankelInv _ (by omega) ht, ite_mul, zero_mul]
  · intro n hn hn'
    simp only [Finset.mem_Ico] at hn hn'
    rw [hV n (by omega), mul_zero]

/-- **The two vector fields agree on the differentiated entry** (`lem:short-slab`): a common value
using letters below `L`, weights agreeing below `L - t`, domains of any lengths at least `L`. -/
theorem deriv_eq_deriv {F' G' : Diagram} {l' e' : ℕ} (h : Coequal F G l) (h' : Coequal F' G' l')
    (hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + e' < l' → SkewExistenceAyb.ent h'.xM i j = 0)
    {a b a' b' t L : ℕ} (htL : t ≤ l) (htL' : t ≤ l') (hL : L ≤ l) (hL' : L ≤ l')
    (hval : SkewExistenceAyb.ent h.xM a b = SkewExistenceAyb.ent h'.xM a' b')
    (hV : ∀ n : ℕ, L ≤ n → dh n.toPNat' (SkewExistenceAyb.ent h.xM a b) = 0)
    (hw : ∀ m, m < L - t → coeff m (wS h.left)⁻¹ = coeff m (wS h'.left)⁻¹) :
    (h.board e hreach).deriv a b (l - t) = (h'.board e' hreach').deriv a' b' (l' - t) := by
  rw [board_deriv_eq h hreach htL hL hV,
    board_deriv_eq h' hreach' htL' hL' (by rwa [← hval]), ← hval]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Ico] at hn
  split_ifs with htn
  · rw [hw (n - t) (by omega)]
  · rfl

/-! ## The individual entry in the smallest domain -/

variable {A D : Diagram} {N a : ℕ}

/-- **The individual entry `c(x,j)` does not depend on the domain** (`subsec:full-domains`): for a
strict interval proper in a positive item whose two gauges are one below `g`, with `x < g` or
`l - j < g`, the ambient entry is the intrinsic one, given that the intrinsic entries of reach
larger than `g` vanish. -/
theorem ent_cM_item (h : ItemOf A a l D) (hA : IsConnectedSkew A) (hN : span A = N) {g x j : ℕ}
    (hx : 0 < x) (hxj : x < j) (hjl : j < l) (hend : x < g ∨ l - j < g)
    (hν : ∀ n, 0 < n → n < g → coeff n (h.nu hA) = 0)
    (hμ : ∀ n, 0 < n → n < g → coeff n (h.mu hA) = 0)
    (hreach : ∀ p q, p ≤ x → j ≤ q → q ≤ l → g < q - p →
      SkewExistenceAyb.ent (cM h.connected h.span_eq) p (l - q) = 0) :
    SkewExistenceAyb.ent (cM hA hN) (a + x) (N - (a + j))
      = SkewExistenceAyb.ent (cM h.connected h.span_eq) x (l - j) := by
  obtain ⟨y, hy⟩ : ∃ y, y = l - j := ⟨_, rfl⟩
  have hj : j = l - y := by omega
  rw [hj, ← Nat.add_sub_assoc (by omega : y ≤ l), h.local_block hA hN (x := x) (y := y)
      (by omega) (by omega),
    show l - (l - y) = y by omega, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · have hn : PowerSeries.coeff 0 (h.nu hA) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu h hA).1]
    have hm : PowerSeries.coeff 0 (h.mu hA) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu h hA).2]
    rw [Nat.sub_self, Nat.sub_self, hn, hm, ite_eq_right (by omega), sub_zero, one_mul, one_mul]
  · intro q hq hqy
    have hq' := Finset.mem_range.1 hq
    by_cases hg : y - q < g
    · rw [hμ _ (by omega) hg, mul_zero, zero_mul]
    · have z := hreach x (l - q) le_rfl (by omega) (by omega) (by omega)
      rw [show l - (l - q) = q by omega] at z
      rw [z, ite_eq_right (by omega), sub_zero, mul_zero]
  · simp
  · intro p hp hpx
    have hp' := Finset.mem_range.1 hp
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.1 hq
    by_cases hg : x - p < g
    · rw [hν _ (by omega) hg, zero_mul, zero_mul]
    by_cases hqy : q = y
    · subst hqy
      have z := hreach p (l - q) (by omega) (by omega) (by omega) (by omega)
      rw [show l - (l - q) = q by omega] at z
      rw [z, ite_eq_right (by omega), sub_zero, mul_zero]
    by_cases hg' : y - q < g
    · rw [hμ _ (by omega) hg', mul_zero, zero_mul]
    have z := hreach p (l - q) (by omega) (by omega) (by omega) (by omega)
    rw [show l - (l - q) = q by omega] at z
    have hpq : ¬(p = 0 ∧ q = 0) := by
      rintro ⟨rfl, rfl⟩
      omega
    rw [z, ite_eq_right hpq, sub_zero, mul_zero]
  · simp

/-- **A discrepancy can be placed inside `[g, N-g]`** (`subsec:full-domains`): with the individual
entries translated by `q` from the two end strips, every strict interval of length at most `g` has a
congruent representative away from both ends. -/
theorem exists_inner_start {α : Type*} (c : ℕ → α) {N g q T x : ℕ} (hT : T ≤ g) (hgq : g ≤ q)
    (hN : q + 3 * g ≤ N) (hx : 1 ≤ x) (hxT : x + T < N)
    (left : ∀ y, 1 ≤ y → y < g → c y = c (y + q))
    (right : ∀ y, N - g < y + T → y + T < N → c y = c (y - q)) :
    ∃ y, g ≤ y ∧ y + T ≤ N - g ∧ y % q = x % q ∧ c y = c x := by
  by_cases h1 : x < g
  · exact ⟨x + q, by omega, by omega, Nat.add_mod_right x q, (left x hx h1).symm⟩
  by_cases h2 : N - g < x + T
  · have hqx : q ≤ x := by omega
    refine ⟨x - q, by omega, by omega, ?_, (right x h2 hxT).symm⟩
    rw [← Nat.mod_eq_sub_mod hqx]
  · exact ⟨x, by omega, by omega, rfl, rfl⟩

end SkewExistenceAyb.Placements
