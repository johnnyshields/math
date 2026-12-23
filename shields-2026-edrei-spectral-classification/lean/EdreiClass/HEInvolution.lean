/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.RationalFactor

/-!
# The complete–elementary involution, and `eq:rational-factor` on `a < b`

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-skew-Schur`, `prop:app-order-one`) and §10 (`sec:rational`,
`eq:rational-factor`).

`EdreiClass.RationalFactor` proves `eq:rational-factor` outright on `b ≤ a` and
reduces it on `a < b` to `eq:D-duality`, which `duality_of_coeff` in turn reduces
to one power-series identity about the alphabet of `eq:app-skew-Schur`.  This
module supplies that identity and closes the reduction.

* **The two variable-extension recursions.**  `completeHom_succ_var` is
  `h_p^{(n+1)} = h_p^{(n)} + x_n h_{p-1}^{(n+1)}` and `elemHom_succ_var` is
  `e_q^{(n+1)} = e_q^{(n)} + x_n e_{q-1}^{(n)}`.  Both are statements about
  `BoundedSSYT` on a one-row and on a one-column shape: in a row the entries
  equal to `n` form a suffix, so a row either avoids `n` altogether or ends in
  one, and in a column there is at most one such entry, which is then the last.
  `restrictShape`, `rowExtend` and `colExtend` are the three tableau maps that
  carry the split.

* **The involution,** `hGF_mul_eAltGF`:
  `(∑_p h_p(x) t^p)(∑_q (-1)^q e_q(x) t^q) = 1`, by induction on the number of
  variables, where the two recursions read
  `H^{(n+1)}(t)(1 - x_n t) = H^{(n)}(t)` and
  `E^{(n+1)}(-t) = E^{(n)}(-t)(1 - x_n t)`.  In coefficients this is
  `sum_completeHom_mul_elemHom`: `∑_{p+q=m} (-1)^q h_p e_q = 0` for `m ≥ 1`.
  Mathlib carries `MvPolynomial.esymm` and `MvPolynomial.hsymm`, and relates
  `esymm` to `psum` in `NewtonIdentities`, but carries no identity relating
  `hsymm` to `esymm` at revision `8e45b0548034eeda677a64e1e0b07837390835b6`.
  The tableau route is in any case the one the definitions here force: these are
  the skew Schur functions of a row and of a column, not `MvPolynomial`s.

* **The alphabet duality,** `superGF_mul_rescale_superGF`: with
  `d_m = superHom b a m β α` and `d^∨_m = superHom a b m α β`,
  `(∑_m d_m t^m)(∑_m (-1)^m d^∨_m t^m) = 1`.  The generating function of
  `superHom` factors as `H_β E_α`, so this is the involution applied twice, once
  to the even alphabet and once to the odd one.

* **`eq:rational-factor` on `a < b`,** `staircasePoly_factor_denomDominant`:
  the `hdual` hypothesis of `RationalFactor.staircasePoly_factor_dual` is
  discharged, so the factorization holds on the denominator-dominant stratum with
  nothing assumed beyond positivity of the two alphabets.  The chain is
  `superGF_mul_rescale_superGF` → `coeff_pencilInv_duality` (through
  `coeff_pencil_duality`) → `RationalFactor.duality_of_coeff`.

Sorry-free.
-/

open scoped BigOperators

namespace EdreiClass

namespace HEInvolution

/-! ## Three maps between bounded tableaux

All three keep the entry function and change only the shape or the bound, so the
round trips below are entry-by-entry checks.
-/

section Tableaux

variable {R : Type*} [CommRing R]

/-- A bounded tableau re-read against a bound its entries already meet. -/
def tighten {μ : YoungDiagram} {N n : ℕ} (T : BoundedSSYT μ N)
    (hb : ∀ i j, (i, j) ∈ μ → T i j < n) : BoundedSSYT μ n := ⟨T.1, hb⟩

/-- A bounded tableau restricted to a sub-diagram, against any bound its
restriction meets. -/
def restrictShape {lam nu : YoungDiagram} (hnu : nu ≤ lam) {N n : ℕ}
    (T : BoundedSSYT lam N) (hb : ∀ i j, (i, j) ∈ nu → T i j < n) : BoundedSSYT nu n :=
  ⟨{ entry := fun i j => if (i, j) ∈ nu then T i j else 0
     row_weak' := by
       intro i j1 j2 hj hcell
       have h1 : (i, j1) ∈ nu := nu.up_left_mem le_rfl (le_of_lt hj) hcell
       rw [ite_eq_left h1, ite_eq_left hcell]
       exact T.1.row_weak hj (hnu hcell)
     col_strict' := by
       intro i1 i2 j hi hcell
       have h1 : (i1, j) ∈ nu := nu.up_left_mem (le_of_lt hi) le_rfl hcell
       rw [ite_eq_left h1, ite_eq_left hcell]
       exact T.1.col_strict hi (hnu hcell)
     zeros' := by
       intro i j hc
       exact ite_eq_right hc },
   by
     intro i j hcell
     change (if (i, j) ∈ nu then (T : ℕ → ℕ → ℕ) i j else 0) < n
     rw [ite_eq_left hcell]
     exact hb i j hcell⟩

theorem restrictShape_apply {lam nu : YoungDiagram} (hnu : nu ≤ lam) {N n : ℕ}
    (T : BoundedSSYT lam N) (hb : ∀ i j, (i, j) ∈ nu → T i j < n) (i j : ℕ) :
    (restrictShape hnu T hb : ℕ → ℕ → ℕ) i j = if (i, j) ∈ nu then T i j else 0 := rfl

theorem rect_le_rect_col {n k k' : ℕ} (h : k ≤ k') : rect n k ≤ rect n k' := by
  intro c hc
  obtain ⟨i, j⟩ := c
  rw [← YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_rect] at hc ⊢
  omega

theorem rect_le_rect_row {n n' k : ℕ} (h : n ≤ n') : rect n k ≤ rect n' k := by
  intro c hc
  obtain ⟨i, j⟩ := c
  rw [← YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_rect] at hc ⊢
  omega

/-- Appending a cell carrying the letter `n` at the right end of a one-row
tableau whose letters are all at most `n`. -/
def rowExtend {p n : ℕ} (T : BoundedSSYT (rect 1 p) (n + 1)) :
    BoundedSSYT (rect 1 (p + 1)) (n + 1) :=
  ⟨{ entry := fun i j => if i = 0 ∧ j = p then n else T i j
     row_weak' := by
       intro i j1 j2 hj hcell
       obtain ⟨hi, hj2⟩ := mem_rect.mp hcell
       have hi0 : i = 0 := by omega
       subst hi0
       rw [ite_eq_right (by omega : ¬ ((0 : ℕ) = 0 ∧ j1 = p))]
       by_cases h : j2 = p
       · subst h
         rw [ite_eq_left ⟨rfl, rfl⟩]
         have := T.lt (mem_rect.mpr ⟨Nat.zero_lt_one, (by omega : j1 < j2)⟩)
         omega
       · rw [ite_eq_right (by omega : ¬ ((0 : ℕ) = 0 ∧ j2 = p))]
         exact T.1.row_weak hj (mem_rect.mpr ⟨Nat.zero_lt_one, by omega⟩)
     col_strict' := by
       intro i1 i2 j hi hcell
       exact absurd (mem_rect.mp hcell).1 (by omega)
     zeros' := by
       intro i j hc
       rw [ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hc (mem_rect.mpr ⟨Nat.zero_lt_one, by omega⟩))]
       exact T.zeros fun h => hc (rect_le_rect_col (Nat.le_succ p) h) },
   by
     intro i j hcell
     obtain ⟨hi, hj⟩ := mem_rect.mp hcell
     change (if i = 0 ∧ j = p then n else (T : ℕ → ℕ → ℕ) i j) < n + 1
     by_cases h : i = 0 ∧ j = p
     · rw [ite_eq_left h]; omega
     · rw [ite_eq_right h]
       exact T.lt (mem_rect.mpr ⟨hi, by omega⟩)⟩

theorem rowExtend_apply {p n : ℕ} (T : BoundedSSYT (rect 1 p) (n + 1)) (i j : ℕ) :
    (rowExtend T : ℕ → ℕ → ℕ) i j = if i = 0 ∧ j = p then n else T i j := rfl

/-- Appending a cell carrying the letter `n` at the bottom of a one-column
tableau whose letters are all below `n`. -/
def colExtend {q n : ℕ} (T : BoundedSSYT (rect q 1) n) :
    BoundedSSYT (rect (q + 1) 1) (n + 1) :=
  ⟨{ entry := fun i j => if i = q ∧ j = 0 then n else T i j
     row_weak' := by
       intro i j1 j2 hj hcell
       exact absurd (mem_rect.mp hcell).2 (by omega)
     col_strict' := by
       intro i1 i2 j hi hcell
       obtain ⟨hi2, hj⟩ := mem_rect.mp hcell
       have hj0 : j = 0 := by omega
       subst hj0
       rw [ite_eq_right (by omega : ¬ (i1 = q ∧ (0 : ℕ) = 0))]
       by_cases h : i2 = q
       · subst h
         rw [ite_eq_left ⟨rfl, rfl⟩]
         exact T.lt (mem_rect.mpr ⟨(by omega : i1 < i2), Nat.zero_lt_one⟩)
       · rw [ite_eq_right (by omega : ¬ (i2 = q ∧ (0 : ℕ) = 0))]
         exact T.1.col_strict hi (mem_rect.mpr ⟨by omega, Nat.zero_lt_one⟩)
     zeros' := by
       intro i j hc
       rw [ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hc (mem_rect.mpr ⟨by omega, Nat.zero_lt_one⟩))]
       exact T.zeros fun h => hc (rect_le_rect_row (Nat.le_succ q) h) },
   by
     intro i j hcell
     obtain ⟨hi, hj⟩ := mem_rect.mp hcell
     change (if i = q ∧ j = 0 then n else (T : ℕ → ℕ → ℕ) i j) < n + 1
     by_cases h : i = q ∧ j = 0
     · rw [ite_eq_left h]; omega
     · rw [ite_eq_right h]
       exact lt_trans (T.lt (mem_rect.mpr ⟨by omega, by omega⟩)) (Nat.lt_succ_self n)⟩

theorem colExtend_apply {q n : ℕ} (T : BoundedSSYT (rect q 1) n) (i j : ℕ) :
    (colExtend T : ℕ → ℕ → ℕ) i j = if i = q ∧ j = 0 then n else T i j := rfl

/-- A sum over the bounded tableaux of shape `μ` whose entries all stay below
`n` is the Schur polynomial in `n` variables.  The index set is given
abstractly, so the caller supplies whichever decidable description of it the
shape makes convenient. -/
theorem sum_eq_schur_of_forall_lt {μ : YoungDiagram} {N n : ℕ} (hn : n ≤ N)
    (s : Finset (BoundedSSYT μ N))
    (hs : ∀ T : BoundedSSYT μ N, T ∈ s ↔ ∀ i j, (i, j) ∈ μ → T i j < n) (x : ℕ → R) :
    ∑ T ∈ s, ∏ c ∈ μ.cells, x (T c.1 c.2) = schur μ n x := by
  rw [schur]
  refine Finset.sum_bij' (fun T hT => tighten T ((hs T).mp hT))
    (fun S _ => tighten S (fun i j h => lt_of_lt_of_le (S.lt h) hn))
    (fun T _ => Finset.mem_univ _) (fun S _ => (hs _).mpr fun i j h => S.lt h)
    (fun T _ => BoundedSSYT.ext fun _ _ => rfl)
    (fun S _ => BoundedSSYT.ext fun _ _ => rfl)
    (fun T _ => Finset.prod_congr rfl fun _ _ => rfl)

theorem prod_cells_rect_row {p : ℕ} (T : ℕ → ℕ → ℕ) (x : ℕ → R) :
    ∏ c ∈ (rect 1 p).cells, x (T c.1 c.2) = ∏ j ∈ Finset.range p, x (T 0 j) := by
  rw [cells_rect, Finset.prod_product, Finset.prod_range_one]

theorem prod_cells_rect_col {q : ℕ} (T : ℕ → ℕ → ℕ) (x : ℕ → R) :
    ∏ c ∈ (rect q 1).cells, x (T c.1 c.2) = ∏ i ∈ Finset.range q, x (T i 0) := by
  rw [cells_rect, Finset.prod_product]
  simp only [Finset.prod_range_one]

end Tableaux

/-! ## The two variable-extension recursions -/

section Recursions

variable {R : Type*} [CommRing R]

/-- **The row recursion.**  `h_p` in `n+1` variables splits by whether the last
letter of the row is the new letter `n`: if it is not, no letter is, because a
row increases weakly; if it is, deleting it leaves an arbitrary row of length
`p-1` in the same `n+1` variables.  This is `H^{(n+1)}(t)(1 - x_n t) = H^{(n)}(t)`. -/
theorem completeHom_succ_var (n p : ℕ) (x : ℕ → R) :
    completeHom (n + 1) (p + 1) x
      = completeHom n (p + 1) x + x n * completeHom (n + 1) p x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (BoundedSSYT (rect 1 (p + 1)) (n + 1)))
    (fun T => (T : ℕ → ℕ → ℕ) 0 p < n)
    (fun T => ∏ c ∈ (rect 1 (p + 1)).cells, x (T c.1 c.2))
  have hlow : ∑ T ∈ Finset.univ.filter
      (fun T : BoundedSSYT (rect 1 (p + 1)) (n + 1) => (T : ℕ → ℕ → ℕ) 0 p < n),
      ∏ c ∈ (rect 1 (p + 1)).cells, x (T c.1 c.2) = schur (rect 1 (p + 1)) n x := by
    refine sum_eq_schur_of_forall_lt (Nat.le_succ n) _ (fun T => ?_) x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩ i j hcell
      obtain ⟨hi, hj⟩ := mem_rect.mp hcell
      have hi0 : i = 0 := by omega
      subst hi0
      exact lt_of_le_of_lt (boundedSSYT_row_mono T (by omega : j ≤ p) (by omega)) h
    · intro h
      exact ⟨Finset.mem_univ _, h 0 p (mem_rect.mpr ⟨Nat.zero_lt_one, by omega⟩)⟩
  have hhigh : ∑ T ∈ Finset.univ.filter
      (fun T : BoundedSSYT (rect 1 (p + 1)) (n + 1) => ¬ ((T : ℕ → ℕ → ℕ) 0 p < n)),
      ∏ c ∈ (rect 1 (p + 1)).cells, x (T c.1 c.2)
      = x n * schur (rect 1 p) (n + 1) x := by
    rw [schur, Finset.mul_sum]
    refine Finset.sum_bij'
      (fun T hT => restrictShape (rect_le_rect_col (Nat.le_succ p)) T (fun i j h => T.lt
        (rect_le_rect_col (Nat.le_succ p) h)))
      (fun S _ => rowExtend S)
      (fun T _ => Finset.mem_univ _) (fun S _ => ?_) (fun T hT => ?_) (fun S _ => ?_)
      (fun T hT => ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [rowExtend_apply, ite_eq_left ⟨rfl, rfl⟩]
      omega
    · refine BoundedSSYT.ext fun i j => ?_
      rw [Finset.mem_filter] at hT
      have hval : (T : ℕ → ℕ → ℕ) 0 p = n := by
        have := T.lt (mem_rect.mpr ⟨Nat.zero_lt_one, (by omega : p < p + 1)⟩)
        omega
      rw [rowExtend_apply, restrictShape_apply]
      by_cases h : i = 0 ∧ j = p
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_left ⟨rfl, rfl⟩, hval]
      · rw [ite_eq_right h]
        by_cases hc : (i, j) ∈ rect 1 p
        · rw [ite_eq_left hc]
        · rw [ite_eq_right hc]
          refine (T.zeros fun hcon => hc ?_).symm
          obtain ⟨hi, hj⟩ := mem_rect.mp hcon
          exact mem_rect.mpr ⟨hi, by omega⟩
    · refine BoundedSSYT.ext fun i j => ?_
      rw [restrictShape_apply]
      by_cases hc : (i, j) ∈ rect 1 p
      · obtain ⟨hi, hj⟩ := mem_rect.mp hc
        rw [ite_eq_left hc, rowExtend_apply, ite_eq_right (by omega : ¬ (i = 0 ∧ j = p))]
      · rw [ite_eq_right hc]
        exact (S.zeros hc).symm
    · rw [prod_cells_rect_row, prod_cells_rect_row, Finset.prod_range_succ]
      have hval : (T : ℕ → ℕ → ℕ) 0 p = n := by
        rw [Finset.mem_filter] at hT
        have := T.lt (mem_rect.mpr ⟨Nat.zero_lt_one, (by omega : p < p + 1)⟩)
        omega
      rw [hval, mul_comm]
      refine congrArg (fun z => x n * z) (Finset.prod_congr rfl fun j hj => ?_)
      rw [restrictShape_apply, ite_eq_left (mem_rect.mpr ⟨Nat.zero_lt_one, Finset.mem_range.mp hj⟩)]
  have hall : schur (rect 1 (p + 1)) (n + 1) x
      = ∑ T : BoundedSSYT (rect 1 (p + 1)) (n + 1),
          ∏ c ∈ (rect 1 (p + 1)).cells, x (T c.1 c.2) := rfl
  rw [completeHom, completeHom, completeHom, skewSchur_bot, skewSchur_bot, skewSchur_bot,
    hall, ← hsplit, hlow, hhigh]

/-- **The column recursion.**  `e_q` in `n+1` variables splits by whether the
last letter of the column is the new letter `n`: a column increases strictly, so
`n` can occur only there, and deleting it leaves a column of height `q-1` in the
old `n` variables.  This is `E^{(n+1)}(-t) = E^{(n)}(-t)(1 - x_n t)`. -/
theorem elemHom_succ_var (n q : ℕ) (x : ℕ → R) :
    elemHom (n + 1) (q + 1) x = elemHom n (q + 1) x + x n * elemHom n q x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (BoundedSSYT (rect (q + 1) 1) (n + 1)))
    (fun T => (T : ℕ → ℕ → ℕ) q 0 < n)
    (fun T => ∏ c ∈ (rect (q + 1) 1).cells, x (T c.1 c.2))
  have hlow : ∑ T ∈ Finset.univ.filter
      (fun T : BoundedSSYT (rect (q + 1) 1) (n + 1) => (T : ℕ → ℕ → ℕ) q 0 < n),
      ∏ c ∈ (rect (q + 1) 1).cells, x (T c.1 c.2) = schur (rect (q + 1) 1) n x := by
    refine sum_eq_schur_of_forall_lt (Nat.le_succ n) _ (fun T => ?_) x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩ i j hcell
      obtain ⟨hi, hj⟩ := mem_rect.mp hcell
      have hj0 : j = 0 := by omega
      subst hj0
      exact lt_of_le_of_lt (boundedSSYT_col_mono T (by omega : i ≤ q) (by omega)) h
    · intro h
      exact ⟨Finset.mem_univ _, h q 0 (mem_rect.mpr ⟨by omega, Nat.zero_lt_one⟩)⟩
  have hhigh : ∑ T ∈ Finset.univ.filter
      (fun T : BoundedSSYT (rect (q + 1) 1) (n + 1) => ¬ ((T : ℕ → ℕ → ℕ) q 0 < n)),
      ∏ c ∈ (rect (q + 1) 1).cells, x (T c.1 c.2) = x n * schur (rect q 1) n x := by
    rw [schur, Finset.mul_sum]
    refine Finset.sum_bij'
      (fun T hT => restrictShape (rect_le_rect_row (Nat.le_succ q)) T (fun i j h => ?_))
      (fun S _ => colExtend S)
      (fun T _ => Finset.mem_univ _) (fun S _ => ?_) (fun T hT => ?_) (fun S _ => ?_)
      (fun T hT => ?_)
    · rw [Finset.mem_filter] at hT
      obtain ⟨hi, hj⟩ := mem_rect.mp h
      have hval : (T : ℕ → ℕ → ℕ) q 0 = n := by
        have := T.lt (mem_rect.mpr ⟨(by omega : q < q + 1), Nat.zero_lt_one⟩)
        omega
      have hj0 : j = 0 := by omega
      subst hj0
      have := T.1.col_strict (by omega : i < q) (mem_rect.mpr ⟨by omega, Nat.zero_lt_one⟩)
      omega
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [colExtend_apply, ite_eq_left ⟨rfl, rfl⟩]
      omega
    · refine BoundedSSYT.ext fun i j => ?_
      rw [Finset.mem_filter] at hT
      have hval : (T : ℕ → ℕ → ℕ) q 0 = n := by
        have := T.lt (mem_rect.mpr ⟨(by omega : q < q + 1), Nat.zero_lt_one⟩)
        omega
      rw [colExtend_apply, restrictShape_apply]
      by_cases h : i = q ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_left ⟨rfl, rfl⟩, hval]
      · rw [ite_eq_right h]
        by_cases hc : (i, j) ∈ rect q 1
        · rw [ite_eq_left hc]
        · rw [ite_eq_right hc]
          refine (T.zeros fun hcon => hc ?_).symm
          obtain ⟨hi, hj⟩ := mem_rect.mp hcon
          exact mem_rect.mpr ⟨by omega, hj⟩
    · refine BoundedSSYT.ext fun i j => ?_
      rw [restrictShape_apply]
      by_cases hc : (i, j) ∈ rect q 1
      · obtain ⟨hi, hj⟩ := mem_rect.mp hc
        rw [ite_eq_left hc, colExtend_apply, ite_eq_right (by omega : ¬ (i = q ∧ j = 0))]
      · rw [ite_eq_right hc]
        exact (S.zeros hc).symm
    · rw [prod_cells_rect_col, prod_cells_rect_col, Finset.prod_range_succ]
      have hval : x ((T : ℕ → ℕ → ℕ) q 0) = x n := by
        rw [Finset.mem_filter] at hT
        have := T.lt (mem_rect.mpr ⟨(by omega : q < q + 1), Nat.zero_lt_one⟩)
        exact congrArg x (by omega)
      rw [hval, mul_comm]
      refine congrArg (fun z => x n * z) (Finset.prod_congr rfl fun i hi => ?_)
      rw [restrictShape_apply, ite_eq_left (mem_rect.mpr ⟨Finset.mem_range.mp hi, Nat.zero_lt_one⟩)]
  have hall : schur (rect (q + 1) 1) (n + 1) x
      = ∑ T : BoundedSSYT (rect (q + 1) 1) (n + 1),
          ∏ c ∈ (rect (q + 1) 1).cells, x (T c.1 c.2) := rfl
  rw [elemHom, elemHom, elemHom, skewSchur_bot, skewSchur_bot, skewSchur_bot,
    hall, ← hsplit, hlow, hhigh]

/-- No variables, no row of positive length. -/
theorem completeHom_zero_var (p : ℕ) (x : ℕ → R) : completeHom 0 (p + 1) x = 0 := by
  rw [completeHom, skewSchur_bot]
  exact schur_eq_zero_of_lt_colLen x (by rw [colLen_rect_of_lt (Nat.succ_pos p)]; omega)

end Recursions

/-! ## The generating functions, and the involution -/

section Series

variable {R : Type*} [CommRing R]

/-- `H^{(n)}(t) = ∑_p h_p(x_0, …, x_{n-1}) t^p`. -/
noncomputable def hGF (n : ℕ) (x : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun p => completeHom n p x

/-- `E^{(n)}(t) = ∑_q e_q(x_0, …, x_{n-1}) t^q`. -/
noncomputable def eGF (n : ℕ) (x : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun q => elemHom n q x

/-- `E^{(n)}(-t) = ∑_q (-1)^q e_q(x_0, …, x_{n-1}) t^q`. -/
noncomputable def eAltGF (n : ℕ) (x : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun q => (-1) ^ q * elemHom n q x

/-- `H^{(n)}(-t) = ∑_p (-1)^p h_p(x_0, …, x_{n-1}) t^p`. -/
noncomputable def hAltGF (n : ℕ) (x : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun p => (-1) ^ p * completeHom n p x

@[simp]
theorem coeff_hGF (n p : ℕ) (x : ℕ → R) :
    PowerSeries.coeff p (hGF n x) = completeHom n p x := PowerSeries.coeff_mk _ _

@[simp]
theorem coeff_eGF (n q : ℕ) (x : ℕ → R) :
    PowerSeries.coeff q (eGF n x) = elemHom n q x := PowerSeries.coeff_mk _ _

@[simp]
theorem coeff_eAltGF (n q : ℕ) (x : ℕ → R) :
    PowerSeries.coeff q (eAltGF n x) = (-1) ^ q * elemHom n q x := PowerSeries.coeff_mk _ _

@[simp]
theorem coeff_hAltGF (n p : ℕ) (x : ℕ → R) :
    PowerSeries.coeff p (hAltGF n x) = (-1) ^ p * completeHom n p x := PowerSeries.coeff_mk _ _

theorem rescale_eGF (n : ℕ) (x : ℕ → R) :
    PowerSeries.rescale (-1 : R) (eGF n x) = eAltGF n x := by
  refine PowerSeries.ext fun m => ?_
  rw [PowerSeries.coeff_rescale, coeff_eGF, coeff_eAltGF]

theorem rescale_hGF (n : ℕ) (x : ℕ → R) :
    PowerSeries.rescale (-1 : R) (hGF n x) = hAltGF n x := by
  refine PowerSeries.ext fun m => ?_
  rw [PowerSeries.coeff_rescale, coeff_hGF, coeff_hAltGF]

theorem rescale_eAltGF (n : ℕ) (x : ℕ → R) :
    PowerSeries.rescale (-1 : R) (eAltGF n x) = eGF n x := by
  rw [← rescale_eGF, PowerSeries.rescale_rescale]
  simp

theorem hGF_zero (x : ℕ → R) : hGF 0 x = 1 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_hGF, PowerSeries.coeff_one]
  cases m with
  | zero => rw [ite_eq_left rfl, completeHom_zero]
  | succ p => rw [ite_eq_right (by omega), completeHom_zero_var]

theorem eAltGF_zero (x : ℕ → R) : eAltGF 0 x = 1 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_eAltGF, PowerSeries.coeff_one]
  cases m with
  | zero => rw [ite_eq_left rfl, elemHom_zero, pow_zero, mul_one]
  | succ q =>
    rw [ite_eq_right (by omega), elemHom_eq_zero_of_lt (by omega) x, mul_zero]

private theorem coeff_zero_mul_C_X (φ : PowerSeries R) (c : R) :
    PowerSeries.coeff 0 (φ * (PowerSeries.C c * PowerSeries.X)) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
    PowerSeries.constantCoeff_X, mul_zero, mul_zero]

private theorem coeff_succ_mul_C_X (φ : PowerSeries R) (c : R) (p : ℕ) :
    PowerSeries.coeff (p + 1) (φ * (PowerSeries.C c * PowerSeries.X))
      = c * PowerSeries.coeff p φ := by
  rw [show φ * (PowerSeries.C c * PowerSeries.X)
      = PowerSeries.C c * (φ * PowerSeries.X) by ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]

/-- The row recursion as a series identity: adjoining the variable `x_n` divides
`H` by `1 - x_n t`. -/
theorem hGF_mul_one_sub (n : ℕ) (x : ℕ → R) :
    hGF (n + 1) x * (1 - PowerSeries.C (x n) * PowerSeries.X) = hGF n x := by
  refine PowerSeries.ext fun m => ?_
  rw [mul_sub, mul_one, map_sub]
  simp only [coeff_hGF]
  cases m with
  | zero => rw [coeff_zero_mul_C_X, sub_zero, completeHom_zero, completeHom_zero]
  | succ p =>
    rw [coeff_succ_mul_C_X, coeff_hGF, completeHom_succ_var]
    ring

/-- The column recursion as a series identity: adjoining the variable `x_n`
multiplies `E(-t)` by `1 - x_n t`. -/
theorem eAltGF_succ (n : ℕ) (x : ℕ → R) :
    eAltGF (n + 1) x = eAltGF n x * (1 - PowerSeries.C (x n) * PowerSeries.X) := by
  refine PowerSeries.ext fun m => ?_
  rw [mul_sub, mul_one, map_sub]
  simp only [coeff_eAltGF]
  cases m with
  | zero => rw [coeff_zero_mul_C_X, sub_zero, elemHom_zero, elemHom_zero]
  | succ q =>
    rw [coeff_succ_mul_C_X, coeff_eAltGF, elemHom_succ_var, pow_succ]
    ring

/-- **The complete–elementary involution.**
`(∑_p h_p(x_0, …, x_{n-1}) t^p)(∑_q (-1)^q e_q(x_0, …, x_{n-1}) t^q) = 1`, over
any commutative ring and for every number of variables. -/
theorem hGF_mul_eAltGF (n : ℕ) (x : ℕ → R) : hGF n x * eAltGF n x = 1 := by
  induction n with
  | zero => rw [hGF_zero, eAltGF_zero, mul_one]
  | succ n ih =>
    calc hGF (n + 1) x * eAltGF (n + 1) x
        = hGF (n + 1) x * (1 - PowerSeries.C (x n) * PowerSeries.X) * eAltGF n x := by
          rw [eAltGF_succ]; ring
      _ = hGF n x * eAltGF n x := by rw [hGF_mul_one_sub]
      _ = 1 := ih

/-- The involution read at `t ↦ -t`:
`(∑_q e_q t^q)(∑_p (-1)^p h_p t^p) = 1`. -/
theorem eGF_mul_hAltGF (n : ℕ) (x : ℕ → R) : eGF n x * hAltGF n x = 1 := by
  have h := congrArg (PowerSeries.rescale (-1 : R)) (hGF_mul_eAltGF n x)
  rw [map_mul, map_one, rescale_hGF, rescale_eAltGF, mul_comm] at h
  exact h

/-- **The involution in coefficients.**  `∑_{p+q=m} (-1)^q h_p e_q = 0` for
`m ≥ 1`; at `m = 0` the sum is `1`. -/
theorem sum_completeHom_mul_elemHom (n m : ℕ) (x : ℕ → R) (hm : 1 ≤ m) :
    ∑ p ∈ Finset.range (m + 1),
      (-1 : R) ^ (m - p) * (completeHom n p x * elemHom n (m - p) x) = 0 := by
  have h := congrArg (PowerSeries.coeff m) (hGF_mul_eAltGF n x)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (by omega : ¬ m = 0),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (hGF n x) * PowerSeries.coeff b (eAltGF n x))] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hGF, eAltGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  ring

end Series

/-! ## The alphabet of `eq:app-skew-Schur`, and its duality -/

section SuperDuality

variable {R : Type*} [CommRing R]

/-- `D(t) = ∑_m d_m t^m` for `d_m = superHom b a m β α`. -/
noncomputable def superGF (b a : ℕ) (β α : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun m => superHom b a m β α

/-- `eq:app-super-branching` as a factorization of generating functions:
`D(t) = H_β(t) E_α(t)`. -/
theorem superGF_eq (b a : ℕ) (β α : ℕ → R) :
    superGF b a β α = hGF b β * eGF a α := by
  refine PowerSeries.ext fun m => ?_
  rw [superGF, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => PowerSeries.coeff u (hGF b β) * PowerSeries.coeff v (eGF a α)), superHom]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hGF, eGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- **The alphabet duality.**  With `d_m = superHom b a m β α` and
`d^∨_m = superHom a b m α β`, `(∑_m d_m t^m)(∑_m (-1)^m d^∨_m t^m) = 1`.  Each
alphabet meets its own involution once. -/
theorem superGF_mul_rescale_superGF (b a : ℕ) (β α : ℕ → R) :
    superGF b a β α * PowerSeries.rescale (-1 : R) (superGF a b α β) = 1 := by
  rw [superGF_eq, superGF_eq, map_mul, rescale_hGF, rescale_eGF]
  calc hGF b β * eGF a α * (hAltGF a α * eAltGF b β)
      = (hGF b β * eAltGF b β) * (eGF a α * hAltGF a α) := by ring
    _ = 1 := by rw [hGF_mul_eAltGF, eGF_mul_hAltGF, mul_one]

/-- The alphabet duality in coefficients: for `m ≥ 1`,
`∑_{u+v=m} (-1)^v d_u d^∨_v = 0`. -/
theorem sum_superHom_mul (b a m : ℕ) (β α : ℕ → R) (hm : 1 ≤ m) :
    ∑ u ∈ Finset.range (m + 1),
      superHom b a u β α * ((-1 : R) ^ (m - u) * superHom a b (m - u) α β) = 0 := by
  have h := congrArg (PowerSeries.coeff m) (superGF_mul_rescale_superGF b a β α)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (by omega : ¬ m = 0),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => PowerSeries.coeff u (superGF b a β α) *
        PowerSeries.coeff v (PowerSeries.rescale (-1 : R) (superGF a b α β)))] at h
  rw [← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [superGF, PowerSeries.coeff_rescale, superGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

end SuperDuality

/-! ## `eq:rational-factor` on the denominator-dominant stratum

The alphabet duality is `eq:B-duality` for the symbol of `eq:rational-f`, so
`coeff_pencil_duality` of `EdreiClass.EdreiDuality` and
`RationalFactor.duality_of_coeff` carry it to `eq:D-duality` for the staircase
polynomials, which is the one hypothesis
`RationalFactor.staircasePoly_factor_dual` was left carrying.
-/

section RationalFactorDual

/-- The reflected symbol `1 - h` of `eq:GF-intro` is the rescaling of the
coefficient series, once the coefficients are normalized. -/
theorem one_sub_hSeries_eq_rescale {R : Type*} [CommRing R] (d : ℕ → R) (hd0 : d 0 = 1) :
    (1 : PowerSeries R) - hSeries d = PowerSeries.rescale (-1 : R) (PowerSeries.mk d) := by
  refine PowerSeries.ext fun m => ?_
  rw [map_sub, PowerSeries.coeff_one, coeff_hSeries, PowerSeries.coeff_rescale,
    PowerSeries.coeff_mk]
  cases m with
  | zero => rw [ite_eq_left rfl, ite_eq_left rfl, sub_zero, pow_zero, one_mul, hd0]
  | succ j =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_sub, pow_succ ((-1 : R)) (j + 1),
      pow_succ ((-1 : R)) j]
    ring

theorem rescale_one_sub_hSeries {R : Type*} [CommRing R] (d : ℕ → R) (hd0 : d 0 = 1) :
    PowerSeries.rescale (-1 : R) ((1 : PowerSeries R) - hSeries d) = PowerSeries.mk d := by
  rw [one_sub_hSeries_eq_rescale d hd0, PowerSeries.rescale_rescale]
  simp

private theorem map_mk_C (d : ℕ → ℝ) :
    PowerSeries.map (Polynomial.C : ℝ →+* Polynomial ℝ) (PowerSeries.mk d)
      = PowerSeries.mk fun m => Polynomial.C (d m) := by
  refine PowerSeries.ext fun m => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- The alphabet duality over `ℝ[p]`, the ring the staircase polynomial lives
in: `Polynomial.C` is a ring map and commutes with the reflection `t ↦ -t`. -/
theorem superGF_duality_polynomial (b a : ℕ) (β α : ℕ → ℝ) :
    (PowerSeries.mk fun m => Polynomial.C (superHom b a m β α))
      * PowerSeries.rescale (-1 : Polynomial ℝ)
          (PowerSeries.mk fun m => Polynomial.C (superHom a b m α β)) = 1 := by
  have h := congrArg (fun s => PowerSeries.map (Polynomial.C : ℝ →+* Polynomial ℝ) s)
    (superGF_mul_rescale_superGF b a β α)
  simp only [map_mul, map_one] at h
  rw [← map_mk_C, ← map_mk_C, ← h]
  congr 1
  rw [← PowerSeries.rescale_map (Polynomial.C : ℝ →+* Polynomial ℝ) (-1 : ℝ)]
  congr 1
  rw [map_neg, map_one]

/-- **`eq:B-duality` for the symbol of `eq:rational-f`.**  The pencil
coefficients of the symbol and of its dual are exchanged, with the sign of
`lem:scalar-duality`.  This is the hypothesis `RationalFactor.duality_of_coeff`
consumes. -/
theorem coeff_pencilInv_duality {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {m : ℕ} (hm : 1 ≤ m) :
    ((1 : Polynomial ℝ) - Polynomial.X) * PowerSeries.coeff m
        (pencilInv (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (d j)))
      = (-1) ^ (m + 1) * (Polynomial.X * PowerSeries.coeff m
          (pencilInv ((1 : Polynomial ℝ) - Polynomial.X) (fun j => Polynomial.C (d' j)))) := by
  have hd0 : Polynomial.C (d 0) = 1 := by rw [hd 0, superHom_zero, map_one]
  have hd0' : Polynomial.C (d' 0) = 1 := by rw [hd' 0, superHom_zero, map_one]
  have he : (fun j => Polynomial.C (d j)) = fun j => Polynomial.C (superHom b a j β α) :=
    funext fun j => by rw [hd j]
  have he' : (fun j => Polynomial.C (d' j)) = fun j => Polynomial.C (superHom a b j α β) :=
    funext fun j => by rw [hd' j]
  have hg : PowerSeries.rescale (-1 : Polynomial ℝ)
        ((1 : PowerSeries (Polynomial ℝ)) - hSeries fun j => Polynomial.C (d j))
      * ((1 : PowerSeries (Polynomial ℝ)) - hSeries fun j => Polynomial.C (d' j)) = 1 := by
    rw [rescale_one_sub_hSeries _ hd0, one_sub_hSeries_eq_rescale _ hd0', he, he']
    exact superGF_duality_polynomial b a β α
  have hF : symbolDenom (Polynomial.X : Polynomial ℝ)
      ((1 : PowerSeries (Polynomial ℝ)) - hSeries fun j => Polynomial.C (d j))
      * pencilInv (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (d j)) = 1 := by
    rw [symbolDenom_eq_pencilDenom]
    exact pencilDenom_mul_pencilInv _ _
  have hG : symbolDenom (1 - (Polynomial.X : Polynomial ℝ))
      ((1 : PowerSeries (Polynomial ℝ)) - hSeries fun j => Polynomial.C (d' j))
      * pencilInv (1 - (Polynomial.X : Polynomial ℝ)) (fun j => Polynomial.C (d' j)) = 1 := by
    rw [symbolDenom_eq_pencilDenom]
    exact pencilDenom_mul_pencilInv _ _
  exact coeff_pencil_duality hg hF hG hm

/-- **`eq:rational-factor` on `a < b`, unconditionally.**  The `hdual`
hypothesis of `RationalFactor.staircasePoly_factor_dual` is discharged by the
alphabet duality, so on the denominator-dominant stratum the staircase
polynomial factors as `p^{k+δ₀}(1-p)^{δ₁}` times a residual nonvanishing at both
endpoints, with nothing assumed beyond positivity of the two alphabets. -/
theorem staircasePoly_factor_denomDominant {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd' : ∀ j, d' j = superHom a b j α β)
    {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n) (hnL : n ≤ Lk) (hab : a ≤ b) (hkb : k ≤ b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Q : Polynomial ℝ,
      staircasePoly d k n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
          * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q
        ∧ Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 :=
  RationalFactor.staircasePoly_factor_dual hd' (by rw [hd' 0, superHom_zero]) hL hkn hnL hab hkb
    hβ hα (RationalFactor.duality_of_coeff d d' hkn
      fun m hm => coeff_pencilInv_duality hd hd' hm)

end RationalFactorDual

/-! ## Axiom footprint -/

section AxiomGuards

/-- info: 'EdreiClass.HEInvolution.completeHom_succ_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completeHom_succ_var

/-- info: 'EdreiClass.HEInvolution.elemHom_succ_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms elemHom_succ_var

/-- info: 'EdreiClass.HEInvolution.hGF_mul_eAltGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hGF_mul_eAltGF

/-- info: 'EdreiClass.HEInvolution.sum_completeHom_mul_elemHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_completeHom_mul_elemHom

/-- info: 'EdreiClass.HEInvolution.superGF_mul_rescale_superGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms superGF_mul_rescale_superGF

/-- info: 'EdreiClass.HEInvolution.coeff_pencilInv_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeff_pencilInv_duality

/-- info: 'EdreiClass.HEInvolution.staircasePoly_factor_denomDominant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_factor_denomDominant

end AxiomGuards

end HEInvolution

end EdreiClass
