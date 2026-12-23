import EdreiRecon.LagrangeCoefficients
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Completeness through largest hook length four

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, App. A (`app:spectral-tests`):
`prop:app-automatic-block`, `cor:app-automatic-hook4`, `prop:app-hook4`,
`prop:first-boundary-levels`.

A partition is carried here as a weakly decreasing list of positive parts, so
`h₁₁(λ) = λ₁ + ℓ(λ) - 1` is a computable function of it and the range `h₁₁ ≤ 4` is a
decidable predicate.  `hook4_complete` proves that exactly fifteen nonempty shapes meet
it — the `2^{N-1} - 1` count of the appendix at `N = 5` — ten rectangles and the five
the paper lists, and `sub22_complete` that exactly five lie inside `(2,2)`.  Every
quantifier below is over those predicates, not over an enumeration asserted to be
exhaustive.

`schurOf` is the Jacobi--Trudi determinant `det[d_{λᵢ - i + j}]` of a shape.  A shape
with `h₁₁ ≤ 4` reaches index at most `4`, so the truncated sequence `dh` of `Rectangles`
computes every determinant in range and no coefficient beyond `dhat₄` is needed —
including for `𝒮₍₄₎` and `𝒮₍₃,₃₎`, which are the rectangles `R₁,₄` and `R₂,₃`.  The
closed form of each of the fifteen is derived from the determinant.

**The measure-theoretic input, and what replaces it.**  `prop:app-hook4` closes its
two endpoint cases by identifying the measure: `a = m₁ = 0` gives `μ = δ₀`, hence
`b = c = 0`.  That step is load-bearing and cannot be dropped:
`rect_not_sufficient_at_zero` and `rect_not_sufficient_at_one` exhibit
`(a,b,c) = (0,0,1/2)` and `(1,1,1/2)`, each satisfying all nine rectangle inequalities
of `eq:app-hook4-rectangles` while some straight shape of hook length four is
negative.  What the endpoints do *not* need is the identification of the measure:
`Hausdorff3` collects the ten conditions `∫ pⁱ(1-p)ʲ dμ ≥ 0` with `i + j ≤ 3`
together with `m₁² ≤ m₂`, and `Hausdorff3.eq_zero`, `Hausdorff3.eq_one` force
`m₂` and `m₃` from `m₁` alone by those inequalities.  So `prop_app_hook4` runs on a
finite list of moment inequalities rather than on a measure.

What is taken from the paper and not proved here: that these determinants are the
Schur determinants `𝒮_λ(μ)`; that `dhat2`, `dhat3`, `dhat4` are the
reconstructed coefficients of `eq:dhat-mu`, which is the Lagrange--Bürmann
extraction of `prop:app-Lagrange-coefficients`; and that a probability measure on
`[0,1]` yields a moment triple satisfying `Hausdorff3`.  The refuting family of
`cor:app-automatic-hook4` is the Bernoulli one, whose moment triples `(t,t,t)` are
realized by `μ_t = (1-t)δ₀ + tδ₁`, so that direction is not weakened by
quantifying over `Hausdorff3` instead of over measures.

Sorry-free.
-/

namespace EdreiRecon

/-! ### Shapes, hook length, and containment -/

/-- Consecutive parts weakly decrease. -/
def Decreasing : List ℕ → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => y ≤ x ∧ Decreasing (y :: t)

instance decidableDecreasing : (l : List ℕ) → Decidable (Decreasing l)
  | [] => .isTrue trivial
  | [_] => .isTrue trivial
  | _ :: y :: t =>
    @instDecidableAnd _ _ (Nat.decLe _ _) (decidableDecreasing (y :: t))

@[simp] theorem decreasing_nil : Decreasing [] := trivial

@[simp] theorem decreasing_singleton (x : ℕ) : Decreasing [x] := trivial

@[simp] theorem decreasing_cons_cons (x y : ℕ) (t : List ℕ) :
    Decreasing (x :: y :: t) ↔ y ≤ x ∧ Decreasing (y :: t) := Iff.rfl

/-- A partition presented as a weakly decreasing list of positive parts. -/
def IsShape (l : List ℕ) : Prop := Decreasing l ∧ ∀ x ∈ l, 0 < x

instance (l : List ℕ) : Decidable (IsShape l) :=
  inferInstanceAs (Decidable (Decreasing l ∧ ∀ x ∈ l, 0 < x))

/-- The largest hook length `h₁₁(λ) = λ₁ + ℓ(λ) - 1`. -/
def hook11 (l : List ℕ) : ℕ := l.headI + l.length - 1

/-- `λ ⊆ (kʳ)`: at most `r` parts, each at most `k`. -/
def SubRect (l : List ℕ) (r k : ℕ) : Prop := l.length ≤ r ∧ ∀ x ∈ l, x ≤ k

instance (l : List ℕ) (r k : ℕ) : Decidable (SubRect l r k) :=
  inferInstanceAs (Decidable (l.length ≤ r ∧ ∀ x ∈ l, x ≤ k))

/-- The conjugate partition `λ'`, whose `j`-th part counts the parts of `λ`
exceeding `j`. -/
def conjShape (l : List ℕ) : List ℕ :=
  (List.range l.headI).map fun j => (l.filter fun x => decide (j < x)).length

/-- The fifteen nonempty shapes with `h₁₁ ≤ 4`. -/
def hook4Shapes : List (List ℕ) :=
  [[1], [2], [3], [4],
   [1, 1], [2, 1], [2, 2], [3, 1], [3, 2], [3, 3],
   [1, 1, 1], [2, 1, 1], [2, 2, 1], [2, 2, 2],
   [1, 1, 1, 1]]

/-- The five nonempty shapes contained in the `2×2` square. -/
def sub22Shapes : List (List ℕ) := [[1], [2], [1, 1], [2, 1], [2, 2]]

theorem hook4Shapes_length : hook4Shapes.length = 15 := rfl

/-- Every listed shape is a nonempty partition of largest hook length at most four. -/
theorem hook4Shapes_sound : ∀ l ∈ hook4Shapes, IsShape l ∧ l ≠ [] ∧ hook11 l ≤ 4 := by
  decide

/-- Every nonempty partition of largest hook length at most four is listed: the
enumeration is exhaustive, not merely sound. -/
theorem hook4_complete (l : List ℕ) (hs : IsShape l) (hne : l ≠ []) (hh : hook11 l ≤ 4) :
    l ∈ hook4Shapes := by
  obtain ⟨hchain, hpos⟩ := hs
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨v, tl⟩⟩⟩⟩⟩
  · exact absurd rfl hne
  · have hx : 0 < x := hpos x (by simp)
    simp only [hook11, List.headI, List.length_cons, List.length_nil] at hh
    have hxb : x ≤ 4 := by omega
    interval_cases x <;> simp [hook4Shapes]
  · have hx : 0 < x := hpos x (by simp)
    have hy : 0 < y := hpos y (by simp)
    have hyx : y ≤ x := hchain.1
    simp only [hook11, List.headI, List.length_cons, List.length_nil] at hh
    have hxb : x ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> simp [hook4Shapes]
  · have hx : 0 < x := hpos x (by simp)
    have hy : 0 < y := hpos y (by simp)
    have hz : 0 < z := hpos z (by simp)
    have hyx : y ≤ x := hchain.1
    have hzy : z ≤ y := hchain.2.1
    simp only [hook11, List.headI, List.length_cons, List.length_nil] at hh
    have hxb : x ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp [hook4Shapes]
  · have hx : 0 < x := hpos x (by simp)
    have hy : 0 < y := hpos y (by simp)
    have hz : 0 < z := hpos z (by simp)
    have hw : 0 < w := hpos w (by simp)
    have hyx : y ≤ x := hchain.1
    have hzy : z ≤ y := hchain.2.1
    have hwz : w ≤ z := hchain.2.2.1
    simp only [hook11, List.headI, List.length_cons, List.length_nil] at hh
    have hxb : x ≤ 1 := by omega
    interval_cases x
    interval_cases y
    interval_cases z
    interval_cases w
    simp [hook4Shapes]
  · exfalso
    have hx : 0 < x := hpos x (by simp)
    simp only [hook11, List.headI, List.length_cons] at hh
    omega

/-- `hook4Shapes` is exactly the range `h₁₁ ≤ 4`. -/
theorem mem_hook4Shapes_iff (l : List ℕ) :
    l ∈ hook4Shapes ↔ IsShape l ∧ l ≠ [] ∧ hook11 l ≤ 4 :=
  ⟨fun h => hook4Shapes_sound l h, fun ⟨h1, h2, h3⟩ => hook4_complete l h1 h2 h3⟩

theorem sub22Shapes_sound : ∀ l ∈ sub22Shapes, IsShape l ∧ l ≠ [] ∧ SubRect l 2 2 := by
  intro l hl
  fin_cases hl <;> refine ⟨?_, ?_, ?_⟩ <;> simp [IsShape, SubRect]

/-- Every nonempty partition inside the `2×2` square is listed. -/
theorem sub22_complete (l : List ℕ) (hs : IsShape l) (hne : l ≠ []) (hsub : SubRect l 2 2) :
    l ∈ sub22Shapes := by
  obtain ⟨hchain, hpos⟩ := hs
  obtain ⟨hlen, hle⟩ := hsub
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, tl⟩⟩⟩
  · exact absurd rfl hne
  · have hx : 0 < x := hpos x (by simp)
    have hx2 : x ≤ 2 := hle x (by simp)
    interval_cases x <;> simp [sub22Shapes]
  · have hx : 0 < x := hpos x (by simp)
    have hy : 0 < y := hpos y (by simp)
    have hx2 : x ≤ 2 := hle x (by simp)
    have hy2 : y ≤ 2 := hle y (by simp)
    have hyx : y ≤ x := hchain.1
    interval_cases x <;> interval_cases y <;> simp [sub22Shapes]
  · exfalso; simp only [List.length_cons] at hlen; omega

/-- Containment in `(2,2)` is inherited by the enumeration: the five shapes inside the
square are the first, second, fifth, sixth and seventh of the fifteen. -/
theorem sub22Shapes_subset : ∀ l ∈ sub22Shapes, l ∈ hook4Shapes := by decide

/-- Conjugation permutes the fifteen shapes. -/
theorem conjShape_mem : ∀ l ∈ hook4Shapes, conjShape l ∈ hook4Shapes := by decide

/-! ### The Jacobi--Trudi determinant of a shape -/

/-- `𝒮_λ = det[d_{λᵢ - i + j}]` of a coefficient sequence
against a shape presented as a list of parts.  Rows and columns are indexed from `0`, so
the paper's `λᵢ - i + j` with `i,j` from `1` reads `l.getD i 0 - i + j` here. -/
def schurOf (d : ℤ → ℚ) (l : List ℕ) : ℚ :=
  Matrix.det (Matrix.of fun i j : Fin l.length =>
    d ((l.getD i 0 : ℤ) - (i : ℕ) + (j : ℕ)))

/-- The list-indexed determinant is `Core`'s `jacobiTrudi` at the partition the list
presents, so the enumeration below quantifies over the paper's `𝒮_λ` and not over a
second notion.  The list form is what carries a decidable range `h₁₁ ≤ 4`. -/
theorem schurOf_eq_jacobiTrudi (d : ℤ → ℚ) (l : List ℕ) :
    schurOf d l = jacobiTrudi d (fun i : Fin l.length => (l.getD i 0 : ℤ)) := rfl

variable (a b c : ℚ)

/-- The `4×4` Toeplitz matrix of the truncated sequence at shift one, which is both
the rectangle `R_{4,1}` and the shape `(1^4)`. -/
theorem det_dh_four_one :
    Matrix.det !![(1 : ℚ), a, b, c; 1, 1, a, b; 0, 1, 1, a; 0, 0, 1, 1]
      = a ^ 2 - 3 * a + 2 * b - c + 1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    show (1 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (2 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (3 : Fin 4).succAbove (2 : Fin 3) = 2 from rfl]
  ring

/-- The ninth rectangle of `eq:app-hook4-rectangles`, absent from `Rectangles`. -/
theorem R_four_one : R a b c 4 1 = a ^ 2 - 3 * a + 2 * b - c + 1 := by
  have h : (Matrix.of fun i j : Fin 4 => dh a b c (1 + (j : ℕ) - (i : ℕ)))
      = !![(1 : ℚ), a, b, c; 1, 1, a, b; 0, 1, 1, a; 0, 0, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dh]
  rw [R, toeplitzMinor, h, det_dh_four_one]

/-! ### The closed form of each of the fifteen shapes -/

theorem schurOf_1 : schurOf (dh a b c) [1] = 1 := by simp [schurOf, dh]

theorem schurOf_2 : schurOf (dh a b c) [2] = a := by simp [schurOf, dh]

theorem schurOf_3 : schurOf (dh a b c) [3] = b := by simp [schurOf, dh]

theorem schurOf_4 : schurOf (dh a b c) [4] = c := by simp [schurOf, dh]

theorem schurOf_11 : schurOf (dh a b c) [1, 1] = 1 - a := by
  simp [schurOf, Matrix.det_fin_two, dh]

theorem schurOf_21 : schurOf (dh a b c) [2, 1] = a - b := by
  simp [schurOf, Matrix.det_fin_two, dh]

theorem schurOf_22 : schurOf (dh a b c) [2, 2] = a ^ 2 - b := by
  simp [schurOf, Matrix.det_fin_two, dh]; ring

theorem schurOf_31 : schurOf (dh a b c) [3, 1] = b - c := by
  simp [schurOf, Matrix.det_fin_two, dh]

theorem schurOf_32 : schurOf (dh a b c) [3, 2] = a * b - c := by
  simp [schurOf, Matrix.det_fin_two, dh]; ring

theorem schurOf_33 : schurOf (dh a b c) [3, 3] = b ^ 2 - a * c := by
  simp [schurOf, Matrix.det_fin_two, dh]; ring

theorem schurOf_111 : schurOf (dh a b c) [1, 1, 1] = 1 - 2 * a + b := by
  simp [schurOf, Matrix.det_fin_three, dh]; ring

theorem schurOf_211 : schurOf (dh a b c) [2, 1, 1] = -a ^ 2 + a - b + c := by
  simp [schurOf, Matrix.det_fin_three, dh]; ring

theorem schurOf_221 : schurOf (dh a b c) [2, 2, 1] = a ^ 2 - a * b - b + c := by
  simp [schurOf, Matrix.det_fin_three, dh]; ring

theorem schurOf_222 :
    schurOf (dh a b c) [2, 2, 2] = a ^ 3 - 2 * a * b - a * c + b ^ 2 + c := by
  simp [schurOf, Matrix.det_fin_three, dh]; ring

theorem schurOf_1111 :
    schurOf (dh a b c) [1, 1, 1, 1] = a ^ 2 - 3 * a + 2 * b - c + 1 := by
  have h : (Matrix.of fun i j : Fin ([1, 1, 1, 1] : List ℕ).length =>
        dh a b c ((([1, 1, 1, 1] : List ℕ).getD i 0 : ℤ) - (i : ℕ) + (j : ℕ)))
      = !![(1 : ℚ), a, b, c; 1, 1, a, b; 0, 1, 1, a; 0, 0, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dh]
  rw [schurOf, h, det_dh_four_one]

/-- The rectangular shapes of the enumeration are the rectangle tests of
`eq:app-hook4-rectangles`, so the hypotheses of `prop:app-hook4` and ten of its
conclusions are literally the same determinants. -/
theorem schurOf_rect_eq :
    schurOf (dh a b c) [1] = R a b c 1 1 ∧
    schurOf (dh a b c) [2] = R a b c 1 2 ∧
    schurOf (dh a b c) [3] = R a b c 1 3 ∧
    schurOf (dh a b c) [4] = R a b c 1 4 ∧
    schurOf (dh a b c) [1, 1] = R a b c 2 1 ∧
    schurOf (dh a b c) [2, 2] = R a b c 2 2 ∧
    schurOf (dh a b c) [3, 3] = R a b c 2 3 ∧
    schurOf (dh a b c) [1, 1, 1] = R a b c 3 1 ∧
    schurOf (dh a b c) [2, 2, 2] = R a b c 3 2 ∧
    schurOf (dh a b c) [1, 1, 1, 1] = R a b c 4 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [schurOf_1]; simp [R, toeplitzMinor, dh]
  · rw [schurOf_2, R_one_two]
  · rw [schurOf_3, R_one_three]
  · rw [schurOf_4, R_one_four]
  · rw [schurOf_11, R_two_one]
  · rw [schurOf_22, R_two_two]
  · rw [schurOf_33, R_two_three]
  · rw [schurOf_111, R_three_one]
  · rw [schurOf_222, R_three_two]
  · rw [schurOf_1111, R_four_one]

/-! ### The nine rectangle hypotheses of `prop:app-hook4` -/

/-- Nonnegativity of the nine nontrivial rectangle tests of `eq:app-hook4-rectangles`.
The tenth pair `(r,k)=(1,1)` gives `R₁,₁ = dhat₁ = 1` and is no test. -/
structure RectNonneg (a b c : ℚ) : Prop where
  r12 : 0 ≤ a
  r21 : 0 ≤ 1 - a
  r13 : 0 ≤ b
  r22 : 0 ≤ a ^ 2 - b
  r31 : 0 ≤ 1 - 2 * a + b
  r14 : 0 ≤ c
  r23 : 0 ≤ b ^ 2 - a * c
  r32 : 0 ≤ a ^ 3 - 2 * a * b - a * c + b ^ 2 + c
  r41 : 0 ≤ a ^ 2 - 3 * a + 2 * b - c + 1

/-- The bundle is the paper's list of rectangles, restated through their closed forms. -/
theorem rectNonneg_iff :
    RectNonneg a b c ↔
      (0 ≤ R a b c 1 2 ∧ 0 ≤ R a b c 2 1 ∧ 0 ≤ R a b c 1 3 ∧ 0 ≤ R a b c 2 2 ∧
        0 ≤ R a b c 3 1 ∧ 0 ≤ R a b c 1 4 ∧ 0 ≤ R a b c 2 3 ∧ 0 ≤ R a b c 3 2 ∧
        0 ≤ R a b c 4 1) := by
  rw [R_one_two, R_two_one, R_one_three, R_two_two, R_three_one, R_one_four, R_two_three,
    R_three_two, R_four_one]
  constructor
  · intro h
    exact ⟨h.r12, h.r21, h.r13, h.r22, h.r31, h.r14, h.r23, h.r32, h.r41⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### `prop:app-hook4`, interior and endpoints -/

/-- The interior case `0<a<1`, which needs no input beyond the nine rectangles: every
one of the fifteen shapes is nonnegative.  The five non-rectangular ones come from
`first_boundary_levels_interior`, which runs the paper's chain `eq:app-ab-region`,
`eq:app-c-upper`, `eq:app-c-lower`, `eq:app-factor-211`, `eq:app-factor-221`. -/
theorem hook4_nonneg_interior (hr : RectNonneg a b c) (ha : 0 < a) (ha1 : a < 1)
    (l : List ℕ) (hl : l ∈ hook4Shapes) : 0 ≤ schurOf (dh a b c) l := by
  have hfive := first_boundary_levels_interior a b c ha ha1 hr.r13
    (by rw [R_two_two]; exact hr.r22) (by rw [R_three_one]; exact hr.r31)
    (by rw [R_two_three]; exact hr.r23) (by rw [R_three_two]; exact hr.r32)
  obtain ⟨e21, e31, e32, e211, e221⟩ := hfive
  rw [S21_eq] at e21
  rw [S31_eq] at e31
  rw [S32_eq] at e32
  rw [S211_eq] at e211
  rw [S221_eq] at e221
  fin_cases hl
  · rw [schurOf_1]; norm_num
  · rw [schurOf_2]; exact hr.r12
  · rw [schurOf_3]; exact hr.r13
  · rw [schurOf_4]; exact hr.r14
  · rw [schurOf_11]; exact hr.r21
  · rw [schurOf_21]; exact e21
  · rw [schurOf_22]; exact hr.r22
  · rw [schurOf_31]; exact e31
  · rw [schurOf_32]; exact e32
  · rw [schurOf_33]; exact hr.r23
  · rw [schurOf_111]; exact hr.r31
  · rw [schurOf_211]; exact e211
  · rw [schurOf_221]; exact e221
  · rw [schurOf_222]; exact hr.r32
  · rw [schurOf_1111]; exact hr.r41

/-- The endpoint `a=0`, at the forced coefficients `b = c = 0`: every shape vanishes. -/
theorem hook4_nonneg_at_zero (l : List ℕ) (hl : l ∈ hook4Shapes) :
    schurOf (dh 0 0 0) l = 0 ∨ schurOf (dh 0 0 0) l = 1 := by
  fin_cases hl
  · right; rw [schurOf_1]
  · left; rw [schurOf_2]
  · left; rw [schurOf_3]
  · left; rw [schurOf_4]
  · right; rw [schurOf_11]; norm_num
  · left; rw [schurOf_21]; norm_num
  · left; rw [schurOf_22]; norm_num
  · left; rw [schurOf_31]; norm_num
  · left; rw [schurOf_32]; norm_num
  · left; rw [schurOf_33]; norm_num
  · right; rw [schurOf_111]; norm_num
  · left; rw [schurOf_211]; norm_num
  · left; rw [schurOf_221]; norm_num
  · left; rw [schurOf_222]; norm_num
  · right; rw [schurOf_1111]; norm_num

theorem hook4_nonneg_zero (l : List ℕ) (hl : l ∈ hook4Shapes) : 0 ≤ schurOf (dh 0 0 0) l := by
  rcases hook4_nonneg_at_zero l hl with h | h
  · exact le_of_eq h.symm
  · rw [h]; norm_num

/-- The endpoint `a=1`, at the forced coefficients `b=c=1`. -/
theorem hook4_nonneg_one (l : List ℕ) (hl : l ∈ hook4Shapes) : 0 ≤ schurOf (dh 1 1 1) l := by
  fin_cases hl
  · rw [schurOf_1]; norm_num
  · rw [schurOf_2]; norm_num
  · rw [schurOf_3]; norm_num
  · rw [schurOf_4]; norm_num
  · rw [schurOf_11]; norm_num
  · rw [schurOf_21]; norm_num
  · rw [schurOf_22]; norm_num
  · rw [schurOf_31]; norm_num
  · rw [schurOf_32]; norm_num
  · rw [schurOf_33]; norm_num
  · rw [schurOf_111]; norm_num
  · rw [schurOf_211]; norm_num
  · rw [schurOf_221]; norm_num
  · rw [schurOf_222]; norm_num
  · rw [schurOf_1111]; norm_num

/-! ### The endpoints are not reachable from the rectangles alone -/

/-- At `a=0` the rectangles force `b=0` — `R₁,₃ = b ≥ 0` and `R₂,₂ = -b ≥ 0` — but leave
`c` free in `[0,1]`, and `𝒮₍₃,₁₎ = b - c` is then negative.  So the endpoint step of
`prop:app-hook4` cannot be replaced by an argument in `a,b,c` alone. -/
theorem rect_not_sufficient_at_zero :
    RectNonneg 0 0 (1 / 2) ∧ schurOf (dh 0 0 (1 / 2)) [3, 1] < 0 ∧
      schurOf (dh 0 0 (1 / 2)) [3, 2] < 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [schurOf_31, schurOf_32]

/-- At `a=1` the rectangles force `b=1` — `R₂,₂ = 1 - b ≥ 0` and `R₃,₁ = b - 1 ≥ 0` — but
again leave `c` free, and `𝒮₍₂,₁,₁₎ = c - 1` is then negative. -/
theorem rect_not_sufficient_at_one :
    RectNonneg 1 1 (1 / 2) ∧ schurOf (dh 1 1 (1 / 2)) [2, 1, 1] < 0 ∧
      schurOf (dh 1 1 (1 / 2)) [2, 2, 1] < 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [schurOf_211, schurOf_221]

/-! ### The Hausdorff conditions through order three -/

/-- The ten conditions `∫₀¹ pⁱ(1-p)ʲ dμ ≥ 0` with `i + j ≤ 3`, together with the
variance inequality `m₁² ≤ m₂`.  Each is an elementary consequence of `0 ≤ p ≤ 1` on
the support; that a probability measure on `[0,1]` satisfies them is the input taken from
the paper.  These replace the identification `μ = δ₀` in the endpoint cases. -/
structure Hausdorff3 (m₁ m₂ m₃ : ℚ) : Prop where
  /-- `∫ p dμ ≥ 0`. -/
  p1 : 0 ≤ m₁
  /-- `∫ (1-p) dμ ≥ 0`. -/
  q1 : m₁ ≤ 1
  /-- `∫ p² dμ ≥ 0`. -/
  p2 : 0 ≤ m₂
  /-- `∫ p(1-p) dμ ≥ 0`. -/
  pq : m₂ ≤ m₁
  /-- `∫ (1-p)² dμ ≥ 0`. -/
  q2 : 0 ≤ 1 - 2 * m₁ + m₂
  /-- `∫ p³ dμ ≥ 0`. -/
  p3 : 0 ≤ m₃
  /-- `∫ p²(1-p) dμ ≥ 0`. -/
  p2q : m₃ ≤ m₂
  /-- `∫ p(1-p)² dμ ≥ 0`. -/
  pq2 : 0 ≤ m₁ - 2 * m₂ + m₃
  /-- `∫ (1-p)³ dμ ≥ 0`. -/
  q3 : 0 ≤ 1 - 3 * m₁ + 3 * m₂ - m₃
  /-- `(∫ p dμ)² ≤ ∫ p² dμ`, the variance inequality. -/
  var : m₁ ^ 2 ≤ m₂

variable {m₁ m₂ m₃ : ℚ}

/-- At `m_1=0` the Hausdorff conditions force `m₂ = m₃ = 0`, hence `b = c = 0`, without
identifying the measure. -/
theorem Hausdorff3.eq_zero (h : Hausdorff3 m₁ m₂ m₃) (h1 : m₁ = 0) : m₂ = 0 ∧ m₃ = 0 := by
  have h2 : m₂ = 0 := le_antisymm (h1 ▸ h.pq) h.p2
  exact ⟨h2, le_antisymm (h2 ▸ h.p2q) h.p3⟩

/-- At `m_1=1` the Hausdorff conditions force `m₂ = m₃ = 1`, hence `b=c=1`. -/
theorem Hausdorff3.eq_one (h : Hausdorff3 m₁ m₂ m₃) (h1 : m₁ = 1) : m₂ = 1 ∧ m₃ = 1 := by
  have hq2 := h.q2
  have hpq2 := h.pq2
  have h2 : m₂ = 1 := le_antisymm (h1 ▸ h.pq) (by rw [h1] at hq2; linarith)
  refine ⟨h2, le_antisymm (h2 ▸ h.p2q) ?_⟩
  rw [h1, h2] at hpq2; linarith

/-- The Bernoulli moment triple of `μ_t = (1-t)δ₀ + tδ₁`. -/
theorem hausdorff3_bernoulli (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Hausdorff3 t t t := by
  refine ⟨h0, h1, h0, le_refl t, by linarith, h0, le_refl t, by linarith, by linarith, ?_⟩
  nlinarith

/-! ### The reconstructed sequence in the moments -/

/-- The truncated reconstructed sequence at a moment triple: `dhat₂ = m₁`,
`dhat₃ = (3m₁² - m₂)/2`, `dhat₄ = (8m₁³ - 6m₁m₂ + m₃)/3` of
`eq:app-first-coefficients`.  A shape with `h₁₁ ≤ 4` reaches index at most `4`, so
these three coefficients compute every determinant in range. -/
def dhatSeq (m₁ m₂ m₃ : ℚ) : ℤ → ℚ := dh (dhat2 m₁) (dhat3 m₁ m₂) (dhat4 m₁ m₂ m₃)

theorem dhatSeq_zero : dhatSeq 0 0 0 = dh 0 0 0 := by
  simp [dhatSeq, dhat2, dhat3, dhat4]

theorem dhatSeq_one : dhatSeq 1 1 1 = dh 1 1 1 := by
  norm_num [dhatSeq, dhat2, dhat3, dhat4]

/-! ### `prop:app-automatic-block` -/

/-- `prop:app-automatic-block`'s five closed forms, each derived from the Jacobi--Trudi
determinant of `eq:app-first-coefficients` rather than transcribed. -/
theorem app_automatic_block :
    schurOf (dhatSeq m₁ m₂ m₃) [1] = 1 ∧
    schurOf (dhatSeq m₁ m₂ m₃) [2] = m₁ ∧
    schurOf (dhatSeq m₁ m₂ m₃) [1, 1] = 1 - m₁ ∧
    2 * schurOf (dhatSeq m₁ m₂ m₃) [2, 1] = m₂ - m₁ ^ 2 + 2 * m₁ * (1 - m₁) ∧
    2 * schurOf (dhatSeq m₁ m₂ m₃) [2, 2] = m₂ - m₁ ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [dhatSeq, schurOf_1, schurOf_2, schurOf_11, schurOf_21, schurOf_22,
      dhat2, dhat3, dhat4] <;>
    ring

/-- `eq:app-obstruction-3`: `2𝒮₍₃₎ = 3m₁² - m₂`. -/
theorem app_obstruction_3 : 2 * schurOf (dhatSeq m₁ m₂ m₃) [3] = 3 * m₁ ^ 2 - m₂ := by
  simp only [dhatSeq, schurOf_3, dhat3]; ring

/-- `eq:app-obstruction-111`: `2𝒮₍₁³₎ = 2 - 4m₁ + 3m₁² - m₂`. -/
theorem app_obstruction_111 :
    2 * schurOf (dhatSeq m₁ m₂ m₃) [1, 1, 1] = 2 - 4 * m₁ + 3 * m₁ ^ 2 - m₂ := by
  simp only [dhatSeq, schurOf_111, dhat2, dhat3]; ring

/-- `eq:app-automatic-square`: every shape inside the `2×2` square is nonnegative for
every moment triple with `0 ≤ m₁ ≤ 1` and `m₁² ≤ m₂`.  The quantifier is over the
predicate `SubRect`, with `sub22_complete` supplying exhaustiveness of the enumeration it
is decided by; `m₂ ≤ m₁` is not needed. -/
theorem app_automatic_square (hm0 : 0 ≤ m₁) (hm1 : m₁ ≤ 1) (hvar : m₁ ^ 2 ≤ m₂)
    (l : List ℕ) (hs : IsShape l) (hne : l ≠ []) (hsub : SubRect l 2 2) :
    0 ≤ schurOf (dhatSeq m₁ m₂ m₃) l := by
  have hl := sub22_complete l hs hne hsub
  obtain ⟨e1, e2, e11, e21, e22⟩ := app_automatic_block (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  fin_cases hl
  · rw [e1]; norm_num
  · rw [e2]; exact hm0
  · rw [e11]; linarith
  · nlinarith [e21]
  · nlinarith [e22]

/-! ### `cor:app-automatic-hook4` -/

/-- A shape is *automatic* when its determinant is nonnegative at every moment triple
satisfying the Hausdorff conditions.  Every probability measure on `[0,1]` gives such a
triple, so this is at least as strong as the paper's quantifier over measures; the
Bernoulli triples used to refute it are realized by measures, so it is no weaker either. -/
def Automatic (l : List ℕ) : Prop :=
  ∀ m₁ m₂ m₃ : ℚ, Hausdorff3 m₁ m₂ m₃ → 0 ≤ schurOf (dhatSeq m₁ m₂ m₃) l

/-- `cor:app-automatic-hook4`: through largest hook length four, the automatic shapes are
exactly those inside the `2×2` square. -/
theorem cor_app_automatic_hook4 (l : List ℕ) (hs : IsShape l) (hne : l ≠ [])
    (hh : hook11 l ≤ 4) : Automatic l ↔ SubRect l 2 2 := by
  constructor
  · intro hauto
    by_contra hsub
    have hl := hook4_complete l hs hne hh
    -- the ten shapes with `h₁₁ ≤ 4` outside the square, each with a Bernoulli witness
    fin_cases hl
    · exact hsub ⟨by norm_num, by decide⟩
    · exact hsub ⟨by norm_num, by decide⟩
    · exact absurd (hauto (1 / 4) (1 / 4) (1 / 4)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_3, dhat3])
    · exact absurd (hauto (1 / 3) (1 / 3) (1 / 3)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_4, dhat4])
    · exact hsub ⟨by norm_num, by decide⟩
    · exact hsub ⟨by norm_num, by decide⟩
    · exact hsub ⟨by norm_num, by decide⟩
    · exact absurd (hauto (1 / 4) (1 / 4) (1 / 4)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_31, dhat3, dhat4])
    · exact absurd (hauto (1 / 4) (1 / 4) (1 / 4)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_32, dhat2, dhat3, dhat4])
    · exact absurd (hauto (1 / 6) (1 / 6) (1 / 6)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_33, dhat2, dhat3, dhat4])
    · exact absurd (hauto (3 / 4) (3 / 4) (3 / 4)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_111, dhat2, dhat3])
    · exact absurd (hauto (3 / 4) (3 / 4) (3 / 4)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_211, dhat2, dhat3, dhat4])
    · exact absurd (hauto (3 / 4) (3 / 4) (3 / 4)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_221, dhat2, dhat3, dhat4])
    · exact absurd (hauto (5 / 6) (5 / 6) (5 / 6)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_222, dhat2, dhat3, dhat4])
    · exact absurd (hauto (2 / 3) (2 / 3) (2 / 3)
        (hausdorff3_bernoulli _ (by norm_num) (by norm_num)))
        (by norm_num [dhatSeq, schurOf_1111, dhat2, dhat3, dhat4])
  · intro hsub n₁ n₂ n₃ hn
    exact app_automatic_square hn.p1 hn.q1 hn.var l hs hne hsub

/-! ### `prop:app-hook4` and `prop:first-boundary-levels` -/

/-- `prop:app-hook4`.  With the nine rectangle tests of `eq:app-hook4-rectangles`
nonnegative at the reconstructed coefficients of a moment triple obeying the Hausdorff
conditions, every shape of largest hook length at most four is nonnegative.  The three
cases are `a=0`, `0<a<1`, `a=1`; only the two endpoints consume the moment hypotheses,
and by `rect_not_sufficient_at_zero`/`rect_not_sufficient_at_one` they must. -/
theorem prop_app_hook4 (hm : Hausdorff3 m₁ m₂ m₃)
    (hr : RectNonneg (dhat2 m₁) (dhat3 m₁ m₂) (dhat4 m₁ m₂ m₃))
    (l : List ℕ) (hs : IsShape l) (hne : l ≠ []) (hh : hook11 l ≤ 4) :
    0 ≤ schurOf (dhatSeq m₁ m₂ m₃) l := by
  have hl := hook4_complete l hs hne hh
  rcases lt_trichotomy m₁ 0 with h | h | h
  · exact absurd hm.p1 (not_le.mpr h)
  · obtain ⟨h2, h3⟩ := hm.eq_zero h
    rw [show dhatSeq m₁ m₂ m₃ = dhatSeq 0 0 0 by rw [h, h2, h3], dhatSeq_zero]
    exact hook4_nonneg_zero l hl
  · rcases lt_trichotomy m₁ 1 with h1 | h1 | h1
    · exact hook4_nonneg_interior _ _ _ hr h h1 l hl
    · obtain ⟨h2, h3⟩ := hm.eq_one h1
      rw [show dhatSeq m₁ m₂ m₃ = dhatSeq 1 1 1 by rw [h1, h2, h3], dhatSeq_one]
      exact hook4_nonneg_one l hl
    · exact absurd hm.q1 (not_le.mpr h1)

/-- `prop:first-boundary-levels`: nonnegativity of every moment-derived *rectangular*
Schur determinant of hook length at most four implies nonnegativity of every straight one.
The hypothesis quantifies over the rectangles rather than listing them. -/
theorem prop_first_boundary_levels (hm : Hausdorff3 m₁ m₂ m₃)
    (hrect : ∀ r k : ℕ, 1 ≤ r → 1 ≤ k → r + k ≤ 5 →
      0 ≤ R (dhat2 m₁) (dhat3 m₁ m₂) (dhat4 m₁ m₂ m₃) r k)
    (l : List ℕ) (hs : IsShape l) (hne : l ≠ []) (hh : hook11 l ≤ 4) :
    0 ≤ schurOf (dhatSeq m₁ m₂ m₃) l := by
  refine prop_app_hook4 hm ((rectNonneg_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    l hs hne hh
  · exact hrect 1 2 (by norm_num) (by norm_num) (by norm_num)
  · exact hrect 2 1 (by norm_num) (by norm_num) (by norm_num)
  · exact hrect 1 3 (by norm_num) (by norm_num) (by norm_num)
  · exact hrect 2 2 (by norm_num) (by norm_num) (by norm_num)
  · exact hrect 3 1 (by norm_num) (by norm_num) (by norm_num)
  · exact hrect 1 4 (by norm_num) (by norm_num) (by norm_num)
  · exact hrect 2 3 (by norm_num) (by norm_num) (by norm_num)
  · exact hrect 3 2 (by norm_num) (by norm_num) (by norm_num)
  · exact hrect 4 1 (by norm_num) (by norm_num) (by norm_num)

/-! ### `lem:app-Bernoulli` -/

/-- The reconstructed sequence of `μ_t = (1-t)δ₀ + tδ₁`, whose moments are all
`t`. -/
def bern (t : ℚ) : ℤ → ℚ := dhatSeq t t t

theorem bern_eq (t : ℚ) :
    bern t = dh t ((3 * t ^ 2 - t) / 2) ((8 * t ^ 3 - 6 * t ^ 2 + t) / 3) := by
  have h2 : dhat2 t = t := rfl
  have h3 : dhat3 t t = (3 * t ^ 2 - t) / 2 := rfl
  have h4 : dhat4 t t t = (8 * t ^ 3 - 6 * t ^ 2 + t) / 3 := by
    simp only [dhat4]; ring
  unfold bern dhatSeq
  rw [h2, h3, h4]

/-- The five entries of the table in `lem:app-Bernoulli`, each computed from the
Jacobi--Trudi determinant rather than transcribed.  `𝒮₍₄₎` and
`𝒮₍₃,₃₎` need only `dhat₄`, since a shape of largest hook length four
reaches index four. -/
theorem bernoulli_table (t : ℚ) :
    schurOf (bern t) [3] = t * (3 * t - 1) / 2 ∧
    schurOf (bern t) [4] = t * (2 * t - 1) * (4 * t - 1) / 3 ∧
    schurOf (bern t) [3, 1] = t * (1 - t) * (16 * t - 5) / 6 ∧
    schurOf (bern t) [3, 2] = t * (1 - t) * (7 * t - 2) / 6 ∧
    schurOf (bern t) [3, 3] = t ^ 2 * (1 - t) * (5 * t - 1) / 12 := by
  rw [bern_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [schurOf_3]; ring
  · rw [schurOf_4]; ring
  · rw [schurOf_31]; ring
  · rw [schurOf_32]; ring
  · rw [schurOf_33]; ring

/-! Conjugation on the fifteen shapes, computed from `conjShape`. -/

@[simp] theorem conjShape_1 : conjShape [1] = [1] := rfl
@[simp] theorem conjShape_2 : conjShape [2] = [1, 1] := rfl
@[simp] theorem conjShape_3 : conjShape [3] = [1, 1, 1] := rfl
@[simp] theorem conjShape_4 : conjShape [4] = [1, 1, 1, 1] := rfl
@[simp] theorem conjShape_11 : conjShape [1, 1] = [2] := rfl
@[simp] theorem conjShape_21 : conjShape [2, 1] = [2, 1] := rfl
@[simp] theorem conjShape_22 : conjShape [2, 2] = [2, 2] := rfl
@[simp] theorem conjShape_31 : conjShape [3, 1] = [2, 1, 1] := rfl
@[simp] theorem conjShape_32 : conjShape [3, 2] = [2, 2, 1] := rfl
@[simp] theorem conjShape_33 : conjShape [3, 3] = [2, 2, 2] := rfl
@[simp] theorem conjShape_111 : conjShape [1, 1, 1] = [3] := rfl
@[simp] theorem conjShape_211 : conjShape [2, 1, 1] = [3, 1] := rfl
@[simp] theorem conjShape_221 : conjShape [2, 2, 1] = [3, 2] := rfl
@[simp] theorem conjShape_222 : conjShape [2, 2, 2] = [3, 3] := rfl
@[simp] theorem conjShape_1111 : conjShape [1, 1, 1, 1] = [4] := rfl

/-- Conjugation is an involution on the fifteen shapes. -/
theorem conjShape_involutive : ∀ l ∈ hook4Shapes, conjShape (conjShape l) = l := by decide

/-- `eq:app-Bernoulli-conjugation`: `𝒮_{λ'}(μ_t) = 𝒮_λ(μ_{1-t})`, proved shape by shape over
`ℚ` for every shape of largest
hook length at most four. -/
theorem bernoulli_conjugation (t : ℚ) (l : List ℕ) (hl : l ∈ hook4Shapes) :
    schurOf (bern t) (conjShape l) = schurOf (bern (1 - t)) l := by
  simp only [bern_eq]
  fin_cases hl <;>
    simp only [conjShape_1, conjShape_2, conjShape_3, conjShape_4, conjShape_11,
      conjShape_21, conjShape_22, conjShape_31, conjShape_32, conjShape_33,
      conjShape_111, conjShape_211, conjShape_221, conjShape_222, conjShape_1111,
      schurOf_1, schurOf_2, schurOf_3, schurOf_4, schurOf_11, schurOf_21, schurOf_22,
      schurOf_31, schurOf_32, schurOf_33, schurOf_111, schurOf_211, schurOf_221,
      schurOf_222, schurOf_1111] <;>
    ring

/-- The Bernoulli triples used to refute the ten shapes outside the square are moment
triples of genuine probability measures, so `cor_app_automatic_hook4` is not weakened by
quantifying over `Hausdorff3`. -/
theorem bernoulli_witnesses :
    schurOf (bern (1 / 4)) [3] < 0 ∧ schurOf (bern (1 / 3)) [4] < 0 ∧
    schurOf (bern (1 / 4)) [3, 1] < 0 ∧ schurOf (bern (1 / 4)) [3, 2] < 0 ∧
    schurOf (bern (1 / 6)) [3, 3] < 0 ∧ schurOf (bern (3 / 4)) [1, 1, 1] < 0 ∧
    schurOf (bern (3 / 4)) [2, 1, 1] < 0 ∧ schurOf (bern (3 / 4)) [2, 2, 1] < 0 ∧
    schurOf (bern (5 / 6)) [2, 2, 2] < 0 ∧ schurOf (bern (2 / 3)) [1, 1, 1, 1] < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [bern_eq, schurOf_3, schurOf_4, schurOf_31, schurOf_32, schurOf_33,
      schurOf_111, schurOf_211, schurOf_221, schurOf_222, schurOf_1111]

/-! ### Axiom footprint -/

/-- info: 'EdreiRecon.hook4_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hook4_complete

/-- info: 'EdreiRecon.prop_app_hook4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_app_hook4

/-- info: 'EdreiRecon.prop_first_boundary_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_first_boundary_levels

/-- info: 'EdreiRecon.cor_app_automatic_hook4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cor_app_automatic_hook4

/-- info: 'EdreiRecon.app_automatic_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms app_automatic_block

/-- info: 'EdreiRecon.rect_not_sufficient_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rect_not_sufficient_at_zero

/-- info: 'EdreiRecon.bernoulli_conjugation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bernoulli_conjugation

end EdreiRecon
