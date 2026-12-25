/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.MixedTerminal

/-!
# `app:cutoffs`: `eq:short-group` and `A_y J_y = 0` on the normalized arrays

The triple of grid legs `(R - i) s`, `(R - j) s`, `(i + j) s` of `eq:polarized` at total `2 R s`.
With no earlier direct term and no direct post at the three legs, it reads

`(a_i + a_j) b_{i+j} + (b_i + b_j) a_{i+j} = a_i b_j + a_j b_i`,

`a_i = A_{R-i}`, `b_i = J_{R-i}`.  At `i + j < R` this is `eq:short-group`; at `i + j = R` it is
the disjointness of the two lists.  With the skewness of `J` this gives three of the hypotheses of
`short_group_cycle`.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- `A_y = X_{y s, (R-y) s}`. -/
def gridA (X : ℕ → ℕ → HField) (R s y : ℕ) : HField := X (y * s) ((R - y) * s)

/-- `J_y = Y_{y s, (R-y) s}`. -/
def gridJ (Y : ℕ → ℕ → HField) (R s y : ℕ) : HField := Y (y * s) ((R - y) * s)

/-- The leg `x` has no earlier direct term and no direct post below `b`, `c`. -/
structure CleanLeg (X : ℕ → ℕ → HField) (R s γ x b c : ℕ) : Prop where
  lower : ∀ l < R, x ≤ l → X (x * s) ((l - x) * s) = 0
  post : ∀ q ≤ max b c, R * s + γ < x * s + q → X (x * s) q = 0

/-- A clean grid leg is its term at the score `R`. -/
theorem legTerm_clean {R s γ x b c : ℕ} (γs : γ < s) (xR : x ≤ R)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (clean : CleanLeg X R s γ x b c) (bR : (R - x) * s ≤ b) (cR : (R - x) * s ≤ c) :
    legTerm X Y (x * s) b c
      = gridA X R s x * (Y (b - (R - x) * s) c + Y (c - (R - x) * s) b) := by
  have part : ∀ (g : ℕ → HField) (d : ℕ), d ≤ max b c → (R - x) * s ≤ d →
      ∑ q ∈ range (d + 1), X (x * s) q * g q = gridA X R s x * g ((R - x) * s) := by
    intro g d dbc Rd
    have e : ∑ q ∈ range (d + 1), X (x * s) q * g q
        = ∑ q ∈ range (d + 1), (if x * s + q ≤ R * s + γ then X (x * s) q * g q else 0) := by
      refine sum_congr rfl fun q hq => ?_
      have qd := mem_range.1 hq
      split_ifs with le
      · rfl
      · rw [clean.post q (by omega) (by omega), zero_mul]
    rw [e, direct_single γs xR grid clean.lower g d, ite_eq_left Rd, gridA]
  unfold legTerm
  rw [part (fun q => Y (b - q) c) b (le_max_left _ _) bR,
    part (fun q => Y (c - q) b) c (le_max_right _ _) cR, mul_add]

/-- **The grid triple at `2 R s`**: `eq:short-group`, for `i + j ≤ R`. -/
theorem grid_triple (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ i j : ℕ} (γs : γ < s)
    (ij : i + j ≤ R) (RN : R * s ≤ N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (c₁ : CleanLeg X R s γ (R - i) ((R - j) * s) ((i + j) * s))
    (c₂ : CleanLeg X R s γ (R - j) ((i + j) * s) ((R - i) * s))
    (c₃ : CleanLeg X R s γ (i + j) ((R - i) * s) ((R - j) * s)) :
    let a := fun k => gridA X R s (R - k)
    let b := fun k => gridJ Y R s (R - k)
    (a i + a j) * b (i + j) + (b i + b j) * a (i + j) = a i * b j + a j * b i := by
  intro a b
  have le : ∀ k, k ≤ R → k * s ≤ N := fun k kR => (Nat.mul_le_mul_right s kR).trans RN
  have sub : ∀ p q : ℕ, q ≤ p → p * s - q * s = (p - q) * s := fun p q _ =>
    (Nat.sub_mul p q s).symm
  have mono : ∀ p q : ℕ, p ≤ q → p * s ≤ q * s := fun p q pq => Nat.mul_le_mul_right s pq
  have e := legTerm_sum H (a := (R - i) * s) (b := (R - j) * s) (c := (i + j) * s)
    (le _ (by omega)) (le _ (by omega)) (le _ ij)
  have r₁ : R - (R - i) = i := by omega
  have r₂ : R - (R - j) = j := by omega
  have r₃ : R - (i + j) = R - i - j := by omega
  rw [legTerm_clean γs (by omega) grid c₁ (by rw [r₁]; exact mono _ _ (by omega))
      (by rw [r₁]; exact mono _ _ (by omega)),
    legTerm_clean γs (by omega) grid c₂ (by rw [r₂]; exact mono _ _ (by omega))
      (by rw [r₂]; exact mono _ _ (by omega)),
    legTerm_clean γs ij grid c₃ (by rw [r₃]; exact mono _ _ (by omega))
      (by rw [r₃]; exact mono _ _ (by omega)),
    r₁, r₂, r₃, sub _ _ (show i ≤ R - j by omega), sub _ _ (show i ≤ i + j by omega),
    sub _ _ (show j ≤ i + j by omega), sub _ _ (show j ≤ R - i by omega),
    sub _ _ (show R - i - j ≤ R - i by omega), sub _ _ (show R - i - j ≤ R - j by omega),
    show i + j - i = j by omega, show i + j - j = i by omega,
    show R - i - (R - i - j) = j by omega, show R - j - (R - i - j) = i by omega,
    show R - j - i = R - i - j by omega, show R - i - j = R - i - j from rfl] at e
  -- the values of `J`
  have J : ∀ k, k ≤ R → Y (k * s) ((R - k) * s) = b (R - k) := fun k kR => by
    change _ = gridJ Y R s (R - (R - k))
    rw [show R - (R - k) = k by omega, gridJ]
  have skewJ : ∀ k, k ≤ R → Y (k * s) ((R - k) * s) = -b k := fun k kR => by
    change _ = -gridJ Y R s (R - k)
    rw [H.Y_skew, gridJ, show R - (R - k) = k by omega]
  have e1 : Y ((R - i - j) * s) ((i + j) * s) = b (i + j) := by
    change _ = gridJ Y R s (R - (i + j))
    rw [gridJ, r₃, show R - (R - i - j) = i + j by omega]
  have e2 : Y (j * s) ((R - j) * s) = -b j := skewJ j (by omega)
  have e3 : Y (i * s) ((R - i) * s) = -b i := skewJ i (by omega)
  have e4 : Y ((R - j - i) * s) ((i + j) * s) = b (i + j) := by
    rw [show R - j - i = R - i - j by omega, e1]
  have A3 : gridA X R s (i + j) = -a (i + j) := by
    change _ = -gridA X R s (R - (i + j))
    unfold gridA
    rw [H.X_skew, show R - (R - (i + j)) = i + j by omega]
  have A1 : gridA X R s (R - i) = a i := rfl
  have A2 : gridA X R s (R - j) = a j := rfl
  rw [A1, A2, A3] at e
  simp only [show R - i - j = R - j - i by omega, e4, e2, e3] at e
  linear_combination e

/-- **`A_y J_y = 0`** from the triple `(R, y, R - y)`. -/
theorem grid_disjoint (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ i : ℕ} (γs : γ < s)
    (iR : i ≤ R) (RN : R * s ≤ N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (c₁ : CleanLeg X R s γ (R - i) (i * s) (R * s))
    (c₂ : CleanLeg X R s γ i (R * s) ((R - i) * s))
    (c₃ : CleanLeg X R s γ R ((R - i) * s) (i * s)) :
    gridA X R s (R - i) * gridJ Y R s (R - i) = 0 := by
  have e := grid_triple H (i := i) (j := R - i) γs (by omega) RN grid
    (by rwa [show R - (R - i) = i by omega, show i + (R - i) = R by omega])
    (by rwa [show R - (R - i) = i by omega, show i + (R - i) = R by omega])
    (by rwa [show R - (R - i) = i by omega, show i + (R - i) = R by omega])
  simp only [show R - (R - i) = i by omega, show i + (R - i) = R by omega, Nat.sub_self] at e
  have a0 : gridA X R s 0 = 0 := by
    unfold gridA
    rw [Nat.zero_mul, H.X_row]
  have skewA : gridA X R s i = -gridA X R s (R - i) := by
    unfold gridA
    rw [H.X_skew, show R - (R - i) = i by omega]
  have skewJ : gridJ Y R s i = -gridJ Y R s (R - i) := by
    unfold gridJ
    rw [H.Y_skew, show R - (R - i) = i by omega]
  rw [a0, skewA, skewJ] at e
  have two : (2 : HField) * (gridA X R s (R - i) * gridJ Y R s (R - i)) = 0 := by
    linear_combination e
  exact (mul_eq_zero.1 two).resolve_left two_ne_zero

/-- **The hypotheses of the high protected choice from the arrays.**  Given clean legs at the
protected positions, the first nonzero distance `w`, the pivot, and the repetition of `J`. -/
theorem shortGroup_of_arrays (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ L w : ℕ} (γs : γ < s)
    (large : 3 * L + 1 ≤ R) (RN : R * s ≤ N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (clean : ∀ x, 0 < x → x ≤ R → (¬L ∣ x ∨ R - L < x) → ∀ b c, b ≤ R * s → c ≤ R * s →
      CleanLeg X R s γ x b c)
    (w0 : 0 < w) (wL : w < L) (bw : gridJ Y R s (R - w) ≠ 0)
    (first : ∀ i, 0 < i → i < w → gridJ Y R s (R - i) = 0)
    (pivot : gridA X R s (R - 1) ≠ 0)
    (rep : ∀ i, 0 < i → i + L < R → (L ∣ R → ¬L ∣ i) →
      gridJ Y R s (R - (i + L)) = gridJ Y R s (R - i)) :
    ShortGroup L R w (fun k => gridA X R s (R - k)) (fun k => gridJ Y R s (R - k)) := by
  have le : ∀ k, k ≤ R → k * s ≤ R * s := fun k kR => Nat.mul_le_mul_right s kR
  -- a distance which is protected gives a protected argument
  have prot : ∀ i, 0 < i → i < R → (¬L ∣ R - i ∨ i < L) → ¬L ∣ R - i ∨ R - L < R - i := by
    intro i i0 iR p
    rcases p with p | p
    · exact Or.inl p
    · exact Or.inr (by omega)
  refine
    { large := large, w_pos := w0, w_lt := wL, b_w := bw, first := first, a_one := pivot
      group := fun i j i0 j0 ijR pi pj pij => ?_
      disjoint := fun i i0 iR p q => ?_
      skew := fun i i0 iR => ?_
      rep := rep }
  · have p3 : ¬L ∣ i + j ∨ R - L < i + j := pij
    exact grid_triple H γs ijR.le RN grid
      (clean (R - i) (by omega) (by omega) (prot i i0 (by omega) pi) _ _ (le _ (by omega))
        (le _ ijR.le))
      (clean (R - j) (by omega) (by omega) (prot j j0 (by omega) pj) _ _ (le _ ijR.le)
        (le _ (by omega)))
      (clean (i + j) (by omega) ijR.le p3 _ _ (le _ (by omega)) (le _ (by omega)))
  · have pR : ¬L ∣ R ∨ R - L < R := Or.inr (by omega)
    exact grid_disjoint H γs iR.le RN grid
      (clean (R - i) (by omega) (by omega) (prot i i0 iR p) _ _ (le _ iR.le) le_rfl)
      (clean i i0 iR.le q _ _ le_rfl (le _ (by omega)))
      (clean R (by omega) le_rfl pR _ _ (le _ (by omega)) (le _ iR.le))
  · change gridJ Y R s (R - (R - i)) = -gridJ Y R s (R - i)
    unfold gridJ
    rw [show R - (R - i) = i by omega, H.Y_skew]

end SkewExistenceAyb.History
