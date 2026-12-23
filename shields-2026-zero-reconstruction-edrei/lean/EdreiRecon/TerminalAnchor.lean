/-
# The terminal anchor
[COPIED] from edrei-spectral-classification/lean/EdreiClass/TerminalAnchor.lean

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.3 (`subsec:setup-quoted`,
`eq:terminal-resultant`, `eq:balanced-collapse`), §5.7 (`prop:no-Markov`) and
`cor:atomic-compactification`.

`Terminal` proves the terminal factorization relative to an anchor: each of its
`terminal_*` and `balanced_collapse_*` results carries `eq:terminal-resultant` as a
hypothesis `hinit : 𝒟_{R,R}(p) = K_{A,C} p^R`, which the paper quotes from the companion
classification.  It is proved here instead, so those results hold with no hypothesis on
the initial value.  The constant is carried in the resultant-free form

  `terminalConst α β R = ∏_j (β_j^{R-a} ∏_i (β_j + α_i))`,

which makes `K_{A,C} > 0` a product of positive numbers over the reals
(`terminalConst_pos`, the sign `cor:atomic-compactification` needs) and is proved equal to
the paper's `∏_j β_j^R A(-β_j^{-1})` in `terminalConst_eq_prod_eval`.

The anchor is reached in three steps.  `candMinor_eq_pow_mul_det` extracts `p^b` from the
`(b, R)` window, where every entry index `R + j - i` is at least one;
`toeplitzMinor_rank_shift` slides the window from the numerator degree `a` out to `R` at
the cost of `B_*^{R-a}`, by the Casorati scaling already in `Terminal`; and
`toeplitzMinor_ratio_eq_resultant` evaluates the window at `a` as `∏_{i,j}(α_i + β_j)`.
That last step runs by induction on `a` through `toeplitzMinor_pencil_step`, which
multiplies a Casorati window by the companion pencil `Q + α·1` of the recurrence; its
determinant is the reversed alternating evaluation of the recurrence polynomial, so the
step contributes one factor `∏_j(α_i + β_j)` per numerator root.  `Polynomial.resultant`
is not used.

What this closes.  `prop:no-Markov` reads `eq:balanced-collapse` on the `n × n` form of
`eq:candD`, and both of its witnesses are balanced with `R = 3`.
`balanced_collapse_candCoeffZ_of_spec` states the collapse from `eq:fAC` alone, and
`cayley_three_collapse_of_spec` and `shiftedPole_three_collapse_of_spec` are the two
witnesses with nothing assumed about the initial value.

Sorry-free.
-/
import EdreiRecon.Terminal

open scoped BigOperators
open PowerSeries

namespace EdreiRecon

/-! ## Compatibility with this tree's names

The companion states the Casorati window as `casoratian B r n = det[B_{n-i+j}]`; here the
same object is `Core.toeplitzMinor B r n = det[B_{n+j-i}]`, and `Terminal` carries the
recurrence lemmas under that name.  Four small bridges reconcile the two, and three
`terminal_case_*` corollaries -- the window forms of `Terminal`'s
`terminal_staircaseMinor_*`, which are stated on `𝒟` rather than on the window -- are
restated here because the anchor is proved on the window first.
-/

section Compat

variable {S : Type*} [CommRing S]

/-- The window written with the row shift on the left, which is the form the reversal and
pencil-step arguments below manipulate. -/
theorem toeplitzMinor_eq_det_rowShift (B : ℤ → S) (r : ℕ) (n : ℤ) :
    toeplitzMinor B r n = (Matrix.of fun i j : Fin r => B (n - (i : ℕ) + (j : ℕ))).det := by
  rw [toeplitzMinor]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply]
  congr 1
  ring

/-- `𝒟_{n,k}(p)` of `eq:candD` is the window of the pencil coefficients. -/
theorem staircaseMinor_eq_toeplitzMinor (p : S) (d : ℕ → S) (k n : ℕ) :
    staircaseMinor p d k n
      = toeplitzMinor (psCoeff (reciprocalPencil (hSeries d) p)) k (n : ℤ) := by
  rw [← pencilCoeffZ_eq_psCoeff, toeplitzMinor_pencilCoeffZ]

/-- `t ↦ -t` is an involution on formal power series. -/
theorem rescale_neg_one_involutive (f : PowerSeries S) :
    PowerSeries.rescale (-1) (PowerSeries.rescale (-1) f) = f := by
  rw [PowerSeries.rescale_rescale, neg_mul_neg, one_mul, PowerSeries.rescale_one,
    RingHom.id_apply]

/-- **Paper `thm:terminal-rank`(1) on the window.**  For `b < a` the terminal rank is
`R = a` and the window is `K A_*^j p^{b+j}`. -/
theorem terminal_case_numer {A C : Polynomial S} {p K Astar : S} {F : PowerSeries S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree < r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hAtop : A.coeff r = (-1) ^ r * Astar)
    (hinit : toeplitzMinor (psCoeff F) r (b : ℤ) = K * p ^ b) (j : ℕ) :
    toeplitzMinor (psCoeff F) r ((b : ℤ) + j) = K * Astar ^ j * p ^ (b + j) := by
  rw [terminal_factorization hA0 hC0 hF hAr hCr.le hr hCb hinit j, ell_case_numer hCr hAtop,
    mul_pow, pow_add]
  ring

/-- **Paper `thm:terminal-rank`(2) on the window.**  For `b > a` the terminal rank is
`R = b` and the window is `(-1)^{Rj} K B_*^j p^b (1-p)^j`. -/
theorem terminal_case_denom {A C : Polynomial S} {p K Bstar : S} {F : PowerSeries S} {r b : ℕ}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree < r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hCtop : C.coeff r = Bstar)
    (hinit : toeplitzMinor (psCoeff F) r (b : ℤ) = K * p ^ b) (j : ℕ) :
    toeplitzMinor (psCoeff F) r ((b : ℤ) + j)
      = (-1) ^ (r * j) * K * Bstar ^ j * p ^ b * (1 - p) ^ j := by
  rw [terminal_factorization hA0 hC0 hF hAr.le hCr hr hCb hinit j, ell_case_denom hAr hCtop,
    mul_pow, mul_pow, ← pow_mul]
  ring

/-- **Paper `eq:balanced-terminal-full` on the window.**  For `a = b = R` both leading
coefficients survive and the ratio is `p A_* + (-1)^R (1-p) B_*`. -/
theorem terminal_case_balanced {A C : Polynomial S} {p K Astar Bstar : S} {F : PowerSeries S}
    {r b : ℕ} (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S))
    (hAr : A.natDegree ≤ r) (hCr : C.natDegree ≤ r) (hr : 0 < r) (hCb : C.natDegree ≤ b)
    (hAtop : A.coeff r = (-1) ^ r * Astar) (hCtop : C.coeff r = Bstar)
    (hinit : toeplitzMinor (psCoeff F) r (b : ℤ) = K * p ^ b) (j : ℕ) :
    toeplitzMinor (psCoeff F) r ((b : ℤ) + j)
      = K * p ^ b * (p * Astar + (-1) ^ r * ((1 - p) * Bstar)) ^ j := by
  rw [terminal_factorization hA0 hC0 hF hAr hCr hr hCb hinit j, ell_case_balanced hAtop hCtop]

end Compat

/-! ## The companion pencil of a linear recurrence -/

section Companion

variable {S : Type*} [CommRing S]

/-- The pencil `Q + α·1` of the companion matrix of a recurrence
`∑_{u=0}^{r} c_u B_{m-u} = 0` normalized by `c_0 = 1`, written with the special row
last and the `1`s on the superdiagonal.  Deleting the first row and the first column
returns the same matrix one size smaller, which is what drives `det_companPencil`. -/
def companPencil (c : ℕ → S) (α : S) (r : ℕ) : Matrix (Fin r) (Fin r) S :=
  Matrix.of fun i j =>
    (if (j : ℕ) = (i : ℕ) then α else 0)
      + (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
      + (if (i : ℕ) + 1 = r then -c (r - (j : ℕ)) else 0)

theorem companPencil_apply (c : ℕ → S) (α : S) (r : ℕ) (i j : Fin r) :
    companPencil c α r i j =
      (if (j : ℕ) = (i : ℕ) then α else 0)
        + (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
        + (if (i : ℕ) + 1 = r then -c (r - (j : ℕ)) else 0) := rfl

theorem companPencil_submatrix_succ (c : ℕ → S) (α : S) (n : ℕ) :
    (companPencil c α (n + 1)).submatrix Fin.succ Fin.succ = companPencil c α n := by
  ext i j
  simp only [Matrix.submatrix_apply, companPencil_apply, Fin.val_succ, Nat.succ_sub_succ,
    Nat.add_right_cancel_iff]

/-- Deleting the last row and the first column of the pencil leaves a lower triangular
matrix with unit diagonal. -/
theorem det_companPencil_last_minor (c : ℕ → S) (α : S) (n : ℕ) :
    ((companPencil c α (n + 1)).submatrix (Fin.last n).succAbove Fin.succ).det = 1 := by
  set M := (companPencil c α (n + 1)).submatrix (Fin.last n).succAbove Fin.succ with hM
  have hentry : ∀ i j : Fin n,
      M i j = (if (j : ℕ) + 1 = (i : ℕ) then α else 0) + (if (j : ℕ) + 1 = (i : ℕ) + 1 then 1
        else 0) := by
    intro i j
    have hi := i.isLt
    rw [hM, Matrix.submatrix_apply, Fin.succAbove_last, companPencil_apply]
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [ite_eq_right (by omega : ¬ ((i : ℕ) + 1 = n + 1)), add_zero]
  have htri : M.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    rw [hentry, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [hentry, ite_eq_right (by omega), ite_eq_left rfl, zero_add]

/-- The determinant of the companion pencil is the reversed alternating evaluation
`∑_{u=0}^{r} (-1)^u c_u α^{r-u}` of the recurrence polynomial. -/
theorem det_companPencil (c : ℕ → S) (hc0 : c 0 = 1) (α : S) (r : ℕ) :
    (companPencil c α r).det = ∑ u ∈ Finset.range (r + 1), (-1) ^ u * c u * α ^ (r - u) := by
  induction r with
  | zero => simp [hc0]
  | succ n ih =>
      have hcol : ∀ i : Fin (n + 1), companPencil c α (n + 1) i 0
          = (if i = 0 then α else 0) + (if i = Fin.last n then -c (n + 1) else 0) := by
        intro i
        have hi := i.isLt
        rw [companPencil_apply]
        change ((if (0 : ℕ) = (i : ℕ) then α else 0)
              + (if (0 : ℕ) = (i : ℕ) + 1 then (1 : S) else 0)
              + (if (i : ℕ) + 1 = n + 1 then -c (n + 1 - (0 : ℕ)) else 0))
            = (if i = 0 then α else 0) + (if i = Fin.last n then -c (n + 1) else 0)
        have e1 : ((0 : ℕ) = (i : ℕ)) ↔ (i = 0) :=
          ⟨fun h => Fin.ext h.symm, fun h => by subst h; rfl⟩
        have e2 : ((i : ℕ) + 1 = n + 1) ↔ (i = Fin.last n) := by
          constructor
          · intro h; exact Fin.ext (by rw [Fin.val_last]; omega)
          · intro h; subst h; rw [Fin.val_last]
        rw [Nat.sub_zero, ite_eq_right (by omega : ¬ ((0 : ℕ) = (i : ℕ) + 1)), add_zero,
          if_congr e1 rfl rfl, if_congr e2 rfl rfl]
      have hsum : ∀ i : Fin (n + 1),
          (-1 : S) ^ (i : ℕ) * companPencil c α (n + 1) i 0
              * ((companPencil c α (n + 1)).submatrix i.succAbove Fin.succ).det
            = (if i = 0 then α * (companPencil c α n).det else 0)
              + (if i = Fin.last n then (-1 : S) ^ n * -c (n + 1) else 0) := by
        intro i
        rw [hcol]
        by_cases h0 : i = 0
        · subst h0
          have hminor : ((companPencil c α (n + 1)).submatrix
              (0 : Fin (n + 1)).succAbove Fin.succ).det = (companPencil c α n).det := by
            rw [Fin.succAbove_zero, companPencil_submatrix_succ]
          rw [hminor, ite_eq_left (rfl : (0 : Fin (n + 1)) = 0),
            ite_eq_left (rfl : (0 : Fin (n + 1)) = 0)]
          simp only [Fin.val_zero, pow_zero, one_mul]
          by_cases hl : (0 : Fin (n + 1)) = Fin.last n
          · have hn0 : n = 0 := by
              have h := congrArg Fin.val hl
              simp only [Fin.val_zero, Fin.val_last] at h
              omega
            subst hn0
            rw [ite_eq_left hl, ite_eq_left hl, Matrix.det_fin_zero]
            ring
          · rw [ite_eq_right hl, ite_eq_right hl]
            ring
        · by_cases hl : i = Fin.last n
          · subst hl
            rw [det_companPencil_last_minor, ite_eq_right h0, ite_eq_right h0,
              ite_eq_left (rfl : Fin.last n = Fin.last n),
              ite_eq_left (rfl : Fin.last n = Fin.last n)]
            simp only [Fin.val_last]
            ring
          · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right hl, ite_eq_right hl]
            ring
      rw [Matrix.det_succ_column_zero, Finset.sum_congr rfl (fun i _ => hsum i),
        Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 1)),
        Finset.sum_ite_eq' Finset.univ (Fin.last n)]
      simp only [Finset.mem_univ, ite_true]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [ih, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hu' : u < n + 1 := Finset.mem_range.mp hu
        rw [show n + 1 - u = (n - u) + 1 by omega, pow_succ]
        ring
      · rw [Nat.sub_self, pow_succ]
        ring

end Companion

/-! ## The reversed Casorati window -/

section RevWindow

variable {S : Type*} [CommRing S]

/-- The Casorati window of `toeplitzMinor` with both indices reversed, `[B_{n+i-j}]`.
Reversing rows and columns together leaves the determinant unchanged, and in this
orientation the shift `n ↦ n + 1` is left multiplication by a companion pencil. -/
def revWindow (B : ℤ → S) (r : ℕ) (n : ℤ) : Matrix (Fin r) (Fin r) S :=
  Matrix.of fun i j => B (n + (i : ℕ) - (j : ℕ))

theorem det_revWindow (B : ℤ → S) (r : ℕ) (n : ℤ) :
    (revWindow B r n).det = toeplitzMinor B r n := by
  rw [toeplitzMinor_eq_det_rowShift,
    ← Matrix.det_submatrix_equiv_self (Fin.revPerm (n := r))
      (Matrix.of fun i j : Fin r => B (n - (i : ℕ) + (j : ℕ)))]
  congr 1
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.submatrix_apply, Matrix.of_apply, revWindow, Matrix.of_apply]
  congr 1
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

/-- One row of the product `(Q + α·1) · W_n`: the first `r-1` rows are shifts, and the
last row is the recurrence. -/
theorem companPencil_mul_revWindow_entry {B : ℤ → S} {c : ℕ → S} {r : ℕ} {N : ℤ} (α : S)
    (hc0 : c 0 = 1)
    (hrec : ∀ m : ℤ, N < m → ∑ u ∈ Finset.range (r + 1), c u * B (m - u) = 0)
    {n : ℤ} (hn : N ≤ n) (i j : Fin r) :
    ∑ l : Fin r, companPencil c α r i l * B (n + (l : ℕ) - (j : ℕ))
      = α * B (n + (i : ℕ) - (j : ℕ)) + B (n + (i : ℕ) + 1 - (j : ℕ)) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [companPencil_apply, add_mul, Finset.sum_add_distrib]
  have s1 : ∑ l : Fin r, (if (l : ℕ) = (i : ℕ) then α else 0) * B (n + (l : ℕ) - (j : ℕ))
      = α * B (n + (i : ℕ) - (j : ℕ)) := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro l _ hl
      rw [ite_eq_right (fun h => hl (Fin.ext h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [s1]
  by_cases hir : (i : ℕ) + 1 = r
  · -- last row: the recurrence
    have s2 : ∑ l : Fin r, (if (l : ℕ) = (i : ℕ) + 1 then (1 : S) else 0)
        * B (n + (l : ℕ) - (j : ℕ)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hl := l.isLt
      rw [ite_eq_right (by omega), zero_mul]
    have s3 : ∑ l : Fin r, (if (i : ℕ) + 1 = r then -c (r - (l : ℕ)) else 0)
          * B (n + (l : ℕ) - (j : ℕ))
        = -∑ l : Fin r, c (r - (l : ℕ)) * B (n + (l : ℕ) - (j : ℕ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ite_eq_left hir, neg_mul]
    have hm : N < n + (r : ℤ) - (j : ℕ) := by omega
    have hzero := hrec (n + (r : ℤ) - (j : ℕ)) hm
    rw [Finset.sum_range_succ', hc0, one_mul] at hzero
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hzero
    have hrefl : ∑ l : Fin r, c (r - (l : ℕ)) * B (n + (l : ℕ) - (j : ℕ))
        = ∑ u ∈ Finset.range r, c (u + 1) * B (n + (r : ℤ) - (j : ℕ) - ((u : ℤ) + 1)) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun m : ℕ => c (r - m) * B (n + (m : ℤ) - (j : ℕ))) r,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' : u < r := Finset.mem_range.mp hu
      have h1 : r - (r - 1 - u) = u + 1 := by omega
      have h2 : n + ((r - 1 - u : ℕ) : ℤ) - (j : ℕ)
          = n + (r : ℤ) - (j : ℕ) - ((u : ℤ) + 1) := by omega
      change c (r - (r - 1 - u)) * B (n + ((r - 1 - u : ℕ) : ℤ) - (j : ℕ))
          = c (u + 1) * B (n + (r : ℤ) - (j : ℕ) - ((u : ℤ) + 1))
      rw [h1, h2]
    rw [s2, s3, hrefl]
    have hkey : ∑ u ∈ Finset.range r, c (u + 1) * B (n + (r : ℤ) - (j : ℕ) - ((u : ℤ) + 1))
        = -B (n + (r : ℤ) - (j : ℕ)) := by linear_combination hzero
    rw [hkey]
    have hshift : n + (i : ℕ) + 1 - (j : ℕ) = n + (r : ℤ) - (j : ℕ) := by
      have hi' : ((i : ℕ) : ℤ) + 1 = (r : ℤ) := by exact_mod_cast hir
      omega
    rw [hshift]
    ring
  · -- an ordinary row: a pure shift
    have hir' : (i : ℕ) + 1 < r := by omega
    have s2 : ∑ l : Fin r, (if (l : ℕ) = (i : ℕ) + 1 then (1 : S) else 0)
        * B (n + (l : ℕ) - (j : ℕ)) = B (n + (i : ℕ) + 1 - (j : ℕ)) := by
      rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hir'⟩ : Fin r)]
      · rw [ite_eq_left rfl, one_mul]
        congr 1
        push_cast
        ring
      · intro l _ hl
        rw [ite_eq_right (fun h => hl (Fin.ext h)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s3 : ∑ l : Fin r, (if (i : ℕ) + 1 = r then -c (r - (l : ℕ)) else 0)
        * B (n + (l : ℕ) - (j : ℕ)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [ite_eq_right hir, zero_mul]
    rw [s2, s3, add_zero]

theorem revWindow_succ {B B' : ℤ → S} {c : ℕ → S} {r : ℕ} {N : ℤ} {α : S}
    (hc0 : c 0 = 1)
    (hrec : ∀ m : ℤ, N < m → ∑ u ∈ Finset.range (r + 1), c u * B (m - u) = 0)
    (hB' : ∀ m : ℤ, B' m = B m + α * B (m - 1))
    {n : ℤ} (hn : N ≤ n) :
    revWindow B' r (n + 1) = companPencil c α r * revWindow B r n := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [revWindow, Matrix.of_apply]
  rw [companPencil_mul_revWindow_entry α hc0 hrec hn i j, hB']
  have h1 : n + 1 + (i : ℕ) - (j : ℕ) - 1 = n + (i : ℕ) - (j : ℕ) := by ring
  have h2 : n + 1 + (i : ℕ) - (j : ℕ) = n + (i : ℕ) + 1 - (j : ℕ) := by ring
  rw [h1, h2]
  ring

/-- **The pencil step.**  If `B` obeys the order-`r` recurrence with coefficients `c`
beyond `N` and `B'_m = B_m + α B_{m-1}`, then the Casorati window of `B'` one step
further along is the reversed alternating evaluation of `c` at `α` times the window
of `B`. -/
theorem toeplitzMinor_pencil_step {B B' : ℤ → S} {c : ℕ → S} {r : ℕ} {N : ℤ} {α : S}
    (hc0 : c 0 = 1)
    (hrec : ∀ m : ℤ, N < m → ∑ u ∈ Finset.range (r + 1), c u * B (m - u) = 0)
    (hB' : ∀ m : ℤ, B' m = B m + α * B (m - 1))
    {n : ℤ} (hn : N ≤ n) :
    toeplitzMinor B' r (n + 1)
      = (∑ u ∈ Finset.range (r + 1), (-1) ^ u * c u * α ^ (r - u)) * toeplitzMinor B r n := by
  rw [← det_revWindow, ← det_revWindow, revWindow_succ hc0 hrec hB' hn, Matrix.det_mul,
    det_companPencil c hc0]

end RevWindow

/-! ## The reversed alternating evaluation -/

section RevAlt

variable {S : Type*} [CommRing S]

/-- `revAlt P N x = ∑_{u=0}^{N} (-1)^u P_u x^{N-u}` — the scalar produced by
`det_companPencil` from a recurrence whose coefficient polynomial is `P`. -/
def revAlt (P : Polynomial S) (N : ℕ) (x : S) : S :=
  ∑ u ∈ Finset.range (N + 1), (-1) ^ u * P.coeff u * x ^ (N - u)

/-- Multiplying the coefficient polynomial by `1 - γ t` multiplies `revAlt` by `x + γ`. -/
theorem revAlt_mul_one_sub {P : Polynomial S} {N : ℕ} (hP : P.natDegree ≤ N) (γ x : S) :
    revAlt ((1 - Polynomial.C γ * Polynomial.X) * P) (N + 1) x = (x + γ) * revAlt P N x := by
  have hS1 : ∑ u ∈ Finset.range (N + 1 + 1), (-1 : S) ^ u * P.coeff u * x ^ (N + 1 - u)
      = x * revAlt P N x := by
    rw [Finset.sum_range_succ,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < N + 1),
      mul_zero, zero_mul, add_zero, revAlt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u < N + 1 := Finset.mem_range.mp hu
    rw [show N + 1 - u = (N - u) + 1 by omega, pow_succ]
    ring
  have hS2 : ∑ u ∈ Finset.range (N + 1 + 1),
        (-1 : S) ^ u * (Polynomial.X * P).coeff u * x ^ (N + 1 - u)
      = -revAlt P N x := by
    rw [Finset.sum_range_succ']
    have hzero : (-1 : S) ^ 0 * (Polynomial.X * P).coeff 0 * x ^ (N + 1 - 0) = 0 := by
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, mul_zero, zero_mul]
    rw [hzero, add_zero, revAlt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Polynomial.coeff_X_mul, Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  have hsplit : ∀ u : ℕ, ((1 - Polynomial.C γ * Polynomial.X) * P).coeff u
      = P.coeff u - γ * (Polynomial.X * P).coeff u := by
    intro u
    rw [show (1 - Polynomial.C γ * Polynomial.X) * P
      = P - Polynomial.C γ * (Polynomial.X * P) by ring, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
  have hcomb : ∑ u ∈ Finset.range (N + 1 + 1),
        (-1 : S) ^ u * ((1 - Polynomial.C γ * Polynomial.X) * P).coeff u * x ^ (N + 1 - u)
      = (∑ u ∈ Finset.range (N + 1 + 1), (-1 : S) ^ u * P.coeff u * x ^ (N + 1 - u))
        - γ * ∑ u ∈ Finset.range (N + 1 + 1),
            (-1 : S) ^ u * (Polynomial.X * P).coeff u * x ^ (N + 1 - u) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hsplit]
    ring
  rw [revAlt, hcomb, hS1, hS2]
  ring

/-- `revAlt` of `∏_j (1 - β_j t)` at `x` is `∏_j (x + β_j)`. -/
theorem revAlt_numerPoly : ∀ {m : ℕ} (γ : Fin m → S) (x : S),
    revAlt (numerPoly γ) m x = ∏ i, (x + γ i) := by
  intro m
  induction m with
  | zero => intro γ x; simp [revAlt, numerPoly]
  | succ n ih =>
      intro γ x
      have hfac : numerPoly γ
          = (1 - Polynomial.C (γ 0) * Polynomial.X)
            * numerPoly (fun i : Fin n => γ i.succ) := by
        rw [numerPoly, numerPoly, Fin.prod_univ_succ]
      rw [hfac, revAlt_mul_one_sub (numerPoly_natDegree_le _) (γ 0) x, ih, Fin.prod_univ_succ]

end RevAlt

/-! ## The resultant window -/

section Resultant

variable {S : Type*} [CommRing S]

/-- Canceling a power series whose constant coefficient is a unit. -/
theorem eq_of_mul_left_constantCoeff_one {H F₁ F₂ : PowerSeries S}
    (hH : PowerSeries.constantCoeff H = ((1 : Sˣ) : S)) (h : H * F₁ = H * F₂) : F₁ = F₂ := by
  have hinv : PowerSeries.invOfUnit H 1 * H = 1 := by
    rw [mul_comm, PowerSeries.mul_invOfUnit _ 1 hH]
  calc F₁ = (PowerSeries.invOfUnit H 1 * H) * F₁ := by rw [hinv, one_mul]
    _ = PowerSeries.invOfUnit H 1 * (H * F₂) := by rw [mul_assoc, h]
    _ = (PowerSeries.invOfUnit H 1 * H) * F₂ := by rw [mul_assoc]
    _ = F₂ := by rw [hinv, one_mul]

/-- The coefficients of `A₊(z) = ∏_i (1 + α_i z)` past the top vanish, and the
coefficient sequence of `C₊(z) = ∏_j (1 - β_j z)` annihilates the Taylor
coefficients of `A₊/C₊` beyond the numerator degree. -/
theorem ratio_recurrence {a b : ℕ} (α : Fin a → S) (β : Fin b → S) {F : PowerSeries S}
    (hF : ((numerPoly β : Polynomial S) : PowerSeries S) * F
      = ((denomPoly α : Polynomial S) : PowerSeries S)) :
    ∀ m : ℤ, (a : ℤ) < m →
      ∑ u ∈ Finset.range (b + 1), (numerPoly β).coeff u * psCoeff F (m - u) = 0 := by
  intro m hm
  have hcvan : ∀ u, b < u →
      PowerSeries.coeff u ((numerPoly β : Polynomial S) : PowerSeries S) = 0 := fun u hu => by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((numerPoly_natDegree_le β).trans_lt hu)
  have hconv : ∑ u ∈ Finset.range (b + 1), (numerPoly β).coeff u * psCoeff F (m - u)
      = ∑ u ∈ Finset.range (b + 1),
        PowerSeries.coeff u ((numerPoly β : Polynomial S) : PowerSeries S)
          * psCoeff F (m - u) :=
    Finset.sum_congr rfl fun u _ => by rw [Polynomial.coeff_coe]
  rw [hconv, psCoeff_mul_recurrence hF hcvan m]
  rcases lt_or_ge m 0 with h | h
  · exact psCoeff_of_neg _ h
  · obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) := ⟨m.toNat, by omega⟩
    rw [psCoeff_natCast, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((denomPoly_natDegree_le α).trans_lt (by exact_mod_cast hm))

/-- **Paper `eq:terminal-resultant`, step (5c).**  The `b × b` Casorati window of the
Taylor coefficients of `A₊/C₊ = ∏_i(1 + α_i z)/∏_j(1 - β_j z)`, taken at the numerator
degree `a`, is the resultant `∏_{i,j}(α_i + β_j)`. -/
theorem toeplitzMinor_ratio_eq_resultant {b : ℕ} (β : Fin b → S) :
    ∀ (a : ℕ) (α : Fin a → S) (F : PowerSeries S),
      ((numerPoly β : Polynomial S) : PowerSeries S) * F
        = ((denomPoly α : Polynomial S) : PowerSeries S) →
      toeplitzMinor (psCoeff F) b (a : ℤ) = ∏ i, ∏ j, (α i + β j) := by
  intro a
  induction a with
  | zero =>
      intro α F hF
      have hd0 : PowerSeries.coeff 0 F = 1 := by
        have h : PowerSeries.constantCoeff ((numerPoly β : Polynomial S) : PowerSeries S)
            * PowerSeries.constantCoeff F
            = PowerSeries.constantCoeff ((denomPoly α : Polynomial S) : PowerSeries S) := by
          rw [← map_mul, hF]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          Polynomial.coeff_coe, Polynomial.coeff_coe, numerPoly_coeff_zero,
          denomPoly_coeff_zero, one_mul] at h
        exact h
      rw [toeplitzMinor_eq_det_rowShift, Nat.cast_zero]
      have htri : (Matrix.of fun i j : Fin b =>
          psCoeff F ((0 : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ))).BlockTriangular id := by
        intro i j hij
        have hij' : (j : ℕ) < (i : ℕ) := hij
        rw [Matrix.of_apply]
        exact psCoeff_of_neg _ (by omega)
      rw [Matrix.det_of_isUpperTriangular htri, show (∏ i : Fin 0, ∏ j, (α i + β j)) = 1 by simp]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Matrix.of_apply,
        show (0 : ℤ) - ((i : ℕ) : ℤ) + ((i : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by push_cast; ring,
        psCoeff_natCast, hd0]
  | succ n ih =>
      intro α F hF
      have hunit : PowerSeries.constantCoeff ((numerPoly β : Polynomial S) : PowerSeries S)
          = ((1 : Sˣ) : S) := constantCoeff_coe_of_coeff_zero (numerPoly_coeff_zero β)
      obtain ⟨F', hF'⟩ : ∃ F' : PowerSeries S,
          ((numerPoly β : Polynomial S) : PowerSeries S) * F'
            = ((denomPoly (fun i : Fin n => α i.succ) : Polynomial S) : PowerSeries S) :=
        ⟨PowerSeries.invOfUnit ((numerPoly β : Polynomial S) : PowerSeries S) 1
            * ((denomPoly (fun i : Fin n => α i.succ) : Polynomial S) : PowerSeries S),
          by rw [← mul_assoc, PowerSeries.mul_invOfUnit _ 1 hunit, one_mul]⟩
      have hdenP : (denomPoly α : Polynomial S)
          = (1 + Polynomial.C (α 0) * Polynomial.X)
            * denomPoly (fun i : Fin n => α i.succ) := by
        rw [denomPoly, denomPoly, Fin.prod_univ_succ]
      have hden : ((denomPoly α : Polynomial S) : PowerSeries S)
          = ((1 : PowerSeries S) + PowerSeries.C (α 0) * PowerSeries.X)
            * ((denomPoly (fun i : Fin n => α i.succ) : Polynomial S) : PowerSeries S) := by
        rw [hdenP, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
          Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
      have hFfac : F = ((1 : PowerSeries S) + PowerSeries.C (α 0) * PowerSeries.X) * F' := by
        refine eq_of_mul_left_constantCoeff_one hunit ?_
        rw [hF, hden, ← hF']
        ring
      have hexp : ((1 : PowerSeries S) + PowerSeries.C (α 0) * PowerSeries.X) * F'
          = F' + PowerSeries.C (α 0) * (PowerSeries.X * F') := by ring
      have hpsc : ∀ m : ℤ, psCoeff F m = psCoeff F' m + α 0 * psCoeff F' (m - 1) := by
        intro m
        rcases lt_or_ge m 0 with hm | hm
        · rw [psCoeff_of_neg _ hm, psCoeff_of_neg _ hm,
            psCoeff_of_neg _ (by omega : m - 1 < 0), mul_zero, add_zero]
        · obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = (M : ℤ) := ⟨m.toNat, by omega⟩
          rcases M with _ | M
          · have hXF : PowerSeries.coeff 0 (PowerSeries.X * F') = 0 := by
              rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
                PowerSeries.constantCoeff_X, zero_mul]
            rw [psCoeff_natCast, psCoeff_natCast,
              psCoeff_of_neg _ (by omega : ((0 : ℕ) : ℤ) - 1 < 0), mul_zero,
              add_zero, hFfac, hexp, map_add, PowerSeries.coeff_C_mul, hXF, mul_zero, add_zero]
          · rw [psCoeff_natCast, psCoeff_natCast,
              show ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) by push_cast; ring, psCoeff_natCast,
              hFfac, hexp, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      have hstep := toeplitzMinor_pencil_step (B := psCoeff F') (B' := psCoeff F)
        (c := fun u => (numerPoly β).coeff u) (r := b) (N := (n : ℤ)) (α := α 0)
        (numerPoly_coeff_zero β) (ratio_recurrence _ β hF') hpsc (n := (n : ℤ)) le_rfl
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, hstep,
        ← revAlt, revAlt_numerPoly β (α 0), ih (fun i : Fin n => α i.succ) F' hF',
        Fin.prod_univ_succ]

end Resultant

/-! ## Reflecting the rational symbol -/

section Reflect

variable {S : Type*} [CommRing S]

theorem coe_prod_powerSeries {ι : Type*} (s : Finset ι) (f : ι → Polynomial S) :
    ((∏ i ∈ s, f i : Polynomial S) : PowerSeries S)
      = ∏ i ∈ s, ((f i : Polynomial S) : PowerSeries S) :=
  map_prod Polynomial.coeToPowerSeries.ringHom f s

/-- `t ↦ -t` turns `∏_i (1 - α_i t)` into `∏_i (1 + α_i t)`. -/
theorem rescale_neg_one_numerPoly {a : ℕ} (α : Fin a → S) :
    PowerSeries.rescale (-1) ((numerPoly α : Polynomial S) : PowerSeries S)
      = ((denomPoly α : Polynomial S) : PowerSeries S) := by
  rw [numerPoly, denomPoly, coe_prod_powerSeries, coe_prod_powerSeries, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  ext m
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X]
  rcases m with _ | _ | k
  · norm_num
  · norm_num
  · rw [ite_eq_right (by omega : ¬ (k + 1 + 1 = 0)), ite_eq_right (by omega : ¬ (1 = k + 1 + 1))]
    ring

/-- `t ↦ -t` turns `∏_j (1 + β_j t)` into `∏_j (1 - β_j t)`. -/
theorem rescale_neg_one_denomPoly {b : ℕ} (β : Fin b → S) :
    PowerSeries.rescale (-1) ((denomPoly β : Polynomial S) : PowerSeries S)
      = ((numerPoly β : Polynomial S) : PowerSeries S) := by
  have h := congrArg (PowerSeries.rescale (-1 : S)) (rescale_neg_one_numerPoly β)
  rw [rescale_neg_one_involutive] at h
  exact h.symm

/-- `1 - h(t)` is the generating function of `d` reflected in `t ↦ -t`. -/
theorem one_sub_hSeries_eq_rescale {d : ℕ → S} (hd0 : d 0 = 1) :
    1 - hSeries d = PowerSeries.rescale (-1) (PowerSeries.mk d) := by
  ext m
  rw [map_sub, PowerSeries.coeff_one, coeff_hSeries, PowerSeries.coeff_rescale,
    PowerSeries.coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [ite_eq_left rfl, ite_eq_left rfl, hd0]
    norm_num
  · rw [ite_eq_right hm, ite_eq_right hm, zero_sub, pow_succ]
    ring

/-- **The reflected rational symbol.**  With `A = ∏_i(1 - α_i t)` and
`C = ∏_j(1 + β_j t)`, the Taylor coefficients `d = ratSymbol A C` of `A/C` satisfy
`∏_j(1 - β_j z) · ∑_n d_n z^n = ∏_i(1 + α_i z)`, i.e. the generating function of `d`
is `A₊/C₊` in the notation of `eq:terminal-resultant`. -/
theorem numerPoly_mul_mk_ratSymbol {a b : ℕ} (α : Fin a → S) (β : Fin b → S) :
    ((numerPoly β : Polynomial S) : PowerSeries S)
        * PowerSeries.mk (ratSymbol (numerPoly α) (denomPoly β))
      = ((denomPoly α : Polynomial S) : PowerSeries S) := by
  have hspec := ratSymbol_spec (numerPoly_coeff_zero α) (denomPoly_coeff_zero β)
  rw [one_sub_hSeries_eq_rescale (ratSymbol_zero (numerPoly α) (denomPoly β))] at hspec
  have h := congrArg (PowerSeries.rescale (-1 : S)) hspec
  rwa [map_mul, rescale_neg_one_denomPoly, rescale_neg_one_involutive,
    rescale_neg_one_numerPoly] at h

end Reflect

/-! ## The two determinant steps -/

section Steps

variable {S : Type*} [CommRing S]

/-- **`eq:terminal-resultant`, step (5a).**  On the window `(n, k) = (b, R)` with
`b ≤ R` every entry index `R + j - i` is at least one, so the deformation parameter
factors out of the whole determinant: `𝒟_{b,R}(p) = p^b det[d_{R+j-i}]`. -/
theorem candMinor_eq_pow_mul_det {b R : ℕ} (p : S) (d : ℕ → S) (hbR : b ≤ R) :
    candMinor p d R b
      = p ^ b * (Matrix.of fun i j : Fin b => d (R + (j : ℕ) - (i : ℕ))).det := by
  have hM : candMatrix p d R b
      = p • (Matrix.of fun i j : Fin b => d (R + (j : ℕ) - (i : ℕ))) := by
    ext i j
    have hi := i.isLt
    simp only [candMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [ite_eq_right (by omega : ¬ (R + (j : ℕ) < (i : ℕ))), candCoeff_of_pos p d (by omega)]
  rw [candMinor, hM, Matrix.det_smul, Fintype.card_fin]

/-- The `p`-free determinant left by (5a) is a Casorati window of the Taylor
coefficients. -/
theorem det_shift_eq_toeplitzMinor {b R : ℕ} (d : ℕ → S) (hbR : b ≤ R) :
    (Matrix.of fun i j : Fin b => d (R + (j : ℕ) - (i : ℕ))).det
      = toeplitzMinor (psCoeff (PowerSeries.mk d)) b (R : ℤ) := by
  rw [toeplitzMinor_eq_det_rowShift]
  congr 1
  ext i j
  have hi := i.isLt
  rw [Matrix.of_apply, Matrix.of_apply,
    show (R : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) = ((R + (j : ℕ) - (i : ℕ) : ℕ) : ℤ) by omega,
    psCoeff_natCast, PowerSeries.coeff_mk]

/-- **`eq:terminal-resultant`, step (5b).**  Sliding the `b × b` window from the
numerator degree `a` out to the terminal rank `R` multiplies it by `B_*^{R-a}`, by the
Casoratian scaling of the order-`b` recurrence with symbol `∏_j(1 - β_j z)`. -/
theorem toeplitzMinor_rank_shift {a b R : ℕ} (α : Fin a → S) (β : Fin b → S) {F : PowerSeries S}
    (hF : ((numerPoly β : Polynomial S) : PowerSeries S) * F
      = ((denomPoly α : Polynomial S) : PowerSeries S)) (haR : a ≤ R) :
    toeplitzMinor (psCoeff F) b (R : ℤ)
      = (∏ j, β j) ^ (R - a) * toeplitzMinor (psCoeff F) b (a : ℤ) := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    simp [toeplitzMinor_eq_det_rowShift]
  · have hkey := toeplitzMinor_add_nat (B := psCoeff F) (h := fun u => (numerPoly β).coeff u)
      hb (numerPoly_coeff_zero β) (ratio_recurrence α β hF) (n := (a : ℤ)) le_rfl (R - a)
    rw [show (a : ℤ) + ((R - a : ℕ) : ℤ) = (R : ℤ) by omega] at hkey
    have hsign : (-1 : S) ^ b * ((-1 : S) ^ b * ∏ j, β j) = ∏ j, β j := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [hkey, numerPoly_coeff_top β, hsign]

end Steps

/-! ## The terminal constant -/

section Constant

variable {S : Type*} [CommRing S]

/-- **Paper `eq:terminal-resultant`.**  The terminal constant
`K_{A,C} = ∏_j (β_j^{R-a} ∏_i (β_j + α_i))`, written so that over the reals it is
visibly a product of positive numbers. -/
def terminalConst {a b : ℕ} (α : Fin a → S) (β : Fin b → S) (R : ℕ) : S :=
  ∏ j, (β j ^ (R - a) * ∏ i, (β j + α i))

/-- `K_{A,C} = B_*^{R-a} Res(A₊, C₊)`, the form the two determinant steps produce. -/
theorem terminalConst_eq {a b : ℕ} (α : Fin a → S) (β : Fin b → S) (R : ℕ) :
    terminalConst α β R = (∏ j, β j) ^ (R - a) * ∏ i, ∏ j, (α i + β j) := by
  rw [terminalConst, Finset.prod_mul_distrib, Finset.prod_pow]
  congr 1
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => add_comm _ _

/-- The terminal constant is positive whenever all the roots are, which is the sign
`cor:atomic-compactification` needs for the limiting measure. -/
theorem terminalConst_pos {a b R : ℕ} {α : Fin a → ℝ} {β : Fin b → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) : 0 < terminalConst α β R := by
  rw [terminalConst]
  exact Finset.prod_pos fun j _ =>
    mul_pos (pow_pos (hβ j) _) (Finset.prod_pos fun i _ => add_pos (hβ j) (hα i))

/-- **The paper's own form of `eq:terminal-resultant`.**  `K_{A,C} = ∏_j β_j^R A(-β_j^{-1})`
agrees with the resultant-free product `terminalConst`. -/
theorem terminalConst_eq_prod_eval {S : Type*} [Field S] {a b : ℕ} (α : Fin a → S)
    (β : Fin b → S) (R : ℕ) (hβ : ∀ j, β j ≠ 0) (haR : a ≤ R) :
    ∏ j, (β j ^ R * (numerPoly α).eval (-(β j)⁻¹)) = terminalConst α β R := by
  rw [terminalConst]
  refine Finset.prod_congr rfl fun j _ => ?_
  have heval : (numerPoly α).eval (-(β j)⁻¹) = ∏ i, ((β j)⁻¹ * (β j + α i)) := by
    rw [numerPoly, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_add, inv_mul_cancel₀ (hβ j)]
    ring
  have hp : β j ^ R = β j ^ (R - a) * β j ^ a := by
    rw [← pow_add]
    congr 1
    omega
  have hinv : β j ^ a * ((β j)⁻¹) ^ a = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (hβ j), one_pow]
  rw [heval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc β j ^ R * (((β j)⁻¹) ^ a * ∏ i, (β j + α i))
      = β j ^ (R - a) * (β j ^ a * ((β j)⁻¹) ^ a) * ∏ i, (β j + α i) := by rw [hp]; ring
    _ = β j ^ (R - a) * ∏ i, (β j + α i) := by rw [hinv]; ring

end Constant

/-! ## The anchor, and the terminal factorization unconditionally -/

section Anchor

variable {S : Type*} [CommRing S]

/-- **Paper `eq:terminal-resultant`, proved.**  For the rational symbol
`∏_i(1 - α_i t)/∏_j(1 + β_j t)` and any rank `R ≥ max(a, b)`, the staircase minor at
the anchor is `𝒟_{b,R}(p) = K_{A,C} p^b`.  This is the hypothesis `hinit` that every
`terminal_*` theorem carries. -/
theorem staircaseMinor_terminal_anchor {a b R : ℕ} (α : Fin a → S) (β : Fin b → S) (p : S)
    (haR : a ≤ R) (hbR : b ≤ R) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) R b
      = terminalConst α β R * p ^ b := by
  rw [← candMinor_eq_staircaseMinor p _ (ratSymbol_zero _ _),
    candMinor_eq_pow_mul_det p _ hbR, det_shift_eq_toeplitzMinor _ hbR,
    toeplitzMinor_rank_shift α β (numerPoly_mul_mk_ratSymbol α β) haR,
    toeplitzMinor_ratio_eq_resultant β a α _ (numerPoly_mul_mk_ratSymbol α β), terminalConst_eq]
  ring

/-- The reciprocal pencil is determined by `H_p F = C`, so the anchor transfers to any
`F` satisfying the hypothesis of `terminal_factorization`. -/
theorem eq_pencilInv_of_mul {A C : Polynomial S} {p : S} {F : PowerSeries S} {d : ℕ → S}
    (hA0 : A.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (hf : (C : PowerSeries S) * (1 - hSeries d) = (A : PowerSeries S))
    (hF : (pencilPolyDenom A C p : PowerSeries S) * F = (C : PowerSeries S)) :
    F = reciprocalPencil (hSeries d) p :=
  eq_of_mul_left_constantCoeff_one
    (constantCoeff_coe_of_coeff_zero (pencilPolyDenom_coeff_zero hA0 hC0))
    (by rw [hF, pencilPolyDenom_mul_reciprocalPencil p hf])

/-- **Paper `eq:terminal-resultant` on the Casorati window.**  The anchor value of the
window of any `F` with `H_p F = C`. -/
theorem toeplitzMinor_terminal_anchor {a b R : ℕ} (α : Fin a → S) (β : Fin b → S) {p : S}
    {F : PowerSeries S}
    (hF : (pencilPolyDenom (numerPoly α) (denomPoly β) p : PowerSeries S) * F
      = ((denomPoly β : Polynomial S) : PowerSeries S))
    (haR : a ≤ R) (hbR : b ≤ R) :
    toeplitzMinor (psCoeff F) R (b : ℤ) = terminalConst α β R * p ^ b := by
  rw [eq_pencilInv_of_mul (numerPoly_coeff_zero α) (denomPoly_coeff_zero β)
      (ratSymbol_spec (numerPoly_coeff_zero α) (denomPoly_coeff_zero β)) hF,
    ← staircaseMinor_eq_toeplitzMinor, staircaseMinor_terminal_anchor α β p haR hbR]

/-- **Paper `prop:app-terminal-factorization`, unconditionally.**  For the rational
symbol of `eq:rational-f` the Casorati window factors as
`K_{A,C} p^b ((-1)^R ℓ(p))^{n-b}` with `K_{A,C}` the resultant of
`eq:terminal-resultant`, with no hypothesis on the initial value. -/
theorem terminal_factorization_of_roots {a b R : ℕ} (α : Fin a → S) (β : Fin b → S) {p : S}
    {F : PowerSeries S}
    (hF : (pencilPolyDenom (numerPoly α) (denomPoly β) p : PowerSeries S) * F
      = ((denomPoly β : Polynomial S) : PowerSeries S))
    (haR : a ≤ R) (hbR : b ≤ R) (hR : 0 < R) (j : ℕ) :
    toeplitzMinor (psCoeff F) R ((b : ℤ) + j)
      = terminalConst α β R * p ^ b
        * ((-1) ^ R * ellCoeff (numerPoly α) (denomPoly β) p R) ^ j :=
  terminal_factorization (numerPoly_coeff_zero α) (denomPoly_coeff_zero β) hF
    ((numerPoly_natDegree_le α).trans haR) ((denomPoly_natDegree_le β).trans hbR) hR
    (denomPoly_natDegree_le β) (toeplitzMinor_terminal_anchor α β hF haR hbR) j

/-- **Paper `thm:terminal-rank`(1), unconditionally.**  For `b < a` the terminal rank is
`R = a` and the window is `K_{A,C} A_*^{n-b} p^n`. -/
theorem terminal_case_numer_of_roots {a b : ℕ} (α : Fin a → S) (β : Fin b → S) {p : S}
    {F : PowerSeries S}
    (hF : (pencilPolyDenom (numerPoly α) (denomPoly β) p : PowerSeries S) * F
      = ((denomPoly β : Polynomial S) : PowerSeries S))
    (hab : b < a) (j : ℕ) :
    toeplitzMinor (psCoeff F) a ((b : ℤ) + j)
      = terminalConst α β a * (∏ i, α i) ^ j * p ^ (b + j) :=
  terminal_case_numer (numerPoly_coeff_zero α) (denomPoly_coeff_zero β) hF
    (numerPoly_natDegree_le α) ((denomPoly_natDegree_le β).trans_lt hab) (by omega)
    (denomPoly_natDegree_le β) (numerPoly_coeff_top α)
    (toeplitzMinor_terminal_anchor α β hF le_rfl hab.le) j

/-- **Paper `thm:terminal-rank`(2), unconditionally.**  For `a < b` the terminal rank is
`R = b` and the window is `(-1)^{b(n-b)} K_{A,C} B_*^{n-b} p^b (1-p)^{n-b}`. -/
theorem terminal_case_denom_of_roots {a b : ℕ} (α : Fin a → S) (β : Fin b → S) {p : S}
    {F : PowerSeries S}
    (hF : (pencilPolyDenom (numerPoly α) (denomPoly β) p : PowerSeries S) * F
      = ((denomPoly β : Polynomial S) : PowerSeries S))
    (hab : a < b) (j : ℕ) :
    toeplitzMinor (psCoeff F) b ((b : ℤ) + j)
      = (-1) ^ (b * j) * terminalConst α β b * (∏ i, β i) ^ j * p ^ b * (1 - p) ^ j :=
  terminal_case_denom (numerPoly_coeff_zero α) (denomPoly_coeff_zero β) hF
    ((numerPoly_natDegree_le α).trans_lt hab) (denomPoly_natDegree_le β) (by omega)
    (denomPoly_natDegree_le β) (denomPoly_coeff_top β)
    (toeplitzMinor_terminal_anchor α β hF hab.le le_rfl) j

/-- **Paper `eq:balanced-terminal-full`, unconditionally.**  For `a = b = R` the window
is `K_{A,C} p^R (p A_* + (-1)^R (1-p) B_*)^{n-R}`. -/
theorem terminal_case_balanced_of_roots {r : ℕ} (hr : 0 < r) (α β : Fin r → S) {p : S}
    {F : PowerSeries S}
    (hF : (pencilPolyDenom (numerPoly α) (denomPoly β) p : PowerSeries S) * F
      = ((denomPoly β : Polynomial S) : PowerSeries S))
    (j : ℕ) :
    toeplitzMinor (psCoeff F) r ((r : ℤ) + j)
      = terminalConst α β r * p ^ r
        * (p * (∏ i, α i) + (-1) ^ r * ((1 - p) * ∏ i, β i)) ^ j :=
  terminal_case_balanced (numerPoly_coeff_zero α) (denomPoly_coeff_zero β) hF
    (numerPoly_natDegree_le α) (denomPoly_natDegree_le β) hr (denomPoly_natDegree_le β)
    (numerPoly_coeff_top α) (denomPoly_coeff_top β)
    (toeplitzMinor_terminal_anchor α β hF le_rfl le_rfl) j

/-- **Paper `eq:terminal-general` on the paper's own determinant, unconditionally.** -/
theorem terminal_staircaseMinor_rational_of_roots {a b R : ℕ} (α : Fin a → S) (β : Fin b → S)
    (p : S) (haR : a ≤ R) (hbR : b ≤ R) (hR : 0 < R) (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) R (b + j)
      = terminalConst α β R * p ^ b
        * ((-1) ^ R * ellCoeff (numerPoly α) (denomPoly β) p R) ^ j :=
  terminal_staircaseMinor_rational α β haR hbR hR
    (staircaseMinor_terminal_anchor α β p haR hbR) j

/-- **Paper `thm:terminal-rank`(1) on the paper's own determinant, unconditionally.** -/
theorem terminal_staircaseMinor_numer_of_roots {a b : ℕ} (α : Fin a → S) (β : Fin b → S)
    (p : S) (hab : b < a) (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) a (b + j)
      = terminalConst α β a * (∏ i, α i) ^ j * p ^ (b + j) :=
  terminal_staircaseMinor_numer α β hab (staircaseMinor_terminal_anchor α β p le_rfl hab.le) j

/-- **Paper `thm:terminal-rank`(2) on the paper's own determinant, unconditionally.** -/
theorem terminal_staircaseMinor_denom_of_roots {a b : ℕ} (α : Fin a → S) (β : Fin b → S)
    (p : S) (hab : a < b) (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) b (b + j)
      = (-1) ^ (b * j) * terminalConst α β b * (∏ i, β i) ^ j * p ^ b * (1 - p) ^ j :=
  terminal_staircaseMinor_denom α β hab (staircaseMinor_terminal_anchor α β p hab.le le_rfl) j

/-- **Paper `eq:balanced-terminal-full` on the paper's own determinant,
unconditionally.** -/
theorem terminal_staircaseMinor_balanced_of_roots {r : ℕ} (hr : 0 < r) (α β : Fin r → S)
    (p : S) (j : ℕ) :
    staircaseMinor p (ratSymbol (numerPoly α) (denomPoly β)) r (r + j)
      = terminalConst α β r * p ^ r
        * (p * (∏ i, α i) + (-1) ^ r * ((1 - p) * ∏ i, β i)) ^ j :=
  terminal_staircaseMinor_balanced hr α β (staircaseMinor_terminal_anchor α β p le_rfl le_rfl) j

end Anchor

/-! ## The balanced collapse, with no hypothesis on the initial value

`Terminal` proves `eq:balanced-collapse` relative to the anchor: `balanced_collapse_*` and
the two witness collapses of `prop:no-Markov` each carry `eq:terminal-resultant` as a
hypothesis `hinit`.  The anchor above discharges it, so each of them holds here with `hf`
alone.
-/

section BalancedAnchor

variable {S : Type*} [CommRing S]

/-- **Paper `eq:terminal-resultant` on `𝒟`, for any symbol with the right generating
function.**  `staircaseMinor_terminal_anchor` is this at `d = ratSymbol A C`; the
generating-function hypothesis `eq:fAC` is all that is used, so it transfers to any `d`. -/
theorem staircaseMinor_terminal_anchor_of_spec {a b R : ℕ} (α : Fin a → S) (β : Fin b → S)
    (p : S) (d : ℕ → S)
    (hf : ((denomPoly β : Polynomial S) : PowerSeries S) * (1 - hSeries d)
      = ((numerPoly α : Polynomial S) : PowerSeries S))
    (haR : a ≤ R) (hbR : b ≤ R) :
    staircaseMinor p d R b = terminalConst α β R * p ^ b := by
  rw [staircaseMinor_eq_toeplitzMinor]
  exact toeplitzMinor_terminal_anchor α β (pencilPolyDenom_mul_reciprocalPencil p hf) haR hbR

end BalancedAnchor

section BalancedOrdered

variable {F : Type*} [Field F] {r : ℕ}

/-- At the balanced rank `a = b = R` the `β_j^{R-a}` factor is empty and the terminal
constant is the resultant `∏_{i,j}(α_i + β_j)` that `Terminal` states the collapse with. -/
theorem terminalConst_balanced (α β : Fin r → F) :
    terminalConst α β r = terminalResultant α β := by
  rw [terminalConst_eq, Nat.sub_self, pow_zero, one_mul, terminalResultant, Finset.prod_comm]

/-- The anchor at the balanced rank, in the form `Terminal`'s collapse asks for. -/
theorem staircaseMinor_terminal_anchor_balanced (α β : Fin r → F) (p : F) (d : ℕ → F)
    (hf : ((denomPoly β : Polynomial F) : PowerSeries F) * (1 - hSeries d)
      = ((numerPoly α : Polynomial F) : PowerSeries F)) :
    staircaseMinor p d r r = terminalResultant α β * p ^ r := by
  rw [← terminalConst_balanced α β]
  exact staircaseMinor_terminal_anchor_of_spec α β p d hf le_rfl le_rfl

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- **Paper `eq:balanced-collapse` on the `k × k` form of `eq:candD`, unconditionally.**
`Terminal.balanced_collapse_staircaseMinor` with its `hinit` discharged by the anchor. -/
theorem balanced_collapse_staircaseMinor_of_spec (hr : Odd r) (hr0 : 0 < r)
    (α β : Fin r → F) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (d : ℕ → F) (p : F)
    (hf : ((denomPoly β : Polynomial F) : PowerSeries F) * (1 - hSeries d)
      = ((numerPoly α : Polynomial F) : PowerSeries F)) (j : ℕ) :
    staircaseMinor p d r (r + j)
      = terminalResultant α β * (prodAlpha α + prodBeta β) ^ j * p ^ r
          * (p - collapsePoint α β) ^ j :=
  balanced_collapse_staircaseMinor hr hr0 α β hα hβ d p hf
    (staircaseMinor_terminal_anchor_balanced α β p d hf) j

/-- **Paper `eq:balanced-collapse` on the `n × n` form of `eq:candD`, unconditionally.**
This is the form `prop:no-Markov` reads the collapse in. -/
theorem balanced_collapse_candCoeffZ_of_spec (hr : Odd r) (hr0 : 0 < r)
    (α β : Fin r → F) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (d : ℕ → F) (p : F)
    (hd0 : d 0 = 1)
    (hf : ((denomPoly β : Polynomial F) : PowerSeries F) * (1 - hSeries d)
      = ((numerPoly α : Polynomial F) : PowerSeries F)) (j : ℕ) :
    toeplitzMinor (candCoeffZ p d) (r + j) (r : ℤ)
      = terminalResultant α β * (prodAlpha α + prodBeta β) ^ j * p ^ r
          * (p - collapsePoint α β) ^ j := by
  refine balanced_collapse_candCoeffZ hr hr0 α β hα hβ d p hd0 hf ?_ j
  rw [toeplitzMinor_candCoeffZ, candMinor_eq_staircaseMinor p d hd0]
  exact staircaseMinor_terminal_anchor_balanced α β p d hf

/-- **`eq:balanced-collapse` at the first witness of `prop:no-Markov`, unconditionally.**
`𝒟_{n,3}(p) = 512 · 2^{n-3} p^3 (p - 1/2)^{n-3}` for `D₁(z) = ((1+z)/(1-z))^3`. -/
theorem cayley_three_collapse_of_spec (d : ℕ → F) (p : F) (hd0 : d 0 = 1)
    (hf : ((denomPoly (cayleyParams (F := F) 3) : Polynomial F) : PowerSeries F)
        * (1 - hSeries d)
      = ((numerPoly (cayleyParams (F := F) 3) : Polynomial F) : PowerSeries F)) (j : ℕ) :
    toeplitzMinor (candCoeffZ p d) (3 + j) (3 : ℤ)
      = 512 * 2 ^ j * p ^ 3 * (p - 1 / 2) ^ j := by
  obtain ⟨hK, hsum, hp⟩ := cayley_three_values (F := F)
  have h := balanced_collapse_candCoeffZ_of_spec (F := F) (r := 3) (by decide) (by norm_num)
    (cayleyParams 3) (cayleyParams 3) (cayleyParams_pos 3) (cayleyParams_pos 3) d p hd0 hf j
  rwa [hK, hsum, hp] at h

/-- **`eq:balanced-collapse` at the second witness of `prop:no-Markov`, unconditionally.**
`𝒟_{n,3}(p) = 1728 · 3^{n-3} p^3 (p - 2/3)^{n-3}` for `D₂(z) = (1+z)^3/((1-2z)(1-z)^2)`. -/
theorem shiftedPole_three_collapse_of_spec (d : ℕ → F) (p : F) (hd0 : d 0 = 1)
    (hf : ((denomPoly (shiftedPoleParams (F := F) 2) : Polynomial F) : PowerSeries F)
        * (1 - hSeries d)
      = ((numerPoly (cayleyParams (F := F) 3) : Polynomial F) : PowerSeries F)) (j : ℕ) :
    toeplitzMinor (candCoeffZ p d) (3 + j) (3 : ℤ)
      = 1728 * 3 ^ j * p ^ 3 * (p - 2 / 3) ^ j := by
  obtain ⟨hK, hsum, hp⟩ := shiftedPole_three_values (F := F)
  have h := balanced_collapse_candCoeffZ_of_spec (F := F) (r := 3) (by decide) (by norm_num)
    (cayleyParams 3) (shiftedPoleParams 2) (cayleyParams_pos 3) (shiftedPoleParams_pos 2)
    d p hd0 hf j
  rwa [hK, hsum, hp] at h

end BalancedOrdered

end EdreiRecon
