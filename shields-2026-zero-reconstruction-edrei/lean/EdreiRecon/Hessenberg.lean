import EdreiRecon.JacobiNoGo
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Toeplitz--Hessenberg realization

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §5.4 «Toeplitz--Hessenberg
realization» (`subsec:functor-Hessenberg`, `thm:Hessenberg`, `eq:operator-duality`).

The germ `ĥ` vanishes at the origin, so `Λ = 1/ĥ` has a pole there and is not a power
series.  Everything below is phrased through the pole-free datum instead: `ĥ = X q` with
`constantCoeff q = 1`, and `r = q⁻¹`.  Then `x Λ(x) = x/ĥ(x) = r`, which fixes the index
alignment of the Laurent coefficients `a_n` of `Λ` once and for all —

    a_n = coeff (n+1) r  for n ≥ 0,     a_{-1} = constantCoeff r = 1,     a_n = 0 for n < -1

— and that is `lamCoeff` together with `lamCoeff_spec`.  The alignment is what makes the
Hessenberg entry uniform: `𝓗_{ij} = a_{j-i}` for all `i, j`, its three printed cases
(`coeff (j-i+1) r` above and on the diagonal, `1` on the subdiagonal, `0` below) being
one formula read at `j - i ≥ 0`, `= -1`, `< -1`.  `hessSection_apply` proves that.

`thm:Hessenberg`: `charSection r p m = det(p·Id_m - 𝓗^{[m]})` and

    Σ_{m ≥ 0} Q_{m+1}(p) x^m = q(x) / (1 - p x q(x)).

The right-hand side is taken as the definition of the generating series (`hessGF`), since
it is pole-free; the paper's `1/(x(Λ_f(x) - p))` is the same object with the pole visible,
since `x(Λ - p) = 1/q - p x`.  `coeff_hessGF_eq_det` is the theorem.
The work is `charSection_succ`, a last-column Laplace expansion: the minor obtained by
deleting row `i` and the last column is `(-1)^{m-1-i}` times the `i × i` section, because
each of its rows below `i` carries a single nonzero entry `-1` on the subdiagonal
(`minorMat_det`).  The generating identity then follows coefficientwise, with no second
induction, from `charSeries_mul_eq_one`.

The witness section derives, from the symbol `f(t) = (1-t)/((1+t)(1+2t))` itself,

    Q₁ = 1,  Q₂ = p - 5/8,  Q₃ = p² - (5/4)p + 11/32,
    Q₄ = p³ - (15/8)p² + (69/64)p - 23/128,

the four polynomials `prop:Jacobi-no-go` displays: `coeff_one_fEx` gives `f'(0) = -4`, so
the normalization is `d₁ = -f'(0) = 4` and `ĥ(x) = 1 - f(x/4)`; `hhatEx_eq` factors it as
`X qEx`; `rEx` inverts `qEx`; and `Q1_eq`--`Q4_eq` evaluate the `1 × 1`, `2 × 2` and
`3 × 3` determinants against `EdreiRecon.Q2`, `Q3`, `Q4`.

`eq:operator-duality`: the Edrei reflection `f^∨(t) = 1/f(-t)` sends `ĥ` to
`ĥ^∨ = 1 - 1/(1 - ĥ(-x))` (`hhatDual`, with the inverse honest — `ĥ(-x)` has zero
constant term), and the datum to `r^∨(x) = x + r(-x)` (`hhatDual_mul_rDual`).  That first
formula is derived, not assumed: `hhatDual_of_reflection` gets it from `G(x) F(-x) = 1`
alone, and `coeff_one_reflection` supplies what licenses using one rescaling on both
sides, `(f^∨)'(0) = f'(0)`, hence `d₁^∨ = d₁`.  It holds as
printed, in both forms and on the subdiagonal: `a₀^∨ = 1 - a₀` and `a_n^∨ = (-1)^{n+1} a_n`
for `n ≥ 1` (`lamCoeff_rDual`), and `𝓗^{[m]}_{f^∨} = Id_m - E_m 𝓗^{[m]}_f E_m`
(`hessSection_rDual`).  At `n = -1` the exponent `(-1)^{n+1}` is `1`, which is why
conjugating by the signature matrix returns the subdiagonal `1` unchanged.

For a rational symbol whose `r` is a polynomial, `charSection_recurrence` gives the
constant-coefficient linear recurrence the sections obey.  Its order is `deg r`, not
`deg r + 1`: `charSection_linear` exhibits `r = 1 + a x` with `φ_m = (p - a)^m`.

Sorry-free.
-/

namespace EdreiRecon

open PowerSeries Matrix Finset

variable {R : Type*} [CommRing R]

/-! ### Laurent coefficients -/

/-- The Laurent coefficients of `Λ = 1/ĥ`, read off `r = q⁻¹` with `ĥ = X q`. -/
noncomputable def lamCoeff (r : R⟦X⟧) : ℤ → R := fun n =>
  if 0 ≤ n + 1 then PowerSeries.coeff (n + 1).toNat r else 0

@[simp] theorem lamCoeff_natCast (r : R⟦X⟧) (n : ℕ) :
    lamCoeff r (n : ℤ) = PowerSeries.coeff (n + 1) r := by
  unfold lamCoeff; rw [ite_eq_left (by positivity)]; norm_num

theorem lamCoeff_of_lt (r : R⟦X⟧) {n : ℤ} (h : n < -1) : lamCoeff r n = 0 := by
  unfold lamCoeff; rw [ite_eq_right (by omega)]

theorem lamCoeff_eq_coeff (r : R⟦X⟧) {n : ℤ} {k : ℕ} (h : n + 1 = (k : ℤ)) :
    lamCoeff r n = PowerSeries.coeff k r := by
  unfold lamCoeff
  rw [ite_eq_left (by omega), h]
  norm_num

theorem lamCoeff_neg_one (r : R⟦X⟧) :
    lamCoeff r (-1) = PowerSeries.constantCoeff r := by
  rw [lamCoeff_eq_coeff r (k := 0) (by norm_num),
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The index alignment, stated once and for all.  With `ĥ = X·q` and `q·r = 1` the series
`r` is the pole-free part `x·Λ(x) = x/ĥ(x)` of the paper's `Λ_f = 1/ĥ`, so `ĥ·r = X`. -/
theorem hhat_mul_eq_X (q r : R⟦X⟧) (hqr : q * r = 1) :
    (PowerSeries.X * q) * r = PowerSeries.X := by
  rw [mul_assoc, hqr, mul_one]

/-- The three clauses of the alignment, spelled out: `r` carries the Laurent coefficients
`a_n` of `Λ` at index `n + 1`, the value at `n = -1` is the normalization `a_{-1} = 1`
supplying the subdiagonal, and every index below `-1` vanishes.

The middle clause is where `constantCoeff q = 1` enters: it is the paper's normalization
`ĥ(x) = x + O(x²)`, i.e. `d₁` scaled to `1`. -/
theorem lamCoeff_spec (q r : R⟦X⟧) (hqr : q * r = 1)
    (hq : PowerSeries.constantCoeff q = (1 : R)) :
    (∀ n : ℕ, lamCoeff r (n : ℤ) = PowerSeries.coeff (n + 1) r)
      ∧ lamCoeff r (-1) = 1
      ∧ ∀ n : ℤ, n < -1 → lamCoeff r n = 0 := by
  refine ⟨fun n => lamCoeff_natCast r n, ?_, fun n hn => lamCoeff_of_lt r hn⟩
  rw [lamCoeff_neg_one]
  have := congrArg PowerSeries.constantCoeff hqr
  simpa [hq] using this

/-! ### The Toeplitz--Hessenberg section -/

/-- Entry `(i, j)` of `p·Id - 𝓗_f`, on natural-number indices. -/
noncomputable def charEntry (r : R⟦X⟧) (p : R) (i j : ℕ) : R :=
  (if i = j then p else 0) - lamCoeff r ((j : ℤ) - (i : ℤ))

/-- The leading `m × m` section of the semi-infinite Toeplitz--Hessenberg matrix. -/
noncomputable def hessSection (r : R⟦X⟧) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => lamCoeff r ((j : ℤ) - (i : ℤ))

/-- The entries of the section in the paper's terms: `a_{j-i}` on and above the diagonal,
`1` on the subdiagonal, `0` strictly below it. -/
theorem hessSection_apply (r : R⟦X⟧) (h1 : PowerSeries.constantCoeff r = (1 : R)) (m : ℕ)
    (i j : Fin m) :
    hessSection r m i j =
      if (i : ℕ) ≤ (j : ℕ) then PowerSeries.coeff ((j : ℕ) - (i : ℕ) + 1) r
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  simp only [hessSection, Matrix.of_apply]
  split_ifs with h h'
  · exact lamCoeff_eq_coeff r (by omega)
  · rw [show ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = -1 by omega, lamCoeff_neg_one, h1]
  · exact lamCoeff_of_lt r (by omega)

/-- `p·Id_m - 𝓗^{[m]}`. -/
noncomputable def charMat (r : R⟦X⟧) (p : R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => charEntry r p (i : ℕ) (j : ℕ)

theorem charMat_eq (r : R⟦X⟧) (p : R) (m : ℕ) :
    charMat r p m = p • (1 : Matrix (Fin m) (Fin m) R) - hessSection r m := by
  ext i j
  simp only [charMat, charEntry, hessSection, Matrix.of_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 2
  simp [Fin.ext_iff]

/-- `Q_{m+1}(p) = det(p·Id_m - 𝓗^{[m]})`. -/
noncomputable def charSection (r : R⟦X⟧) (p : R) (m : ℕ) : R := (charMat r p m).det

@[simp] theorem charSection_zero (r : R⟦X⟧) (p : R) : charSection r p 0 = 1 := by
  simp [charSection]

/-- The minor obtained from `p·Id_n - 𝓗^{[n+1]}` by deleting row `i` and the last column. -/
noncomputable def minorMat (r : R⟦X⟧) (p : R) (i n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun s c => charEntry r p (if (s : ℕ) < i then (s : ℕ) else (s : ℕ) + 1) (c : ℕ)

theorem minorMat_self (r : R⟦X⟧) (p : R) (n : ℕ) : minorMat r p n n = charMat r p n := by
  ext s c
  simp only [minorMat, charMat, Matrix.of_apply]
  rw [ite_eq_left s.isLt]

theorem minorMat_castSucc (r : R⟦X⟧) (p : R) (i n : ℕ) :
    (minorMat r p i (n + 1)).submatrix Fin.castSucc Fin.castSucc = minorMat r p i n := by
  ext s c
  simp [minorMat]

theorem minorMat_last_row (r : R⟦X⟧) (h1 : PowerSeries.constantCoeff r = (1 : R)) (p : R)
    {i n : ℕ} (hi : i ≤ n) (c : Fin (n + 1)) :
    minorMat r p i (n + 1) (Fin.last n) c = if c = Fin.last n then -1 else 0 := by
  simp only [minorMat, Matrix.of_apply, Fin.val_last, charEntry]
  rw [ite_eq_right (show ¬ (n < i) by omega),
    ite_eq_right (show ¬ (n + 1 = (c : ℕ)) by have := c.isLt; omega)]
  by_cases hc : c = Fin.last n
  · subst hc
    rw [ite_eq_left rfl, lamCoeff_eq_coeff r (k := 0) (by simp),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h1]
    ring
  · have hlt : (c : ℕ) < n := by
      have h2 := c.isLt
      rcases Nat.lt_or_ge (c : ℕ) n with h | h
      · exact h
      · exact absurd (Fin.ext (by simp only [Fin.val_last]; omega)) hc
    rw [ite_eq_right hc, lamCoeff_of_lt r (by push_cast; omega)]
    ring

/-- Evaluation of the minor: deleting row `i` and the last column of `p·Id_n - 𝓗^{[n]}`
leaves `(-1)^{n-1-i}` times the leading `i × i` characteristic determinant. -/
theorem minorMat_det (r : R⟦X⟧) (h1 : PowerSeries.constantCoeff r = (1 : R)) (p : R) :
    ∀ n i : ℕ, i ≤ n → (minorMat r p i n).det = (-1) ^ (n - i) * charSection r p i := by
  intro n
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge n i with hin | hin
    · obtain rfl : i = n + 1 := by omega
      rw [minorMat_self]
      simp [charSection]
    · rw [Matrix.det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
      · rw [minorMat_last_row r h1 p hin, ite_eq_left rfl, Fin.succAbove_last, minorMat_castSucc,
          ih i hin]
        have hpow : (-1 : R) ^ (((Fin.last n : Fin (n + 1)) : ℕ)
            + ((Fin.last n : Fin (n + 1)) : ℕ)) = 1 := by
          simp only [Fin.val_last, show n + n = 2 * n by ring, pow_mul]
          simp
        rw [hpow, show n + 1 - i = (n - i) + 1 by omega, pow_succ]
        ring
      · intro b _ hb
        rw [minorMat_last_row r h1 p hin, ite_eq_right hb]
        ring
      · intro h; exact absurd (Finset.mem_univ _) h

theorem charMat_submatrix (r : R⟦X⟧) (p : R) (n : ℕ) (i : Fin (n + 1)) :
    (charMat r p (n + 1)).submatrix i.succAbove Fin.castSucc = minorMat r p (i : ℕ) n := by
  ext s c
  simp only [Matrix.submatrix_apply, charMat, minorMat, Matrix.of_apply, Fin.val_castSucc]
  congr 1
  by_cases h : (s : ℕ) < (i : ℕ)
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp
  · rw [ite_eq_right h,
      Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using Nat.not_lt.mp h)]
    simp

/-- The determinant recurrence of `thm:Hessenberg`, as the last-column Laplace expansion
produces it. -/
theorem charSection_succ (r : R⟦X⟧) (h1 : PowerSeries.constantCoeff r = (1 : R)) (p : R)
    (n : ℕ) :
    charSection r p (n + 1)
      = ∑ i ∈ Finset.range (n + 1), charEntry r p i n * charSection r p i := by
  rw [charSection, Matrix.det_succ_column _ (Fin.last n), ← Fin.sum_univ_eq_sum_range
    (fun i => charEntry r p i n * charSection r p i) (n + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.succAbove_last, charMat_submatrix, minorMat_det r h1 p n (i : ℕ) (by omega)]
  have hcm : charMat r p (n + 1) i (Fin.last n) = charEntry r p (i : ℕ) n := by
    simp [charMat]
  have hpow : (-1 : R) ^ ((i : ℕ) + ((Fin.last n : Fin (n + 1)) : ℕ)) * (-1) ^ (n - (i : ℕ))
      = 1 := by
    rw [← pow_add,
      show (i : ℕ) + ((Fin.last n : Fin (n + 1)) : ℕ) + (n - (i : ℕ)) = 2 * n by
        simp only [Fin.val_last]; omega,
      pow_mul]
    simp
  rw [hcm]
  calc (-1 : R) ^ ((i : ℕ) + ((Fin.last n : Fin (n + 1)) : ℕ)) * charEntry r p (i : ℕ) n
        * ((-1) ^ (n - (i : ℕ)) * charSection r p (i : ℕ))
      = ((-1 : R) ^ ((i : ℕ) + ((Fin.last n : Fin (n + 1)) : ℕ)) * (-1) ^ (n - (i : ℕ)))
        * (charEntry r p (i : ℕ) n * charSection r p (i : ℕ)) := by ring
    _ = charEntry r p (i : ℕ) n * charSection r p (i : ℕ) := by rw [hpow, one_mul]

/-- The recurrence in the paper's form:
`φ_m = (p - a₀)φ_{m-1} - Σ_{j≥1} a_j φ_{m-1-j}`. -/
theorem charSection_succ' (r : R⟦X⟧) (h1 : PowerSeries.constantCoeff r = (1 : R)) (p : R)
    (n : ℕ) :
    charSection r p (n + 1)
      = p * charSection r p n
        - ∑ i ∈ Finset.range (n + 1), lamCoeff r ((n : ℤ) - (i : ℤ)) * charSection r p i := by
  rw [charSection_succ r h1]
  have key : ∀ i ∈ Finset.range (n + 1), charEntry r p i n * charSection r p i
      = (if i = n then p * charSection r p i else 0)
        - lamCoeff r ((n : ℤ) - (i : ℤ)) * charSection r p i := by
    intro i _
    simp only [charEntry]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (n + 1))
    n (fun i => p * charSection r p i), ite_eq_left (Finset.self_mem_range_succ n)]

/-! ### The generating function -/

/-- `Φ(x) = Σ_{m ≥ 0} Q_{m+1}(p) x^m`. -/
noncomputable def charSeries (r : R⟦X⟧) (p : R) : R⟦X⟧ := PowerSeries.mk (charSection r p)

@[simp] theorem coeff_charSeries (r : R⟦X⟧) (p : R) (m : ℕ) :
    PowerSeries.coeff m (charSeries r p) = charSection r p m :=
  PowerSeries.coeff_mk _ _

theorem coeff_charSeries_mul (r : R⟦X⟧) (p : R) (n : ℕ) :
    PowerSeries.coeff n (charSeries r p * r)
      = ∑ k ∈ Finset.range (n + 1), charSection r p k * PowerSeries.coeff (n - k) r := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_charSeries]

/-- The generating identity in its pole-free form: `Φ(x)·(xΛ(x) - px) = 1`, where
`xΛ(x) = r`.  Multiplying through by the pole `x` is what makes this an identity of
power series rather than of Laurent series. -/
theorem charSeries_mul_eq_one (r : R⟦X⟧) (h1 : PowerSeries.constantCoeff r = (1 : R)) (p : R) :
    charSeries r p * (r - PowerSeries.C p * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, map_sub, coeff_charSeries_mul]
  have hX : charSeries r p * (PowerSeries.C p * PowerSeries.X)
      = PowerSeries.C p * charSeries r p * PowerSeries.X := by ring
  cases n with
  | zero => simp [hX, h1]
  | succ m =>
    rw [hX, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul, coeff_charSeries,
      Finset.sum_range_succ]
    have hlast : PowerSeries.coeff (m + 1 - (m + 1)) r = (1 : R) := by
      simpa using h1
    have hsum : ∀ k ∈ Finset.range (m + 1),
        charSection r p k * PowerSeries.coeff (m + 1 - k) r
          = lamCoeff r ((m : ℤ) - (k : ℤ)) * charSection r p k := by
      intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [lamCoeff_eq_coeff r (k := m + 1 - k) (by omega)]
      ring
    rw [Finset.sum_congr rfl hsum, hlast, charSection_succ' r h1 p m,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
    ring

/-- The right-hand side of `thm:Hessenberg`, `q(x)/(1 - p x q(x))`, built from an honest
inverse: the denominator has constant term `1`, so it is a unit of `R⟦X⟧`. -/
noncomputable def hessGF (q : R⟦X⟧) (p : R) : R⟦X⟧ :=
  q * PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X * q) 1

theorem constantCoeff_denom (q : R⟦X⟧) (p : R) :
    PowerSeries.constantCoeff (1 - PowerSeries.C p * PowerSeries.X * q) = ((1 : Rˣ) : R) := by
  simp

theorem hessGF_mul (q : R⟦X⟧) (p : R) :
    hessGF q p * (1 - PowerSeries.C p * PowerSeries.X * q) = q := by
  rw [hessGF, mul_assoc, PowerSeries.invOfUnit_mul _ _ (constantCoeff_denom q p), mul_one]

/-- `thm:Hessenberg`.  For every `m ≥ 0`,

    Q_{m+1}(p) = det(p·Id_m - 𝓗^{[m]}),

where the left-hand side is read off the generating identity
`Σ_{m ≥ 0} Q_{m+1}(p) x^m = q(x)/(1 - p x q(x))`. -/
theorem charSeries_eq_hessGF (q r : R⟦X⟧) (hqr : q * r = 1)
    (hq : PowerSeries.constantCoeff q = (1 : R)) (p : R) :
    charSeries r p = hessGF q p := by
  have h1 : PowerSeries.constantCoeff r = (1 : R) := by
    have := congrArg PowerSeries.constantCoeff hqr
    simpa [hq] using this
  have key : charSeries r p * (1 - PowerSeries.C p * PowerSeries.X * q) = q := by
    have hfac : (1 : R⟦X⟧) - PowerSeries.C p * PowerSeries.X * q
        = (r - PowerSeries.C p * PowerSeries.X) * q := by
      rw [sub_mul, mul_comm r q, hqr]
    rw [hfac, ← mul_assoc, charSeries_mul_eq_one r h1 p, one_mul]
  have hv := PowerSeries.mul_invOfUnit (1 - PowerSeries.C p * PowerSeries.X * q) 1
    (constantCoeff_denom q p)
  calc charSeries r p
      = charSeries r p * ((1 - PowerSeries.C p * PowerSeries.X * q)
          * PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X * q) 1) := by
        rw [hv, mul_one]
    _ = (charSeries r p * (1 - PowerSeries.C p * PowerSeries.X * q))
          * PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X * q) 1 := by ring
    _ = hessGF q p := by rw [key, hessGF]

/-- `thm:Hessenberg`, coefficient form. -/
theorem coeff_hessGF_eq_det (q r : R⟦X⟧) (hqr : q * r = 1)
    (hq : PowerSeries.constantCoeff q = (1 : R)) (p : R) (m : ℕ) :
    PowerSeries.coeff m (hessGF q p) = (charMat r p m).det := by
  rw [← charSeries_eq_hessGF q r hqr hq p, coeff_charSeries, charSection]

/-! ### The witness symbol of `prop:Jacobi-no-go`

`f(t) = (1-t)/((1+t)(1+2t))`, carried from the symbol itself all the way to the four monic
polynomials the proposition prints. -/

/-- `(1+t)(1+2t)`, expanded. -/
noncomputable def symDen : ℚ⟦X⟧ :=
  1 + PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2

theorem symDen_eq :
    symDen = (1 + PowerSeries.X) * (1 + PowerSeries.C 2 * PowerSeries.X) := by
  have h : PowerSeries.C (3 : ℚ) = 1 + PowerSeries.C (2 : ℚ) := by
    rw [show (3 : ℚ) = 1 + 2 by norm_num, map_add, map_one]
  rw [symDen, h]; ring

theorem constantCoeff_symDen : PowerSeries.constantCoeff symDen = ((1 : ℚˣ) : ℚ) := by
  simp [symDen]

/-- The witness symbol `f(t) = (1-t)/((1+t)(1+2t))`. -/
noncomputable def fEx : ℚ⟦X⟧ := (1 - PowerSeries.X) * PowerSeries.invOfUnit symDen 1

theorem fEx_mul : fEx * symDen = 1 - PowerSeries.X := by
  rw [fEx, mul_assoc, PowerSeries.invOfUnit_mul _ _ constantCoeff_symDen, mul_one]

private theorem coeff_one_mul' (φ ψ : R⟦X⟧) :
    PowerSeries.coeff 1 (φ * ψ)
      = PowerSeries.coeff 0 φ * PowerSeries.coeff 1 ψ
        + PowerSeries.coeff 1 φ * PowerSeries.coeff 0 ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]

theorem coeff_zero_fEx : PowerSeries.coeff 0 fEx = 1 := by
  have h := congrArg (PowerSeries.coeff 0) fEx_mul
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_symDen] at h
  simpa using h

theorem coeff_one_symDen : PowerSeries.coeff 1 symDen = 3 := by
  rw [symDen]
  simp [PowerSeries.coeff_X_pow]

/-- `d₁ = -f'(0) = 4`.  This is the normalization the paper's `ĥ(x) = h(x/d₁)` divides out;
every coefficient below is stated after it. -/
theorem coeff_one_fEx : PowerSeries.coeff 1 fEx = -4 := by
  have h := congrArg (PowerSeries.coeff 1) fEx_mul
  rw [coeff_one_mul', coeff_zero_fEx, coeff_one_symDen,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_symDen] at h
  simp only [Units.val_one, mul_one, one_mul] at h
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X] at h
  norm_num at h
  linarith

/-- `x·N(x)` with `ĥ·D = x·N`: the numerator of the unnormalized germ `h = 1 - f`. -/
noncomputable def symNum : ℚ⟦X⟧ := PowerSeries.C 4 + PowerSeries.C 2 * PowerSeries.X

theorem hEx_mul : (1 - fEx) * symDen = PowerSeries.X * symNum := by
  have h4 : PowerSeries.C (4 : ℚ) = 1 + PowerSeries.C (3 : ℚ) := by
    rw [show (4 : ℚ) = 1 + 3 by norm_num, map_add, map_one]
  rw [sub_mul, one_mul, fEx_mul, symDen, symNum, h4]
  ring

/-- The denominator of the normalized germ: `D(x) = 1 + (3/4)x + (1/8)x²`. -/
noncomputable def denN : ℚ⟦X⟧ :=
  1 + PowerSeries.C (3 / 4) * PowerSeries.X + PowerSeries.C (1 / 8) * PowerSeries.X ^ 2

/-- The numerator of the normalized germ: `N(x) = 1 + (1/8)x`. -/
noncomputable def numN : ℚ⟦X⟧ := 1 + PowerSeries.C (1 / 8) * PowerSeries.X

private theorem rescale_C' (a b : ℚ) :
    PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h]; simp
  · ring

theorem rescale_symDen : PowerSeries.rescale (1 / 4 : ℚ) symDen = denN := by
  have e1 : PowerSeries.C (3 : ℚ) * PowerSeries.C (1 / 4 : ℚ) = PowerSeries.C (3 / 4 : ℚ) := by
    rw [← map_mul]; norm_num
  have e2 : PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (1 / 4 : ℚ)
      = PowerSeries.C (1 / 8 : ℚ) := by
    rw [← map_mul, ← map_mul]; norm_num
  rw [symDen, denN, map_add, map_add, map_one, map_mul, map_mul, map_pow,
    PowerSeries.rescale_X]
  simp only [rescale_C']
  linear_combination PowerSeries.X * e1 + PowerSeries.X ^ 2 * e2

theorem rescale_symNum :
    PowerSeries.rescale (1 / 4 : ℚ) (PowerSeries.X * symNum) = PowerSeries.X * numN := by
  have e1 : PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (4 : ℚ) = 1 := by
    rw [← map_mul]; norm_num
  have e2 : PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 4 : ℚ))
      = PowerSeries.C (1 / 8 : ℚ) := by
    rw [← map_mul, ← map_mul]; norm_num
  rw [symNum, numN, map_mul, map_add, map_mul, PowerSeries.rescale_X]
  simp only [rescale_C']
  linear_combination PowerSeries.X * e1 + PowerSeries.X ^ 2 * e2

/-- The normalized germ `ĥ(x) = h(x/d₁)` with `h = 1 - f` and `d₁ = 4`. -/
noncomputable def hhatEx : ℚ⟦X⟧ := PowerSeries.rescale (1 / 4 : ℚ) (1 - fEx)

theorem hhatEx_mul : hhatEx * denN = PowerSeries.X * numN := by
  rw [hhatEx, ← rescale_symDen, ← map_mul, hEx_mul, rescale_symNum]

theorem constantCoeff_denN : PowerSeries.constantCoeff denN = ((1 : ℚˣ) : ℚ) := by
  simp [denN]

theorem constantCoeff_numN : PowerSeries.constantCoeff numN = ((1 : ℚˣ) : ℚ) := by
  simp [numN]

/-- `q = N/D`, the pole-free factor of `ĥ = X·q`. -/
noncomputable def qEx : ℚ⟦X⟧ := numN * PowerSeries.invOfUnit denN 1

/-- `r = q⁻¹ = D/N`, the series `x·Λ(x)` whose coefficients are the `a_n`. -/
noncomputable def rEx : ℚ⟦X⟧ := denN * PowerSeries.invOfUnit numN 1

theorem qEx_mul_rEx : qEx * rEx = 1 := by
  rw [qEx, rEx]
  calc numN * PowerSeries.invOfUnit denN 1 * (denN * PowerSeries.invOfUnit numN 1)
      = denN * PowerSeries.invOfUnit denN 1 * (numN * PowerSeries.invOfUnit numN 1) := by ring
    _ = 1 := by
        rw [PowerSeries.mul_invOfUnit _ _ constantCoeff_denN,
          PowerSeries.mul_invOfUnit _ _ constantCoeff_numN, mul_one]

theorem constantCoeff_qEx : PowerSeries.constantCoeff qEx = 1 := by
  rw [qEx, map_mul, PowerSeries.constantCoeff_invOfUnit, constantCoeff_numN]
  simp

theorem rEx_mul_numN : rEx * numN = denN := by
  rw [rEx, mul_assoc, PowerSeries.invOfUnit_mul _ _ constantCoeff_numN, mul_one]

/-- The germ factors as `ĥ = X·q` with `q(0) = 1`: the index alignment of `lamCoeff_spec`
applies to this symbol. -/
theorem hhatEx_eq : hhatEx = PowerSeries.X * qEx := by
  have hv := PowerSeries.mul_invOfUnit denN 1 constantCoeff_denN
  calc hhatEx = hhatEx * (denN * PowerSeries.invOfUnit denN 1) := by rw [hv, mul_one]
    _ = hhatEx * denN * PowerSeries.invOfUnit denN 1 := by ring
    _ = PowerSeries.X * numN * PowerSeries.invOfUnit denN 1 := by rw [hhatEx_mul]
    _ = PowerSeries.X * qEx := by rw [qEx]; ring

/-! The Laurent coefficients `a_n = coeff (n+1) r`, read off `r·N = D`. -/

theorem coeff_rEx_zero : PowerSeries.coeff 0 rEx = 1 := by
  have h := congrArg (PowerSeries.coeff 0) rEx_mul_numN
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] at h
  rw [constantCoeff_numN, constantCoeff_denN] at h
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simpa using h

private theorem coeff_succ_rEx (n : ℕ) :
    PowerSeries.coeff (n + 1) rEx + (1 / 8 : ℚ) * PowerSeries.coeff n rEx
      = PowerSeries.coeff (n + 1) denN := by
  have h := congrArg (PowerSeries.coeff (n + 1)) rEx_mul_numN
  rw [numN, mul_add, mul_one, map_add, show rEx * (PowerSeries.C (1 / 8 : ℚ) * PowerSeries.X)
    = PowerSeries.C (1 / 8 : ℚ) * (rEx * PowerSeries.X) by ring, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_mul_X] at h
  exact h

theorem coeff_rEx_one : PowerSeries.coeff 1 rEx = 5 / 8 := by
  have h := coeff_succ_rEx 0
  rw [coeff_rEx_zero, denN] at h
  simp [PowerSeries.coeff_X_pow] at h
  linarith

theorem coeff_rEx_two : PowerSeries.coeff 2 rEx = 3 / 64 := by
  have h := coeff_succ_rEx 1
  rw [coeff_rEx_one, denN] at h
  simp [PowerSeries.coeff_X_pow] at h
  linarith

theorem coeff_rEx_three : PowerSeries.coeff 3 rEx = -3 / 512 := by
  have h := coeff_succ_rEx 2
  rw [coeff_rEx_two, denN] at h
  simp [PowerSeries.coeff_X_pow] at h
  linarith

@[simp] theorem lam_rEx_neg_two : lamCoeff rEx (-2) = 0 := lamCoeff_of_lt rEx (by norm_num)

@[simp] theorem lam_rEx_neg_one : lamCoeff rEx (-1) = 1 := by
  rw [lamCoeff_eq_coeff rEx (k := 0) (by norm_num), coeff_rEx_zero]

@[simp] theorem lam_rEx_zero : lamCoeff rEx 0 = 5 / 8 := by
  rw [lamCoeff_eq_coeff rEx (k := 1) (by norm_num), coeff_rEx_one]

@[simp] theorem lam_rEx_one : lamCoeff rEx 1 = 3 / 64 := by
  rw [lamCoeff_eq_coeff rEx (k := 2) (by norm_num), coeff_rEx_two]

@[simp] theorem lam_rEx_two : lamCoeff rEx 2 = -3 / 512 := by
  rw [lamCoeff_eq_coeff rEx (k := 3) (by norm_num), coeff_rEx_three]

/-! The four monic polynomials of `prop:Jacobi-no-go`, each computed as
`det(p·Id_m - 𝓗^{[m]})` from the sections above rather than transcribed. -/

theorem Q1_eq (p : ℚ) : charSection rEx p 0 = 1 := charSection_zero rEx p

theorem Q2_eq (p : ℚ) : charSection rEx p 1 = Q2 p := by
  rw [charSection, Matrix.det_fin_one, Q2]
  simp [charMat, charEntry]

theorem Q3_eq (p : ℚ) : charSection rEx p 2 = Q3 p := by
  rw [charSection, Matrix.det_fin_two, Q3]
  simp [charMat, charEntry]
  ring

theorem Q4_eq (p : ℚ) : charSection rEx p 3 = Q4 p := by
  rw [charSection, Matrix.det_fin_three, Q4]
  simp [charMat, charEntry]
  ring

/-! ### The Edrei reflection and `eq:operator-duality` -/

theorem constantCoeff_rescale (a : R) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_zero, one_mul]

/-- The reflected datum `r^∨(x) = x + r(-x)`. -/
noncomputable def rDual (r : R⟦X⟧) : R⟦X⟧ := PowerSeries.rescale (-1) r + PowerSeries.X

theorem coeff_rDual (r : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (rDual r)
      = (-1) ^ n * PowerSeries.coeff n r + (if n = 1 then 1 else 0) := by
  rw [rDual, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_X]

theorem constantCoeff_rDual (r : R⟦X⟧) :
    PowerSeries.constantCoeff (rDual r) = PowerSeries.constantCoeff r := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rDual,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  norm_num

/-- The reflected germ `ĥ^∨ = 1 - 1/(1 - ĥ(-x))` of `eq:operator-duality`, built from an
honest inverse: `ĥ(-x)` has zero constant term, so `1 - ĥ(-x)` is a unit. -/
noncomputable def hhatDual (q : R⟦X⟧) : R⟦X⟧ :=
  1 - PowerSeries.invOfUnit (1 - PowerSeries.rescale (-1) (PowerSeries.X * q)) 1

theorem constantCoeff_reflDenom (q : R⟦X⟧) :
    PowerSeries.constantCoeff (1 - PowerSeries.rescale (-1) (PowerSeries.X * q))
      = ((1 : Rˣ) : R) := by
  simp [constantCoeff_rescale]

/-- The reflection preserves the normalization.  If `G` is the reflection of `F`, i.e.
`G(x) F(-x) = 1`, then `(f^∨)'(0) = f'(0)`, so `d₁^∨ = -(f^∨)'(0) = d₁` and one and the
same rescaling normalizes the symbol and its reflection. -/
theorem coeff_one_reflection (F G : R⟦X⟧) (hF : PowerSeries.constantCoeff F = (1 : R))
    (hG : G * PowerSeries.rescale (-1) F = 1) :
    PowerSeries.coeff 1 G = PowerSeries.coeff 1 F := by
  have hG0 : PowerSeries.constantCoeff G = (1 : R) := by
    have h := congrArg PowerSeries.constantCoeff hG
    rwa [map_mul, constantCoeff_rescale, hF, mul_one, map_one] at h
  have hF0 : PowerSeries.coeff 0 F = (1 : R) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hF
  have hG0' : PowerSeries.coeff 0 G = (1 : R) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hG0
  have h1 := congrArg (PowerSeries.coeff 1) hG
  rw [coeff_one_mul', PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, hF0, hG0',
    PowerSeries.coeff_one, ite_eq_right (Nat.one_ne_zero)] at h1
  simp only [pow_zero, pow_one, one_mul, mul_one] at h1
  linear_combination h1

/-- `ĥ^∨(x) = 1 - 1/(1 - ĥ(-x))` derived from the Edrei reflection itself, not assumed.
`F` is the normalized symbol `F(x) = f(x/d₁)`, so the germ is `ĥ = 1 - F = X q`; `G` is
its reflection, `G(x) F(-x) = 1`, whose germ is `1 - G` by the same normalization
(`coeff_one_reflection`).  Then `1 - ĥ(-x) = F(-x)`, so `1 - G = hhatDual q`. -/
theorem hhatDual_of_reflection (F G q : R⟦X⟧) (hF : 1 - F = PowerSeries.X * q)
    (hG : G * PowerSeries.rescale (-1) F = 1) :
    1 - G = hhatDual q := by
  have hden : 1 - PowerSeries.rescale (-1) (PowerSeries.X * q)
      = PowerSeries.rescale (-1) F := by
    rw [← hF, map_sub, map_one]; ring
  have hv := PowerSeries.mul_invOfUnit (1 - PowerSeries.rescale (-1) (PowerSeries.X * q)) 1
    (constantCoeff_reflDenom q)
  have hv' : PowerSeries.rescale (-1) F
      * PowerSeries.invOfUnit (1 - PowerSeries.rescale (-1) (PowerSeries.X * q)) 1 = 1 := by
    rw [← hden]; exact hv
  have hGeq : G = PowerSeries.invOfUnit (1 - PowerSeries.rescale (-1) (PowerSeries.X * q)) 1 := by
    calc G = G * (PowerSeries.rescale (-1) F
              * PowerSeries.invOfUnit (1 - PowerSeries.rescale (-1) (PowerSeries.X * q)) 1) := by
          rw [hv', mul_one]
      _ = (G * PowerSeries.rescale (-1) F)
              * PowerSeries.invOfUnit (1 - PowerSeries.rescale (-1) (PowerSeries.X * q)) 1 := by
          ring
      _ = _ := by rw [hG, one_mul]
  rw [hhatDual, hGeq]

/-- The reflection always exists: `constantCoeff F = 1` makes `F(-x)` a unit, so the
hypotheses of `hhatDual_of_reflection` are not vacuous. -/
theorem exists_reflection (F : R⟦X⟧) (hF : PowerSeries.constantCoeff F = (1 : R)) :
    ∃ G : R⟦X⟧, G * PowerSeries.rescale (-1) F = 1 := by
  have hc : PowerSeries.constantCoeff (PowerSeries.rescale (-1) F) = ((1 : Rˣ) : R) := by
    rw [constantCoeff_rescale, hF]; simp
  exact ⟨PowerSeries.invOfUnit (PowerSeries.rescale (-1) F) 1,
    PowerSeries.invOfUnit_mul _ _ hc⟩

/-- The witness symbol meets that hypothesis: its normalized form `F(x) = f(x/4)` has germ
`1 - F = X qEx`, so `hhatDual_of_reflection` applies to it with `q = qEx`. -/
theorem fEx_normalized : 1 - PowerSeries.rescale (1/4 : ℚ) fEx = PowerSeries.X * qEx := by
  rw [← hhatEx_eq, hhatEx, map_sub, map_one]

/-- The reflection carries `r` to `r^∨ = x + r(-x)`: the reflected germ and the reflected
datum satisfy the same relation `ĥ^∨·r^∨ = X` that `ĥ·r = X` states for the original. -/
theorem hhatDual_mul_rDual (q r : R⟦X⟧) (hqr : q * r = 1) :
    hhatDual q * rDual r = PowerSeries.X := by
  have hHr : PowerSeries.rescale (-1) (PowerSeries.X * q) * PowerSeries.rescale (-1) r
      = -PowerSeries.X := by
    rw [← map_mul, hhat_mul_eq_X q r hqr, PowerSeries.rescale_neg_one_X]
  have hw := PowerSeries.mul_invOfUnit (1 - PowerSeries.rescale (-1) (PowerSeries.X * q)) 1
    (constantCoeff_reflDenom q)
  rw [hhatDual, rDual]
  linear_combination (-(PowerSeries.rescale (-1) r)) * hw
    + (-(PowerSeries.invOfUnit (1 - PowerSeries.rescale (-1) (PowerSeries.X * q)) 1)) * hHr

/-- The reflection fixes the normalization: `constantCoeff r^∨ = constantCoeff r`, so
`d₁^∨ = d₁` and the reflected germ again factors as `ĥ^∨ = X·q^∨` with `q^∨(0) = 1`. -/
theorem hhatDual_eq (q r : R⟦X⟧) (hqr : q * r = 1)
    (h1 : PowerSeries.constantCoeff r = (1 : R)) :
    hhatDual q = PowerSeries.X * PowerSeries.invOfUnit (rDual r) 1 := by
  have hc : PowerSeries.constantCoeff (rDual r) = ((1 : Rˣ) : R) := by
    rw [constantCoeff_rDual, h1]; simp
  have hv := PowerSeries.mul_invOfUnit (rDual r) 1 hc
  calc hhatDual q = hhatDual q * (rDual r * PowerSeries.invOfUnit (rDual r) 1) := by
        rw [hv, mul_one]
    _ = hhatDual q * rDual r * PowerSeries.invOfUnit (rDual r) 1 := by ring
    _ = PowerSeries.X * PowerSeries.invOfUnit (rDual r) 1 := by rw [hhatDual_mul_rDual q r hqr]

/-- `eq:operator-duality`, coefficient form.  For every `n ≥ -1`,

    a_n^∨ = (-1)^{n+1} a_n + [n = 0],

which is `a₀^∨ = 1 - a₀`, `a_n^∨ = (-1)^{n+1} a_n` for `n ≥ 1`, and — at `n = -1`, where the
exponent is `0` — the subdiagonal value `a_{-1}^∨ = a_{-1}` unchanged. -/
theorem lamCoeff_rDual (r : R⟦X⟧) (n : ℕ) :
    lamCoeff (rDual r) (n : ℤ) = (-1) ^ (n + 1) * lamCoeff r (n : ℤ)
      + (if n = 0 then 1 else 0) := by
  rw [lamCoeff_natCast, lamCoeff_natCast, coeff_rDual]
  congr 1
  by_cases h : n = 0 <;> simp [h]

theorem lamCoeff_rDual_neg_one (r : R⟦X⟧) : lamCoeff (rDual r) (-1) = lamCoeff r (-1) := by
  rw [lamCoeff_neg_one, lamCoeff_neg_one, constantCoeff_rDual]

/-- The signature matrix `E_m = diag(1, -1, 1, -1, …)`. -/
def sigMat (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.diagonal fun i => (-1) ^ (i : ℕ)

theorem sigMat_conj (m : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    sigMat m * A * sigMat m
      = Matrix.of fun i j : Fin m => (-1) ^ (i : ℕ) * A i j * (-1) ^ (j : ℕ) := by
  ext i j
  simp only [sigMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]

/-- The entrywise content of `eq:operator-duality`, over all four index regimes at once:
`i ≤ j`, the subdiagonal `i = j + 1`, and everything strictly below it. -/
theorem lamCoeff_rDual_sub (r : R⟦X⟧) (i j : ℕ) :
    lamCoeff (rDual r) ((j : ℤ) - (i : ℤ))
      = (if i = j then 1 else 0)
        - (-1) ^ i * lamCoeff r ((j : ℤ) - (i : ℤ)) * (-1) ^ j := by
  rcases Nat.lt_or_ge j i with hji | hij
  · -- below the diagonal: either the subdiagonal, or a vanishing entry
    rcases Nat.lt_or_ge (j + 1) i with hlt | hge
    · rw [lamCoeff_of_lt _ (by omega), lamCoeff_of_lt r (by omega), ite_eq_right (by omega)]
      ring
    · obtain rfl : i = j + 1 := by omega
      rw [show ((j : ℤ) - ((j + 1 : ℕ) : ℤ)) = -1 by push_cast; ring,
        lamCoeff_rDual_neg_one, ite_eq_right (by omega)]
      have hp : (-1 : R) ^ (j + 1) * (-1) ^ j = -1 := by
        rw [← pow_add, show j + 1 + j = 2 * j + 1 by ring, pow_succ, pow_mul]
        simp
      calc lamCoeff r (-1) = -((-1 : R) ^ (j + 1) * (-1) ^ j * lamCoeff r (-1)) := by
            rw [hp]; ring
        _ = 0 - (-1 : R) ^ (j + 1) * lamCoeff r (-1) * (-1) ^ j := by ring
  · -- on or above the diagonal
    obtain ⟨n, rfl⟩ : ∃ n, j = i + n := ⟨j - i, by omega⟩
    have hidx : ((i + n : ℕ) : ℤ) - (i : ℤ) = (n : ℤ) := by push_cast; ring
    have hp : (-1 : R) ^ i * (-1) ^ (i + n) = (-1) ^ n := by
      rw [← pow_add, show i + (i + n) = 2 * i + n by ring, pow_add, pow_mul]
      simp
    rw [hidx, lamCoeff_rDual]
    calc (-1 : R) ^ (n + 1) * lamCoeff r (n : ℤ) + (if n = 0 then 1 else 0)
        = (if i = i + n then 1 else 0) - (-1) ^ i * lamCoeff r (n : ℤ) * (-1) ^ (i + n) := by
          rw [show (if i = i + n then (1 : R) else 0) = (if n = 0 then (1 : R) else 0) by
            by_cases h : n = 0 <;> simp [h]]
          calc (-1 : R) ^ (n + 1) * lamCoeff r (n : ℤ) + (if n = 0 then 1 else 0)
              = (if n = 0 then (1 : R) else 0)
                - ((-1) ^ i * (-1) ^ (i + n)) * lamCoeff r (n : ℤ) := by
                rw [hp, pow_succ]; ring
            _ = (if n = 0 then (1 : R) else 0)
                - (-1) ^ i * lamCoeff r (n : ℤ) * (-1) ^ (i + n) := by ring

/-- `eq:operator-duality` as a matrix identity: `𝓗^{[m]}_{f^∨} = Id_m - E_m 𝓗^{[m]}_f E_m`.
It holds as printed, on the subdiagonal and at `n = 1` included. -/
theorem hessSection_rDual (r : R⟦X⟧) (m : ℕ) :
    hessSection (rDual r) m = 1 - sigMat m * hessSection r m * sigMat m := by
  rw [sigMat_conj]
  ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply, hessSection, Matrix.one_apply]
  rw [lamCoeff_rDual_sub]
  congr 1
  by_cases h : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]
  · rw [ite_eq_right h, ite_eq_right (fun hij => h (congrArg Fin.val hij))]

/-! ### Finite-order recurrence for a rational symbol -/

/-- The hypothesis `a_j = 0` for `j > K` says exactly that `r = q⁻¹` is a polynomial of
degree at most `K + 1`. -/
theorem lamCoeff_vanish_iff (r : R⟦X⟧) (K : ℕ) :
    (∀ j : ℕ, K < j → lamCoeff r (j : ℤ) = 0)
      ↔ ∀ n : ℕ, K + 1 < n → PowerSeries.coeff n r = 0 := by
  constructor
  · intro h n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [← lamCoeff_natCast r j]
    exact h j (by omega)
  · intro h j hj
    rw [lamCoeff_natCast]
    exact h (j + 1) (by omega)

/-- For a rational symbol whose `r = q⁻¹` is a polynomial — `a_j = 0` for `j > K` — the
sections satisfy a constant-coefficient linear recurrence of order `K + 1`:

    φ_{m+K+1} = p φ_{m+K} - Σ_{u=0}^{K} a_{K-u} φ_{m+u}.

The order is `K + 1 = deg r`, not `deg r + 1`: at `r = 1 + a₀x` the recurrence
`φ_{m+1} = (p - a₀) φ_m` has order one. -/
theorem charSection_recurrence (r : R⟦X⟧) (h1 : PowerSeries.constantCoeff r = (1 : R)) (p : R)
    (K : ℕ) (hK : ∀ j : ℕ, K < j → lamCoeff r (j : ℤ) = 0) (m : ℕ) :
    charSection r p (m + K + 1)
      = p * charSection r p (m + K)
        - ∑ u ∈ Finset.range (K + 1),
            lamCoeff r ((K : ℤ) - (u : ℤ)) * charSection r p (m + u) := by
  rw [charSection_succ' r h1 p (m + K)]
  congr 1
  rw [show m + K + 1 = m + (K + 1) from rfl, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range m,
      lamCoeff r (((m + K : ℕ) : ℤ) - (i : ℤ)) * charSection r p i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [show ((m + K : ℕ) : ℤ) - (i : ℤ) = ((m + K - i : ℕ) : ℤ) by omega,
      hK _ (by omega), zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show ((m + K : ℕ) : ℤ) - ((m + u : ℕ) : ℤ) = (K : ℤ) - (u : ℤ) by push_cast; ring]

/-- The instance that fixes the order.  For `r = 1 + a x`, a polynomial of degree one, the
hypothesis of `charSection_recurrence` holds with `K = 0`, the recurrence reads
`φ_{m+1} = (p - a) φ_m`, and the closed form is `φ_m = (p - a)^m`: order one, not two. -/
theorem charSection_linear (a p : R) (m : ℕ) :
    charSection (1 + PowerSeries.C a * PowerSeries.X) p m = (p - a) ^ m := by
  have h1 : PowerSeries.constantCoeff (1 + PowerSeries.C a * PowerSeries.X) = (1 : R) := by
    simp
  have hlam : ∀ n : ℕ, lamCoeff (1 + PowerSeries.C a * PowerSeries.X) (n : ℤ)
      = if n = 0 then a else 0 := by
    intro n
    rw [lamCoeff_natCast, map_add, PowerSeries.coeff_one, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_C]
    simp
  induction m with
  | zero => simp
  | succ n ih =>
      rw [charSection_succ' _ h1 p n]
      have hsum : ∑ i ∈ Finset.range (n + 1),
          lamCoeff (1 + PowerSeries.C a * PowerSeries.X) ((n : ℤ) - (i : ℤ))
            * charSection (1 + PowerSeries.C a * PowerSeries.X) p i
          = a * charSection (1 + PowerSeries.C a * PowerSeries.X) p n := by
        rw [Finset.sum_range_succ, sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) by norm_num,
          hlam 0, ite_eq_left rfl]
        have : ∀ i ∈ Finset.range n,
            lamCoeff (1 + PowerSeries.C a * PowerSeries.X) ((n : ℤ) - (i : ℤ))
              * charSection (1 + PowerSeries.C a * PowerSeries.X) p i = 0 := by
          intro i hi
          have hin : i < n := Finset.mem_range.mp hi
          rw [show ((n : ℤ) - (i : ℤ)) = ((n - i : ℕ) : ℤ) by omega,
            hlam (n - i), ite_eq_right (by omega), zero_mul]
        rw [Finset.sum_eq_zero this, zero_add]
      rw [hsum, ih, pow_succ]
      ring

end EdreiRecon
