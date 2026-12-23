/-
# Even-rank positivity and residual degree on the rational strata

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`prop:app-even-positive`, `prop:app-residual-degree`, `cor:app-terminal-cases`).

Two independent pieces, in the order the appendix proves them.

* **`prop:app-even-positive`.**  `candMinor_pos_of_even` is the proposition:
  for even `k` the staircase determinant `eq:candD` is strictly positive on
  `(0,1)`.  It is `eq:app-Laplace` read with no cancellation — at even `k` every
  Laplace sign is `1`, so the expansion is a sum of nonnegative amplitudes, and
  it is enough that one of them is nonzero somewhere.  The proof contraposes: a
  vanishing at a single interior `p` forces every amplitude to vanish, and an
  amplitude is a function of the pair of index sets alone, so the determinant
  would then vanish at every `p`.  Non-vanishing at one point is therefore the
  whole content of the strict half, and it is what the appendix supplies from
  `eq:app-full-factor` and `eq:app-valuation-minor`.
  `candMinor_pos_of_even_rootProd` specializes to a finite Pólya-frequency
  symbol, where the total nonnegativity hypothesis is discharged outright and
  only the hook minor remains;  `candMinor_pos_of_even_rootProd_row` is a
  concrete instance, so the hypothesis set is inhabited.

* **`prop:app-residual-degree`.**  `residualDeg` is the residual degree
  `eq:app-residual-degree`.  `residualDeg_eq_natDegree` is the degree identity,
  derived from the factorization `eq:app-full-factor` together with its two
  inputs — the total degree and the two endpoint multiplicities — carried as
  hypotheses.  `residualDeg_succ_sub` is the ledger "one new degree goes to
  exactly one of the residual, the atom at `0`, the atom at `1`",
  unconditional, and with it `residualDeg_increment_mem` is the increment claim
  and `residualDeg_increment_eq_zero_iff` is "the increment is zero exactly when
  one endpoint multiplicity increases".  The arithmetic under all of these is
  `delta0_increment_mem`: passing from `n` to `n+1` moves the packing length by
  one, and the closed form `eq:app-packing-bound` moves by `0` or `1` because
  `k - b` does not exceed `a - b`, which is the hypothesis `k ≤ R`.
  `residualDeg_density` is the residual mass of `prop:app-atomic-masses`,
  `residualDeg_density_of_lt` is the same limit with both endpoint densities
  discharged on the stratum where the first parameter count dominates, and
  `omega_pos` is its positivity below the terminal rank.

Three of the appendix's targets are not restated here because they are already
proved in the tree under their `sec:rational` names.  `cor:app-terminal-cases`
is the terminal-rank block of `Terminal`: `balanced_odd_collapse`,
`pStar_mem_Ioo` and `balanced_even_pos` with the root lemmas beside them.  The
two endpoint densities of `prop:app-atomic-masses` are
`Terminal.tendsto_delta_zero_density` and `Terminal.tendsto_delta_one_density`.
Only the residual mass was missing, and it is here.

`prop:app-L1-rational` is not formalized: it is a weak-convergence statement
about the empirical measures of the parameter zeros, and Mathlib carries no
logarithmic potential theory.

Sorry-free.
-/
import EdreiClass.Hook
import EdreiClass.LaplaceSet
import EdreiClass.Packing
import EdreiClass.Terminal
import EdreiClass.TerminalCutoff
import Mathlib.Data.Rat.Floor

open Finset

namespace EdreiClass

namespace RationalOrders

/-! ## `prop:app-even-positive`

`eq:app-Laplace` writes the staircase determinant as a sum over pairs of index
sets of a monomial in `p` times a sign times a symbol-window minor times a
complementary shift minor.  For even `k` the sign is `1` and the sum has no
cancellation, which is the whole of the proposition. -/

section EvenPositive

variable {n : ℕ}

/-- The amplitude of `eq:app-Laplace` at a pair of index sets: the symbol-window
minor against the complementary shift minor.  It does not depend on `p`, which
is what makes a single non-vanishing point decide positivity everywhere. -/
noncomputable def amp (d : ℕ → ℝ) (k : ℕ) (n : ℕ) (s t : Finset (Fin n)) : ℝ :=
  LaplaceSet.minor (symbolWindow d k n) s t
    * LaplaceSet.minor (shiftPow (R := ℝ) k n) sᶜ tᶜ

/-- Every amplitude is nonnegative when the symbol window is totally
nonnegative: the shift minor is `0` or `1` by `LaplaceSet.minor_shiftPow`, and
the symbol minor is a minor of a totally nonnegative matrix listed increasingly
on both sides. -/
theorem amp_nonneg {d : ℕ → ℝ} {k : ℕ}
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (s t : Finset (Fin n)) : 0 ≤ amp d k n s t := by
  have hΔ : 0 ≤ LaplaceSet.minor (symbolWindow d k n) s t := by
    by_cases h : t.card = s.card
    · rw [LaplaceSet.minor_of_card _ h]
      exact hTN s.card _ _
        (mem_increasingSelections.mpr (s.orderEmbOfFin rfl).strictMono)
        (mem_increasingSelections.mpr (t.orderEmbOfFin h).strictMono)
    · rw [LaplaceSet.minor_of_card_ne _ h]
  have hshift : 0 ≤ LaplaceSet.minor (shiftPow (R := ℝ) k n) sᶜ tᶜ := by
    by_cases h : tᶜ.card = sᶜ.card
    · rw [LaplaceSet.minor_shiftPow k h]
      split <;> norm_num
    · rw [LaplaceSet.minor_of_card_ne _ h]
  exact mul_nonneg hΔ hshift

/-- **`eq:app-Laplace` at even `k`.**  The sign collapses and the staircase
determinant is the plain nonnegative combination of its amplitudes. -/
theorem candMinor_eq_sum_amp {d : ℕ → ℝ} {k : ℕ} (hd0 : d 0 = 1) (hk : Even k) (p : ℝ) :
    candMinor p d k n
      = ∑ s : Finset (Fin n), ∑ t ∈ Finset.univ.powersetCard s.card,
          p ^ s.card * (1 - p) ^ sᶜ.card * amp d k n s t := by
  rw [candMinor, candMatrix_eq_transpose p d hd0, Matrix.det_transpose, pencilWindow,
    LaplaceSet.det_pencil_eq_sum_minor]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [amp, ← mul_assoc, mul_comm ((-1 : ℝ) ^ (LaplaceSet.idxSum s + LaplaceSet.idxSum t)),
    mul_assoc, LaplaceSet.sign_mul_minor_shiftPow k s t,
    (hk.mul_right sᶜ.card).neg_one_pow, one_mul]

/-- **`prop:app-even-positive`.**  For even `k`, a totally nonnegative symbol
window and a symbol normalized by `d 0 = 1`, the staircase determinant
`eq:candD` is strictly positive throughout `(0,1)` as soon as it is nonzero at a
single point.

The appendix supplies that point from `eq:app-full-factor`: below the terminal
rank the finite factorization leaves a residual that does not vanish at the
endpoint, and `eq:app-valuation-minor` exhibits the positive minor.  Here the
non-vanishing is the hypothesis `hne`, and no constraint is placed on where it
holds — the amplitudes are independent of `p`, so one point anywhere is
enough. -/
theorem candMinor_pos_of_even {d : ℕ → ℝ} {k : ℕ} (hd0 : d 0 = 1) (hk : Even k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    {p₀ : ℝ} (hne : candMinor p₀ d k n ≠ 0)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < candMinor p d k n := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  have hterm : ∀ s : Finset (Fin n), ∀ t ∈ Finset.univ.powersetCard s.card,
      0 ≤ p ^ s.card * (1 - p) ^ sᶜ.card * amp d k n s t := fun s t _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq.le _)) (amp_nonneg hTN s t)
  have hnn : 0 ≤ candMinor p d k n := by
    rw [candMinor_eq_sum_amp hd0 hk p]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg (hterm s)
  rcases hnn.lt_or_eq with h | h
  · exact h
  -- A zero at one interior point forces every amplitude to vanish, and the
  -- amplitudes do not see `p`, so the determinant would vanish identically.
  exfalso
  refine hne ?_
  have hsum : ∑ s : Finset (Fin n), ∑ t ∈ Finset.univ.powersetCard s.card,
      p ^ s.card * (1 - p) ^ sᶜ.card * amp d k n s t = 0 := by
    rw [← candMinor_eq_sum_amp hd0 hk p, ← h]
  have hzero : ∀ s : Finset (Fin n), ∀ t ∈ Finset.univ.powersetCard s.card,
      amp d k n s t = 0 := by
    intro s t ht
    have h1 : ∀ u ∈ (Finset.univ : Finset (Finset (Fin n))),
        ∑ v ∈ Finset.univ.powersetCard u.card,
          p ^ u.card * (1 - p) ^ uᶜ.card * amp d k n u v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => Finset.sum_nonneg (hterm u))).mp hsum
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (hterm s)).mp (h1 s (Finset.mem_univ s)) t ht
    have hpow : p ^ s.card * (1 - p) ^ sᶜ.card ≠ 0 :=
      ne_of_gt (mul_pos (pow_pos hp0 _) (pow_pos hq _))
    exact (mul_eq_zero.mp h2).resolve_left hpow
  rw [candMinor_eq_sum_amp hd0 hk p₀]
  exact Finset.sum_eq_zero fun s _ =>
    Finset.sum_eq_zero fun t ht => by rw [hzero s t ht, mul_zero]

/-- **`prop:app-even-positive` on a finite Pólya-frequency symbol.**  For a
symbol whose generating function is a finite product of factors `1 + y z` with
every `y ≥ 0`, the total nonnegativity hypothesis is discharged by
`minorsNonneg_symbolWindow_rootProd`, and the non-vanishing input reduces to the
hook minor at `p = 1` of `thm:classification`. -/
theorem candMinor_pos_of_even_rootProd {ys : List ℝ} (hy : ∀ y ∈ ys, 0 ≤ y) {k : ℕ}
    (hk : Even k) (hΔ : (hookMatrix (rootProdCoeff ys) n k).det ≠ 0)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < candMinor p (rootProdCoeff ys) k n := by
  refine candMinor_pos_of_even (rootProdCoeff_zero ys) hk
    (fun r => minorsNonneg_symbolWindow_rootProd hy k n r) (p₀ := 1) ?_ hp0 hp1
  rw [candMinor_one_eq_det_hookMatrix _ (rootProdCoeff_zero ys)]
  exact hΔ

/-- The hypotheses of `candMinor_pos_of_even_rootProd` are inhabited: at `n = 1`
the hook minor is an elementary symmetric function of the roots, positive as
soon as `k` does not exceed their number.  This is the one-row case of
`eq:hook-criterion`, `det_hookMatrix_rootProd_one_pos_iff`. -/
theorem candMinor_pos_of_even_rootProd_row {ys : List ℝ} (hy : ∀ y ∈ ys, 0 < y) {k : ℕ}
    (hk : Even k) (hka : k ≤ ys.length) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < candMinor p (rootProdCoeff ys) k 1 :=
  candMinor_pos_of_even_rootProd (fun y hy' => (hy y hy').le) hk
    (ne_of_gt ((det_hookMatrix_rootProd_one_pos_iff ys hy k).mpr hka)) hp0 hp1

end EvenPositive

/-! ## `prop:app-residual-degree`

`eq:app-full-factor` splits the staircase determinant into a power of `p`, a
power of `1 - p` and a residual, and `eq:app-residual-degree` says the residual
carries the rest of the total degree.  What the increment claim needs is
arithmetic: the closed form `eq:app-packing-bound` of the exponent at `p = 0`
moves by `0` or `1` when the size moves by one. -/

section ResidualDegree

open Packing

/-- **`eq:app-residual-degree`**, the residual degree. -/
noncomputable def residualDeg (n k a b : ℕ) : ℤ :=
  (n : ℤ) - k - delta0 n k a b - delta1 n k a b

/-- **`eq:app-full-factor` with `eq:app-residual-degree`.**  Once the two
endpoint multiplicities of `prop:app-endpoint-orders` and `prop:app-order-one`
are known and the total degree is `n`, the residual degree is the stated
difference, by arithmetic on degrees.

The three inputs are hypotheses in the type, but none of them is open.

`hdeg` is *not* the perturbation argument of the proposition's first paragraph.
At odd `k` it is `RationalSigns.natDegree_staircasePoly`, four lemmas over
`eq:app-Laplace` read at the *top* coefficient rather than the bottom: the
Laplace sign `(-1)^{k|C|}` and the leading coefficient `(-1)^{|C|}` of
`X^i(1-X)^m` cancel, so `[p^n]𝒟_{n,k}` is the plain sum of the amplitudes, which
are nonnegative and so vanish together only when `𝒟_{n,k} ≡ 0`.  No deformation,
no root-locus compactness, no limit.

`he0` and `he1` are the endpoint orders, which rest on the skew-hook criterion
`lem:app-skew-hook`; that criterion needs supersymmetric skew Schur functions,
absent from Mathlib, and is built over `LGV` and its five companion modules, so
it too is a theorem now (`LGVOddTableauM.endpoint_order_uncond`) rather than an
assumption.  `RationalSigns.natDegree_residual_of_factor` supplies all three. -/
theorem residualDeg_eq_natDegree {P Q : Polynomial ℝ} {n k a b e0 e1 : ℕ}
    (hfac : P = Polynomial.X ^ e0 * (Polynomial.X - Polynomial.C 1) ^ e1 * Q)
    (hQ : Q ≠ 0) (hdeg : P.natDegree = n)
    (he0 : (e0 : ℤ) = (k : ℤ) + delta0 n k a b) (he1 : (e1 : ℤ) = delta1 n k a b) :
    (Q.natDegree : ℤ) = residualDeg n k a b := by
  have hX : (Polynomial.X : Polynomial ℝ) ^ e0 ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hX1 : ((Polynomial.X - Polynomial.C 1 : Polynomial ℝ)) ^ e1 ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)
  have hd1 : ((Polynomial.X - Polynomial.C 1 : Polynomial ℝ)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C 1
  have hsplit : P.natDegree = e0 + e1 + Q.natDegree := by
    rw [hfac, Polynomial.natDegree_mul (mul_ne_zero hX hX1) hQ,
      Polynomial.natDegree_mul hX hX1, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_X, hd1, mul_one, mul_one]
  rw [hdeg] at hsplit
  have hcast : (n : ℤ) = (e0 : ℤ) + (e1 : ℤ) + (Q.natDegree : ℤ) := by exact_mod_cast hsplit
  rw [residualDeg]
  omega

/-- **The ledger.**  One degree is added at each step, and it goes to exactly one
of the residual, the endpoint at `0`, or the endpoint at `1`.  Unconditional. -/
theorem residualDeg_succ_sub (n k a b : ℕ) :
    residualDeg (n + 1) k a b - residualDeg n k a b
      = 1 - ((delta0 (n + 1) k a b - delta0 n k a b)
              + (delta1 (n + 1) k a b - delta1 n k a b)) := by
  rw [residualDeg, residualDeg]
  push_cast
  ring

/-! ### The arithmetic of the increment

`eq:app-packing-bound` evaluates the exponent at `p = 0` in closed form.
Stepping the size steps the packing length, and the closed form moves by `0` or
`1` precisely because the number of blocks does not exceed the period. -/

/-- The closed form moves by `0` or `1` when the packing length moves by one,
provided the block count `s` does not exceed the period `r`.  Inside a period
the truncated remainder advances by at most one; at the wrap the quotient gains
`s` and the remainder drops to `0`, a net `0` for `s < r` and a net `1` for
`s = r`. -/
private theorem packing_incr (r s L : ℕ) (hr : 0 < r) (hsr : s ≤ r) :
    s * ((L + 1) / r) + min s ((L + 1) % r) = s * (L / r) + min s (L % r)
      ∨ s * ((L + 1) / r) + min s ((L + 1) % r) = s * (L / r) + min s (L % r) + 1 := by
  have hmod : L % r < r := Nat.mod_lt _ hr
  have hdm := Nat.div_add_mod L r
  rcases Nat.lt_or_ge (L % r + 1) r with hlt | hge
  · have hL1 : L + 1 = (L % r + 1) + r * (L / r) := by omega
    have hd : (L + 1) / r = L / r := by
      rw [hL1, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hm : (L + 1) % r = L % r + 1 := by
      rw [hL1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hd, hm]
    have key : ∀ X M : ℕ,
        X + min s (M + 1) = X + min s M ∨ X + min s (M + 1) = X + min s M + 1 := by
      intro X M; omega
    exact key _ _
  · have hwrap : L % r + 1 = r := by omega
    have hstep : r * (L / r + 1) = r * (L / r) + r := by ring
    have hL1 : L + 1 = 0 + r * (L / r + 1) := by omega
    have hd : (L + 1) / r = L / r + 1 := by
      rw [hL1, Nat.add_mul_div_left _ _ hr, Nat.zero_div, Nat.zero_add]
    have hm : (L + 1) % r = 0 := by
      rw [hL1, Nat.add_mul_mod_self_left, Nat.zero_mod]
    have hms : s * (L / r + 1) = s * (L / r) + s := by ring
    rw [hd, hm, hms]
    have key : ∀ X : ℕ, X + s + min s 0 = X + min s (L % r)
        ∨ X + s + min s 0 = X + min s (L % r) + 1 := by
      intro X; omega
    exact key _

/-- **The exponent at `p = 0` in the closed form `eq:app-packing-bound`.**  For
`b < k ≤ a` and `a ≤ n` it is the packing count with block number `k - b`,
period `a - b` and length `n - a`. -/
theorem delta0_eq_packing (n k a b : ℕ) (hba : b < a) (hbk : b < k) (hka : k ≤ a)
    (han : a ≤ n) :
    delta0 n k a b
      = ((k - b : ℕ) : ℤ) * (((n - a) / (a - b) : ℕ) : ℤ)
          + ((min (k - b) ((n - a) % (a - b)) : ℕ) : ℤ) := by
  have hr : 0 < a - b := by omega
  have hsr : k - b ≤ a - b := by omega
  rw [delta0, ite_eq_left ⟨hba, hbk⟩]
  have hcongr : ∀ j ∈ Finset.Icc 1 (k - b),
      ceilDivInt ((n : ℤ) - a - j + 1) ((a : ℤ) - b)
        = ceilDivInt (((n - a : ℕ) : ℤ) - j + 1) (((a - b : ℕ) : ℤ)) := by
    intro j _
    congr 1 <;> omega
  rw [Finset.sum_congr rfl hcongr, sum_ceilDivInt_eq_packing (a - b) (k - b) (n - a) hr hsr]

/-- **`prop:app-residual-degree`, the arithmetic core.**  Stepping the size moves
the exponent at `p = 0` by `0` or `1`.  This is where `k ≤ R` is used: it makes
the block count `k - b` no larger than the period `a - b`, so at most one block
boundary is crossed at any one step. -/
theorem delta0_increment_mem (n k a b : ℕ) (hka : k ≤ a) (han : a ≤ n) :
    delta0 (n + 1) k a b - delta0 n k a b = 0
      ∨ delta0 (n + 1) k a b - delta0 n k a b = 1 := by
  rcases Nat.lt_or_ge b a with hba | hba
  · rcases Nat.lt_or_ge b k with hbk | hbk
    · have hL : n + 1 - a = (n - a) + 1 := by omega
      rw [delta0_eq_packing n k a b hba hbk hka han,
        delta0_eq_packing (n + 1) k a b hba hbk hka (by omega), hL]
      rcases packing_incr (a - b) (k - b) (n - a) (by omega) (by omega) with h | h
      · left
        have h' : ((k - b : ℕ) : ℤ) * ((((n - a) + 1) / (a - b) : ℕ) : ℤ)
            + ((min (k - b) (((n - a) + 1) % (a - b)) : ℕ) : ℤ)
            = ((k - b : ℕ) : ℤ) * (((n - a) / (a - b) : ℕ) : ℤ)
              + ((min (k - b) ((n - a) % (a - b)) : ℕ) : ℤ) := by exact_mod_cast h
        omega
      · right
        have h' : ((k - b : ℕ) : ℤ) * ((((n - a) + 1) / (a - b) : ℕ) : ℤ)
            + ((min (k - b) (((n - a) + 1) % (a - b)) : ℕ) : ℤ)
            = ((k - b : ℕ) : ℤ) * (((n - a) / (a - b) : ℕ) : ℤ)
              + ((min (k - b) ((n - a) % (a - b)) : ℕ) : ℤ) + 1 := by exact_mod_cast h
        omega
    · left
      rw [delta0_eq_zero_of_le n k a b hbk, delta0_eq_zero_of_le (n + 1) k a b hbk]
      ring
  · left
    rw [delta0, delta0, ite_eq_right (by omega : ¬(b < a ∧ b < k)),
      ite_eq_right (by omega : ¬(b < a ∧ b < k))]
    ring

/-- The mirror at `p = 1`: the exponent there is the one at `p = 0` with the two
parameter counts exchanged, so the same bound holds with the roles swapped. -/
theorem delta1_increment_mem (n k a b : ℕ) (hkb : k ≤ b) (hbn : b ≤ n) :
    delta1 (n + 1) k a b - delta1 n k a b = 0
      ∨ delta1 (n + 1) k a b - delta1 n k a b = 1 := by
  have h : ∀ m : ℕ, delta1 m k a b = delta0 m k b a := fun m => by
    rw [delta1, delta0]
  rw [h, h]
  exact delta0_increment_mem n k b a hkb hbn

/-- **`prop:app-residual-degree`, the increment.**  Below the terminal rank the
residual degree gains `0` or `1` at each step.  `k ≤ max a b` is the hypothesis
`k ≤ R`; `max a b ≤ n` puts the step inside the range where the endpoint
formulas are the packing bound. -/
theorem residualDeg_increment_mem (n k a b : ℕ) (hk : k ≤ max a b) (hn : max a b ≤ n) :
    residualDeg (n + 1) k a b - residualDeg n k a b = 0
      ∨ residualDeg (n + 1) k a b - residualDeg n k a b = 1 := by
  rw [residualDeg_succ_sub]
  rcases Nat.le_total a b with hab | hab
  · -- The second parameter count dominates: the atom at `0` is identically zero.
    have hz : ∀ m : ℕ, delta0 m k a b = 0 := fun m => by
      rw [delta0, ite_eq_right (by omega : ¬(b < a ∧ b < k))]
    have h1 := delta1_increment_mem n k a b (by omega) (by omega)
    rw [hz, hz]
    rcases h1 with h | h <;> [right; left] <;> omega
  · -- The first dominates: the atom at `1` is identically zero.
    have hz : ∀ m : ℕ, delta1 m k a b = 0 := fun m => by
      rw [delta1, ite_eq_right (by omega : ¬(a < b ∧ a < k))]
    have h0 := delta0_increment_mem n k a b (by omega) (by omega)
    rw [hz, hz]
    rcases h0 with h | h <;> [right; left] <;> omega

/-- **`prop:app-residual-degree`, last sentence.**  The increment is zero exactly
when one endpoint multiplicity increases at that step.  Unconditional: it is the
ledger read as an equivalence. -/
theorem residualDeg_increment_eq_zero_iff (n k a b : ℕ) :
    residualDeg (n + 1) k a b - residualDeg n k a b = 0
      ↔ (delta0 (n + 1) k a b - delta0 n k a b)
          + (delta1 (n + 1) k a b - delta1 n k a b) = 1 := by
  rw [residualDeg_succ_sub]
  omega

end ResidualDegree

/-! ## The residual mass of `prop:app-atomic-masses`

The two endpoint densities are `Terminal.tendsto_delta_zero_density` and
`Terminal.tendsto_delta_one_density`.  What remains is that the residual carries
the rest of the mass, and that it is strictly positive below the terminal
rank. -/

section Density

open Filter Topology Packing

/-- `Packing.ceilDivInt` is the real ceiling of the same quotient.  The endpoint
formulas are stated over the rationals inside `ceilDivInt` and over the reals in
the density limits; this is the bridge, `Rat.ceil_cast`. -/
theorem ceilDivInt_eq_ceil_real (x r : ℤ) :
    ceilDivInt x r = ⌈((x : ℝ) / (r : ℝ))⌉ := by
  rw [ceilDivInt, ← Rat.ceil_cast (α := ℝ) ((x : ℚ) / (r : ℚ))]
  congr 1
  push_cast
  ring

/-- The exponent at `p = 0` in the real-ceiling form the density limits use. -/
theorem delta0_eq_realSum (n k a b : ℕ) (hba : b < a) (hbk : b < k) :
    (delta0 n k a b : ℝ)
      = ∑ j ∈ Finset.Icc 1 (k - b), (⌈((n : ℝ) - a - j + 1) / ((a : ℝ) - b)⌉ : ℝ) := by
  rw [delta0, ite_eq_left ⟨hba, hbk⟩, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq : (((n : ℤ) - a - j + 1 : ℤ) : ℝ) / (((a : ℤ) - b : ℤ) : ℝ)
      = ((n : ℝ) - a - j + 1) / ((a : ℝ) - b) := by push_cast; ring
  rw [ceilDivInt_eq_ceil_real, hq]

/-- The mirror statement at `p = 1`. -/
theorem delta1_eq_realSum (n k a b : ℕ) (hab : a < b) (hak : a < k) :
    (delta1 n k a b : ℝ)
      = ∑ j ∈ Finset.Icc 1 (k - a), (⌈((n : ℝ) - b - j + 1) / ((b : ℝ) - a)⌉ : ℝ) := by
  have h : delta1 n k a b = delta0 n k b a := by rw [delta1, delta0]
  rw [h]
  exact delta0_eq_realSum n k b a hab hak

/-- `eq:app-theta0` on `delta0` itself: `tendsto_delta_zero_density` read
through `delta0_eq_realSum`. -/
theorem tendsto_delta0_density {k a b : ℕ} (hba : b < a) (hbk : b < k) :
    Tendsto (fun n : ℕ => (delta0 n k a b : ℝ) / ((n : ℝ) - k)) atTop
      (𝓝 (((k : ℝ) - b) / ((a : ℝ) - b))) := by
  refine (tendsto_delta_zero_density hba hbk.le).congr fun n => ?_
  rw [delta0_eq_realSum n k a b hba hbk]

/-- When the first parameter count dominates there is no atom at `1`. -/
theorem tendsto_delta1_density_zero {k a b : ℕ} (hba : b ≤ a) :
    Tendsto (fun n : ℕ => (delta1 n k a b : ℝ) / ((n : ℝ) - k)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n => ?_
  rw [delta1, ite_eq_right (by omega : ¬(a < b ∧ a < k))]
  simp

/-- **`prop:app-atomic-masses`, the residual mass.**  The three densities sum to
one, so once the endpoint atoms are known the residual carries what is left. -/
theorem residualDeg_density {k a b : ℕ} {θ0 θ1 : ℝ}
    (h0 : Tendsto (fun n : ℕ => (delta0 n k a b : ℝ) / ((n : ℝ) - k)) atTop (𝓝 θ0))
    (h1 : Tendsto (fun n : ℕ => (delta1 n k a b : ℝ) / ((n : ℝ) - k)) atTop (𝓝 θ1)) :
    Tendsto (fun n : ℕ => (residualDeg n k a b : ℝ) / ((n : ℝ) - k)) atTop
      (𝓝 (1 - θ0 - θ1)) := by
  have hone : Tendsto (fun n : ℕ => ((n : ℝ) - k) / ((n : ℝ) - k)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have hlt : (k : ℝ) < n := by exact_mod_cast hn
    rw [div_self (by linarith : ((n : ℝ) - k) ≠ 0)]
  refine ((hone.sub h0).sub h1).congr' ?_
  filter_upwards with n
  rw [residualDeg]
  push_cast
  rw [div_sub_div_same, div_sub_div_same]

/-- **`prop:app-atomic-masses` on the stratum where the first parameter count
dominates**, with both endpoint densities discharged: the residual mass is
`1 - (k-b)/(a-b)`. -/
theorem residualDeg_density_of_lt {k a b : ℕ} (hba : b < a) (hbk : b < k) :
    Tendsto (fun n : ℕ => (residualDeg n k a b : ℝ) / ((n : ℝ) - k)) atTop
      (𝓝 (1 - ((k : ℝ) - b) / ((a : ℝ) - b))) := by
  simpa using
    residualDeg_density (tendsto_delta0_density hba hbk) (tendsto_delta1_density_zero hba.le)

/-- **`prop:app-atomic-masses`, positivity of the residual mass.**  Below the
terminal rank the residual keeps strictly positive mass: with the first
parameter count dominating and `k` below it, the atom at `0` is strictly less
than one and the atom at `1` vanishes. -/
theorem omega_pos {k a b : ℕ} (hba : b < a) (hka : k < a) :
    0 < 1 - ((k : ℝ) - b) / ((a : ℝ) - b) := by
  have hb : (b : ℝ) < a := by exact_mod_cast hba
  have hk : (k : ℝ) < a := by exact_mod_cast hka
  have hd : (0 : ℝ) < (a : ℝ) - b := by linarith
  rw [sub_pos, div_lt_one hd]
  linarith

end Density

end RationalOrders

end EdreiClass
