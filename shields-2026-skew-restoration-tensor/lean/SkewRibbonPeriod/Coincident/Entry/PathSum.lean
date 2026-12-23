-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/PathSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/PathSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/PathSum.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.BandInverse

/-!
# The clock trace of the bordered band matrix as a sum over band paths

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The full finite inverse is the sum over increasing
band paths.  A surviving differentiated edge originally has length `B` or `B + 1`, and every other
edge has length one."

The marked matrix of the coincident source is a band-staircase matrix `A` (diagonal blocks `M_a`,
rank-one couplings `x_{a-c} E_{j₀,k₀}`), bordered by an end column `c` at band `0` and an end row
`r` at band `L` (`stairBorder`).  A clock shifts every entry down by the band gap `B ≥ 1`, so the
shifted matrix `E` of the interior is strictly band-lower.

* `trace_stair_strict`: `tr(A⁻¹ E) = 0` for a strictly band-lower `E`.
* `bordered_inv`: the inverse of `[[A, c], [r, 0]]` with `ρ = r A⁻¹ c ≠ 0`.
* `bordered_trace`: for a bordered matrix `[[A, c], [r, 0]]` and any bordered `[[E, e_c], [e_r,
  e₀₀]]` with `tr(A⁻¹ E) = 0`, the trace against the inverse is
  `-(r A⁻¹ E A⁻¹ c - e_r A⁻¹ c - r A⁻¹ e_c + e₀₀) / (r A⁻¹ c)`.
* `stairInvBlock_rankOne_gt`: below the diagonal every inverse block is rank one,
  `X_{a,b} = σ_{b,a} (M_a⁻¹ e_{j₀}) (e_{k₀}ᵗ M_b⁻¹)` with `σ_{b,a} = -∑_{b ≤ c < a} x_{a-c} t_{b,c}`
  (`stairSigma`).
* `portTV_adjacent`: with the adjacent coupling `x₁ = y` alone, the port recursion is
  `t_{b,b+k} = (-y)^k ∏_{b < c ≤ b+k} q_c`, and `t_{b,a} = q_a σ_{b,a}` (`portTV_eq_sigma`).
* `stair_path_sum`: `r A⁻¹ E A⁻¹ c` is the sum over pairs of bands `c < a` of the end vector of
  band `a`, the block `E_{a,c}` and the start vector of band `c`; `endVec_lt`, `startVec_pos`
  identify these, away from the two end bands, with `σ_{a,L} (r M_L⁻¹ e_{j₀})` times the row `k₀`
  of `M_a⁻¹` and `σ_{0,c} (e_{k₀}ᵗ M_0⁻¹ c)` times the column `j₀` of `M_c⁻¹`.  The middle factor
  is then the long-edge contraction of `LongEdge` (`Contacts.edge_clock`, `Contacts.edge_hall`).

The scripted check is `scripts/check_long_edge.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The bordered trace -/

section Bordered

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- The trace of a strictly lower matrix against a lower-triangular inverse vanishes: if every
nonzero entry of `E` pairs with a vanishing entry of `X`, `∑ E_{pq} X_{qp} = 0`. -/
theorem trace_zero_of_pairing (E X : Matrix m m K) (h : ∀ p q, E p q = 0 ∨ X q p = 0) :
    ∑ p, ∑ q, E p q * X q p = 0 :=
  Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
    rcases h p q with h | h <;> simp [h]

/-- The inverse of a bordered matrix `[[A, c], [r, 0]]`, with `s = -1 / (r A⁻¹ c)`. -/
theorem bordered_inv (A : Matrix m m K) (c : Matrix m Unit K) (r : Matrix Unit m K)
    (hA : IsUnit A.det) (hρ : (r * A⁻¹ * c) () () ≠ 0) :
    (fromBlocks A c r 0)⁻¹ =
      fromBlocks (A⁻¹ + (-((r * A⁻¹ * c) () ())⁻¹) • (A⁻¹ * c * r * A⁻¹))
        ((((r * A⁻¹ * c) () ())⁻¹) • (A⁻¹ * c)) ((((r * A⁻¹ * c) () ())⁻¹) • (r * A⁻¹))
        (Matrix.of fun _ _ => -((r * A⁻¹ * c) () ())⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have hAX : A * A⁻¹ = 1 := mul_nonsing_inv A hA
  set ρ := (r * A⁻¹ * c) () () with hρdef
  have hrc : r * A⁻¹ * c = Matrix.of fun _ _ => ρ := by ext ⟨⟩ ⟨⟩; rfl
  rw [fromBlocks_multiply]
  have e1 : A * (A⁻¹ + (-ρ⁻¹) • (A⁻¹ * c * r * A⁻¹)) + c * ((ρ⁻¹) • (r * A⁻¹)) = 1 := by
    rw [Matrix.mul_add, hAX, Matrix.mul_smul, Matrix.mul_smul]
    simp only [← Matrix.mul_assoc, hAX, Matrix.one_mul]
    rw [neg_smul, neg_add_cancel_right]
  have e2 : A * (ρ⁻¹ • (A⁻¹ * c)) + c * (Matrix.of fun _ _ => -ρ⁻¹ : Matrix Unit Unit K) = 0 := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hAX, Matrix.one_mul]
    ext i ⟨⟩
    simp [Matrix.mul_apply, mul_comm]
  have e3 : r * (A⁻¹ + (-ρ⁻¹) • (A⁻¹ * c * r * A⁻¹)) + (0 : Matrix Unit Unit K) * (ρ⁻¹ • (r * A⁻¹)) = 0 := by
    rw [Matrix.zero_mul, add_zero, Matrix.mul_add, Matrix.mul_smul]
    have : r * (A⁻¹ * c * r * A⁻¹) = (r * A⁻¹ * c) * (r * A⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [this, hrc]
    ext ⟨⟩ j
    simp [Matrix.mul_apply, hρ]
  have e4 : r * (ρ⁻¹ • (A⁻¹ * c)) + (0 : Matrix Unit Unit K) * (Matrix.of fun _ _ => -ρ⁻¹) = 1 := by
    rw [Matrix.zero_mul, add_zero, Matrix.mul_smul, ← Matrix.mul_assoc, hrc]
    ext ⟨⟩ ⟨⟩
    simp [hρ]
  rw [e1, e2, e3, e4, fromBlocks_one]

/-- **The bordered trace.**  For `𝓜 = [[A, c], [r, 0]]` with `A` invertible and `ρ = r A⁻¹ c ≠ 0`,
and any `𝓔 = [[E, e_c], [e_r, e₀₀]]` with `tr(A⁻¹ E) = 0`,
`tr(𝓜⁻¹ 𝓔) = -(r A⁻¹ E A⁻¹ c - e_r A⁻¹ c - r A⁻¹ e_c + e₀₀) / ρ`. -/
theorem bordered_trace (A E : Matrix m m K) (c ec : Matrix m Unit K) (r er : Matrix Unit m K)
    (e00 : K) (hA : IsUnit A.det) (hρ : (r * A⁻¹ * c) () () ≠ 0)
    (htr : ∑ p, ∑ q, E p q * A⁻¹ q p = 0) :
    ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q * (fromBlocks A c r 0)⁻¹ q p =
      -((r * A⁻¹ * E * A⁻¹ * c) () () - (er * A⁻¹ * c) () () - (r * A⁻¹ * ec) () () + e00) /
        (r * A⁻¹ * c) () () := by
  have htrace : ∀ (P Q : Matrix (m ⊕ Unit) (m ⊕ Unit) K),
      ∑ p, ∑ q, P p q * Q q p = (P * Q).trace := fun P Q => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have htrE : (E * A⁻¹).trace = 0 := by rw [← htr]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hunit : ∀ U : Matrix Unit Unit K, U.trace = U () () := fun U => by
    simp [Matrix.trace]
  rw [htrace, bordered_inv A c r hA hρ, fromBlocks_multiply]
  set ρ := (r * A⁻¹ * c) () ()
  have hsplit : ∀ (P : Matrix m m K) (Q R : Matrix _ _ K) (U : Matrix Unit Unit K),
      (fromBlocks P Q R U).trace = P.trace + U () () := fun P Q R U => by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [hsplit]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, htrE,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : (E * (A⁻¹ * c * r * A⁻¹)).trace = (r * A⁻¹ * E * A⁻¹ * c) () () := by
    rw [← hunit (r * A⁻¹ * E * A⁻¹ * c)]
    have : E * (A⁻¹ * c * r * A⁻¹) = (E * A⁻¹ * c) * (r * A⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : (ec * (r * A⁻¹)).trace = (r * A⁻¹ * ec) () () := by
    rw [Matrix.trace_mul_comm, hunit]
  have h3 : (er * (A⁻¹ * c)) () () = (er * A⁻¹ * c) () () := by
    rw [Matrix.mul_assoc]
  have h4 : ((Matrix.of fun _ _ => e00 : Matrix Unit Unit K) *
      (Matrix.of fun _ _ => -ρ⁻¹ : Matrix Unit Unit K)) () () = -(e00 * ρ⁻¹) := by
    simp [Matrix.mul_apply]
  rw [h1, h2, h3, h4]
  field_simp
  ring

end Bordered

/-! ### Rank-one inverse blocks -/

section RankOne

variable (M : ℕ → Matrix n n K) (x : ℕ → K) (j0 k0 : n)

/-- The path weight `σ_{b,a} = -∑_{b ≤ c < a} x_{a-c} t_{b,c}` of the block `(a, b)`. -/
noncomputable def stairSigma (b a : ℕ) : K :=
  -∑ c ∈ Finset.Ico b a, x (a - c) * portTV (fun a => (M a)⁻¹ k0 j0) x b c

/-- **The inverse blocks below the diagonal are rank one**:
`X_{a,b} = σ_{b,a} (M_a⁻¹ e_{j₀}) (e_{k₀}ᵗ M_b⁻¹)` for `b < a`. -/
theorem stairInvBlock_rankOne_gt {a b : ℕ} (hab : b < a) (i s : n) :
    stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) a b i s =
      stairSigma M x j0 k0 b a * ((M a)⁻¹ i j0 * (M b)⁻¹ k0 s) := by
  rw [stairInvBlock_gt _ _ hab]
  simp only [Matrix.neg_apply, Matrix.mul_apply]
  have h1 : ∀ t, (∑ c ∈ Finset.Ico b a, rankOne j0 k0 (x (a - c)) *
      stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) c b) t s =
        if t = j0 then ∑ c ∈ Finset.Ico b a, x (a - c) *
          (portTV (fun a => (M a)⁻¹ k0 j0) x b c * (M b)⁻¹ k0 s) else 0 := by
    intro t
    rw [Matrix.sum_apply t s (Finset.Ico b a)]
    simp only [rankOne_mul_apply]
    by_cases ht : t = j0
    · simp only [ht, if_true]
      exact Finset.sum_congr rfl fun c _ => by rw [stairInvBlock_row_rankOne]
    · simp [ht]
  simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold stairSigma
  rw [neg_mul, Finset.sum_mul, neg_inj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The port recursion is `q_a σ_{b,a}` above the start. -/
theorem portTV_eq_sigma {a b : ℕ} (hab : b < a) :
    portTV (fun a => (M a)⁻¹ k0 j0) x b a = (M a)⁻¹ k0 j0 * stairSigma M x j0 k0 b a := by
  rw [portTV_gt _ _ hab, stairSigma, mul_neg]

/-- **Adjacent couplings alone**: with `x₁ = y` and `x_d = 0` for `d ≥ 2`, the port recursion is
`t_{b,a} = (-y)^{a-b} ∏_{b < c ≤ a} q_c`. -/
theorem portTV_adjacent (y : K) (hx : ∀ d, x d = if d = 1 then y else 0) (b : ℕ) :
    ∀ k, portTV (fun a => (M a)⁻¹ k0 j0) x b (b + k) =
      (-y) ^ k * ∏ c ∈ Finset.Ioc b (b + k), (M c)⁻¹ k0 j0 := by
  intro k
  induction k with
  | zero => simp [portTV_self]
  | succ k ih =>
    rw [portTV_gt _ _ (by omega)]
    rw [Finset.sum_eq_single (b + k)]
    · rw [show b + (k + 1) - (b + k) = 1 by omega, hx, if_pos rfl, ih,
        show b + (k + 1) = (b + k) + 1 by omega, Finset.prod_Ioc_succ_top (by omega)]
      ring
    · intro c hc hne
      have := Finset.mem_Ico.mp hc
      rw [hx, if_neg (by omega), zero_mul]
    · intro h; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h

end RankOne

/-! ### The interior path sum -/

section PathSum

variable {L : ℕ} (M : ℕ → Matrix n n K) (x : ℕ → K) (j0 k0 : n)

/-- `r A⁻¹ E A⁻¹ c` for a band matrix `A` with inverse blocks `X`: the sum over pairs of bands of
the end row against `X_{L,a}`, the block `E_{a,c}`, and `X_{c,0}` against the end column. -/
theorem stair_path_sum (C : ℕ → ℕ → Matrix n n K) (hM : ∀ a ≤ L, IsUnit (M a).det)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K) (c r : n → K) :
    (stairEndRow L r * (stairMat L M C)⁻¹ * E * (stairMat L M C)⁻¹ * stairEndCol L c) () () =
      ∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
        (∑ p : n, r p * stairInvBlock M C L a p i) * E (a, i) (b, j) *
          (∑ q : n, stairInvBlock M C b 0 j q * c q) := by
  rw [stairMat_inv L M C hM]
  have hR : stairEndRow L r * stairInv L M C =
      Matrix.of fun _ q => ∑ p : n, r p * stairInvBlock M C L q.1 p q.2 := by
    ext ⟨⟩ ⟨a, i⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, stairEndRow, stairInv, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.last L)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ L := fun h => hb (Fin.ext (by simpa using h))
      simp [this]
    · simp
  have hC : stairInv L M C * stairEndCol L c =
      Matrix.of fun p _ => ∑ q : n, stairInvBlock M C p.1 0 p.2 q * c q := by
    ext ⟨b, j⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, stairEndCol, stairInv, Matrix.of_apply]
    rw [Finset.sum_eq_single (0 : Fin (L + 1))]
    · simp
    · intro b' _ hb
      have : (b' : ℕ) ≠ 0 := fun h => hb (Fin.ext (by simpa using h))
      simp [this]
    · simp
  rw [Matrix.mul_assoc _ _ (stairEndCol L c), hC, hR]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Finset.sum_mul]

/-- **The trace of a strictly band-lower matrix against the inverse vanishes.** -/
theorem trace_stair_strict (C : ℕ → ℕ → Matrix n n K) (hM : ∀ a ≤ L, IsUnit (M a).det)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) ≤ q.1 → E p q = 0) :
    ∑ p, ∑ q, E p q * (stairMat L M C)⁻¹ q p = 0 := by
  rw [stairMat_inv L M C hM]
  refine trace_zero_of_pairing _ _ fun p q => ?_
  by_cases h : (p.1 : ℕ) ≤ q.1
  · exact Or.inl (hE p q h)
  · exact Or.inr (by simp only [stairInv, Matrix.of_apply]; rw [stairInvBlock_lt M C (by omega)]; rfl)

/-- The end vector of an interior band: `r X_{L,a} = σ_{a,L} (r M_L⁻¹ e_{j₀}) (e_{k₀}ᵗ M_a⁻¹)`. -/
theorem endVec_lt {a : ℕ} (ha : a < L) (r : n → K) (i : n) :
    ∑ p, r p * stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) L a p i =
      stairSigma M x j0 k0 a L * (∑ p, r p * (M L)⁻¹ p j0) * (M a)⁻¹ k0 i := by
  simp only [stairInvBlock_rankOne_gt M x j0 k0 ha, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The start vector of an interior band: `X_{b,0} c = σ_{0,b} (M_b⁻¹ e_{j₀}) (e_{k₀}ᵗ M_0⁻¹ c)`. -/
theorem startVec_pos {b : ℕ} (hb : 0 < b) (c : n → K) (j : n) :
    ∑ q, stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) b 0 j q * c q =
      stairSigma M x j0 k0 0 b * (M b)⁻¹ j j0 * ∑ q, (M 0)⁻¹ k0 q * c q := by
  simp only [stairInvBlock_rankOne_gt M x j0 k0 hb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- **The clock trace of the bordered band matrix as a path sum.**  For the bordered rank-one band
matrix and a bordered shifted matrix whose interior `E` is strictly band-lower, the trace of the
shifted matrix against the inverse is `-(Σ - e_r A⁻¹ c - r A⁻¹ e_c + e₀₀) / ρ`, where
`ρ = r A⁻¹ c` and `Σ` is the sum over pairs of bands of the end vector, the block of `E`, and the
start vector. -/
theorem stairBorder_clock_trace (hM : ∀ a ≤ L, IsUnit (M a).det)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) ≤ q.1 → E p q = 0) (c r : n → K)
    (ec : Matrix (Fin (L + 1) × n) Unit K) (er : Matrix Unit (Fin (L + 1) × n) K) (e00 : K)
    (hρ : (stairEndRow L r * (stairMat L M (fun a b => rankOne j0 k0 (x (a - b))))⁻¹ *
      stairEndCol L c) () () ≠ 0) :
    ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
        (stairBorder L M x j0 k0 c r)⁻¹ q p =
      -((∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
          (∑ p : n, r p * stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) L a p i) *
            E (a, i) (b, j) *
            (∑ q : n, stairInvBlock M (fun a c => rankOne j0 k0 (x (a - c))) b 0 j q * c q)) -
          (er * (stairMat L M (fun a b => rankOne j0 k0 (x (a - b))))⁻¹ * stairEndCol L c) () () -
          (stairEndRow L r * (stairMat L M (fun a b => rankOne j0 k0 (x (a - b))))⁻¹ * ec) () () +
          e00) /
        (stairEndRow L r * (stairMat L M (fun a b => rankOne j0 k0 (x (a - b))))⁻¹ *
          stairEndCol L c) () () := by
  have hA : IsUnit (stairMat L M (fun a b => rankOne j0 k0 (x (a - b)))).det := by
    rw [det_stairMat]
    exact Finset.prod_induction _ IsUnit (fun a b => IsUnit.mul) isUnit_one
      (fun a _ => hM a (by have := a.2; omega))
  unfold stairBorder
  rw [bordered_trace _ E _ ec _ er e00 hA hρ (trace_stair_strict M _ hM E hE),
    stair_path_sum M _ hM E c r]

end PathSum


end SkewRibbonPeriod
