/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Stationary.lean (border matching and window readout)
import SkewRestorationClock.Operators.Energy
import SkewRestorationClock.Operators.EmptyOverlap

/-!
# The matrix algebra of `lem:stationary`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:stationary`, proof).

Let `S_v` (`shiftMat n v`) be the matrix of multiplication by `z^v` on `n` coefficients and `ΔB`
a matrix whose entries at upper displacement `b - c > v` vanish (the disputed displacement `v` is
the greatest).  Then `S_v ΔB` is lower triangular and its diagonal is the displacement-`v`
diagonal of `ΔB` (`trace_shift_mul`, `diag_shift_mul`).  For a lower triangular Toeplitz `Z`
(a truncated multiplication) with constant coefficient `c`, `tr (S_v Z ΔB) = c · tr (S_v ΔB)`
(`trace_shift_mul_toeplitz`): the moving term of `eq:energy` is a fixed scalar times
`tr (S_v ΔB)`.

`stationary_step` is the sum-of-squares argument: given the energy equation summed over the two
readings with opposite changes, the telescoped moving traces, the displacement-`v` entries of
every change vanish.  The analytic inputs, kept as hypotheses and named after the paper, are

* `hopp` : the two mate changes are opposite (`lem:paired`);
* `henergy` : the common value of `eq:energy` on the two boards is the source value, zero
  (`eq:energy`, `lem:paired`, stationary source blocks);
* `hends` : the telescoped moving traces vanish (the first and last weak determinants and ranks
  agree, `lem:paired`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Matrix Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix of multiplication by `z^v` on `n` coefficients. -/
def shiftMat (n v : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if (a : ℕ) = b + v then 1 else 0

/-- The sum of the entries of `D` at upper displacement exactly `v`. -/
def dispSum (v : ℕ) (D : Matrix (Fin n) (Fin n) K) : K :=
  ∑ c : Fin n, ∑ a : Fin n, if (a : ℕ) = c + v then D c a else 0

theorem trace_shift_mul (v : ℕ) (D : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (shiftMat n v * D) = dispSum v D := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, shiftMat, Matrix.of_apply, dispSum,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]

/-- Entries of `S_v D` above the diagonal vanish when `D` has no entries of upper displacement
greater than `v`. -/
theorem shift_mul_upper {v : ℕ} {D : Matrix (Fin n) (Fin n) K}
    (hD : ∀ c a : Fin n, (c : ℕ) + v < a → D c a = 0) :
    ∀ i j : Fin n, i < j → (shiftMat (K := K) n v * D) i j = 0 := by
  intro i j hij
  simp only [Matrix.mul_apply, shiftMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with h
  · exact hD c j (by have := Fin.lt_def.mp hij; omega)
  · rfl

/-- The diagonal entry `(a, a)` of `S_v D` is the entry of `D` at displacement `v`. -/
theorem diag_shift_mul {v : ℕ} (D : Matrix (Fin n) (Fin n) K) (a c : Fin n)
    (h : (a : ℕ) = c + v) : (shiftMat (K := K) n v * D) a a = D c a := by
  simp only [Matrix.mul_apply, shiftMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c]
  · simp [h]
  · intro b _ hb
    have : (a : ℕ) ≠ b + v := by
      intro e; apply hb; apply Fin.ext; omega
    simp [this]
  · simp

/-- **The moving term.**  For a lower triangular Toeplitz `Z` with constant coefficient `c` and
`D` without entries above displacement `v`, `tr (S_v Z D) = c · tr (S_v D)`. -/
theorem trace_shift_mul_toeplitz {v : ℕ} {Z D : Matrix (Fin n) (Fin n) K} {c : K}
    (hZlow : ∀ a b : Fin n, a < b → Z a b = 0) (hZdiag : ∀ b : Fin n, Z b b = c)
    (hD : ∀ a b : Fin n, (a : ℕ) + v < b → D a b = 0) :
    Matrix.trace (shiftMat n v * Z * D) = c * Matrix.trace (shiftMat n v * D) := by
  have term : ∀ a b : Fin n, (shiftMat (K := K) n v * Z) a b * D b a =
      c * (if (a : ℕ) = b + v then D b a else 0) := by
    intro a b
    simp only [Matrix.mul_apply, shiftMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases h1 : (a : ℕ) = b + v
    · rw [Finset.sum_eq_single b]
      · simp [h1, hZdiag]
      · intro x _ hx
        have : (a : ℕ) ≠ x + v := by intro e; apply hx; apply Fin.ext; omega
        simp [this]
      · simp
    · by_cases h2 : (a : ℕ) < b + v
      · have : ∑ x : Fin n, (if (a : ℕ) = x + v then Z x b else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            split_ifs with h
            · exact hZlow x b (by rw [Fin.lt_def]; omega)
            · rfl
        simp [this, h1]
      · have := hD b a (by omega)
        simp [this, h1]
  have e1 : Matrix.trace (shiftMat (K := K) n v * Z * D) =
      ∑ a : Fin n, ∑ b : Fin n, (shiftMat (K := K) n v * Z) a b * D b a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [e1, trace_shift_mul, dispSum, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => term a b

section Step

variable [IsFormallyReal K]

/-- **One step of `lem:stationary`.**  Let `v` be a displacement above which no change has an
entry, `T = S_v`, and `Z^±` lower triangular Toeplitz commuting with `T`, with constant
coefficients `c^±`.  The blocks `B^σ_i`, `0 ≤ i ≤ M`, of the two readings have opposite changes
(`hopp`), the energy of each edge `B_i → B_{i+1}`, summed over the two readings, vanishes (the
common value on the two boards equals the source value `0`: `henergy`), and the moving traces
telescope to zero (`hends`).  Then every change has vanishing displacement-`v` entries. -/
theorem stationary_step (M v : ℕ) (Bp Bm : ℕ → Matrix (Fin n) (Fin n) K)
    (Zp Zm : Matrix (Fin n) (Fin n) K) (cp cm : K)
    (hZpl : ∀ a b : Fin n, a < b → Zp a b = 0) (hZpd : ∀ b : Fin n, Zp b b = cp)
    (hZml : ∀ a b : Fin n, a < b → Zm a b = 0) (hZmd : ∀ b : Fin n, Zm b b = cm)
    (hTZp : shiftMat n v * Zp = Zp * shiftMat n v) (hTZm : shiftMat n v * Zm = Zm * shiftMat n v)
    (hD : ∀ i < M, ∀ a b : Fin n, (a : ℕ) + v < b → (Bp (i + 1) - Bp i) a b = 0)
    (hopp : ∀ i < M, Bm (i + 1) - Bm i = -(Bp (i + 1) - Bp i))
    (henergy : ∀ i < M,
      (2 * Matrix.trace (shiftMat n v * (Bp (i + 1) * shiftMat n v * (1 - Bp i) + Zp * Bp i -
          Bp (i + 1) * Zp)) -
        Matrix.trace (shiftMat n v * (Bp i * shiftMat n v * (1 - Bp i))) -
        Matrix.trace (shiftMat n v * (Bp (i + 1) * shiftMat n v * (1 - Bp (i + 1)))) ) +
      (2 * Matrix.trace (shiftMat n v * (Bm (i + 1) * shiftMat n v * (1 - Bm i) + Zm * Bm i -
          Bm (i + 1) * Zm)) -
        Matrix.trace (shiftMat n v * (Bm i * shiftMat n v * (1 - Bm i))) -
        Matrix.trace (shiftMat n v * (Bm (i + 1) * shiftMat n v * (1 - Bm (i + 1)))) ) = 0)
    (hends : cp * (Matrix.trace (shiftMat n v * Bp M) - Matrix.trace (shiftMat n v * Bp 0)) +
      cm * (Matrix.trace (shiftMat n v * Bm M) - Matrix.trace (shiftMat n v * Bm 0)) = 0) :
    ∀ i < M, ∀ a b : Fin n, (a : ℕ) = b + v → (Bp (i + 1) - Bp i) b a = 0 := by
  set T : Matrix (Fin n) (Fin n) K := shiftMat n v with hT
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : (1 : K) * 1 + 1 * 1 = 0 := by rw [← h]; ring
    have := IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (1 : K)) (IsSumSq.mul_self 1) h'
    have h1 : (1 : K) * 1 = 0 := this
    simp at h1
  -- per edge
  have hedge : ∀ i < M, Matrix.trace ((T * (Bp (i + 1) - Bp i)) * (T * (Bp (i + 1) - Bp i))) =
      (cp - cm) * Matrix.trace (T * (Bp (i + 1) - Bp i)) := by
    intro i hi
    have e1 := Operators.energy_identity T Zp (Bp i) (Bp (i + 1)) hTZp
    have e2 := Operators.energy_identity T Zm (Bm i) (Bm (i + 1)) hTZm
    have h := henergy i hi
    have hm := hopp i hi
    have tp := trace_shift_mul_toeplitz (v := v) hZpl hZpd (hD i hi)
    have tm := trace_shift_mul_toeplitz (v := v) (c := cm) hZml hZmd
      (D := -(Bp (i + 1) - Bp i)) (by intro a b hab; simp [hD i hi a b hab])
    rw [← hT] at tp tm
    rw [e1, e2, hm] at h
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_neg] at h tm
    have h3 : (2 : K) * (Matrix.trace ((T * (Bp (i + 1) - Bp i)) * (T * (Bp (i + 1) - Bp i))) -
        (cp - cm) * Matrix.trace (T * (Bp (i + 1) - Bp i))) = 0 := by
      linear_combination h + 2 * tp + 2 * tm
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 h2
    · exact sub_eq_zero.mp h4
  -- telescoping of the moving traces
  have htel : ∑ i ∈ Finset.range M, Matrix.trace (T * (Bp (i + 1) - Bp i)) =
      Matrix.trace (T * Bp M) - Matrix.trace (T * Bp 0) := by
    have := Finset.sum_range_sub (fun i => Matrix.trace (T * Bp i)) M
    simpa [Matrix.mul_sub, Matrix.trace_sub] using this
  have htelm : Matrix.trace (T * Bm M) - Matrix.trace (T * Bm 0) =
      -(Matrix.trace (T * Bp M) - Matrix.trace (T * Bp 0)) := by
    have := Finset.sum_range_sub (fun i => Matrix.trace (T * Bm i)) M
    have h5 : ∀ i ∈ Finset.range M, Matrix.trace (T * Bm (i + 1)) - Matrix.trace (T * Bm i) =
        -(Matrix.trace (T * Bp (i + 1)) - Matrix.trace (T * Bp i)) := by
      intro i hi
      have := hopp i (Finset.mem_range.mp hi)
      have h6 : Matrix.trace (T * (Bm (i + 1) - Bm i)) =
          -Matrix.trace (T * (Bp (i + 1) - Bp i)) := by
        rw [this, Matrix.mul_neg, Matrix.trace_neg]
      simpa [Matrix.mul_sub, Matrix.trace_sub] using h6
    rw [Finset.sum_congr rfl h5, Finset.sum_neg_distrib,
      Finset.sum_range_sub (fun i => Matrix.trace (T * Bp i)) M] at this
    simpa using this.symm
  have hQ : ∑ i ∈ Finset.range M,
      Matrix.trace ((T * (Bp (i + 1) - Bp i)) * (T * (Bp (i + 1) - Bp i))) = 0 := by
    rw [Finset.sum_congr rfl fun i hi => hedge i (Finset.mem_range.mp hi), ← Finset.mul_sum,
      htel]
    rw [htelm] at hends
    linear_combination hends
  -- the sum of squares
  have hlow : ∀ i < M, ∀ a b : Fin n, a < b → (T * (Bp (i + 1) - Bp i)) a b = 0 :=
    fun i hi => shift_mul_upper (hD i hi)
  let y : ℕ × Fin n → K := fun x => (T * (Bp (x.1 + 1) - Bp x.1)) x.2 x.2
  have hsq : ∑ x ∈ Finset.range M ×ˢ (Finset.univ : Finset (Fin n)), y x * y x = 0 := by
    rw [Finset.sum_product]
    rw [← hQ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Operators.trace_sq_lowerTriangular _ (hlow i (Finset.mem_range.mp hi))]
  have hy := Operators.eq_zero_of_sum_mul_self_eq_zero _ y hsq
  intro i hi a b hab
  have := hy (i, a) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_univ _⟩)
  simp only [y] at this
  rw [diag_shift_mul _ a b hab] at this
  exact this

end Step

section Step2

variable [IsFormallyReal K]

/-- The data attached to the driver `z^v` in `lem:stationary`: the multipliers `Z^±` of
`eq:edge`, lower triangular Toeplitz commuting with `S_v`, the energy equation summed over the
two readings (common value on the two boards equal to the source value `0`), and the vanishing of
the telescoped moving traces.  All of these hold for every `v`; they do not depend on the
induction on the displacement. -/
structure DriverData (n M : ℕ) (Bp Bm : ℕ → Matrix (Fin n) (Fin n) K) (v : ℕ) : Prop where
  exists_Z : ∃ (Zp Zm : Matrix (Fin n) (Fin n) K) (cp cm : K),
    (∀ a b : Fin n, a < b → Zp a b = 0) ∧ (∀ b : Fin n, Zp b b = cp) ∧
    (∀ a b : Fin n, a < b → Zm a b = 0) ∧ (∀ b : Fin n, Zm b b = cm) ∧
    shiftMat n v * Zp = Zp * shiftMat n v ∧ shiftMat n v * Zm = Zm * shiftMat n v ∧
    (∀ i < M,
      (2 * Matrix.trace (shiftMat n v * (Bp (i + 1) * shiftMat n v * (1 - Bp i) + Zp * Bp i -
          Bp (i + 1) * Zp)) -
        Matrix.trace (shiftMat n v * (Bp i * shiftMat n v * (1 - Bp i))) -
        Matrix.trace (shiftMat n v * (Bp (i + 1) * shiftMat n v * (1 - Bp (i + 1)))) ) +
      (2 * Matrix.trace (shiftMat n v * (Bm (i + 1) * shiftMat n v * (1 - Bm i) + Zm * Bm i -
          Bm (i + 1) * Zm)) -
        Matrix.trace (shiftMat n v * (Bm i * shiftMat n v * (1 - Bm i))) -
        Matrix.trace (shiftMat n v * (Bm (i + 1) * shiftMat n v * (1 - Bm (i + 1)))) ) = 0) ∧
    cp * (Matrix.trace (shiftMat n v * Bp M) - Matrix.trace (shiftMat n v * Bp 0)) +
      cm * (Matrix.trace (shiftMat n v * Bm M) - Matrix.trace (shiftMat n v * Bm 0)) = 0

/-- **`lem:stationary`, matrix part.**  If the two mate readings have opposite changes along
the chain `B_0, …, B_M` and every driver `z^v` carries `DriverData`, all upper entries
(displacement `≥ 0`) of every change vanish. -/
theorem stationary_all (M : ℕ) (Bp Bm : ℕ → Matrix (Fin n) (Fin n) K)
    (hopp : ∀ i < M, Bm (i + 1) - Bm i = -(Bp (i + 1) - Bp i))
    (hdata : ∀ v, DriverData n M Bp Bm v) :
    ∀ i < M, ∀ a b : Fin n, (b : ℕ) ≤ a → (Bp (i + 1) - Bp i) b a = 0 := by
  -- downward induction on the lower bound of the displacement
  have main : ∀ m : ℕ, ∀ i < M, ∀ b a : Fin n, (b : ℕ) + (n - m) ≤ a →
      (Bp (i + 1) - Bp i) b a = 0 := by
    intro m
    induction m with
    | zero =>
      intro i _ b a h
      exfalso
      have := a.isLt
      omega
    | succ m ih =>
      intro i hi b a h
      by_cases hm : n - m ≤ n - (m + 1)
      · exact ih i hi b a (by omega)
      · -- the displacement `v = n - (m + 1)` is the new top
        obtain ⟨Zp, Zm, cp, cm, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (hdata (n - (m + 1))).exists_Z
        have hv := stationary_step M (n - (m + 1)) Bp Bm Zp Zm cp cm h1 h2 h3 h4 h5 h6
          (fun i hi a b hab => ih i hi a b (by omega)) hopp h7 h8 i hi
        by_cases hba : (b : ℕ) + (n - (m + 1)) = a
        · exact hv a b hba.symm
        · exact ih i hi b a (by omega)
  intro i hi a b hab
  exact main n i hi b a (by omega)

end Step2

/-! ## Non-vacuity

The hypotheses of `stationary_all` are satisfiable: the constant chain `B_i = 0` with `Z = 0`
carries `DriverData` for every driver. -/

example (v : ℕ) : DriverData (K := ℚ) 2 1 (fun _ => 0) (fun _ => 0) v := by
  refine ⟨⟨0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp

end SkewRestorationClock.Ribbon
