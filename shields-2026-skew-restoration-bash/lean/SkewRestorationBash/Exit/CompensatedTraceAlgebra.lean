/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SymmetricEdges
import SkewRestorationBash.Exit.CapEdgeEnergy

/-!
# The compensated entering trace, at the matrix level

Let `X_σ = Z_σ - I_σ` be the change from the cap window to the first band in the two readings of the
mate, with zero first row of the cap, first row supported on the inputs `0, …, d`, and non-first
rows `±E`, with `E` zero through row `d` and of upper ceiling `d`.  The exact entering mixed trace
at the offsets `(v, d)` and `(v, v)`, the entering entry `(0, j)` at the raw `p + v`, and the
nonzero first-row pivot `(Z_f - Z_t)_{0,d}` force `E` to be strictly lower: at the greatest changed
upper offset `v < d` the trace of the `v`-diagonal of `T_v E` vanishes, and then its sum of squares,
so the diagonal is zero in a formally real field.  This is the compensated trace of
`rs:two-cap-traces`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

variable {K : Type*} [Field K] {w : ℕ}

/-- The first-row part of a matrix. -/
def firstRowPart (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Matrix.of fun i j => if i = 0 then Z 0 j else 0

/-- A shift times a first-row matrix is supported on the row `r`. -/
theorem shift_mul_firstRow (r : ℕ) (R : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hR : ∀ i j, i ≠ 0 → R i j = 0) (a b : Fin (w + 1)) :
    (ordinaryStrideShift K (w + 1) r * R) a b = if a.val = r then R 0 b else 0 := by
  have h0v : ((0 : Fin (w + 1)) : ℕ) = 0 := rfl
  by_cases hra : r ≤ a.val
  · have hk : a.val - r < w + 1 := by have := a.isLt; omega
    rw [capShift_mul_apply r R a ⟨a.val - r, hk⟩ b (by simp only; omega)]
    by_cases h0 : a.val = r
    · have : (⟨a.val - r, hk⟩ : Fin (w + 1)) = 0 := Fin.ext (by simp only; omega)
      rw [this]; simp [h0]
    · simp only [h0, ↓reduceIte]
      apply hR
      intro h
      apply h0
      have := congrArg Fin.val h
      simp only [h0v] at this
      omega
  · rw [capShift_mul_apply_lt r R a b (by omega)]
    simp only [show a.val ≠ r by omega, ↓reduceIte]

/-- The trace of a single-row matrix against a matrix. -/
theorem trace_row_mul (r : Fin (w + 1)) (g : Fin (w + 1) → K)
    (M N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hM : ∀ a b, M a b = if a = r then g b else 0) :
    Matrix.trace (M * N) = ∑ b, g b * N b r := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hM]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `T_r F` for a first-row matrix `F`, as a single-row matrix. -/
theorem trace_shift_firstRow_mul (r : ℕ) (hr : r ≤ w) (R : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hR : ∀ i j, i ≠ 0 → R i j = 0) (N : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    Matrix.trace (ordinaryStrideShift K (w + 1) r * R * N) =
      ∑ b, R 0 b * N b ⟨r, by omega⟩ := by
  refine trace_row_mul ⟨r, by omega⟩ (fun b => R 0 b) _ N fun a b => ?_
  rw [shift_mul_firstRow r R hR a b]
  by_cases h : a.val = r
  · simp [h, Fin.ext_iff]
  · have : a ≠ (⟨r, by omega⟩ : Fin (w + 1)) := fun e => h (congrArg Fin.val e)
    simp [h, this]

section Eval

/-- The first-row part is supported on the first row. -/
theorem firstRowPart_row (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    ∀ i j, i ≠ 0 → firstRowPart Z i j = 0 := by
  intro i j hi
  simp [firstRowPart, hi]

theorem firstRowPart_zero (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (j : Fin (w + 1)) :
    firstRowPart Z 0 j = Z 0 j := by
  simp [firstRowPart]

/-- `tr(T_r F T_q F) = F_{0,q} F_{0,r}` for a first-row matrix. -/
theorem trace_firstRow_self (r q : ℕ) (hr : r ≤ w) (hq : q ≤ w)
    (F : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hF : ∀ i j, i ≠ 0 → F i j = 0) :
    Matrix.trace (ordinaryStrideShift K (w + 1) r * F * ordinaryStrideShift K (w + 1) q * F) =
      F 0 ⟨q, by omega⟩ * F 0 ⟨r, by omega⟩ := by
  rw [Matrix.mul_assoc (ordinaryStrideShift K (w + 1) r * F), trace_shift_firstRow_mul r hr F hF]
  simp only [shift_mul_firstRow q F hF]
  rw [Finset.sum_eq_single ⟨q, by omega⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ q := fun e => hb (Fin.ext e)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A first-row matrix supported on inputs `≤ d` against `E` with zero rows through `d`. -/
theorem trace_firstRow_cross (r q d : ℕ) (hr : r ≤ w) (F E : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hF : ∀ i j, i ≠ 0 → F i j = 0) (hsup : ∀ b : Fin (w + 1), d < b.val → F 0 b = 0)
    (hrows : ∀ i j : Fin (w + 1), i.val ≤ d → E i j = 0) :
    Matrix.trace (ordinaryStrideShift K (w + 1) r * F *
      (ordinaryStrideShift K (w + 1) q * E)) = 0 := by
  rw [trace_shift_firstRow_mul r hr F hF]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : d < b.val
  · rw [hsup b hb, zero_mul]
  · by_cases hqb : q ≤ b.val
    · have hk : b.val - q < w + 1 := by have := b.isLt; omega
      rw [capShift_mul_apply q E b ⟨b.val - q, hk⟩ ⟨r, by omega⟩ (by simp only; omega),
        hrows _ _ (by simp only; omega), mul_zero]
    · rw [capShift_mul_apply_lt q E b _ (by omega), mul_zero]

/-- The cross trace with the factors exchanged. -/
theorem trace_cross_firstRow (r q d : ℕ) (hq : q ≤ w) (F E : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hF : ∀ i j, i ≠ 0 → F i j = 0) (hsup : ∀ b : Fin (w + 1), d < b.val → F 0 b = 0)
    (hrows : ∀ i j : Fin (w + 1), i.val ≤ d → E i j = 0) :
    Matrix.trace (ordinaryStrideShift K (w + 1) r * E *
      (ordinaryStrideShift K (w + 1) q * F)) = 0 := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc] at *
  have := trace_firstRow_cross q r d hq F E hF hsup hrows
  simpa only [Matrix.mul_assoc] using this

/-- A first-row matrix against a lower Toeplitz multiplier. -/
theorem trace_firstRow_toeplitz (r : ℕ) (hr : r ≤ w) (F : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hF : ∀ i j, i ≠ 0 → F i j = 0) (u : ℕ → K) :
    Matrix.trace (ordinaryStrideShift K (w + 1) r * F * lowerToeplitz w u) =
      ∑ b, F 0 b * lowerToeplitz w u b ⟨r, by omega⟩ :=
  trace_shift_firstRow_mul r hr F hF _

end Eval

/-! ### The functionals -/

/-- The lower Toeplitz multiplier of the column `q` of `Z`. -/
noncomputable def Lc (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (q : Fin (w + 1)) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  lowerToeplitz w (colFn Z q)

/-- The mixed first-order trace functional of the paired comparison. -/
noncomputable def mixM (Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (r q : Fin (w + 1)) : K :=
  Matrix.trace (ordinaryStrideShift K (w + 1) r.val * (Z - I) *
      ordinaryStrideShift K (w + 1) q.val * (Z - I)) -
    Matrix.trace (ordinaryStrideShift K (w + 1) r.val * (Z - I) * Lc Z q) -
    Matrix.trace (ordinaryStrideShift K (w + 1) q.val * (Z - I) * Lc Z r)

/-- The entry `(0, j)` of the entering derivative at the raw `p + v`. -/
noncomputable def entE (Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (v j : Fin (w + 1)) : K :=
  (Z * ordinaryStrideShift K (w + 1) v.val * I + Z * Lc Z v - Lc Z v * I) 0 j

/-- The entry `(0, j)` of `Z T_v Z`. -/
noncomputable def selfG (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (v j : Fin (w + 1)) : K :=
  (Z * ordinaryStrideShift K (w + 1) v.val * Z) 0 j

theorem Lc_apply (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (j b v : Fin (w + 1)) :
    Lc Z j b v = (ordinaryStrideShift K (w + 1) v.val * Z) b j := by
  unfold Lc lowerToeplitz
  simp only [Matrix.of_apply]
  by_cases h : v.val ≤ b.val
  · simp only [h, ↓reduceIte]
    have hk : b.val - v.val < w + 1 := by have := b.isLt; omega
    rw [capShift_mul_apply v.val Z b ⟨b.val - v.val, hk⟩ j (by simp only; omega)]
    exact colFn_apply Z j ⟨b.val - v.val, hk⟩
  · simp only [h, ↓reduceIte]
    rw [capShift_mul_apply_lt v.val Z b j (by omega)]

/-- `tr(T_v F L_j) = (Z T_v Z)_{0,j}` for the first-row part `F` of `Z`. -/
theorem trace_firstRowPart_Lc (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (v j : Fin (w + 1)) :
    Matrix.trace (ordinaryStrideShift K (w + 1) v.val * firstRowPart Z * Lc Z j) = selfG Z v j := by
  rw [trace_shift_firstRow_mul v.val (by have := v.isLt; omega) _ (firstRowPart_row Z)]
  unfold selfG
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [firstRowPart_zero, Lc_apply]

/-! ### One reading -/

/-- The structure of one reading: the first row of the cap is zero, the change from the cap to the
first band is its first row plus `ε E`, the first row of the band ends at `d`, and `E` has zero rows
through `d` and no entry above the `v`-diagonal. -/
structure CompReading (Z I E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (ε : K) (d v : ℕ) : Prop where
  hI : ∀ j, I 0 j = 0
  hdec : Z - I = firstRowPart Z + ε • E
  hsup : ∀ b : Fin (w + 1), d < b.val → Z 0 b = 0
  hrows : ∀ i j : Fin (w + 1), i.val ≤ d → E i j = 0
  hoff : ∀ i j : Fin (w + 1), i.val + v < j.val → E i j = 0

variable {Z I E : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {ε : K} {d v : ℕ}

/-- The diagonal of the shifted `E`. -/
noncomputable def trE (E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (v : ℕ) : K :=
  ∑ i, (ordinaryStrideShift K (w + 1) v * E) i i

/-- The diagonal of `T_d E` vanishes when `E` has no entry on the `d`-diagonal. -/
theorem shiftE_diag_zero (E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (d : ℕ)
    (hE : ∀ i j : Fin (w + 1), i.val + d ≤ j.val → E i j = 0) (i : Fin (w + 1)) :
    (ordinaryStrideShift K (w + 1) d * E) i i = 0 := by
  rcases shift_diag_cases d E i with ⟨-, h⟩ | ⟨k, hk, h⟩
  · exact h
  · rw [h]; exact hE k i (by omega)

theorem trace_E_E_of_lt (hR : CompReading Z I E ε d v) (hvd : v < d) :
    Matrix.trace (ordinaryStrideShift K (w + 1) v * E * ordinaryStrideShift K (w + 1) d * E) = 0 := by
  have hM := shift_mul_lower v E hR.hoff
  have hN := shift_mul_lower d E (fun i j h => hR.hoff i j (by omega))
  have := trace_mul_of_lower _ _ hM hN
  rw [Matrix.mul_assoc (ordinaryStrideShift K (w + 1) v * E), this]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [shiftE_diag_zero E d (fun i j h => hR.hoff i j (by omega)) i, mul_zero]

theorem selfG_top (hR : CompReading Z I E ε d v) (hd : d ≤ w) (dF vF : Fin (w + 1))
    (hdd : dF.val = d) :
    selfG Z dF vF = Z 0 dF * Z 0 vF := by
  unfold selfG
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rw [Finset.sum_eq_single dF]
  · rw [capShift_mul_apply dF.val Z dF 0 vF (by simp [hdd] ), ]
  · intro b _ hb
    by_cases hbd : d < b.val
    · rw [hR.hsup b hbd, zero_mul]
    · have hblt : b.val < d := by
        rcases lt_or_eq_of_le (not_lt.mp hbd) with h | h
        · exact h
        · exact absurd (Fin.ext (h.trans hdd.symm)) hb
      rw [capShift_mul_apply_lt dF.val Z b vF (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem colFn_zero (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (j : Fin (w + 1)) :
    colFn Z j 0 = Z 0 j := by
  simpa using colFn_apply Z j 0

/-- The decomposition used in every evaluation. -/
theorem CompReading.expand (hR : CompReading Z I E ε d v) :
    Z - I = firstRowPart Z + ε • E := hR.hdec

/-- The mixed functional at `(v, d)`. -/
theorem mixM_vd (hR : CompReading Z I E ε d v) (hvd : v < d) (hd : d ≤ w) :
    mixM Z I ⟨v, by omega⟩ ⟨d, by omega⟩ = -selfG Z ⟨v, by omega⟩ ⟨d, by omega⟩ -
      ε * Z 0 ⟨d, by omega⟩ * trE E v := by
  have hvw : v ≤ w := by omega
  set vF : Fin (w + 1) := ⟨v, by omega⟩ with hvF
  set dF : Fin (w + 1) := ⟨d, by omega⟩ with hdF
  have hdd : dF.val = d := rfl
  have hv : vF.val = v := rfl
  have hF := firstRowPart_row Z
  have hsupF : ∀ b : Fin (w + 1), d < b.val → firstRowPart Z 0 b = 0 := fun b hb => by
    rw [firstRowPart_zero]; exact hR.hsup b hb
  unfold mixM
  rw [hR.hdec]
  have hA1 := trace_firstRow_self v d hvw hd (firstRowPart Z) hF
  have hA2 := trace_firstRow_cross v d d hvw (firstRowPart Z) E hF hsupF hR.hrows
  have hA3 := trace_cross_firstRow v d d hd (firstRowPart Z) E hF hsupF hR.hrows
  have hA4 := trace_E_E_of_lt hR hvd
  have hB1 := trace_firstRowPart_Lc Z vF dF
  have hB2 := trace_toeplitz_eq v E (colFn Z dF) hR.hoff
  have hB3 := selfG_top hR hd dF vF hdd
  have hC1 := trace_firstRowPart_Lc Z dF vF
  have hC2 := trace_toeplitz_eq d E (colFn Z vF) (fun i j h => hR.hoff i j (by omega))
  have hC3 : ∑ i, (ordinaryStrideShift K (w + 1) d * E) i i = 0 :=
    Finset.sum_eq_zero fun i _ => shiftE_diag_zero E d (fun i j h => hR.hoff i j (by omega)) i
  simp only [hv, hdd, colFn_zero, hC3, mul_zero] at hB2 hC2 hA1 hA2 hA3 hB1 hC1 ⊢
  have e1 : Matrix.trace (ordinaryStrideShift K (w + 1) v *
      (firstRowPart Z + ε • E) * ordinaryStrideShift K (w + 1) d * (firstRowPart Z + ε • E)) =
      Matrix.trace (ordinaryStrideShift K (w + 1) v * firstRowPart Z *
        ordinaryStrideShift K (w + 1) d * firstRowPart Z) +
      ε * Matrix.trace (ordinaryStrideShift K (w + 1) v * firstRowPart Z *
        (ordinaryStrideShift K (w + 1) d * E)) +
      ε * Matrix.trace (ordinaryStrideShift K (w + 1) v * E *
        (ordinaryStrideShift K (w + 1) d * firstRowPart Z)) +
      ε * ε * Matrix.trace (ordinaryStrideShift K (w + 1) v * E *
        ordinaryStrideShift K (w + 1) d * E) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    ring
  have e2 : Matrix.trace (ordinaryStrideShift K (w + 1) v * (firstRowPart Z + ε • E) *
      Lc Z dF) = Matrix.trace (ordinaryStrideShift K (w + 1) v * firstRowPart Z * Lc Z dF) +
      ε * Matrix.trace (ordinaryStrideShift K (w + 1) v * E * Lc Z dF) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  have e3 : Matrix.trace (ordinaryStrideShift K (w + 1) d * (firstRowPart Z + ε • E) *
      Lc Z vF) = Matrix.trace (ordinaryStrideShift K (w + 1) d * firstRowPart Z * Lc Z vF) +
      ε * Matrix.trace (ordinaryStrideShift K (w + 1) d * E * Lc Z vF) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  rw [e1, e2, e3]
  unfold Lc at hB1 hC1 ⊢
  unfold trE
  rw [hA1, hA2, hA3, hA4, hB1, hB2, hC1, hC2, hB3]
  simp only [firstRowPart_zero]
  ring

/-- The mixed functional at `(v, v)`. -/
theorem mixM_vv (hR : CompReading Z I E ε d v) (hvw : v ≤ w) :
    mixM Z I ⟨v, by omega⟩ ⟨v, by omega⟩ =
      Z 0 ⟨v, by omega⟩ * Z 0 ⟨v, by omega⟩ +
        ε * ε * ∑ i, ((ordinaryStrideShift K (w + 1) v * E) i i) ^ 2 -
        2 * selfG Z ⟨v, by omega⟩ ⟨v, by omega⟩ - 2 * (ε * Z 0 ⟨v, by omega⟩ * trE E v) := by
  set vF : Fin (w + 1) := ⟨v, by omega⟩ with hvF
  have hF := firstRowPart_row Z
  have hsupF : ∀ b : Fin (w + 1), d < b.val → firstRowPart Z 0 b = 0 := fun b hb => by
    rw [firstRowPart_zero]; exact hR.hsup b hb
  unfold mixM
  rw [hR.hdec]
  have hA1 := trace_firstRow_self v v hvw hvw (firstRowPart Z) hF
  have hA2 := trace_firstRow_cross v v d hvw (firstRowPart Z) E hF hsupF hR.hrows
  have hA3 := trace_cross_firstRow v v d hvw (firstRowPart Z) E hF hsupF hR.hrows
  have hA4 := trace_sq_eq v E hR.hoff
  have hB1 := trace_firstRowPart_Lc Z vF vF
  have hB2 := trace_toeplitz_eq v E (colFn Z vF) hR.hoff
  simp only [colFn_zero] at hB2
  have e1 : Matrix.trace (ordinaryStrideShift K (w + 1) v *
      (firstRowPart Z + ε • E) * ordinaryStrideShift K (w + 1) v * (firstRowPart Z + ε • E)) =
      Matrix.trace (ordinaryStrideShift K (w + 1) v * firstRowPart Z *
        ordinaryStrideShift K (w + 1) v * firstRowPart Z) +
      ε * Matrix.trace (ordinaryStrideShift K (w + 1) v * firstRowPart Z *
        (ordinaryStrideShift K (w + 1) v * E)) +
      ε * Matrix.trace (ordinaryStrideShift K (w + 1) v * E *
        (ordinaryStrideShift K (w + 1) v * firstRowPart Z)) +
      ε * ε * Matrix.trace (ordinaryStrideShift K (w + 1) v * E *
        ordinaryStrideShift K (w + 1) v * E) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    ring
  have e2 : Matrix.trace (ordinaryStrideShift K (w + 1) v * (firstRowPart Z + ε • E) *
      Lc Z vF) = Matrix.trace (ordinaryStrideShift K (w + 1) v * firstRowPart Z * Lc Z vF) +
      ε * Matrix.trace (ordinaryStrideShift K (w + 1) v * E * Lc Z vF) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  rw [e1, e2]
  unfold Lc at hB1 ⊢
  unfold trE
  rw [hA1, hA2, hA3, hA4, hB1, hB2]
  simp only [firstRowPart_zero]
  ring

/-- The entering entry. -/
theorem entE_eq (hR : CompReading Z I E ε d v) (vF jF : Fin (w + 1)) :
    entE Z I vF jF = selfG Z vF jF + selfG Z jF vF - Z 0 vF * Z 0 jF := by
  have hI : I = Z - (firstRowPart Z + ε • E) := by rw [← hR.hdec]; abel
  have hFr := firstRowPart_row Z
  have q1 : (Z * ordinaryStrideShift K (w + 1) vF.val * firstRowPart Z) 0 jF =
      Z 0 vF * Z 0 jF := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [shift_mul_firstRow vF.val _ hFr, firstRowPart_zero]
    rw [Finset.sum_eq_single vF]
    · simp
    · intro b _ hb
      have : b.val ≠ vF.val := fun e => hb (Fin.ext e)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have q2 : (Z * ordinaryStrideShift K (w + 1) vF.val * E) 0 jF = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : d < b.val
    · rw [hR.hsup b hb, zero_mul]
    · by_cases hqb : vF.val ≤ b.val
      · have hk : b.val - vF.val < w + 1 := by have := b.isLt; omega
        rw [capShift_mul_apply vF.val E b ⟨b.val - vF.val, hk⟩ jF (by simp only; omega),
          hR.hrows _ _ (by simp only; omega), mul_zero]
      · rw [capShift_mul_apply_lt vF.val E b _ (by omega), mul_zero]
  have p1 : (Z * ordinaryStrideShift K (w + 1) vF.val * I) 0 jF =
      selfG Z vF jF - Z 0 vF * Z 0 jF := by
    rw [hI, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, q1, q2]
    unfold selfG
    simp
  have p2 : (Z * Lc Z vF) 0 jF = selfG Z jF vF := by
    unfold selfG
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Lc_apply]
  have p3 : (Lc Z vF * I) 0 jF = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = 0
    · rw [hb, hR.hI, mul_zero]
    · have : 0 < b.val := by
        rcases Nat.eq_zero_or_pos b.val with h | h
        · exact absurd (Fin.ext h) hb
        · exact h
      have h0 : Lc Z vF 0 b = 0 := lowerToeplitz_lower _ 0 b (by
        rw [Fin.lt_def]; simpa using this)
      rw [h0, zero_mul]
  unfold entE
  rw [Matrix.sub_apply, Matrix.add_apply, p1, p2, p3]
  ring

/-! ### The master theorem -/

theorem sum_sq_eq_zero_diag [IsFormallyReal K] (a : Fin (w + 1) → K)
    (h : ∑ i, (a i) ^ 2 = 0) (i : Fin (w + 1)) : a i = 0 := by
  classical
  have h1 : ∑ i, a i * a i = 0 := by simpa only [sq] using h
  rw [← Finset.add_sum_erase Finset.univ (fun j => a j * a j) (Finset.mem_univ i)] at h1
  exact mul_self_eq_zero.mp <| IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (a i))
    (IsSumSq.sum_mul_self (Finset.univ.erase i) a) h1

open SkewCoframeRigidity.Coframe (CohField)

/-- **The change from the cap to the first band is strictly lower.**  Matrix-level form of the
compensated entering trace: with the first rows supported through `d`, zero non-first rows through
`d`, the ceiling `d`, and the paired mixed traces and entering entries at `(v, d)` and `(v, v)`
for every `v < d`, the non-first rows of `Z_f - I_f` have no entry on or above the diagonal. -/
theorem compensated_strict_lower {w d : ℕ} (hd : d ≤ w)
    (Zf If Zt It Zfs Ifs Zts Its : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hIf : ∀ j, If 0 j = 0) (hIt : ∀ j, It 0 j = 0) (hIfs : ∀ j, Ifs 0 j = 0)
    (hIts : ∀ j, Its 0 j = 0)
    (hsF : Zfs = Ifs) (hsT : ∀ i j, i ≠ 0 → (Zts - Its) i j = 0)
    (hpair : (Zf - If) + (Zt - It) = (Zfs - Ifs) + (Zts - Its))
    (hceil : ∀ i j : Fin (w + 1), i.val + d ≤ j.val → dropFirstRow (Zf - If) i j = 0)
    (hrows : ∀ i j : Fin (w + 1), i.val ≤ d → dropFirstRow (Zf - If) i j = 0)
    (hsup : ∀ b : Fin (w + 1), d < b.val → Zf 0 b = 0 ∧ Zt 0 b = 0 ∧ Zts 0 b = 0)
    (hcd : Zf 0 ⟨d, by omega⟩ - Zt 0 ⟨d, by omega⟩ ≠ 0)
    (hM1 : ∀ v (hv : v < d), mixM Zf If ⟨v, by omega⟩ ⟨d, by omega⟩ +
        mixM Zt It ⟨v, by omega⟩ ⟨d, by omega⟩ =
      mixM Zfs Ifs ⟨v, by omega⟩ ⟨d, by omega⟩ + mixM Zts Its ⟨v, by omega⟩ ⟨d, by omega⟩)
    (hM2 : ∀ v (hv : v < d), mixM Zf If ⟨v, by omega⟩ ⟨v, by omega⟩ +
        mixM Zt It ⟨v, by omega⟩ ⟨v, by omega⟩ =
      mixM Zfs Ifs ⟨v, by omega⟩ ⟨v, by omega⟩ + mixM Zts Its ⟨v, by omega⟩ ⟨v, by omega⟩)
    (hE1 : ∀ v (hv : v < d), entE Zf If ⟨v, by omega⟩ ⟨d, by omega⟩ +
        entE Zt It ⟨v, by omega⟩ ⟨d, by omega⟩ =
      entE Zfs Ifs ⟨v, by omega⟩ ⟨d, by omega⟩ + entE Zts Its ⟨v, by omega⟩ ⟨d, by omega⟩)
    (hE2 : ∀ v (hv : v < d), entE Zf If ⟨v, by omega⟩ ⟨v, by omega⟩ +
        entE Zt It ⟨v, by omega⟩ ⟨v, by omega⟩ =
      entE Zfs Ifs ⟨v, by omega⟩ ⟨v, by omega⟩ + entE Zts Its ⟨v, by omega⟩ ⟨v, by omega⟩) :
    ∀ i j : Fin (w + 1), i.val ≤ j.val → dropFirstRow (Zf - If) i j = 0 := by
  classical
  haveI : IsFormallyReal CohField := coh_field_isFormallyReal
  set E := dropFirstRow (Zf - If) with hEdef
  have hE0 : ∀ j, E 0 j = 0 := fun j => by simp [hEdef, dropFirstRow]
  have hEr : ∀ i j, i ≠ 0 → E i j = (Zf - If) i j := fun i j hi => by
    simp [hEdef, dropFirstRow, hi]
  have hXt : ∀ i j, i ≠ 0 → (Zt - It) i j = - E i j := by
    intro i j hi
    have h := congrFun (congrFun hpair i) j
    simp only [Matrix.add_apply] at h
    rw [hsF, sub_self, Matrix.zero_apply, hsT i j hi, add_zero] at h
    rw [hEr i j hi]
    linear_combination h
  have hFs0 : ∀ j, Zfs 0 j = 0 := fun j => by rw [hsF]; exact hIfs j
  have hFsF : firstRowPart Zfs = 0 := by
    ext i j
    by_cases hi : i = 0
    · subst hi; simp [firstRowPart, hFs0]
    · simp [firstRowPart, hi]
  -- the step at one offset
  have step : ∀ v (hv : v < d), (∀ i j : Fin (w + 1), i.val + v < j.val → E i j = 0) →
      ∀ i j : Fin (w + 1), i.val + v = j.val → E i j = 0 := by
    intro v hv hup
    have hvw : v ≤ w := by omega
    have Rf : CompReading Zf If E 1 d v := by
      refine ⟨hIf, ?_, fun b hb => (hsup b hb).1, hrows, hup⟩
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp [firstRowPart, hE0, hIf]
      · simp [firstRowPart, hi, hEr i j hi]
    have Rt : CompReading Zt It E (-1) d v := by
      refine ⟨hIt, ?_, fun b hb => (hsup b hb).2.1, hrows, hup⟩
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp [firstRowPart, hE0, hIt]
      · simp [firstRowPart, hi, hXt i j hi]
    have Rfs : CompReading Zfs Ifs (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) 0 d v := by
      refine ⟨hIfs, ?_, fun b _ => hFs0 b, fun i j _ => rfl, fun i j _ => rfl⟩
      rw [hFsF, hsF, sub_self]; simp
    have Rts : CompReading Zts Its (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) 0 d v := by
      refine ⟨hIts, ?_, fun b hb => (hsup b hb).2.2, fun i j _ => rfl, fun i j _ => rfl⟩
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp [firstRowPart, hIts]
      · simp [firstRowPart, hi, hsT i j hi]
    have hdw : d ≤ w := hd
    -- the trace of the diagonal vanishes
    have hT : trE E v = 0 := by
      have m1 := mixM_vd Rf hv hd
      have m2 := mixM_vd Rt hv hd
      have m3 := mixM_vd Rfs hv hd
      have m4 := mixM_vd Rts hv hd
      have n1 := entE_eq Rf ⟨v, by omega⟩ ⟨d, by omega⟩
      have n2 := entE_eq Rt ⟨v, by omega⟩ ⟨d, by omega⟩
      have n3 := entE_eq Rfs ⟨v, by omega⟩ ⟨d, by omega⟩
      have n4 := entE_eq Rts ⟨v, by omega⟩ ⟨d, by omega⟩
      have s1 := selfG_top Rf hd ⟨d, by omega⟩ ⟨v, by omega⟩ rfl
      have s2 := selfG_top Rt hd ⟨d, by omega⟩ ⟨v, by omega⟩ rfl
      have s3 := selfG_top Rfs hd ⟨d, by omega⟩ ⟨v, by omega⟩ rfl
      have s4 := selfG_top Rts hd ⟨d, by omega⟩ ⟨v, by omega⟩ rfl
      have a1 := hM1 v hv
      have a2 := hE1 v hv
      rw [m1, m2, m3, m4] at a1
      rw [n1, n2, n3, n4, s1, s2, s3, s4] at a2
      have : (Zf 0 ⟨d, by omega⟩ - Zt 0 ⟨d, by omega⟩) * trE E v = 0 := by
        linear_combination (-1 : CohField) * a1 - a2
      exact (mul_eq_zero.mp this).resolve_left hcd
    have hS : ∑ i, ((ordinaryStrideShift CohField (w + 1) v * E) i i) ^ 2 = 0 := by
      have m1 := mixM_vv Rf hvw
      have m2 := mixM_vv Rt hvw
      have m3 := mixM_vv Rfs hvw
      have m4 := mixM_vv Rts hvw
      rw [hT] at m1 m2
      have n1 := entE_eq Rf ⟨v, by omega⟩ ⟨v, by omega⟩
      have n2 := entE_eq Rt ⟨v, by omega⟩ ⟨v, by omega⟩
      have n3 := entE_eq Rfs ⟨v, by omega⟩ ⟨v, by omega⟩
      have n4 := entE_eq Rts ⟨v, by omega⟩ ⟨v, by omega⟩
      have a1 := hM2 v hv
      have a2 := hE2 v hv
      rw [m1, m2, m3, m4] at a1
      rw [n1, n2, n3, n4] at a2
      simp only [zero_mul, mul_zero, add_zero, sub_zero, neg_mul, mul_neg, neg_neg, one_mul,
        mul_one] at a1 a2
      have h2 : (2 : CohField) * ∑ i, ((ordinaryStrideShift CohField (w + 1) v * E) i i) ^ 2 = 0 := by
        linear_combination a1 + a2
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    intro i j hij
    have hz := sum_sq_eq_zero_diag (fun k => (ordinaryStrideShift CohField (w + 1) v * E) k k) hS j
    change (ordinaryStrideShift CohField (w + 1) v * E) j j = 0 at hz
    rw [capShift_mul_apply v E j i j (by omega)] at hz
    exact hz
  have key : ∀ k v, d - v = k → v ≤ d → ∀ i j : Fin (w + 1), i.val + v ≤ j.val → E i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro v hk hvd
      have : v = d := by omega
      subst this
      exact hceil
    | succ k ih =>
      intro v hk hvd i j hij
      have hvlt : v < d := by omega
      have hup := ih (v + 1) (by omega) (by omega)
      by_cases hlt : i.val + v < j.val
      · exact hup i j (by omega)
      · exact step v hvlt (fun i j h => hup i j (by omega)) i j (by omega)
  intro i j hij
  exact key d 0 (by omega) (Nat.zero_le _) i j (by omega)


end SkewRestorationBash
