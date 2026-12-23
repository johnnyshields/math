/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SymmetricEdges

/-!
# The energy identity of the cap-to-first-marked edge

Let `T = T_d`, let `Z_σ` be the first marked band and `I_σ` the cap window of a reading, and
`X_σ = Z_σ - I_σ`, assumed to have no entry above the `d`-diagonal.  Then `T X_σ` is lower
triangular, with diagonal the `d`-diagonal strain `x_i = (X_σ)_{i,i+d}`.  The entering derivative at
the raw `h_{p+d}` traced against `T_d`, together with the same-index self traces at the two windows,
gives, over the two readings of the mate and of the source,
\[
 \sum_\sigma\Bigl(\tfrac12\operatorname{tr}(TX_\sigma TX_\sigma)
 -\operatorname{tr}(TX_\sigma L_{u_\sigma})\Bigr)
\]
equal for mate and source, where `u_σ` is the column `d` of `Z_σ`.  With the source difference
supported on the first row, zero in the forward reading, and the cap first rows zero, this is
\[
 \sum_i x_i^2=(D_{0,d})\sum_i x_i ,\qquad D=Z_f-Z_t ,
\]
the paper's "\(\sum_i x_i^2=\chi_T^{-1}\sum_i x_i\)" (`subsec:private-suffix-e31`: "Therefore the
\(d\)-th diagonal strain \(x_i=(\Delta Y)_{i,i+d}\) obeys").

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {w : ℕ}

/-- The trace of a product of two lower triangular matrices is the sum of the diagonal products. -/
theorem trace_mul_of_lower (M N : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hM : ∀ i j, i < j → M i j = 0) (hN : ∀ i j, i < j → N i j = 0) :
    Matrix.trace (M * N) = ∑ i, M i i * N i i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hN j i h, mul_zero]
    · rw [hM i j h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A shift times a matrix with no entry above its `d`-diagonal is lower triangular. -/
theorem shift_mul_lower (d : ℕ) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hX : ∀ i j : Fin (w + 1), i.val + d < j.val → X i j = 0) :
    ∀ i j : Fin (w + 1), i < j → (ordinaryStrideShift K (w + 1) d * X) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [ordinaryStrideShift, Matrix.of_apply]
  by_cases hk : i.val = k.val + d
  · rw [if_pos hk, hX k j (by rw [Fin.lt_def] at hij; omega), mul_zero]
  · rw [if_neg hk, zero_mul]

/-- The diagonal of a shift times a matrix. -/
theorem capShift_mul_apply (d : ℕ) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i k j : Fin (w + 1))
    (h : i.val = k.val + d) : (ordinaryStrideShift K (w + 1) d * X) i j = X k j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [ordinaryStrideShift, h]
  · intro b _ hb
    have : ¬ i.val = b.val + d := fun e => hb (Fin.ext (by omega))
    simp [ordinaryStrideShift, this]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem capShift_mul_apply_lt (d : ℕ) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i j : Fin (w + 1))
    (h : i.val < d) : (ordinaryStrideShift K (w + 1) d * X) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ¬ i.val = k.val + d := by omega
  simp [ordinaryStrideShift, this]

theorem lowerToeplitz_lower (u : ℕ → K) : ∀ i j : Fin (w + 1), i < j → lowerToeplitz w u i j
  = 0 := by
  intro i j hij
  simp only [lowerToeplitz, Matrix.of_apply]
  rw [if_neg]
  rw [Fin.lt_def] at hij
  omega

theorem lowerToeplitz_diag (u : ℕ → K) (i : Fin (w + 1)) : lowerToeplitz w u i i = u 0 := by
  simp [lowerToeplitz]

/-- The scalar algebra of the energy identity. -/
theorem energy_algebra {n : ℕ} [CharZero K] (a b c : Fin n → K) (dI : Fin n) (zf zt ζ : K)
    (hb : ∀ i, i ≠ dI → b i = -a i) (hc : ∀ i, i ≠ dI → c i = 0)
    (ha : a dI = zf) (hb' : b dI = zt) (hc' : c dI = ζ) (hz : zf + zt = ζ)
    (h : -(∑ i, a i ^ 2) - ∑ i, b i ^ 2 + 2 * zf * ∑ i, a i + 2 * zt * ∑ i, b i =
      -(∑ i, c i ^ 2) + 2 * ζ * ∑ i, c i) :
    ∑ i, a i ^ 2 = (zf - zt) * ∑ i, a i ∧ ∑ i, b i ^ 2 = (zt - zf) * ∑ i, b i := by
  classical
  have hsplit : ∀ f : Fin n → K, ∑ i, f i = f dI + ∑ i ∈ Finset.univ.erase dI, f i := fun f =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ dI)).symm
  have hbs : ∑ i ∈ Finset.univ.erase dI, b i = -∑ i ∈ Finset.univ.erase dI, a i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => hb i (Finset.ne_of_mem_erase hi)
  have hbs2 : ∑ i ∈ Finset.univ.erase dI, b i ^ 2 = ∑ i ∈ Finset.univ.erase dI, a i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [hb i (Finset.ne_of_mem_erase hi), neg_sq]
  have hcs : ∑ i ∈ Finset.univ.erase dI, c i = 0 :=
    Finset.sum_eq_zero fun i hi => hc i (Finset.ne_of_mem_erase hi)
  have hcs2 : ∑ i ∈ Finset.univ.erase dI, c i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hc i (Finset.ne_of_mem_erase hi)]; ring
  rw [hsplit (fun i => a i ^ 2), hsplit (fun i => b i ^ 2), hsplit a, hsplit b, hsplit (fun i =>
    c i ^ 2),
    hsplit c] at h
  rw [hsplit (fun i => a i ^ 2), hsplit a, hsplit (fun i => b i ^ 2), hsplit b]
  simp only [ha, hb', hc', hbs, hbs2, hcs, hcs2] at h ⊢
  rw [← hz] at h
  generalize ∑ i ∈ Finset.univ.erase dI, a i ^ 2 = Q at h ⊢
  generalize ∑ i ∈ Finset.univ.erase dI, a i = S at h ⊢
  have h2 : Q = (zf - zt) * S - zf * zt := by
    have : (2 : K) * (Q - ((zf - zt) * S - zf * zt)) = 0 := by linear_combination -h
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    have := (mul_eq_zero.mp this).resolve_left h2ne
    linear_combination this
  constructor
  · linear_combination h2
  · linear_combination h2

/-- The two cross traces agree. -/
theorem trace_cross_comm (T Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    Matrix.trace (T * Z * T * I) = Matrix.trace (T * I * T * Z) := by
  have h := Matrix.trace_mul_comm (T * Z * T) I
  have h2 := Matrix.trace_mul_comm T (I * (T * Z))
  simp only [mul_assoc] at h h2 ⊢
  rw [h]
  exact h2.symm

/-- The cross trace in terms of the self traces and the difference. -/
theorem trace_diff_sq (T Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    Matrix.trace (T * (Z - I) * T * (Z - I)) =
      Matrix.trace (T * Z * T * Z) + Matrix.trace (T * I * T * I) -
        2 * Matrix.trace (T * Z * T * I) := by
  have hc := trace_cross_comm T Z I
  simp only [mul_sub, sub_mul, Matrix.trace_sub]
  linear_combination (1 : K) * hc

/-- The self trace of a strain with no entry above the `d`-diagonal. -/
theorem trace_sq_eq (d : ℕ) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hX : ∀ i j : Fin (w + 1), i.val + d < j.val → X i j = 0) :
    Matrix.trace (ordinaryStrideShift K (w + 1) d * X * ordinaryStrideShift K (w + 1) d * X) =
      ∑ i, ((ordinaryStrideShift K (w + 1) d * X) i i) ^ 2 := by
  have h := trace_mul_of_lower (ordinaryStrideShift K (w + 1) d * X)
    (ordinaryStrideShift K (w + 1) d * X) (shift_mul_lower d X hX) (shift_mul_lower d X hX)
  simp only [mul_assoc] at h ⊢
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The cross term with a lower Toeplitz multiplier reads the constant coefficient. -/
theorem trace_toeplitz_eq (d : ℕ) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : ℕ → K)
    (hX : ∀ i j : Fin (w + 1), i.val + d < j.val → X i j = 0) :
    Matrix.trace (ordinaryStrideShift K (w + 1) d * X * lowerToeplitz w u) =
      u 0 * ∑ i, (ordinaryStrideShift K (w + 1) d * X) i i := by
  have h1 := Matrix.trace_mul_comm (ordinaryStrideShift K (w + 1) d * X) (lowerToeplitz w u)
  rw [h1, trace_mul_of_lower _ _ (lowerToeplitz_lower u) (shift_mul_lower d X hX)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [lowerToeplitz_diag]

/-- The diagonal of a shift times a matrix, by cases. -/
theorem shift_diag_cases (d : ℕ) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)) :
    (i.val < d ∧ (ordinaryStrideShift K (w + 1) d * X) i i = 0) ∨
      ∃ k : Fin (w + 1), i.val = k.val + d ∧
        (ordinaryStrideShift K (w + 1) d * X) i i = X k i := by
  by_cases hlt : i.val < d
  · exact Or.inl ⟨hlt, capShift_mul_apply_lt d X i i hlt⟩
  · right
    have hk : i.val - d < w + 1 := by have := i.isLt; omega
    exact ⟨⟨i.val - d, hk⟩, by simp only; omega, capShift_mul_apply d X i ⟨i.val - d, hk⟩ i
      (by simp only; omega)⟩

/-- **The energy identity of the cap-to-first-marked edge.**  See the module docstring.  The
hypotheses `hE`, `hS1`, `hS0` are the entering trace, and the self traces at the first band and at
the cap window, summed over the two readings of the mate and of the source. -/
theorem cap_edge_energy [CharZero K] {d : ℕ} (hd : d ≤ w)
    (Zf If Zt It Zfs Ifs Zts Its : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (cf : ∀ i j : Fin (w + 1), i.val + d < j.val → (Zf - If) i j = 0)
    (ct : ∀ i j : Fin (w + 1), i.val + d < j.val → (Zt - It) i j = 0)
    (cs : ∀ i j : Fin (w + 1), i.val + d < j.val → (Zts - Its) i j = 0)
    (hsF : Zfs = Ifs) (hsT : ∀ i j : Fin (w + 1), i ≠ 0 → (Zts - Its) i j = 0)
    (hpair : (Zf - If) + (Zt - It) = (Zfs - Ifs) + (Zts - Its))
    (hIf : If 0 ⟨d, by omega⟩ = 0) (hIt : It 0 ⟨d, by omega⟩ = 0)
    (hIts : Its 0 ⟨d, by omega⟩ = 0)
    (hE : (Matrix.trace (ordinaryStrideShift K (w + 1) d * Zf * ordinaryStrideShift K (w + 1) d *
      If) +
          Matrix.trace (ordinaryStrideShift K (w + 1) d * (Zf - If) *
            lowerToeplitz w (colFn Zf ⟨d, by omega⟩))) +
        (Matrix.trace (ordinaryStrideShift K (w + 1) d * Zt * ordinaryStrideShift K (w + 1) d *
          It) +
          Matrix.trace (ordinaryStrideShift K (w + 1) d * (Zt - It) *
            lowerToeplitz w (colFn Zt ⟨d, by omega⟩))) =
      (Matrix.trace (ordinaryStrideShift K (w + 1) d * Zfs * ordinaryStrideShift K (w + 1) d *
        Ifs) +
          Matrix.trace (ordinaryStrideShift K (w + 1) d * (Zfs - Ifs) *
            lowerToeplitz w (colFn Zfs ⟨d, by omega⟩))) +
        (Matrix.trace (ordinaryStrideShift K (w + 1) d * Zts * ordinaryStrideShift K (w + 1) d *
          Its) +
          Matrix.trace (ordinaryStrideShift K (w + 1) d * (Zts - Its) *
            lowerToeplitz w (colFn Zts ⟨d, by omega⟩))))
    (hS1 : Matrix.trace (ordinaryStrideShift K (w + 1) d * Zf * ordinaryStrideShift K (w + 1) d *
      Zf) +
        Matrix.trace (ordinaryStrideShift K (w + 1) d * Zt * ordinaryStrideShift K (w + 1) d * Zt) =
      Matrix.trace (ordinaryStrideShift K (w + 1) d * Zfs * ordinaryStrideShift K (w + 1) d * Zfs) +
        Matrix.trace (ordinaryStrideShift K (w + 1) d * Zts * ordinaryStrideShift K (w + 1) d *
          Zts))
    (hS0 : Matrix.trace (ordinaryStrideShift K (w + 1) d * If * ordinaryStrideShift K (w + 1) d *
      If) +
        Matrix.trace (ordinaryStrideShift K (w + 1) d * It * ordinaryStrideShift K (w + 1) d * It) =
      Matrix.trace (ordinaryStrideShift K (w + 1) d * Ifs * ordinaryStrideShift K (w + 1) d * Ifs) +
        Matrix.trace (ordinaryStrideShift K (w + 1) d * Its * ordinaryStrideShift K (w + 1) d *
          Its)) :
    (∑ i, ((ordinaryStrideShift K (w + 1) d * (Zf - If)) i i) ^ 2 =
      (Zf - Zt) 0 ⟨d, by omega⟩ * ∑ i, (ordinaryStrideShift K (w + 1) d * (Zf - If)) i i) ∧
    (∑ i, ((ordinaryStrideShift K (w + 1) d * (Zt - It)) i i) ^ 2 =
      (Zt - Zf) 0 ⟨d, by omega⟩ * ∑ i, (ordinaryStrideShift K (w + 1) d * (Zt - It)) i i) := by
  classical
  set T := ordinaryStrideShift K (w + 1) d with hT
  let dI : Fin (w + 1) := ⟨d, by omega⟩
  have hF0 : Zfs - Ifs = 0 := by rw [hsF, sub_self]
  have cF0 : ∀ i j : Fin (w + 1), i.val + d < j.val → (Zfs - Ifs) i j = 0 := by
    intro i j _; rw [hF0]; rfl
  -- per-reading identity
  have key : ∀ (Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : ℕ → K),
      (∀ i j : Fin (w + 1), i.val + d < j.val → (Z - I) i j = 0) →
      2 * (Matrix.trace (T * Z * T * I) + Matrix.trace (T * (Z - I) * lowerToeplitz w u)) =
        Matrix.trace (T * Z * T * Z) + Matrix.trace (T * I * T * I) -
          ∑ i, ((T * (Z - I)) i i) ^ 2 + 2 * (u 0 * ∑ i, (T * (Z - I)) i i) := by
    intro Z I u hX
    rw [← trace_sq_eq d _ hX, ← trace_toeplitz_eq d _ u hX, trace_diff_sq]
    ring
  have kf := key Zf If (colFn Zf dI) cf
  have kt := key Zt It (colFn Zt dI) ct
  have kfs := key Zfs Ifs (colFn Zfs dI) cF0
  have kts := key Zts Its (colFn Zts dI) cs
  -- the sum identity
  have hsum : -(∑ i, ((T * (Zf - If)) i i) ^ 2) - ∑ i, ((T * (Zt - It)) i i) ^ 2 +
      2 * ((colFn Zf dI 0) * ∑ i, (T * (Zf - If)) i i) +
        2 * ((colFn Zt dI 0) * ∑ i, (T * (Zt - It)) i i) =
      -(∑ i, ((T * (Zfs - Ifs)) i i) ^ 2) - ∑ i, ((T * (Zts - Its)) i i) ^ 2 +
        2 * ((colFn Zfs dI 0) * ∑ i, (T * (Zfs - Ifs)) i i) +
          2 * ((colFn Zts dI 0) * ∑ i, (T * (Zts - Its)) i i) := by
    linear_combination (2 : K) * hE - hS1 - hS0 - kf - kt + kfs + kts
  have u0 : ∀ Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K, colFn Z dI 0 = Z 0 dI := fun Z => by
    simpa using colFn_apply Z dI 0
  have hdI : dI.val = (0 : Fin (w + 1)).val + d := by simp [dI]
  have hMf0 : T * (Zfs - Ifs) = 0 := by rw [hF0, Matrix.mul_zero]
  rw [hMf0] at hsum
  simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, neg_zero, mul_zero, add_zero, zero_sub, sub_zero] at hsum
  -- the pair identities off the first row
  have hoff : ∀ (k i : Fin (w + 1)), k ≠ 0 → (Zf - If) k i + (Zt - It) k i = 0 := by
    intro k i hk
    have h := congrFun (congrFun hpair k) i
    simp only [Matrix.add_apply] at h
    rw [h, hF0, Matrix.zero_apply, hsT k i hk, zero_add]
  have hzz : (Zf - If) 0 dI + (Zt - It) 0 dI = (Zts - Its) 0 dI := by
    have h := congrFun (congrFun hpair 0) dI
    simp only [Matrix.add_apply] at h
    rw [h, hF0, Matrix.zero_apply, zero_add]
  have hdiag : ∀ (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)), i ≠ dI →
      (∀ k : Fin (w + 1), k ≠ 0 → X k i + Y k i = 0) → (T * Y) i i = -(T * X) i i := by
    intro X Y i hi hXY
    rcases shift_diag_cases d X i with ⟨hl, hx⟩ | ⟨k, hk, hx⟩
    · rcases shift_diag_cases d Y i with ⟨-, hy⟩ | ⟨k, hk, hy⟩
      · rw [hx, hy]; simp
      · omega
    · rcases shift_diag_cases d Y i with ⟨hl, -⟩ | ⟨k', hk', hy⟩
      · omega
      · have hkk : k' = k := Fin.ext (by omega)
        subst hkk
        have hk0 : k' ≠ 0 := by
          intro h0
          apply hi
          apply Fin.ext
          rw [hk', h0]; simp [dI]
        rw [hx, hy]
        linear_combination hXY k' hk0
  have hzero : ∀ (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)), i ≠ dI →
      (∀ k : Fin (w + 1), k ≠ 0 → X k i = 0) → (T * X) i i = 0 := by
    intro X i hi hX
    rcases shift_diag_cases d X i with ⟨-, hx⟩ | ⟨k, hk, hx⟩
    · exact hx
    · have hk0 : k ≠ 0 := by
        intro h0
        apply hi
        apply Fin.ext
        rw [hk, h0]; simp [dI]
      rw [hx]; exact hX k hk0
  have hMa : (T * (Zf - If)) dI dI = (Zf - If) 0 dI := capShift_mul_apply d _ dI 0 dI hdI
  have hMb : (T * (Zt - It)) dI dI = (Zt - It) 0 dI := capShift_mul_apply d _ dI 0 dI hdI
  have hMc : (T * (Zts - Its)) dI dI = (Zts - Its) 0 dI := capShift_mul_apply d _ dI 0 dI hdI
  have e1 : (Zf - If) 0 dI = Zf 0 dI := by rw [Matrix.sub_apply, hIf, sub_zero]
  have e2 : (Zt - It) 0 dI = Zt 0 dI := by rw [Matrix.sub_apply, hIt, sub_zero]
  have e3 : (Zts - Its) 0 dI = Zts 0 dI := by rw [Matrix.sub_apply, hIts, sub_zero]
  have hmain := energy_algebra (fun i => (T * (Zf - If)) i i) (fun i => (T * (Zt - It)) i i)
    (fun i => (T * (Zts - Its)) i i) dI ((Zf - If) 0 dI) ((Zt - It) 0 dI) ((Zts - Its) 0 dI)
    (fun i hi => hdiag (Zf - If) (Zt - It) i hi (fun k hk => hoff k i hk))
    (fun i hi => hzero (Zts - Its) i hi (fun k hk => hsT k i hk))
    hMa hMb hMc hzz (by
      rw [u0, u0, u0] at hsum
      rw [e1, e2, e3] at *
      linear_combination hsum)
  have e4 : (Zf - Zt) 0 dI = (Zf - If) 0 dI - (Zt - It) 0 dI := by
    rw [Matrix.sub_apply, e1, e2]
  have e5 : (Zt - Zf) 0 dI = (Zt - It) 0 dI - (Zf - If) 0 dI := by
    rw [Matrix.sub_apply, e1, e2]
  rw [e4, e5]
  exact hmain

end SkewRestorationBash
