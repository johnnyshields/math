/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsQCutLower
import SkewRestorationBash.Exit.CellsThreeBandStatement

/-!
# The derivative of a normalized inverse at the three-band entry

For a matrix `Q` that is block lower triangular for the cuts before the `s`-board, before the
`t`-board and after the `m = s + t` board, the entry `(m₀ + k, t₀ + l)` of
`Q T_x Q + (Q Γ_x − Γ_x Q)`, with `x = s₀ + a` and `Γ_x` the Toeplitz matrix of the column
`Q e_x`, is the corresponding entry of
`Q_m T_a Q_t + Q_m M_{Q_s e_a} − M_{Q_s e_a} Q_t`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Window

variable {N : ℕ}

/-- A sum supported on a stride window is the sum over the window. -/
theorem sum_stride_window {o w : ℕ} (h : o + (w + 1) ≤ N) (f : Fin N → CohField)
    (hf : ∀ z : Fin N, ¬(o ≤ z.val ∧ z.val < o + (w + 1)) → f z = 0) :
    ∑ z, f z = ∑ j : Fin (w + 1), f (strideWindow h j) := by
  have hinj : Function.Injective (strideWindow h) := by
    intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simp only [strideWindow] at this
    omega
  rw [← Finset.sum_image (f := f) (fun i _ j _ hij => hinj hij)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  apply hf
  rintro ⟨h1, h2⟩
  apply hz
  refine Finset.mem_image.mpr ⟨⟨z.val - o, by omega⟩, Finset.mem_univ _, ?_⟩
  apply Fin.ext
  simp only [strideWindow]
  omega

/-- Right multiplication by a shift matrix reads the entry `t` positions later. -/
theorem mul_shift_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) CohField) (t : ℕ) (r z : Fin n) :
    (A * Matrix.of (fun i j : Fin n => if i.val = j.val + t then (1 : CohField) else 0)) r z =
      if h : z.val + t < n then A r ⟨z.val + t, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : z.val + t < n
  · rw [dif_pos h, Finset.sum_eq_single ⟨z.val + t, h⟩]
    · simp
    · intro j _ hj
      have : ¬ j.val = z.val + t := fun e => hj (Fin.ext e)
      simp [this]
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ j.val = z.val + t := by have := j.isLt; omega
    simp [this]

theorem physical_shift_eq_of (t : ℕ) :
    physicalShift N t = Matrix.of (fun i j : Fin N => if i.val = j.val + t then (1 : CohField) else 0) := by
  ext i j
  exact physical_shift_apply t i j

/-- Entries of the Toeplitz connection of a column. -/
theorem connection_entry (Q : Matrix (Fin N) (Fin N) CohField) (x : Fin N) (z y : Fin N) :
    Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single x 1)) N z y =
      if h : y.val ≤ z.val then Q ⟨z.val - y.val, by omega⟩ x else 0 := by
  rw [Shields.toeplitzLower_apply]
  by_cases h : y.val ≤ z.val
  · have hk : z.val - y.val < N := by have := z.isLt; omega
    rw [if_pos h, dif_pos h, columnCoefficients, dif_pos hk]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  · rw [if_neg h, dif_neg h]

end Window

section Entry

variable {N : ℕ}

theorem cut_zero {Cs : Finset ℕ} {Q : Matrix (Fin N) (Fin N) CohField} (hQ : CutLower Cs Q)
    (x z : Fin N) {c : ℕ} (hc : c ∈ Cs) (h1 : x.val < c) (h2 : c ≤ z.val) : Q x z = 0 :=
  hQ x z ⟨c, hc, h1, h2⟩

variable {s₀ t₀ w : ℕ} {Q : Matrix (Fin N) (Fin N) CohField}

theorem entry_term1 (hs : s₀ + (w + 1) ≤ N) (ht : t₀ + (w + 1) ≤ N) (hm : s₀ + t₀ + (w + 1) ≤ N)
    (hQ : CutLower {s₀, t₀, s₀ + t₀ + w + 1} Q) (a k l : Fin (w + 1)) :
    (Q * physicalShift N (s₀ + a.val) * Q) (strideWindow hm k) (strideWindow ht l) =
      (Q.submatrix (strideWindow hm) (strideWindow hm) *
        ordinaryStrideShift CohField (w + 1) a.val *
        Q.submatrix (strideWindow ht) (strideWindow ht)) k l := by
  calc _ = ∑ z, ((Q * physicalShift N (s₀ + a.val)) (strideWindow hm k) z) *
          Q z (strideWindow ht l) := Matrix.mul_apply
    _ = ∑ j : Fin (w + 1), ((Q * physicalShift N (s₀ + a.val)) (strideWindow hm k)
          (strideWindow ht j)) * Q (strideWindow ht j) (strideWindow ht l) := by
      apply sum_stride_window ht
      intro z hz
      rw [physical_shift_eq_of, mul_shift_entry]
      by_cases h1 : z.val < t₀
      · rw [cut_zero hQ z (strideWindow ht l) (c := t₀) (by simp) h1 (by simp [strideWindow])]
        simp
      · have h2 : t₀ + (w + 1) ≤ z.val := by omega
        split_ifs with h
        · rw [cut_zero hQ (strideWindow hm k) ⟨z.val + (s₀ + a.val), h⟩
            (c := s₀ + t₀ + w + 1) (by simp) (by simp [strideWindow]; omega)
            (by simp; omega)]
          simp
        · simp
    _ = ∑ j : Fin (w + 1), ((Q.submatrix (strideWindow hm) (strideWindow hm) *
          ordinaryStrideShift CohField (w + 1) a.val) k j) *
          Q.submatrix (strideWindow ht) (strideWindow ht) j l := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold ordinaryStrideShift
      rw [physical_shift_eq_of, mul_shift_entry, mul_shift_entry]
      simp only [Matrix.submatrix_apply]
      by_cases h' : (strideWindow ht j).val + (s₀ + a.val) < N
      · by_cases h : j.val + a.val < w + 1
        · rw [dif_pos h', dif_pos h]
          have e : (⟨(strideWindow ht j).val + (s₀ + a.val), h'⟩ : Fin N) =
              strideWindow hm ⟨j.val + a.val, h⟩ := Fin.ext (by
            show t₀ + j.val + (s₀ + a.val) = s₀ + t₀ + (j.val + a.val)
            omega)
          rw [e]
        · rw [dif_pos h', dif_neg h,
            cut_zero hQ (strideWindow hm k) ⟨(strideWindow ht j).val + (s₀ + a.val), h'⟩
              (c := s₀ + t₀ + w + 1) (by simp) (by show s₀ + t₀ + k.val < _; omega)
              (by show s₀ + t₀ + w + 1 ≤ t₀ + j.val + (s₀ + a.val); omega)]
      · have h : ¬ j.val + a.val < w + 1 := by
          intro h; apply h'; show t₀ + j.val + (s₀ + a.val) < N; omega
        rw [dif_neg h', dif_neg h]
    _ = _ := Matrix.mul_apply.symm


theorem entry_term2 (hs : s₀ + (w + 1) ≤ N) (ht : t₀ + (w + 1) ≤ N) (hm : s₀ + t₀ + (w + 1) ≤ N)
    (hQ : CutLower {s₀, t₀, s₀ + t₀ + w + 1} Q) (a k l : Fin (w + 1)) :
    (Q * Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N)
        (strideWindow hm k) (strideWindow ht l) =
      (Q.submatrix (strideWindow hm) (strideWindow hm) *
        connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a)) k l := by
  calc _ = ∑ z, Q (strideWindow hm k) z *
          Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N z
            (strideWindow ht l) := Matrix.mul_apply
    _ = ∑ j : Fin (w + 1), Q (strideWindow hm k) (strideWindow hm j) *
          Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N
            (strideWindow hm j) (strideWindow ht l) := by
      apply sum_stride_window hm
      intro z hz
      rw [connection_entry]
      by_cases h1 : (strideWindow ht l).val ≤ z.val
      · rw [dif_pos h1]
        have h1' : t₀ + l.val ≤ z.val := h1
        by_cases h2 : z.val < s₀ + t₀
        · rw [cut_zero hQ ⟨z.val - (strideWindow ht l).val, by omega⟩ (strideWindow hs a)
            (c := s₀) (by simp) (by show z.val - (t₀ + l.val) < s₀; omega)
            (by show s₀ ≤ s₀ + a.val; omega)]
          simp
        · have h3 : s₀ + t₀ + (w + 1) ≤ z.val := by omega
          rw [cut_zero hQ (strideWindow hm k) z (c := s₀ + t₀ + w + 1) (by simp)
            (by show s₀ + t₀ + k.val < _; omega) (by omega)]
          simp
      · rw [dif_neg h1]; simp
    _ = ∑ j : Fin (w + 1), Q.submatrix (strideWindow hm) (strideWindow hm) k j *
          connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) j l := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [connection_entry]
      simp only [connMat, Shields.toeplitzLower_apply, Matrix.submatrix_apply]
      by_cases h : l.val ≤ j.val
      · have hc : (strideWindow ht l).val ≤ (strideWindow hm j).val := by
          show t₀ + l.val ≤ s₀ + t₀ + j.val; omega
        have hk : j.val - l.val < w + 1 := by omega
        rw [dif_pos hc, if_pos h, columnCoefficients, dif_pos hk]
        have e : (⟨(strideWindow hm j).val - (strideWindow ht l).val, by omega⟩ : Fin N) =
            strideWindow hs ⟨j.val - l.val, hk⟩ := Fin.ext (by
          show s₀ + t₀ + j.val - (t₀ + l.val) = s₀ + (j.val - l.val)
          omega)
        rw [e]
      · rw [if_neg h]
        by_cases hc : (strideWindow ht l).val ≤ (strideWindow hm j).val
        · have hc' : t₀ + l.val ≤ s₀ + t₀ + j.val := hc
          rw [dif_pos hc, cut_zero hQ ⟨(strideWindow hm j).val - (strideWindow ht l).val, by omega⟩
            (strideWindow hs a) (c := s₀) (by simp)
            (by show s₀ + t₀ + j.val - (t₀ + l.val) < s₀; omega) (by show s₀ ≤ s₀ + a.val; omega)]
        · rw [dif_neg hc]
    _ = _ := Matrix.mul_apply.symm


theorem entry_term3 (hs : s₀ + (w + 1) ≤ N) (ht : t₀ + (w + 1) ≤ N) (hm : s₀ + t₀ + (w + 1) ≤ N)
    (hQ : CutLower {s₀, t₀, s₀ + t₀ + w + 1} Q) (a k l : Fin (w + 1)) :
    (Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N * Q)
        (strideWindow hm k) (strideWindow ht l) =
      (connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) *
        Q.submatrix (strideWindow ht) (strideWindow ht)) k l := by
  calc _ = ∑ z, Shields.toeplitzLower
            (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N (strideWindow hm k) z *
          Q z (strideWindow ht l) := Matrix.mul_apply
    _ = ∑ j : Fin (w + 1), Shields.toeplitzLower
            (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N (strideWindow hm k)
            (strideWindow ht j) * Q (strideWindow ht j) (strideWindow ht l) := by
      apply sum_stride_window ht
      intro z hz
      rw [connection_entry]
      by_cases h1 : z.val < t₀
      · rw [cut_zero hQ z (strideWindow ht l) (c := t₀) (by simp) h1
          (by show t₀ ≤ t₀ + l.val; omega)]
        simp
      · have h2 : t₀ + (w + 1) ≤ z.val := by omega
        by_cases hc : z.val ≤ (strideWindow hm k).val
        · have hc' : z.val ≤ s₀ + t₀ + k.val := hc
          rw [dif_pos hc, cut_zero hQ ⟨(strideWindow hm k).val - z.val, by omega⟩
            (strideWindow hs a) (c := s₀) (by simp)
            (by show s₀ + t₀ + k.val - z.val < s₀; omega) (by show s₀ ≤ s₀ + a.val; omega)]
          simp
        · rw [dif_neg hc]; simp
    _ = ∑ j : Fin (w + 1), connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a)
          k j * Q.submatrix (strideWindow ht) (strideWindow ht) j l := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [connection_entry]
      simp only [connMat, Shields.toeplitzLower_apply, Matrix.submatrix_apply]
      by_cases h : j.val ≤ k.val
      · have hc : (strideWindow ht j).val ≤ (strideWindow hm k).val := by
          show t₀ + j.val ≤ s₀ + t₀ + k.val; omega
        have hk : k.val - j.val < w + 1 := by omega
        rw [dif_pos hc, if_pos h, columnCoefficients, dif_pos hk]
        have e : (⟨(strideWindow hm k).val - (strideWindow ht j).val, by omega⟩ : Fin N) =
            strideWindow hs ⟨k.val - j.val, hk⟩ := Fin.ext (by
          show s₀ + t₀ + k.val - (t₀ + j.val) = s₀ + (k.val - j.val)
          omega)
        rw [e]
      · rw [if_neg h]
        by_cases hc : (strideWindow ht j).val ≤ (strideWindow hm k).val
        · have hc' : t₀ + j.val ≤ s₀ + t₀ + k.val := hc
          rw [dif_pos hc, cut_zero hQ ⟨(strideWindow hm k).val - (strideWindow ht j).val, by omega⟩
            (strideWindow hs a) (c := s₀) (by simp)
            (by show s₀ + t₀ + k.val - (t₀ + j.val) < s₀; omega) (by show s₀ ≤ s₀ + a.val; omega)]
        · rw [dif_neg hc]
    _ = _ := Matrix.mul_apply.symm


/-- The three-band entry of the derivative of a block lower triangular normalized inverse, with the
`m` window at the offset `m₀ = s₀ + t₀`. -/
theorem entry_derivative_window {m₀ : ℕ} (hmo : m₀ = s₀ + t₀) (hs : s₀ + (w + 1) ≤ N)
    (ht : t₀ + (w + 1) ≤ N) (hm : m₀ + (w + 1) ≤ N) (hQ : CutLower {s₀, t₀, m₀ + w + 1} Q)
    (a k l : Fin (w + 1)) :
    (Q * physicalShift N (strideWindow hs a).val * Q +
        (Q * Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N -
          Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N * Q))
        (strideWindow hm k) (strideWindow ht l) =
      (Q.submatrix (strideWindow hm) (strideWindow hm) *
          ordinaryStrideShift CohField (w + 1) a.val *
          Q.submatrix (strideWindow ht) (strideWindow ht) +
        (Q.submatrix (strideWindow hm) (strideWindow hm) *
            connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) -
          connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) *
            Q.submatrix (strideWindow ht) (strideWindow ht))) k l := by
  subst hmo
  simp only [Matrix.add_apply, Matrix.sub_apply]
  have h1 := entry_term1 hs ht hm (by simpa [add_assoc] using hQ) a k l
  have h2 := entry_term2 hs ht hm (by simpa [add_assoc] using hQ) a k l
  have h3 := entry_term3 hs ht hm (by simpa [add_assoc] using hQ) a k l
  have e : (strideWindow hs a).val = s₀ + a.val := rfl
  rw [e, h1, h2, h3]

end Entry


end SkewRestorationBash
