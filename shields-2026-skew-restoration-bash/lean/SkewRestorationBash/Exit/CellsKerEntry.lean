/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowEntry

/-!
# The three-band entry when the `t`-cut is crossed by one row

At a grid whose head interval is the end of a full cell there is no square cut before the
`t`-board: the northeast rectangle of the normalized inverse at that crossing has only the cell's
start row `c₀` nonzero.  The entry of `Q T_x Q + (Q Γ_x − Γ_x Q)` then differs from the window
expression by the terms `(Q T_x)(m + k, c₀) ρ_l` and `Γ(m + k, c₀) ρ_l`, with `ρ_l = Q(c₀, t + l)`,
and both vanish on test vectors in the kernel of `ρ`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section KerEntry

variable {N : ℕ}

/-- Block lower triangular for the cuts `Cs`, except that at the cut `t₀` the single row `c₀` may be
nonzero on the columns `t₀, ..., t₀ + w`. -/
def CutLowerExc (Cs : Finset ℕ) (c₀ t₀ w : ℕ) (Q : Matrix (Fin N) (Fin N) CohField) : Prop :=
  ∀ (x z : Fin N) (c : ℕ), c ∈ Cs → x.val < c → c ≤ z.val → Q x z ≠ 0 →
    x.val = c₀ ∧ c = t₀ ∧ z.val ≤ t₀ + w

theorem cutExc_zero {Cs : Finset ℕ} {c₀ t₀ w : ℕ} {Q : Matrix (Fin N) (Fin N) CohField}
    (hQ : CutLowerExc Cs c₀ t₀ w Q) (x z : Fin N) {c : ℕ} (hc : c ∈ Cs) (h1 : x.val < c)
    (h2 : c ≤ z.val) (hne : c ≠ t₀) : Q x z = 0 := by
  by_contra h
  exact hne (hQ x z c hc h1 h2 h).2.1

theorem cutExc_zero_row {Cs : Finset ℕ} {c₀ t₀ w : ℕ} {Q : Matrix (Fin N) (Fin N) CohField}
    (hQ : CutLowerExc Cs c₀ t₀ w Q) (x z : Fin N) (ht : t₀ ∈ Cs) (h1 : x.val < t₀)
    (h2 : t₀ ≤ z.val) (hx : x.val ≠ c₀) : Q x z = 0 := by
  by_contra h
  exact hx (hQ x z t₀ ht h1 h2 h).1

theorem cutExc_zero_far {Cs : Finset ℕ} {c₀ t₀ w : ℕ} {Q : Matrix (Fin N) (Fin N) CohField}
    (hQ : CutLowerExc Cs c₀ t₀ w Q) (x z : Fin N) (ht : t₀ ∈ Cs) (h1 : x.val < t₀)
    (h2 : t₀ + w < z.val) : Q x z = 0 := by
  by_contra h
  have := (hQ x z t₀ ht h1 (by omega) h).2.2
  omega

/-- A sum supported on a stride window and one extra index below it. -/
theorem sum_window_plus {o w : ℕ} (h : o + (w + 1) ≤ N) (f : Fin N → CohField) (c : Fin N)
    (hc : c.val < o)
    (hf : ∀ z : Fin N, ¬(o ≤ z.val ∧ z.val < o + (w + 1)) → z ≠ c → f z = 0) :
    ∑ z, f z = f c + ∑ j : Fin (w + 1), f (strideWindow h j) := by
  classical
  let g : Fin N → CohField := fun z => if z = c then 0 else f z
  have h1 : ∑ z, f z = ∑ z, g z + ∑ z, (if z = c then f z else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z = c <;> simp [g, hz]
  have h2 : ∑ z, (if z = c then f z else 0) = f c := by
    simp
  have h3 : ∑ z, g z = ∑ j : Fin (w + 1), g (strideWindow h j) := by
    apply sum_stride_window h
    intro z hz
    by_cases hzc : z = c
    · simp [g, hzc]
    · simp only [g, hzc, if_false]; exact hf z hz hzc
  have h4 : ∀ j : Fin (w + 1), g (strideWindow h j) = f (strideWindow h j) := by
    intro j
    have : strideWindow h j ≠ c := by
      intro e
      have := congrArg Fin.val e
      simp only [strideWindow] at this
      omega
    simp [g, this]
  rw [h1, h2, h3, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => h4 j

variable {s₀ t₀ w c₀ : ℕ} {Q : Matrix (Fin N) (Fin N) CohField}

theorem entryK_term1 (hs : s₀ + (w + 1) ≤ N) (ht : t₀ + (w + 1) ≤ N) (hm : s₀ + t₀ + (w + 1) ≤ N)
    (hc₀ : c₀ < t₀)
    (hQ : CutLowerExc {s₀, t₀, s₀ + t₀ + w + 1} c₀ t₀ w Q) (a k l : Fin (w + 1)) :
    (Q * physicalShift N (s₀ + a.val) * Q) (strideWindow hm k) (strideWindow ht l) =
      (Q.submatrix (strideWindow hm) (strideWindow hm) *
        ordinaryStrideShift CohField (w + 1) a.val *
        Q.submatrix (strideWindow ht) (strideWindow ht)) k l +
      (Q * physicalShift N (s₀ + a.val)) (strideWindow hm k) ⟨c₀, by omega⟩ *
        Q ⟨c₀, by omega⟩ (strideWindow ht l) := by
  have hmc : s₀ + t₀ + w + 1 ≠ t₀ := by omega
  calc _ = ∑ z, ((Q * physicalShift N (s₀ + a.val)) (strideWindow hm k) z) *
          Q z (strideWindow ht l) := Matrix.mul_apply
    _ = ((Q * physicalShift N (s₀ + a.val)) (strideWindow hm k) ⟨c₀, by omega⟩ *
          Q ⟨c₀, by omega⟩ (strideWindow ht l)) +
        ∑ j : Fin (w + 1), ((Q * physicalShift N (s₀ + a.val)) (strideWindow hm k)
          (strideWindow ht j)) * Q (strideWindow ht j) (strideWindow ht l) := by
      apply sum_window_plus ht _ ⟨c₀, by omega⟩ hc₀
      intro z hz hzc
      rw [physical_shift_eq_of, mul_shift_entry]
      by_cases h1 : z.val < t₀
      · rw [cutExc_zero_row hQ z (strideWindow ht l) (by simp) h1 (by simp [strideWindow])
          (fun e => hzc (Fin.ext e))]
        simp
      · have h2 : t₀ + (w + 1) ≤ z.val := by omega
        split_ifs with h
        · rw [cutExc_zero hQ (strideWindow hm k) ⟨z.val + (s₀ + a.val), h⟩
            (c := s₀ + t₀ + w + 1) (by simp) (by simp [strideWindow]; omega)
            (by simp; omega) hmc]
          simp
        · simp
    _ = _ := by
      rw [add_comm]
      congr 1
      rw [Matrix.mul_apply (M := Q.submatrix (strideWindow hm) (strideWindow hm) *
        ordinaryStrideShift CohField (w + 1) a.val)]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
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
            cutExc_zero hQ (strideWindow hm k) ⟨(strideWindow ht j).val + (s₀ + a.val), h'⟩
              (c := s₀ + t₀ + w + 1) (by simp) (by show s₀ + t₀ + k.val < _; omega)
              (by show s₀ + t₀ + w + 1 ≤ t₀ + j.val + (s₀ + a.val); omega) hmc]
      · have h : ¬ j.val + a.val < w + 1 := by
          intro h; apply h'; show t₀ + j.val + (s₀ + a.val) < N; omega
        rw [dif_neg h', dif_neg h]

theorem entryK_term2 (hs : s₀ + (w + 1) ≤ N) (ht : t₀ + (w + 1) ≤ N) (hm : s₀ + t₀ + (w + 1) ≤ N)
    (hS : ∀ x z : Fin N, x.val < s₀ → s₀ ≤ z.val → Q x z = 0) (hc₀ : c₀ < t₀)
    (hQ : CutLowerExc {s₀, t₀, s₀ + t₀ + w + 1} c₀ t₀ w Q) (a k l : Fin (w + 1)) :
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
        · rw [hS ⟨z.val - (strideWindow ht l).val, by omega⟩ (strideWindow hs a)
            (by show z.val - (t₀ + l.val) < s₀; omega)
            (by show s₀ ≤ s₀ + a.val; omega)]
          simp
        · have h3 : s₀ + t₀ + (w + 1) ≤ z.val := by omega
          rw [cutExc_zero hQ (strideWindow hm k) z (c := s₀ + t₀ + w + 1) (by simp)
            (by show s₀ + t₀ + k.val < _; omega) (by omega) (by omega)]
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
          rw [dif_pos hc, hS ⟨(strideWindow hm j).val - (strideWindow ht l).val, by omega⟩
            (strideWindow hs a)
            (by show s₀ + t₀ + j.val - (t₀ + l.val) < s₀; omega) (by show s₀ ≤ s₀ + a.val; omega)]
        · rw [dif_neg hc]
    _ = _ := Matrix.mul_apply.symm



theorem entryK_term3 (hs : s₀ + (w + 1) ≤ N) (ht : t₀ + (w + 1) ≤ N) (hm : s₀ + t₀ + (w + 1) ≤ N)
    (hS : ∀ x z : Fin N, x.val < s₀ → s₀ ≤ z.val → Q x z = 0) (hc₀ : c₀ < t₀)
    (hQ : CutLowerExc {s₀, t₀, s₀ + t₀ + w + 1} c₀ t₀ w Q) (a k l : Fin (w + 1)) :
    (Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N * Q)
        (strideWindow hm k) (strideWindow ht l) =
      Shields.toeplitzLower
            (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N (strideWindow hm k)
            ⟨c₀, by omega⟩ * Q ⟨c₀, by omega⟩ (strideWindow ht l) +
      (connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) *
        Q.submatrix (strideWindow ht) (strideWindow ht)) k l := by
  calc _ = ∑ z, Shields.toeplitzLower
            (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N (strideWindow hm k) z *
          Q z (strideWindow ht l) := Matrix.mul_apply
    _ = Shields.toeplitzLower
            (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N (strideWindow hm k)
            ⟨c₀, by omega⟩ * Q ⟨c₀, by omega⟩ (strideWindow ht l) +
        ∑ j : Fin (w + 1), Shields.toeplitzLower
            (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N (strideWindow hm k)
            (strideWindow ht j) * Q (strideWindow ht j) (strideWindow ht l) := by
      apply sum_window_plus ht _ ⟨c₀, by omega⟩ hc₀
      intro z hz hzc
      rw [connection_entry]
      by_cases h1 : z.val < t₀
      · rw [cutExc_zero_row hQ z (strideWindow ht l) (by simp) h1
          (by show t₀ ≤ t₀ + l.val; omega) (fun e => hzc (Fin.ext e))]
        simp
      · have h2 : t₀ + (w + 1) ≤ z.val := by omega
        by_cases hc : z.val ≤ (strideWindow hm k).val
        · have hc' : z.val ≤ s₀ + t₀ + k.val := hc
          rw [dif_pos hc, hS ⟨(strideWindow hm k).val - z.val, by omega⟩
            (strideWindow hs a)
            (by show s₀ + t₀ + k.val - z.val < s₀; omega) (by show s₀ ≤ s₀ + a.val; omega)]
          simp
        · rw [dif_neg hc]; simp
    _ = Shields.toeplitzLower
            (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N (strideWindow hm k)
            ⟨c₀, by omega⟩ * Q ⟨c₀, by omega⟩ (strideWindow ht l) +
        ∑ j : Fin (w + 1), connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a)
          k j * Q.submatrix (strideWindow ht) (strideWindow ht) j l := by
      congr 1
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
          rw [dif_pos hc, hS ⟨(strideWindow hm k).val - (strideWindow ht j).val, by omega⟩
            (strideWindow hs a)
            (by show s₀ + t₀ + k.val - (t₀ + j.val) < s₀; omega) (by show s₀ ≤ s₀ + a.val; omega)]
        · rw [dif_neg hc]
    _ = _ := by rw [Matrix.mul_apply (M := connMat fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a)]



/-- The exception form from the square cuts at `s₀` and at the end of the `m`-board and the stencil
at `t₀`: only the row `c₀` is nonzero across `t₀`, and only on the columns of the `t`-window. -/
theorem cutLowerExc_of_stencil {s₀ t₀ w c₀ : ℕ} {Q : Matrix (Fin N) (Fin N) CohField}
    (hst : s₀ < t₀)
    (hcut : CutLower {s₀, s₀ + t₀ + w + 1} Q)
    (hsten : ∀ x z : Fin N, x.val < t₀ → t₀ ≤ z.val → Q x z ≠ 0 → x.val = c₀ ∧ z.val ≤ t₀ + w) :
    CutLowerExc {s₀, t₀, s₀ + t₀ + w + 1} c₀ t₀ w Q := by
  intro x z c hc h1 h2 hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact absurd (hcut x z ⟨_, by simp, h1, h2⟩) hne
  · exact ⟨(hsten x z h1 h2 hne).1, rfl, (hsten x z h1 h2 hne).2⟩
  · exact absurd (hcut x z ⟨_, by simp, h1, h2⟩) hne

/-- A square cut at `t₀` makes the exception vacuous. -/
theorem cutLowerExc_of_cut {s₀ t₀ w c₀ : ℕ} {Q : Matrix (Fin N) (Fin N) CohField}
    (hcut : CutLower {s₀, t₀, s₀ + t₀ + w + 1} Q) :
    CutLowerExc {s₀, t₀, s₀ + t₀ + w + 1} c₀ t₀ w Q := by
  intro x z c hc h1 h2 hne
  exact absurd (hcut x z ⟨c, hc, h1, h2⟩) hne

/-- **The three-band entry tested on the kernel of the stencil row.**  For `Q` block lower
triangular for the cuts before the `s`-board and after the `m`-board and for the cut before the
`t`-board except for the row `c₀`, the entry of `Q T_x Q + (Q Γ_x − Γ_x Q)` at `(m + k, t + l)`,
summed against any `v` with `Σ_l Q(c₀, t + l) v_l = 0`, is the same sum of the window expression. -/
theorem entryK_derivative_window
    (hS : ∀ x z : Fin N, x.val < s₀ → s₀ ≤ z.val → Q x z = 0) (hc₀ : c₀ < t₀)
    (hs : s₀ + (w + 1) ≤ N) (ht : t₀ + (w + 1) ≤ N) (hm : s₀ + t₀ + (w + 1) ≤ N)
    (hQ : CutLowerExc {s₀, t₀, s₀ + t₀ + w + 1} c₀ t₀ w Q) (a k : Fin (w + 1))
    (v : Fin (w + 1) → CohField)
    (hv : ∑ l : Fin (w + 1), Q ⟨c₀, by omega⟩ (strideWindow ht l) * v l = 0) :
    ∑ l : Fin (w + 1),
      (Q * physicalShift N (s₀ + a.val) * Q +
        (Q * Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N -
          Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N * Q))
        (strideWindow hm k) (strideWindow ht l) * v l =
    ∑ l : Fin (w + 1),
      (Q.submatrix (strideWindow hm) (strideWindow hm) * ordinaryStrideShift CohField (w + 1) a.val *
          Q.submatrix (strideWindow ht) (strideWindow ht) +
        (Q.submatrix (strideWindow hm) (strideWindow hm) *
            connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) -
          connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) *
            Q.submatrix (strideWindow ht) (strideWindow ht))) k l * v l := by
  have e : ∀ l : Fin (w + 1),
      (Q * physicalShift N (s₀ + a.val) * Q +
        (Q * Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N -
          Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N * Q))
        (strideWindow hm k) (strideWindow ht l) =
      (Q.submatrix (strideWindow hm) (strideWindow hm) * ordinaryStrideShift CohField (w + 1) a.val *
          Q.submatrix (strideWindow ht) (strideWindow ht) +
        (Q.submatrix (strideWindow hm) (strideWindow hm) *
            connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) -
          connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) *
            Q.submatrix (strideWindow ht) (strideWindow ht))) k l +
      ((Q * physicalShift N (s₀ + a.val)) (strideWindow hm k) ⟨c₀, by omega⟩ -
        Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N
          (strideWindow hm k) ⟨c₀, by omega⟩) * Q ⟨c₀, by omega⟩ (strideWindow ht l) := by
    intro l
    simp only [Matrix.add_apply, Matrix.sub_apply]
    rw [entryK_term1 hs ht hm hc₀ hQ a k l, entryK_term2 hs ht hm hS hc₀ hQ a k l,
      entryK_term3 hs ht hm hS hc₀ hQ a k l]
    ring
  simp only [e, add_mul, Finset.sum_add_distrib]
  have h0 : ∑ l : Fin (w + 1), ((Q * physicalShift N (s₀ + a.val)) (strideWindow hm k)
      ⟨c₀, by omega⟩ - Shields.toeplitzLower
        (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N
          (strideWindow hm k) ⟨c₀, by omega⟩) * Q ⟨c₀, by omega⟩ (strideWindow ht l) * v l = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show ∑ l : Fin (w + 1), Q ⟨c₀, by omega⟩ (strideWindow ht l) * v l = 0 from hv, mul_zero]
  rw [h0, add_zero]

/-- `entryK_derivative_window` with the `m`-window at an offset `m₀ = s₀ + t₀`. -/
theorem entryK_derivative_window' {m₀ : ℕ} (hmo : m₀ = s₀ + t₀)
    (hS : ∀ x z : Fin N, x.val < s₀ → s₀ ≤ z.val → Q x z = 0) (hc₀ : c₀ < t₀)
    (hs : s₀ + (w + 1) ≤ N) (ht : t₀ + (w + 1) ≤ N) (hm : m₀ + (w + 1) ≤ N)
    (hQ : CutLowerExc {s₀, t₀, m₀ + w + 1} c₀ t₀ w Q) (a k : Fin (w + 1))
    (v : Fin (w + 1) → CohField)
    (hv : ∑ l : Fin (w + 1), Q ⟨c₀, by omega⟩ (strideWindow ht l) * v l = 0) :
    ∑ l : Fin (w + 1),
      (Q * physicalShift N (s₀ + a.val) * Q +
        (Q * Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N -
          Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single (strideWindow hs a) 1)) N * Q))
        (strideWindow hm k) (strideWindow ht l) * v l =
    ∑ l : Fin (w + 1),
      (Q.submatrix (strideWindow hm) (strideWindow hm) * ordinaryStrideShift CohField (w + 1) a.val *
          Q.submatrix (strideWindow ht) (strideWindow ht) +
        (Q.submatrix (strideWindow hm) (strideWindow hm) *
            connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) -
          connMat (fun j => Q.submatrix (strideWindow hs) (strideWindow hs) j a) *
            Q.submatrix (strideWindow ht) (strideWindow ht))) k l * v l := by
  subst hmo
  exact entryK_derivative_window hS hc₀ hs ht hm hQ a k v hv

end KerEntry

end SkewRestorationBash
