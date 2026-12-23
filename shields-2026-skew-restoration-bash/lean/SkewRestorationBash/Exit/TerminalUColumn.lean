/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryStrideProjection
import SkewRestorationBash.PhysicalRawShift
import SkewRestorationBash.Exit.OneTailFrameCorner


/-!
# The last column of the entering operator at the terminal shifts

In the head-run callers of `rs:terminal-matrix-energy` (paragraph M2), \(U=TD+\Omega\) with
\(T=T_q-\rho_qT_w\) and \(\Omega=M_{Dt_q}\), where \(M_x\) is the Toeplitz multiplier of
\(x\) and \(t_q=e_q-\rho_qe_w\).  When \(D_{0w}=0\) the last column of \(U\) is
\(T_qDe_w+D_{0q}e_w\); it vanishes for every \(q\ge L\) when the last column of \(D\) is
supported in \([w-L,w]\), its first row has ceiling \(L\), and the extreme entries satisfy
\(D_{w-L,w}=-D_{0L}\).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [CommRing K] {w : ℕ}

/-- Shifting on the left reads the earlier row. -/
theorem shift_mul_apply {n : ℕ} (q : ℕ) (X : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (ordinaryStrideShift K n q * X) i j =
      if h : q ≤ i.val then X ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩ j else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hi : q ≤ i.val
  · rw [dite_eq_left hi]
    let k : Fin n := ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hk : i.val = k.val + q := by change i.val = i.val - q + q; omega
    rw [Finset.sum_eq_single k]
    · change (if i.val = k.val + q then (1 : K) else 0) * X k j = X k j
      rw [ite_eq_left hk, one_mul]
    · intro l _ hl
      have he : i.val ≠ l.val + q := by
        intro he
        apply hl
        exact Fin.ext (by change l.val = i.val - q; omega)
      simp [ordinaryStrideShift, he]
    · simp
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : i.val ≠ j.val + q := by omega
    simp [ordinaryStrideShift, hn]

/-- The Toeplitz multiplier of a vector. -/
noncomputable def terminalMult (x : Fin (w + 1) → K) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Shields.toeplitzLower (columnCoefficients x) (w + 1)

theorem terminalMult_last (x : Fin (w + 1) → K) (i : Fin (w + 1)) :
    terminalMult x i (Fin.last w) = if i = Fin.last w then x 0 else 0 := by
  unfold terminalMult
  rw [Shields.toeplitzLower_apply]
  by_cases hi : i = Fin.last w
  · subst hi
    simp [columnCoefficients]
  · have : ¬ (Fin.last w).val ≤ i.val := by
      intro h
      apply hi
      apply Fin.ext
      have := i.isLt
      change i.val = w
      change w ≤ i.val at h
      omega
    rw [if_neg this, if_neg hi]

/-- The last column of \(U=TD+\Omega\) with \(T=T_q-\rho_qT_w\), \(\Omega=M_{Dt_q}\), when
\(D_{0w}=0\). -/
theorem terminal_U_last_col (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h0w : D 0 (Fin.last w) = 0) (ρ : Fin (w + 1) → K) (q : Fin (w + 1))
    (i : Fin (w + 1)) :
    ((ordinaryStrideShift K (w + 1) q.val - ρ q • ordinaryStrideShift K (w + 1) w) * D +
        terminalMult (D *ᵥ (Pi.single q (1 : K) - ρ q • Pi.single (Fin.last w) (1 : K))))
        i (Fin.last w) =
      (ordinaryStrideShift K (w + 1) q.val * D) i (Fin.last w) +
        (if i = Fin.last w then D 0 q else 0) := by
  have hTw : (ordinaryStrideShift K (w + 1) w * D) i (Fin.last w) = 0 := by
    rw [shift_mul_apply]
    split
    · rename_i h
      have hi : i = Fin.last w := by
        apply Fin.ext
        have := i.isLt
        change i.val = w
        omega
      have : (⟨i.val - w, (Nat.sub_le _ _).trans_lt i.isLt⟩ : Fin (w + 1)) = 0 := by
        apply Fin.ext
        change i.val - w = 0
        have := i.isLt
        omega
      rw [this]; exact h0w
    · rfl
  have hx : (D *ᵥ (Pi.single q (1 : K) - ρ q • Pi.single (Fin.last w) (1 : K))) 0 = D 0 q := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    simp [h0w]
  rw [Matrix.add_apply, terminalMult_last, hx, sub_mul, Matrix.sub_apply, Matrix.smul_mul,
    Matrix.smul_apply, hTw]
  simp

/-- **\(Ue_w\) vanishes for \(q\ge L\).**  If the last column of \(D\) is supported in
\([w-L,w]\), its first row has ceiling \(L\), \(D_{0w}=0\) and the extreme entries satisfy
\(D_{w-L,w}=-D_{0L}\), then the last column of \(U=TD+\Omega\) vanishes at every \(q\ge L\). -/
theorem terminal_U_last_col_zero (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (L : ℕ) (hLw : L ≤ w)
    (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (hceil : ∀ b : Fin (w + 1), L < b.val → D 0 b = 0)
    (hext : ∀ a b : Fin (w + 1), a.val + L = w → b.val = L → D a (Fin.last w) = -D 0 b)
    (ρ : Fin (w + 1) → K) (q : Fin (w + 1)) (hq : L ≤ q.val) (i : Fin (w + 1)) :
    ((ordinaryStrideShift K (w + 1) q.val - ρ q • ordinaryStrideShift K (w + 1) w) * D +
        terminalMult (D *ᵥ (Pi.single q (1 : K) - ρ q • Pi.single (Fin.last w) (1 : K))))
        i (Fin.last w) = 0 := by
  rw [terminal_U_last_col D h0w ρ q i, shift_mul_apply]
  have hi := i.isLt
  by_cases hqi : q.val ≤ i.val
  · rw [dif_pos hqi]
    by_cases hil : i = Fin.last w
    · subst hil
      rw [if_pos rfl]
      by_cases hqL : q.val = L
      · have := hext ⟨(Fin.last w).val - q.val, by omega⟩ q (by simp; omega) hqL
        rw [this]; ring
      · have h1 : D ⟨(Fin.last w).val - q.val, by omega⟩ (Fin.last w) = 0 :=
          hsupp _ (by simp; omega)
        rw [h1, hceil q (by omega)]; ring
    · rw [if_neg hil]
      have hl : i.val < w := by
        have : i.val ≠ w := fun h => hil (Fin.ext h)
        omega
      rw [hsupp _ (by simp; omega)]; ring
  · rw [dif_neg hqi]
    have hil : i ≠ Fin.last w := by
      intro h; subst h; apply hqi; have := q.isLt; simp; omega
    rw [if_neg hil]; ring

section Reflection

open SkewCoframeRigidity.Coframe (CohField)

/-- **\(Ue_w\) vanishes for \(q\ge L\), from the weighted reflection.**  If the weighted
reflection \(\Psi\) (the frame turn by the two own gauges) sends \(D\) to \(-D\), \(D_{0w}=0\), and
the last column of \(D\) is supported in \([w-L,w]\), then the first row of \(D\) has ceiling
\(L\), the extreme entries satisfy \(D_{w-L,w}=-D_{0L}\), and the last column of
\(U=TD+\Omega\) vanishes at every \(q\ge L\). -/
theorem terminal_U_last_col_zero_of_reflection {w : ℕ} (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (L : ℕ) (hLw : L ≤ w)
    (h0w : D 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0)
    (hΨ : ordinaryCapFrameTurn g h D = -D)
    (ρ : Fin (w + 1) → CohField) (q : Fin (w + 1)) (hq : L ≤ q.val) (i : Fin (w + 1)) :
    ((ordinaryStrideShift CohField (w + 1) q.val -
          ρ q • ordinaryStrideShift CohField (w + 1) w) * D +
        terminalMult (D *ᵥ (Pi.single q (1 : CohField) -
          ρ q • Pi.single (Fin.last w) (1 : CohField)))) i (Fin.last w) = 0 := by
  have hc : ∀ a : Fin (w + 1), a.val < w - L → D a (Fin.last w) = 0 :=
    fun a ha => hsupp a (by omega)
  have hrow : ∀ b : Fin (w + 1), (ordinaryCapFrameTurn g h D) 0 b = -D 0 b := fun b => by
    rw [hΨ]; rfl
  refine terminal_U_last_col_zero D L hLw h0w hsupp ?_ ?_ ρ q hq i
  · intro b hb
    have h1 := frame_turn_first_row_of_last_col g h D (w - L) hc b (by omega)
    rw [hrow b] at h1
    exact neg_eq_zero.mp h1
  · intro a b ha hb
    have h1 := frame_turn_first_row_corner g h hg0 hh0 D (w - L) hc b a (by omega) (by omega)
    rw [hrow b] at h1
    exact h1.symm

end Reflection

end SkewRestorationBash
