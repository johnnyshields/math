/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Lie

/-!
# The available one-way blocks

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`), the converse direction: the matrices that shear the even stream
to the odd stream by an independent phase diagonal, and the odd stream to the even stream by an
independent entry for every positive gap and departure content phase, lie in the Lie closure of
the colored hop matrices and square to zero.

`Gmat coef` is the combination `Σ coef(l, c) · Z^l Π_c`, with entry `coef (a - b) (b mod 2d)` at
`(a, b)` below the diagonal.  `Dmat dv` hops each even slot of content phase `i` to the odd slot
to its right with the weight `dv i`; `Tmat tv` carries the odd slot `2y + 1` to the even slot
`2(y + k)`, along the path of length `2k - 1`, with the weight `tv k (y mod d)`.

* `inLie_Dmat`, `inLie_Tmat`: both lie in the Lie closure (`inLie_Jmat`).
* `Dmat_mul_self`, `Tmat_mul_self`: both square to zero.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewParityWord Finset

variable {N : ℕ}

/-- The combination `Σ coef(l, c) · Z^l Π_c` over the lengths `1 ≤ l ≤ 2N + 2` and the residues
`c < m`. -/
noncomputable def Gmat (m : ℕ) (coef : ℕ → ℕ → ℚ) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) ℚ :=
  ∑ l ∈ Finset.Icc 1 (nSlots N), ∑ c ∈ Finset.range m, coef l c • Jmat m c l

/-- The entries of `Gmat`: `coef (a - b) (b mod m)` below the diagonal, with `0 < m`. -/
theorem Gmat_apply {m : ℕ} (hm : 0 < m) (coef : ℕ → ℕ → ℚ) (a b : Fin (nSlots N)) :
    Gmat m coef a b = if b.1 < a.1 then coef (a.1 - b.1) (b.1 % m) else 0 := by
  have ha := a.isLt
  unfold Gmat
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Jmat_apply, smul_eq_mul]
  by_cases hba : b.1 < a.1
  · rw [ite_eq_left hba, Finset.sum_eq_single (a.1 - b.1)]
    · rw [Finset.sum_eq_single (b.1 % m)]
      · rw [ite_eq_left ⟨by omega, by rw [Nat.mod_mod]⟩, mul_one]
      · intro c hcm hc
        have hc' : c < m := Finset.mem_range.1 hcm
        have : ¬ (a.1 = b.1 + (a.1 - b.1) ∧ b.1 % m = c % m) := by
          rintro ⟨_, h⟩
          apply hc
          rw [Nat.mod_eq_of_lt hc'] at h
          exact h.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hm)) h
    · intro l _ hl
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hl (by have := h.1; omega)), mul_zero]
    · intro h
      exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h
  · rw [ite_eq_right hba]
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have hl1 := (Finset.mem_Icc.1 hl).1
    rw [ite_eq_right (fun h ↦ hba (by have := h.1; omega)), mul_zero]

theorem InLie.sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (nSlots N)) (Fin (nSlots N)) ℚ) (h : ∀ i ∈ s, InLie d (f i)) :
    InLie d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (InLie d) (fun _ _ hx hy ↦ hx.add hy) InLie.zero h

/-- A combination with no coefficient at a length divisible by `2d` is in the Lie closure. -/
theorem inLie_Gmat {d : ℕ} (hd : 0 < d) (coef : ℕ → ℕ → ℚ)
    (hcoef : ∀ l c, 2 * d ∣ l → coef l c = 0) : InLie (N := N) d (Gmat (2 * d) coef) := by
  refine InLie.sum _ _ fun l hl ↦ InLie.sum _ _ fun c _ ↦ ?_
  by_cases hdv : 2 * d ∣ l
  · rw [hcoef l c hdv, zero_smul]; exact InLie.zero
  · exact (inLie_Jmat hd l (Finset.mem_Icc.1 hl).1 hdv c).smul _

/-! ## The even-to-odd and odd-to-even blocks -/

/-- Even to odd: each even slot of content phase `i` hops one slot to the right with the weight
`dv i`. -/
noncomputable def Dmat (d : ℕ) (dv : ℕ → ℚ) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) ℚ :=
  Gmat (2 * d) fun l c ↦ if l = 1 ∧ c % 2 = 0 then dv (c / 2) else 0

/-- Odd to even: the odd slot `2y + 1` is carried to the even slot `2(y + k)`, along a path of
length `2k - 1`, with the weight `tv k (y mod d)`. -/
noncomputable def Tmat (d : ℕ) (tv : ℕ → ℕ → ℚ) :
    Matrix (Fin (nSlots N)) (Fin (nSlots N)) ℚ :=
  Gmat (2 * d) fun l c ↦ if l % 2 = 1 ∧ c % 2 = 1 then tv ((l + 1) / 2) (c / 2) else 0

theorem mod_mod_two {d : ℕ} (b : ℕ) : b % (2 * d) % 2 = b % 2 :=
  Nat.mod_mod_of_dvd b (dvd_mul_right 2 d)

theorem mod_div_two {d : ℕ} (b : ℕ) : b % (2 * d) / 2 = b / 2 % d :=
  Nat.mod_mul_right_div_self b 2 d

theorem Dmat_apply {d : ℕ} (hd : 0 < d) (dv : ℕ → ℚ) (a b : Fin (nSlots N)) :
    Dmat d dv a b = if a.1 = b.1 + 1 ∧ b.1 % 2 = 0 then dv (b.1 / 2 % d) else 0 := by
  unfold Dmat
  rw [Gmat_apply (by omega)]
  simp only [mod_mod_two, mod_div_two]
  by_cases h : a.1 = b.1 + 1 ∧ b.1 % 2 = 0
  · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left ⟨by omega, h.2⟩]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exfalso; exact h ⟨by omega, h2.2⟩
    · rfl
    · rfl

theorem Tmat_apply {d : ℕ} (hd : 0 < d) (tv : ℕ → ℕ → ℚ) (a b : Fin (nSlots N)) :
    Tmat d tv a b = if b.1 < a.1 ∧ (a.1 - b.1) % 2 = 1 ∧ b.1 % 2 = 1 then
      tv ((a.1 - b.1 + 1) / 2) (b.1 / 2 % d) else 0 := by
  unfold Tmat
  rw [Gmat_apply (by omega)]
  simp only [mod_mod_two, mod_div_two]
  by_cases h : b.1 < a.1 ∧ (a.1 - b.1) % 2 = 1 ∧ b.1 % 2 = 1
  · rw [ite_eq_left h.1, ite_eq_left h, ite_eq_left ⟨h.2.1, h.2.2⟩]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exfalso; exact h ⟨h1, h2.1, h2.2⟩
    · rfl
    · rfl

theorem inLie_Dmat {d : ℕ} (hd : 0 < d) (dv : ℕ → ℚ) : InLie (N := N) d (Dmat d dv) :=
  inLie_Gmat hd _ fun l c hl ↦ by
    rw [ite_eq_right]
    rintro ⟨rfl, -⟩
    have := Nat.le_of_dvd one_pos hl
    omega

theorem inLie_Tmat {d : ℕ} (hd : 0 < d) (tv : ℕ → ℕ → ℚ) : InLie (N := N) d (Tmat d tv) :=
  inLie_Gmat hd _ fun l c hl ↦ by
    rw [ite_eq_right]
    rintro ⟨h1, -⟩
    obtain ⟨k, rfl⟩ := hl
    have : 2 * d * k % 2 = 0 := by rw [mul_assoc, Nat.mul_mod_right]
    omega

theorem Dmat_mul_self {d : ℕ} (hd : 0 < d) (dv : ℕ → ℚ) :
    Dmat (N := N) d dv * Dmat d dv = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans (by simp)
  rw [Dmat_apply hd, Dmat_apply hd]
  split_ifs <;> first | (exfalso; omega) | simp

theorem Tmat_mul_self {d : ℕ} (hd : 0 < d) (tv : ℕ → ℕ → ℚ) :
    Tmat (N := N) d tv * Tmat d tv = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans (by simp)
  rw [Tmat_apply hd, Tmat_apply hd]
  split_ifs <;> first | (exfalso; omega) | simp

end SkewCoframeRigidity.Chronological
