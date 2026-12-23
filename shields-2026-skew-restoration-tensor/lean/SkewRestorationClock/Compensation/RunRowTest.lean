/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/RunRowTest.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.RunKernel

/-!
# A deviation with vanishing last column and a row test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:last-column`): "The first nonzero output row `r` of `X` has a nonzero
entry at a column at least `r`. ... If `X e_w = 0`, choose `y ∈ im X` of order `r`.  The kernel of
`X M_y` has second degree at least `r + 1` and hence first degree at least `r + 1`.  Since
`y R = z^r R`, this contradicts the preceding row test."

`FirstRowReach X` is the row test (a statement about the board, not about the algebra): the first
nonzero output row `r` of `X` has a nonzero entry at a column `c ≥ r`.  Given the kernel identity
of `run_kernel_eq` and `X e_w = 0`, `X` maps `z^r R` into `z^{r+1} R` (`run_low_zero`), which
contradicts `FirstRowReach` (`no_run_of_last_col_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- **The row test.**  The first nonzero output row `r` of `X` has a nonzero entry at a column
`c ≥ r`. -/
def FirstRowReach (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Prop :=
  ∀ r : Fin (w + 1), (∀ r' : Fin (w + 1), r' < r → ∀ c, X r' c = 0) → (∃ c, X r c ≠ 0) →
    ∃ c, r ≤ c ∧ X r c ≠ 0

/-- A nonzero matrix has a first nonzero output row. -/
theorem exists_first_nonzero_row (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hX : X ≠ 0) :
    ∃ r : Fin (w + 1), (∀ r' : Fin (w + 1), r' < r → ∀ c, X r' c = 0) ∧ ∃ c, X r c ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hX
  have key : ∀ r : Fin (w + 1), ∀ c, X r c = 0 := fun r =>
    (wellFounded_lt (α := Fin (w + 1))).induction (C := fun r => ∀ c, X r c = 0) r
      (fun r ih => hcon r (fun r' hr' => ih r' hr'))
  ext r c
  exact key r c

/-- The first nonzero coordinate of a nonzero vector. -/
theorem exists_first_nonzero (y : Fin (w + 1) → K) (hy : y ≠ 0) :
    ∃ k : Fin (w + 1), y k ≠ 0 ∧ ∀ j : Fin (w + 1), j < k → y j = 0 := by
  by_contra hcon
  push_neg at hcon
  apply hy
  have key : ∀ k : Fin (w + 1), y k = 0 := fun k =>
    (wellFounded_lt (α := Fin (w + 1))).induction (C := fun k => y k = 0) k
      (fun k ih => by
        by_contra hne
        obtain ⟨j, hj, hjne⟩ := hcon k hne
        exact hjne (ih j hj))
  funext k
  exact key k

/-- The entries of `M_y`. -/
theorem mulMat_ofVec_entry (y : Fin (w + 1) → K) (i j : Fin (w + 1)) :
    mulMat w (ofVec w y) i j = if h : (j : ℕ) ≤ i then y ⟨(i : ℕ) - j, by omega⟩ else 0 := by
  rw [mulMat_apply]
  by_cases h : (j : ℕ) ≤ i
  · rw [if_pos h, dif_pos h, coeff_ofVec_of_lt _ (by omega)]
  · rw [if_neg h, dif_neg h]

/-- `M_y z^{w-l} = 0` for `y` of order greater than `l`. -/
theorem mulMat_ofVec_single_lt {y : Fin (w + 1) → K} {r : ℕ}
    (hy : ∀ j : Fin (w + 1), (j : ℕ) < r → y j = 0) {l : ℕ} (hl : l < r) :
    mulMat w (ofVec w y) *ᵥ Pi.single (⟨w - l, by omega⟩ : Fin (w + 1)) 1 = 0 := by
  funext i
  rw [mulVec_single_apply, mulMat_ofVec_entry]
  dsimp only
  by_cases hc : w - l ≤ (i : ℕ)
  · rw [dif_pos hc]
    exact hy _ (by show (i : ℕ) - (w - l) < r; omega)
  · rw [dif_neg hc]; rfl

/-- `M_y z^{w-r} = y_r z^w` for `y` of order at least `r`. -/
theorem mulMat_ofVec_single_eq {y : Fin (w + 1) → K} {r : ℕ} (hr : r ≤ w)
    (hy : ∀ j : Fin (w + 1), (j : ℕ) < r → y j = 0) :
    mulMat w (ofVec w y) *ᵥ Pi.single (⟨w - r, by omega⟩ : Fin (w + 1)) 1 =
      y ⟨r, by omega⟩ • lastVec w := by
  funext i
  rw [mulVec_single_apply, mulMat_ofVec_entry, Pi.smul_apply, lastVec, smul_eq_mul]
  dsimp only
  have hi : (i : ℕ) ≤ w := Nat.lt_succ_iff.mp i.2
  by_cases hiw : (i : ℕ) = w
  · have hc : w - r ≤ (i : ℕ) := by omega
    rw [dif_pos hc]
    have hidx : (⟨(i : ℕ) - (w - r), by omega⟩ : Fin (w + 1)) = ⟨r, by omega⟩ :=
      Fin.ext (by show (i : ℕ) - (w - r) = r; omega)
    have hik : i = Fin.last w := Fin.ext hiw
    have hs : (Pi.single (Fin.last w) (1 : K) : Fin (w + 1) → K) i = 1 := by
      rw [hik, Pi.single_eq_same]
    rw [hidx, hs, mul_one]
  · have hne : i ≠ Fin.last w := fun e => hiw (by simpa using congrArg Fin.val e)
    rw [Pi.single_eq_of_ne hne, mul_zero]
    by_cases hc : w - r ≤ (i : ℕ)
    · rw [dif_pos hc]
      exact hy _ (by show (i : ℕ) - (w - r) < r; omega)
    · rw [dif_neg hc]

/-- **`X` maps `z^r R` into `z^{r+1} R`.**  Let `y` have order at least `r`, let `X` satisfy
the kernel identity for `y`, and let `X e_w = 0`.  Then the output of `X` on every vector in the
image of `M_y` vanishes in the coordinates `0, …, r`. -/
theorem run_low_zero [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (y : Fin (w + 1) → K)
    (r : ℕ) (hr : r ≤ w) (hy : ∀ j : Fin (w + 1), (j : ℕ) < r → y j = 0)
    (hker : ∀ v : Fin (w + 1) → K,
      S.D *ᵥ (mulMat w (ofVec w y) *ᵥ v) - mulMat w (ofVec w y) *ᵥ (S.D *ᵥ v) =
        -((2 : K) • (Q *ᵥ (mulMat w (ofVec w y) *ᵥ v))))
    (hlast : Q *ᵥ lastVec w = 0) (x : Fin (w + 1) → K) (j : Fin (w + 1)) (hj : (j : ℕ) ≤ r) :
    (Q *ᵥ (mulMat w (ofVec w y) *ᵥ x)) j = 0 := by
  have hsymm := run_bilG_symm hW S Q y hker
  have hZ : ∀ a : Fin (w + 1) → K,
      (Q * mulMat w (ofVec w y)) *ᵥ a = Q *ᵥ (mulMat w (ofVec w y) *ᵥ a) := fun a =>
    (Matrix.mulVec_mulVec a Q _).symm
  have h := low_coords_zero (W := W) hW (Q * mulMat w (ofVec w y))
    (fun a b => by rw [hZ, hZ]; exact hsymm a b) r hr
    (fun l hl => by
      rw [hZ]
      rcases hl.lt_or_eq with h | h
      · rw [mulMat_ofVec_single_lt hy h, Matrix.mulVec_zero]
      · subst h
        rw [mulMat_ofVec_single_eq hr hy, Matrix.mulVec_smul, hlast, smul_zero]) x j.1 j rfl hj
  rwa [hZ] at h

/-- **A run whose last column vanishes cannot satisfy the row test.**  If `X ≠ 0` satisfies the
kernel identity for every `y ∈ im X` and `X e_w = 0`, the first nonzero output row `r` of `X` has
no entry at a column `c ≥ r`, contradicting `FirstRowReach X`. -/
theorem no_run_of_last_col_zero [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hker : ∀ x₀ v : Fin (w + 1) → K,
      S.D *ᵥ (mulMat w (ofVec w (Q *ᵥ x₀)) *ᵥ v) - mulMat w (ofVec w (Q *ᵥ x₀)) *ᵥ (S.D *ᵥ v) =
        -((2 : K) • (Q *ᵥ (mulMat w (ofVec w (Q *ᵥ x₀)) *ᵥ v))))
    (hne : Q ≠ 0) (hreach : FirstRowReach Q) (hlast : Q *ᵥ lastVec w = 0) : False := by
  obtain ⟨r, hr0, c₀, hc₀⟩ := exists_first_nonzero_row Q hne
  obtain ⟨c, hrc, hXrc⟩ := hreach r hr0 ⟨c₀, hc₀⟩
  obtain ⟨y, hydef⟩ : ∃ y : Fin (w + 1) → K, y = Q *ᵥ Pi.single c₀ 1 := ⟨_, rfl⟩
  have hy : ∀ j : Fin (w + 1), (j : ℕ) < (r : ℕ) → y j = 0 := by
    intro j hj
    rw [hydef, mulVec_single_apply]
    exact hr0 j hj c₀
  have hyr : y r ≠ 0 := by
    rw [hydef, mulVec_single_apply]; exact hc₀
  have hrw : (r : ℕ) ≤ w := Nat.lt_succ_iff.mp r.2
  have hker' : ∀ v : Fin (w + 1) → K,
      S.D *ᵥ (mulMat w (ofVec w y) *ᵥ v) - mulMat w (ofVec w y) *ᵥ (S.D *ᵥ v) =
        -((2 : K) • (Q *ᵥ (mulMat w (ofVec w y) *ᵥ v))) := by
    intro v
    rw [hydef]
    exact hker (Pi.single c₀ 1) v
  -- `ofVec y = z^r v` with `v` a unit
  obtain ⟨v, hv⟩ : ∃ v : K⟦X⟧, v = PowerSeries.mk (fun n => coeff (n + (r : ℕ)) (ofVec w y)) :=
    ⟨_, rfl⟩
  have hYv : ofVec w y = (X : K⟦X⟧) ^ (r : ℕ) * v := by
    ext n
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hn : (r : ℕ) ≤ n
    · rw [if_pos hn, hv, coeff_mk, Nat.sub_add_cancel hn]
    · rw [if_neg hn]
      by_cases hnw : n < w + 1
      · rw [coeff_ofVec_of_lt _ hnw]
        exact hy _ (by show n < (r : ℕ); omega)
      · exact coeff_ofVec_of_not_lt _ hnw
  have hv0 : constantCoeff v ≠ 0 := by
    have h1 : constantCoeff v = coeff (r : ℕ) (ofVec w y) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hv, coeff_mk, zero_add]
    rw [h1, coeff_ofVec_fin]
    exact hyr
  have hvv : v * v⁻¹ = 1 := PowerSeries.mul_inv_cancel v hv0
  have hrc' : (r : ℕ) ≤ (c : ℕ) := Fin.le_def.mp hrc
  have hprod : ofVec w y * ((X : K⟦X⟧) ^ ((c : ℕ) - r) * v⁻¹) = (X : K⟦X⟧) ^ (c : ℕ) := by
    rw [hYv]
    calc (X : K⟦X⟧) ^ (r : ℕ) * v * ((X : K⟦X⟧) ^ ((c : ℕ) - r) * v⁻¹)
        = (X : K⟦X⟧) ^ (r : ℕ) * (X : K⟦X⟧) ^ ((c : ℕ) - r) * (v * v⁻¹) := by ring
      _ = (X : K⟦X⟧) ^ (c : ℕ) := by
        rw [hvv, mul_one, ← pow_add, Nat.add_sub_cancel' hrc']
  have hmul : mulMat w (ofVec w y) *ᵥ coeffVec w ((X : K⟦X⟧) ^ ((c : ℕ) - r) * v⁻¹) =
      Pi.single c 1 := by
    have h1 := mulMat_mulVec (m := w) (ofVec w y) ((X : K⟦X⟧) ^ ((c : ℕ) - r) * v⁻¹)
    rw [hprod] at h1
    rw [h1]
    funext i
    simp [coeffVec, coeff_X_pow, Pi.single_apply, Fin.ext_iff]
  have h0 := run_low_zero hW S Q y (r : ℕ) hrw hy hker' hlast
    (coeffVec w ((X : K⟦X⟧) ^ ((c : ℕ) - r) * v⁻¹)) r le_rfl
  rw [hmul, mulVec_single_apply] at h0
  exact hXrc h0

end SkewRestorationClock.Compensation
