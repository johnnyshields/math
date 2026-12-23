/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsToeplitzGale

/-!
# The last column of an inverse board decides its cut

For sorted flags `ρ` (rows) and `σ` (columns) with a nonsingular board `W = T[ρ, σ]` of the physical
Toeplitz matrix, if the last column of `W⁻¹` vanishes at every output column below `s` and is nonzero
at the output column `s`, then the rows and columns of the board have the same number of flags below
`s`: the board has a strict cut at `s`.  The entries of `W⁻¹` are signed minors of `W` over `det W`,
a minor with the last row and one column deleted is again a Toeplitz minor with sorted flags, and
`physToeplitz_minor_ne_zero_iff` reads its nonvanishing off the flags.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- A strictly increasing flag list is cut by a threshold into an initial segment. -/
theorem exists_cut_index {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f) (s : ℕ) :
    ∃ c ≤ m, ∀ i : Fin m, f i < s ↔ i.val < c := by
  classical
  by_cases h : ∃ i : Fin m, s ≤ f i
  · let P : ℕ → Prop := fun k => ∃ i : Fin m, i.val = k ∧ s ≤ f i
    have hP : ∃ k, P k := by obtain ⟨i, hi⟩ := h; exact ⟨i.val, i, rfl, hi⟩
    refine ⟨Nat.find hP, ?_, fun i => ?_⟩
    · obtain ⟨i, hi, -⟩ := Nat.find_spec hP; omega
    · obtain ⟨i0, hi0, hs0⟩ := Nat.find_spec hP
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        have hle : i0 ≤ i := by
          apply Fin.le_def.mpr; omega
        have := hf.monotone hle
        omega
      · intro hlt
        by_contra hge
        push Not at hge
        have := Nat.find_min hP hlt
        exact this ⟨i, rfl, hge⟩
  · push Not at h
    exact ⟨m, le_rfl, fun i => ⟨fun _ => i.isLt, fun _ => h i⟩⟩

theorem succAbove_val {n : ℕ} (i : Fin (n + 1)) (b : Fin n) :
    ((i.succAbove b : Fin (n + 1)) : ℕ) = if (b : ℕ) < (i : ℕ) then (b : ℕ) else (b : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; rw [Fin.lt_def] at h1; simp at h1; omega
  · exfalso; rw [Fin.lt_def] at h1; simp at h1 ; omega
  · rfl

/-- The entry of the inverse as a signed minor, and its vanishing. -/
theorem inv_ne_zero_iff {n : ℕ} (ρ σ : Fin (n + 1) → ℕ) (hρ : StrictMono ρ) (hσ : StrictMono σ)
    (hdet : (physToeplitz.submatrix ρ σ).det ≠ 0) (i j : Fin (n + 1)) :
    (physToeplitz.submatrix ρ σ)⁻¹ i j ≠ 0 ↔ ∀ b : Fin n, σ (i.succAbove b) ≤ ρ (j.succAbove b) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsub : (physToeplitz.submatrix ρ σ).submatrix j.succAbove i.succAbove =
      physToeplitz.submatrix (ρ ∘ j.succAbove) (σ ∘ i.succAbove) := rfl
  rw [hsub]
  have hρ' : StrictMono (ρ ∘ j.succAbove) := hρ.comp (Fin.strictMono_succAbove j)
  have hσ' : StrictMono (σ ∘ i.succAbove) := hσ.comp (Fin.strictMono_succAbove i)
  have key := physToeplitz_minor_ne_zero_iff hρ' hσ'
  constructor
  · intro h
    apply key.mp
    intro h0
    apply h
    rw [h0]; ring
  · intro h h0
    have hk := key.mpr h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact (inv_ne_zero hdet) h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h2
      · exact hk h2

/-- **The last column of the inverse decides the cut.** -/
theorem sorted_last_column_cut {n : ℕ} (ρ σ : Fin (n + 1) → ℕ) (hρ : StrictMono ρ)
    (hσ : StrictMono σ) (hdet : (physToeplitz.submatrix ρ σ).det ≠ 0) (s : ℕ)
    (hzero : ∀ i, σ i < s → (physToeplitz.submatrix ρ σ)⁻¹ i (Fin.last n) = 0)
    (i0 : Fin (n + 1)) (hi0 : σ i0 = s)
    (hne : (physToeplitz.submatrix ρ σ)⁻¹ i0 (Fin.last n) ≠ 0) :
    ∃ c, (∀ i, σ i < s ↔ i.val < c) ∧ (∀ i, ρ i < s ↔ i.val < c) := by
  have hdom : ∀ b, σ b ≤ ρ b := (physToeplitz_minor_ne_zero_iff hρ hσ).mp hdet
  obtain ⟨c, hcle, hc⟩ := exists_cut_index σ hσ s
  obtain ⟨c', hc'le, hc'⟩ := exists_cut_index ρ hρ s
  refine ⟨c, hc, ?_⟩
  have hle : c' ≤ c := by
    by_contra hlt0
    have hlt : c < c' := not_le.mp hlt0
    have hi : c < n + 1 := by omega
    have h1 := (hc' ⟨c, hi⟩).mpr hlt
    have h2 := (hc ⟨c, hi⟩).mp (lt_of_le_of_lt (hdom ⟨c, hi⟩) h1)
    exact absurd h2 (lt_irrefl c)
  have hge : c ≤ c' := by
    by_contra hlt0
    have hlt : c' < c := not_le.mp hlt0
    have hci0 : c ≤ i0.val := by
      by_contra h
      have h' : i0.val < c := not_le.mp h
      have := (hc i0).mpr h'
      omega
    have hcn : c < n + 1 := by omega
    have hi0c : i0 = ⟨c, hcn⟩ := by
      apply Fin.ext
      by_contra hne'
      have hlt' : c < i0.val := lt_of_le_of_ne hci0 (fun e => hne' e.symm)
      have h1 := hσ (show (⟨c, hcn⟩ : Fin (n + 1)) < i0 from hlt')
      have h2 : ¬ σ ⟨c, hcn⟩ < s := fun h => by
        have := (hc ⟨c, hcn⟩).mp h
        exact absurd this (lt_irrefl c)
      omega
    have hpos : 0 < c := by omega
    have hc1 : c - 1 < n + 1 := by omega
    set i1 : Fin (n + 1) := ⟨c - 1, hc1⟩ with hi1
    have hσ1 : σ i1 < s := (hc i1).mpr (by simp [hi1]; omega)
    have hz := hzero i1 hσ1
    rw [← not_ne_iff, inv_ne_zero_iff ρ σ hρ hσ hdet] at hz
    apply hz
    have hall := (inv_ne_zero_iff ρ σ hρ hσ hdet i0 (Fin.last n)).mp hne
    intro b
    have hb := hall b
    rw [Fin.succAbove_last] at hb ⊢
    have e1 := succAbove_val i1 b
    have e2 := succAbove_val (⟨c, hcn⟩ : Fin (n + 1)) b
    simp only [hi1] at e1
    rw [hi0c] at hb
    by_cases hb1 : (b : ℕ) < c - 1
    · have : i1.succAbove b = (⟨c, hcn⟩ : Fin (n + 1)).succAbove b := by
        apply Fin.ext
        rw [e1, e2, if_pos hb1, if_pos (by show (b : ℕ) < c; omega)]
      rw [this]; exact hb
    · by_cases hb2 : (b : ℕ) = c - 1
      · have hv : i1.succAbove b = (⟨c, hcn⟩ : Fin (n + 1)) := by
          apply Fin.ext
          rw [e1, if_neg hb1]
          show (b : ℕ) + 1 = c
          omega
        rw [hv]
        have hσs : σ (⟨c, hcn⟩ : Fin (n + 1)) = s := by rw [← hi0c]; exact hi0
        have hρs : ¬ ρ ⟨c - 1, hc1⟩ < s := fun hh => by
          have := (hc' ⟨c - 1, hc1⟩).mp hh
          simp only at this
          omega
        have hcs : (Fin.castSucc b : Fin (n + 1)) = ⟨c - 1, hc1⟩ := Fin.ext (by simpa using hb2)
        rw [hcs, hσs]
        omega
      · have : i1.succAbove b = (⟨c, hcn⟩ : Fin (n + 1)).succAbove b := by
          apply Fin.ext
          rw [e1, e2, if_neg hb1, if_neg (by show ¬ (b : ℕ) < c; omega)]
        rw [this]; exact hb
  have hcc : c = c' := le_antisymm hge hle
  subst hcc
  exact hc'

/-- **A nonzero corner excludes every later cut.**  If the entry of the inverse at the output
column `s` is nonzero in the last column, no threshold `c > s` cuts both sorted flag lists after
the same number `k ≤ n` of flags. -/
theorem sorted_no_inner_cut {n : ℕ} (ρ σ : Fin (n + 1) → ℕ) (hρ : StrictMono ρ)
    (hσ : StrictMono σ) (hdet : (physToeplitz.submatrix ρ σ).det ≠ 0)
    (i0 : Fin (n + 1)) (s : ℕ) (hi0 : σ i0 = s)
    (hne : (physToeplitz.submatrix ρ σ)⁻¹ i0 (Fin.last n) ≠ 0)
    (c : ℕ) (hsc : s < c) (k : ℕ) (hk : k ≤ n)
    (hσc : ∀ i, σ i < c ↔ i.val < k) (hρc : ∀ i, ρ i < c ↔ i.val < k) : False := by
  have hall := (inv_ne_zero_iff ρ σ hρ hσ hdet i0 (Fin.last n)).mp hne
  have hi0k : i0.val < k := (hσc i0).mp (by omega)
  have hb := hall ⟨k - 1, by omega⟩
  have e1 : (i0.succAbove (⟨k - 1, by omega⟩ : Fin n) : Fin (n + 1)) = ⟨k, by omega⟩ := by
    apply Fin.ext
    rw [succAbove_val]
    simp only
    rw [if_neg (by omega)]
    omega
  have e2 : ((Fin.last n).succAbove (⟨k - 1, by omega⟩ : Fin n) : Fin (n + 1)) =
      ⟨k - 1, by omega⟩ := by
    rw [Fin.succAbove_last]
    rfl
  rw [e1, e2] at hb
  have a1 := hσc ⟨k, by omega⟩
  have a2 := hρc ⟨k - 1, by omega⟩
  simp only at a1 a2
  have := a2.mpr (by omega)
  have := a1.not.mpr (by omega)
  omega

end SkewRestorationBash
