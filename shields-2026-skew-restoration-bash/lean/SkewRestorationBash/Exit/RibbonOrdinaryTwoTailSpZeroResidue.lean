/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LiveCapAssembly

/-!
# The residues of two proportional rank-one gaps agree

In each reading of the source, the live band is regular at the root of the zero board and the
zero band is occupied there, with full corner \(-1\).  The live-minus-zero gap of each reading is
a multiple of one common matrix.  The residue of the zero band is minus the residue of the gap, and
two matrices proportional to one matrix with the same corner residue have the same residue.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

section ZeroResidue

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)

/-- The negative of a cleared matrix is cleared with the negative residue.  Its only consumer is
`tts_zero_residues_agree`. -/
theorem tts_cleared_neg (e : L[X] →+* K) (α : L) {Q : Matrix Seat Seat K} {V : Matrix Seat Seat L}
    (h : HasClearedLiveMatrix e α Q V) : HasClearedLiveMatrix e α (-Q) (-V) := by
  obtain ⟨N, d, hd, he, hρ⟩ := h
  refine ⟨-N, d, hd, ?_, ?_⟩
  · ext i j
    have := congrArg (fun M : Matrix Seat Seat K => M i j) he
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at this ⊢
    simp only [map_neg, this, mul_neg]
  · ext i j
    have := congrArg (fun M : Matrix Seat Seat L => M i j) hρ
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at this ⊢
    simp only [Matrix.neg_apply, map_neg, this, mul_neg]

/-- **Equal residues from proportionality.**  Its only consumer is `tts_zero_residues_agree`.  If
two cleared matrices `Q₁`, `Q₂` satisfy the
cross-multiplied rank-one identity `Q₁ i j * Q₂ a b = Q₂ i j * Q₁ a b` and their residues agree at
the corner `(a, b)` with a nonzero value, then their residues are equal. -/
theorem tts_cleared_residue_of_proportional (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    {Q₁ Q₂ : Matrix Seat Seat K} {R₁ R₂ : Matrix Seat Seat L}
    (h₁ : HasClearedLiveMatrix e α Q₁ R₁) (h₂ : HasClearedLiveMatrix e α Q₂ R₂) (a b : Seat)
    (hcross : ∀ i j, Q₁ i j * Q₂ a b = Q₂ i j * Q₁ a b)
    (hcorner : R₁ a b = R₂ a b) (hne : R₁ a b ≠ 0) : R₁ = R₂ := by
  obtain ⟨N₁, d₁, hd₁, he₁, hρ₁⟩ := h₁
  obtain ⟨N₂, d₂, hd₂, he₂, hρ₂⟩ := h₂
  have ev₁ (i j : Seat) : e (N₁ i j) = e d₁ * (e (X - C α) * Q₁ i j) :=
    congrArg (fun M : Matrix Seat Seat K => M i j) he₁
  have ev₂ (i j : Seat) : e (N₂ i j) = e d₂ * (e (X - C α) * Q₂ i j) :=
    congrArg (fun M : Matrix Seat Seat K => M i j) he₂
  have er₁ (i j : Seat) : (N₁ i j).eval α = d₁.eval α * R₁ i j := by
    have := congrArg (fun M : Matrix Seat Seat L => M i j) hρ₁
    simpa [Matrix.map_apply] using this
  have er₂ (i j : Seat) : (N₂ i j).eval α = d₂.eval α * R₂ i j := by
    have := congrArg (fun M : Matrix Seat Seat L => M i j) hρ₂
    simpa [Matrix.map_apply] using this
  ext i j
  have hp : N₁ i j * N₂ a b = N₂ i j * N₁ a b := by
    apply he
    rw [map_mul, map_mul, ev₁, ev₂, ev₂, ev₁]
    linear_combination (e d₁ * e d₂ * (e (X - C α)) ^ 2) * hcross i j
  have hq := congrArg (Polynomial.eval α) hp
  rw [eval_mul, eval_mul, er₁, er₂, er₂, er₁] at hq
  have hd : d₁.eval α * d₂.eval α ≠ 0 := mul_ne_zero hd₁ hd₂
  have hk : (d₁.eval α * d₂.eval α * R₁ a b) * (R₁ i j - R₂ i j) = 0 := by
    rw [← hcorner] at hq
    linear_combination hq
  rcases mul_eq_zero.mp hk with h | h
  · exact absurd h (mul_ne_zero hd hne)
  · exact sub_eq_zero.mp h

/-- **The zero residues agree.**  No declaration consumes it: the double-zero step is closed by the
doubled-residue recognition without comparing the residues of the zero bands, and this is kept as the
general residue statement.  Let `PF σ` be regular at the root and `PZ σ` occupied there with
corner residue `-1`, in two readings whose live-minus-zero gaps are multiples of one matrix `T`
(images under an injective ring map `ι`).  Then the two residues of the zero bands are equal. -/
theorem tts_zero_residues_agree {M : Type*} [Field M] (e : L[X] →+* K) (he : Function.Injective e)
    (ι₀ : K →+* M) (hι : Function.Injective ι₀) (α : L)
    {PF₁ PZ₁ PF₂ PZ₂ : Matrix Seat Seat K} {VZ₁ VZ₂ : Matrix Seat Seat L}
    (hF₁ : HasClearedLiveMatrix e α PF₁ 0) (hZ₁ : HasClearedLiveMatrix e α PZ₁ VZ₁)
    (hF₂ : HasClearedLiveMatrix e α PF₂ 0) (hZ₂ : HasClearedLiveMatrix e α PZ₂ VZ₂)
    (a b : Seat) (hc₁ : VZ₁ a b = -1) (hc₂ : VZ₂ a b = -1)
    (T : Matrix Seat Seat M) (c₁ c₂ : M)
    (hg₁ : (PF₁ - PZ₁).map ι₀ = c₁ • T) (hg₂ : (PF₂ - PZ₂).map ι₀ = c₂ • T) :
    VZ₁ = VZ₂ := by
  have h1 : HasClearedLiveMatrix e α (PF₁ - PZ₁) (0 - VZ₁) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have := cleared_live_matrix_add e α hF₁ (tts_cleared_neg e α hZ₁)
    simpa using this
  have h2 : HasClearedLiveMatrix e α (PF₂ - PZ₂) (0 - VZ₂) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have := cleared_live_matrix_add e α hF₂ (tts_cleared_neg e α hZ₂)
    simpa using this
  have hcross : ∀ i j, (PF₁ - PZ₁) i j * (PF₂ - PZ₂) a b =
      (PF₂ - PZ₂) i j * (PF₁ - PZ₁) a b := by
    intro i j
    apply hι
    have e1 := congrArg (fun A : Matrix Seat Seat M => A i j) hg₁
    have e2 := congrArg (fun A : Matrix Seat Seat M => A a b) hg₂
    have e3 := congrArg (fun A : Matrix Seat Seat M => A i j) hg₂
    have e4 := congrArg (fun A : Matrix Seat Seat M => A a b) hg₁
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 e3 e4
    rw [map_mul, map_mul, e1, e2, e3, e4]
    ring
  have := tts_cleared_residue_of_proportional e he α h1 h2 a b hcross
    (by simp [hc₁, hc₂]) (by simp [hc₁])
  simpa using this

end ZeroResidue

end SkewRestorationBash
