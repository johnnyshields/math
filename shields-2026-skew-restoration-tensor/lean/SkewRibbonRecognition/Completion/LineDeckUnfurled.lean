-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckUnfurled.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckUnfurled.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckUnfurled.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckGeneric
import SkewRibbonRecognition.Comparison.LandingGradientJ
import SkewRibbonRecognition.Completion.LineDeckK

/-!
# The unfurled prefix against the signed prefix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: "Applying the signed operator
to `ΔA` instead of `A_V` would give `2 C_{a,D}`".  The cutoff current `J_a` of the cutoff
equation weights the difference array by the signed prefix `[k < a] - [j > M - a]`, while one
coarse orientation of the numerator wave and `ph:all-J` weight it by the unfurled prefix
`-[k ≥ a]`.  The two differ by the full diagonal sums and the reflected prefix.

* `unfJ`: the unfurled current `-∑_{k ≥ a} ΔA(j,k) R_{j-k+a-1}` (positive letters).
* `fullJ`: the full diagonal current `∑_{j,k} ΔA(j,k) R_{j-k+a-1}`.
* `revJ`: the reflected current `∑_{j > M-a} ΔA(j,k) R_{j-k+a-1}`.
* `jacobiForm_eq_unf`: the signed current is `fullJ + unfJ - revJ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

section

variable {K : Type*} [CommRing K]

/-- The full diagonal current `∑_{j,k} a(j,k) R_{j-k+b-1}`. -/
def fullJ (a : ℕ → ℕ → K) (R : ℤ → K) (M b : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M, a j k * R ((j : ℤ) - k + b - 1)

/-- The unfurled current `-∑_{k ≥ b} a(j,k) R_{j-k+b-1}`. -/
def unfJ (a : ℕ → ℕ → K) (R : ℤ → K) (M b : ℕ) : K :=
  -∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    (if b ≤ k then a j k * R ((j : ℤ) - k + b - 1) else 0)

/-- The reflected current `∑_{j > M-b} a(j,k) R_{j-k+b-1}`. -/
def revJ (a : ℕ → ℕ → K) (R : ℤ → K) (M b : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    (if (M : ℤ) - b < j then a j k * R ((j : ℤ) - k + b - 1) else 0)

/-- **The signed current is the full diagonal current, the unfurled current and minus the
reflected current.** -/
theorem jacobiForm_eq_unf (a : ℕ → ℕ → K) (R : ℤ → K) (M b : ℕ) :
    jacobiForm a R M b = fullJ a R M b + unfJ a R M b - revJ a R M b := by
  unfold jacobiForm fullJ unfJ revJ
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : k < b <;> by_cases h2 : (M : ℤ) - b < j
  · simp [h1, h2, show ¬ b ≤ k by omega]
  · simp [h1, h2, show ¬ b ≤ k by omega]
  · simp [h1, h2, show b ≤ k by omega]
  · simp [h1, h2, show b ≤ k by omega]

/-- The full diagonal current is the sum over diagonals of the windowed diagonal sums. -/
theorem fullJ_eq_diag (a : ℕ → ℕ → K) (R : ℤ → K) (M b : ℕ) :
    fullJ a R M b = ∑ q ∈ Finset.Icc (-(M : ℤ)) M,
      (∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M, (if (j : ℤ) - k = q then a j k else 0)) *
        R (q + b - 1) := by
  unfold fullJ
  simp only [Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_range.mp hk
  rw [Finset.sum_eq_single ((j : ℤ) - k)]
  · simp
  · intro q _ hq
    rw [if_neg (Ne.symm hq)]; simp
  · intro h; exfalso; apply h
    rw [Finset.mem_Icc]; omega

end

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition.LineTail

open SkewRibbonRecognition.Comparison SkewGluing Endpoints

/-- **Under `LandingAllKZero` every windowed diagonal sum of the difference array vanishes**
(the positive labels and the label zero follow from the common function and span). -/
theorem window_diag_zero (L : LandingData) (s : ℕ) (h : LandingAllKZero L s) (q : ℤ) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      (if (j : ℤ) - k = q then landingArray L s j k else 0) = 0 := by
  rcases lt_or_ge q 0 with hq | hq
  · exact h q hq
  obtain ⟨⟨n, P⟩, hP⟩ : ∃ X, cellProfile L.V = X := ⟨_, rfl⟩
  obtain ⟨⟨n', P'⟩, hP'⟩ : ∃ X, cellProfile L.V' = X := ⟨_, rfl⟩
  have h1 := (cellProfile_spec L.connV).1
  have h2 := (cellProfile_spec L.connV').1
  rw [hP] at h1; rw [hP'] at h2
  have hrows := numRows_eq_of_cellSchur_eq L.connV L.connV' L.schur_eq
  have hnn : n' = n := by
    change n + 1 = numRows L.V at h1; change n' + 1 = numRows L.V' at h2; omega
  subst hnn
  have hsP : P.schur = P'.schur := by
    have := L.schur_eq
    rw [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV', hP, hP']
      at this
    exact this
  have hspan : P.xi 0 = P'.xi 0 := by
    have e1 := span_eq_xi_zero L.connV
    have e2 := span_eq_xi_zero L.connV'
    rw [hP] at e1; rw [hP'] at e2
    have := L.span_eq
    change (span L.V : ℤ) = P.xi 0 at e1
    change (span L.V' : ℤ) = P'.xi 0 at e2
    rw [← e1, ← e2, this]
  rw [window_landingArray' L s hP hP' q, sub_eq_zero, landingEv_groupC, landingEv_groupC]
  congr 2
  rcases eq_or_lt_of_le hq with rfl | hpos
  · exact deckC_zero_eq hsP hspan
  · have he : (jtOf P.xi P.zeta).det = (jtOf P'.xi P'.zeta).det := hsP
    obtain ⟨q', rfl⟩ : ∃ q' : ℕ+, q = (q' : ℤ) := ⟨⟨q.toNat, by omega⟩, by simp; omega⟩
    change deck P.xi P.zeta q' = deck P'.xi P'.zeta q'
    rw [deck_pos, deck_pos, he]

/-- **Under `LandingAllKZero` the signed current is the unfurled current minus the reflected
current.** -/
theorem jacobiForm_landing_of_allKZero (L : LandingData) (s : ℕ) (h : LandingAllKZero L s)
    (b : ℕ) (R : ℤ → CoordField (LandingCoords L)) :
    jacobiForm (landingArray L s) R L.M b =
      unfJ (landingArray L s) R L.M b - revJ (landingArray L s) R L.M b := by
  rw [jacobiForm_eq_unf, fullJ_eq_diag]
  rw [Finset.sum_eq_zero fun q _ => by rw [window_diag_zero L s h q, zero_mul], zero_add]

end SkewRibbonRecognition.LineTail
