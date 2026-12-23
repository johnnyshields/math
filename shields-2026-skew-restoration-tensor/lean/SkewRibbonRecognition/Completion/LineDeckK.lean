-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckK.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckK.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckK.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckHalf

/-!
# The cutoff sums `K_a`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: "For `D + a ≤ 1` the prefix
equals `K_{1-D}`, where `K_a = -∑_{j-q=1-a} ΔA(j,q)`.  Here `K_1 = 0` by the one coherent-unit
derivative of the entire equal-rank identity."

* `landingK L s a`: the cutoff sum `K_a` of the difference array of a landing.
* `landingK_one`: `K_1 = 0`, from the Euler identity at the label zero of the grouped deck.
* `landingAllKZero_iff`: `LandingAllKZero` is the vanishing of `K_a` for `2 ≤ a`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Endpoints Comparison

namespace LineTail

/-- The label-zero deck is determined by the function, the span and the positive labels. -/
theorem label_le_top' {n : ℕ} (P : Profile n) (i j : Fin (n + 1)) :
    P.xi i - P.zeta j ≤ ((P.xi 0).toNat : ℤ) := by
  have h1 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have h2 := P.zeta_nonneg j
  have h3 := P.xi_pos 0
  omega

theorem deckC_zero_eq {n : ℕ} {P P' : Profile n} (hs : P.schur = P'.schur)
    (hM : P.xi 0 = P'.xi 0) : deckC P 0 = deckC P' 0 := by
  have he : (jtOf P.xi P.zeta).det = (jtOf P'.xi P'.zeta).det := hs
  have hposC : ∀ q : ℕ+, deckC P q = deckC P' q := fun q => by
    change deck P.xi P.zeta q = deck P'.xi P'.zeta q
    rw [deck_pos, deck_pos, he]
  have sumC : ∑ l ∈ Finset.Icc 1 (P.xi 0).toNat, hh (l : ℤ) * deck P.xi P.zeta l =
      ∑ l ∈ Finset.Icc 1 (P'.xi 0).toNat, hh (l : ℤ) * deck P'.xi P'.zeta l := by
    rw [show (P.xi 0).toNat = (P'.xi 0).toNat by rw [hM]]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl1 := (Finset.mem_Icc.1 hl).1
    exact congrArg _ (hposC ⟨l, hl1⟩)
  change deck P.xi P.zeta 0 = deck P'.xi P'.zeta 0
  rw [deck_zero _ _ (fun i j => label_le_top' P i j),
    deck_zero _ _ (fun i j => label_le_top' P' i j), he, sumC]

end LineTail

namespace LineTail

/-- **The cutoff sum `K_a = -∑_{j-k=1-a} ΔA(j,k)`** of the difference array of a landing. -/
noncomputable def landingK (L : LandingData) (s a : ℕ) : CoordField (LandingCoords L) :=
  -∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
    (if (j : ℤ) - k = 1 - (a : ℤ) then landingArray L s j k else 0)

theorem landingK_eq_zero_iff (L : LandingData) (s a : ℕ) :
    landingK L s a = 0 ↔ ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      (if (j : ℤ) - k = 1 - (a : ℤ) then landingArray L s j k else 0) = 0 := by
  unfold landingK; rw [neg_eq_zero]

/-- The windowed difference sum for general profiles (any number of rows). -/
theorem window_landingArray' (L : LandingData) (s : ℕ) {n : ℕ} {P P' : Profile n}
    (hP : cellProfile L.V = ⟨n, P⟩) (hP' : cellProfile L.V' = ⟨n, P'⟩) (q : ℤ) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      (if (j : ℤ) - k = q then landingArray L s j k else 0) =
    evalOne (landingEv L s) (groupC P q) - evalOne (landingEv L s) (groupC P' q) := by
  have h1 := span_eq_xi_zero L.connV
  have h2 := span_eq_xi_zero L.connV'
  rw [hP] at h1; rw [hP'] at h2
  have hM : P.xi 0 = L.M := by
    change (span L.V : ℤ) = P.xi 0 at h1; exact h1.symm
  have hM' : P'.xi 0 = L.M := by
    change (span L.V' : ℤ) = P'.xi 0 at h2
    rw [← h2, ← L.span_eq]; rfl
  rw [← window_sum_eq_groupC P hM q, ← window_sum_eq_groupC P' hM' q, ← map_sub,
    ← Finset.sum_sub_distrib]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold landingArray
  rw [hP, hP']
  split_ifs <;> simp

/-- **`K_1 = 0`.** -/
theorem landingK_one (L : LandingData) (s : ℕ) : landingK L s 1 = 0 := by
  rw [landingK_eq_zero_iff]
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
  have := window_landingArray' L s hP hP' (1 - (1 : ℕ))
  rw [show (1 : ℤ) - ((1 : ℕ) : ℤ) = 0 by norm_num] at this ⊢
  rw [this]
  have hz := deckC_zero_eq hsP hspan
  rw [sub_eq_zero]
  have e1 := landingEv_groupC L s P 0
  have e2 := landingEv_groupC L s P' 0
  rw [e1, e2, hz]

/-- **`LandingAllKZero` is the vanishing of every `K_a`, `a ≥ 2`**, and `K_1 = 0` always. -/
theorem landingAllKZero_iff (L : LandingData) (s : ℕ) :
    LandingAllKZero L s ↔ ∀ a : ℕ, 1 ≤ a → landingK L s a = 0 := by
  constructor
  · intro h a ha
    rcases Nat.lt_or_ge a 2 with h1 | h2
    · obtain rfl : a = 1 := by omega
      exact landingK_one L s
    · rw [landingK_eq_zero_iff]
      exact h _ (by omega)
  · intro h q hq
    have := h (1 - q).toNat (by omega)
    rw [landingK_eq_zero_iff] at this
    rw [show (((1 - q).toNat : ℕ) : ℤ) = 1 - q by omega] at this
    simpa using this

end LineTail

end SkewRibbonRecognition
