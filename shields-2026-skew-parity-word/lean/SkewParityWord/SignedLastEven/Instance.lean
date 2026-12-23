/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.SignedLastEven
import SkewParityWord.Example.Residuals

/-!
# Instances of `prop:signed-last-even`

Non-vacuity of `eq:signed-last-even` and `prop:signed-last-even` in «Cutting at the last even
letter» (`sec:reduction`).

* The two eight-cell diagrams `cellF`, `cellZ` of the example (`N = 7`, `r = 4`): the vacancies are
  `{1, 5}` and `{1, 3}`, the index set at `k = 0` is the two cuts `j = 2, 6` of `cellF` and
  `j = 4, 6` of `cellZ`, with relative signs `-, +`, so `L_0(F) = Q - P` and `L_0(Z) = S - R`
  (`signedLastEven_zero_cellF`, `signedLastEven_zero_cellZ`), and `L_0(F) = L_0(Z)` is the
  displayed `P - Q = R - S` (`signedLastEven_zero_cell_eq`).  `prop:signed-last-even` then gives
  `L_k(F) = L_k(Z)` for every `k ≤ 4` (`signedLastEven_cell_eq_all`).
* The pair `N = 2`, `X = {2}`, `Y = {0}` has one vacancy and, at `k = 1`, the two reverse even
  hops `j = 0, 1`, each of sign `-1` and residual determinant `h₁`: `L_1 = -2 h₁`
  (`signedLastEven_one_exPair2`).

Sorry-free.
-/

namespace SkewParityWord.Example

open Finset

theorem revEven_empty_iff {N r : ℕ} (G : FlagPair N r) (j : ℕ) :
    G.RevEven ∅ j ↔ j ∈ cuts G := by
  unfold cuts
  simp only [mem_filter, mem_range]
  constructor
  · intro h; exact ⟨h.lt, by simpa using h.mem_Y, by simpa using h.mem_X, h.pos⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by simpa using h2, by simpa using h3, h4⟩

/-- **No consumer here:** a non-vacuity witness for the vacancy set of `cellF` in
`prop:signed-last-even`. -/
theorem vac_cellF : cellF.vac = {1, 5} := by decide
/-- **No consumer here:** a non-vacuity witness for the vacancy set of `cellZ` in
`prop:signed-last-even`. -/
theorem vac_cellZ : cellZ.vac = {1, 3} := by decide
theorem relSign_cellF_j2 : cellF.relSign ∅ 2 = -1 := by decide
theorem relSign_cellF_j6 : cellF.relSign ∅ 6 = 1 := by decide
theorem relSign_cellZ_j4 : cellZ.relSign ∅ 4 = -1 := by decide
theorem relSign_cellZ_j6 : cellZ.relSign ∅ 6 = 1 := by decide

theorem revEven_cellF (j : ℕ) : cellF.RevEven ∅ j ↔ j = 2 ∨ j = 6 := by
  rw [revEven_empty_iff, cuts_cellF]; simp

theorem revEven_cellZ (j : ℕ) : cellZ.RevEven ∅ j ↔ j = 4 ∨ j = 6 := by
  rw [revEven_empty_iff, cuts_cellZ]; simp

/-- At `k = 0` the signed sum over the cuts of a pair with two cuts `j₁ ≠ j₂`. -/
theorem signedLastEven_zero {N r : ℕ} (G : FlagPair N r) (j₁ j₂ : ℕ) (h12 : j₁ ≠ j₂)
    (hrev : ∀ j, G.RevEven ∅ j ↔ j = j₁ ∨ j = j₂) (hN : j₁ < N) (hN2 : j₂ < N) :
    G.signedLastEven 0 =
      G.relSign ∅ j₁ • (G.residual ∅ (empty_subset _) j₁ ((hrev j₁).2 (Or.inl rfl))).s +
      G.relSign ∅ j₂ • (G.residual ∅ (empty_subset _) j₂ ((hrev j₂).2 (Or.inr rfl))).s := by
  classical
  unfold FlagPair.signedLastEven
  rw [powersetCard_zero, sum_singleton]
  have : range N = insert j₁ (insert j₂ ((range N).erase j₁ |>.erase j₂)) := by
    ext x; simp only [mem_insert, mem_erase, mem_range]; constructor
    · intro hx; by_cases a : x = j₁
      · exact Or.inl a
      · by_cases b : x = j₂
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr ⟨b, a, hx⟩)
    · rintro (rfl | rfl | ⟨_, _, hx⟩) <;> omega
  rw [this, sum_insert (by simp [h12]), sum_insert (by simp)]
  have c1 : ∅ ⊆ G.vac ∧ G.RevEven ∅ j₁ := ⟨empty_subset _, (hrev j₁).2 (Or.inl rfl)⟩
  have c2 : ∅ ⊆ G.vac ∧ G.RevEven ∅ j₂ := ⟨empty_subset _, (hrev j₂).2 (Or.inr rfl)⟩
  simp only [c1, c2, and_self, ↓reduceDIte]
  rw [sum_eq_zero, add_zero]
  intro x hx
  simp only [mem_erase] at hx
  have hn : ¬ (True ∧ G.RevEven ∅ x) := by
    rintro ⟨_, h⟩
    rcases (hrev x).1 h with e | e
    · exact hx.2.1 e
    · exact hx.1 e
  simp only [hn, ↓reduceDIte]

theorem residual_s_eq {N q q' : ℕ} (R : FlagPair N q) (P : FlagPair N q') (h : q = q')
    (hX : R.X = P.X) (hY : R.Y = P.Y) : R.s = P.s := by
  rw [← R.castRow_s h, FlagPair.ext_row (D := R.castRow h) (D' := P)
    (by rw [R.castRow_X h, hX]) (by rw [R.castRow_Y h, hY])]

theorem res_cellF_j2 (h : cellF.RevEven ∅ 2) : (cellF.residual ∅ (empty_subset _) 2 h).s = resP.s :=
  residual_s_eq _ _ (by decide) (by rw [FlagPair.residual_X]; decide)
    (by rw [FlagPair.residual_Y]; decide)

theorem res_cellF_j6 (h : cellF.RevEven ∅ 6) : (cellF.residual ∅ (empty_subset _) 6 h).s = resQ.s :=
  residual_s_eq _ _ (by decide) (by rw [FlagPair.residual_X]; decide)
    (by rw [FlagPair.residual_Y]; decide)

theorem res_cellZ_j4 (h : cellZ.RevEven ∅ 4) : (cellZ.residual ∅ (empty_subset _) 4 h).s = resR.s :=
  residual_s_eq _ _ (by decide) (by rw [FlagPair.residual_X]; decide)
    (by rw [FlagPair.residual_Y]; decide)

theorem res_cellZ_j6 (h : cellZ.RevEven ∅ 6) : (cellZ.residual ∅ (empty_subset _) 6 h).s = resS.s :=
  residual_s_eq _ _ (by decide) (by rw [FlagPair.residual_X]; decide)
    (by rw [FlagPair.residual_Y]; decide)

/-- `L_0` of the first eight-cell diagram: the two cuts `j = 2, 6` with signs `-, +`. -/
theorem signedLastEven_zero_cellF : cellF.signedLastEven 0 = resQ.s - resP.s := by
  rw [signedLastEven_zero cellF 2 6 (by decide) revEven_cellF (by decide) (by decide),
    relSign_cellF_j2, relSign_cellF_j6, res_cellF_j2, res_cellF_j6]
  simp; ring

/-- `L_0` of the second eight-cell diagram: the two cuts `j = 4, 6` with signs `-, +`. -/
theorem signedLastEven_zero_cellZ : cellZ.signedLastEven 0 = resS.s - resR.s := by
  rw [signedLastEven_zero cellZ 4 6 (by decide) revEven_cellZ (by decide) (by decide),
    relSign_cellZ_j4, relSign_cellZ_j6, res_cellZ_j4, res_cellZ_j6]
  simp; ring

/-- The `k = 0` signed sums of `cellF` and `cellZ` agree, as displayed.

**No consumer here:** a non-vacuity witness for `prop:signed-last-even` at `k = 0`. -/
theorem signedLastEven_zero_cell_eq : cellF.signedLastEven 0 = cellZ.signedLastEven 0 := by
  rw [signedLastEven_zero_cellF, signedLastEven_zero_cellZ]
  have := resP_sub_resQ
  linear_combination -this

/-- `prop:signed-last-even` at the eight-cell pair: `L_k` agree for every `k ≤ 4`.

**No consumer here:** a non-vacuity witness for `prop:signed-last-even`. -/
theorem signedLastEven_cell_eq_all (k : ℕ) (hk : k ≤ 7 + 1 - 4) :
    cellF.signedLastEven k = cellZ.signedLastEven k :=
  (signed_last_even cellF cellZ (by rw [area_cellF]; decide) (by rw [area_cellZ]; decide)).1
    cellF_s_eq_cellZ_s k hk

end SkewParityWord.Example

namespace SkewParityWord

open Finset

theorem exPair2_revEven_one : exPair2.RevEven {1} 1 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem FlagPair.s_single {N : ℕ} (D : FlagPair N 1) {a b : ℕ} (hX : D.X = {a}) (hY : D.Y = {b}) :
    D.s = hh ((a : ℤ) - b) := by
  have hx : D.x 0 = a := by
    have := Finset.orderEmbOfFin_unique (s := D.X) D.hX (f := fun _ : Fin 1 ↦ a)
      (fun _ ↦ by rw [hX]; simp) (fun i j h ↦ absurd h (by omega))
    exact (congrFun this 0).symm
  have hy : D.y 0 = b := by
    have := Finset.orderEmbOfFin_unique (s := D.Y) D.hY (f := fun _ : Fin 1 ↦ b)
      (fun _ ↦ by rw [hY]; simp) (fun i j h ↦ absurd h (by omega))
    exact (congrFun this 0).symm
  have : D.s = (Matrix.of fun i j : Fin 1 ↦ hh ((D.x i : ℤ) - D.y j)).det := rfl
  rw [this, Matrix.det_unique]
  simp [hx, hy]

theorem FlagPair.s_single' {N q : ℕ} (D : FlagPair N q) (h : q = 1) {a b : ℕ} (hX : D.X = {a})
    (hY : D.Y = {b}) : D.s = hh ((a : ℤ) - b) := by
  rw [← D.castRow_s h]
  exact FlagPair.s_single _ (by rw [D.castRow_X, hX]) (by rw [D.castRow_Y, hY])

/-- **No consumer here:** a non-vacuity witness for the vacancy set of `exPair2` in
`prop:signed-last-even`. -/
theorem exPair2_vac : exPair2.vac = {1} := by decide

theorem exPair2_revEven_iff (j : ℕ) : exPair2.RevEven {1} j ↔ j = 0 ∨ j = 1 := by
  constructor
  · intro h
    have := h.lt
    have hp := h.pos
    interval_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨by decide, by decide, by decide, by decide⟩
    · exact exPair2_revEven_one

theorem exPair2_relSign0 : exPair2.relSign {1} 0 = -1 := by decide
theorem exPair2_relSign1 : exPair2.relSign {1} 1 = -1 := by decide

theorem exPair2_res0_s (h : exPair2.RevEven {1} 0) :
    (exPair2.residual {1} (by decide) 0 h).s = hh 1 := by
  have := FlagPair.s_single' (exPair2.residual {1} (by decide) 0 h) (by decide) (a := 2) (b := 1)
    (by rw [FlagPair.residual_X]; decide) (by rw [FlagPair.residual_Y]; decide)
  simpa using this

theorem exPair2_res1_s (h : exPair2.RevEven {1} 1) :
    (exPair2.residual {1} (by decide) 1 h).s = hh 1 := by
  have := FlagPair.s_single' (exPair2.residual {1} (by decide) 1 h) (by decide) (a := 1) (b := 0)
    (by rw [FlagPair.residual_X]; decide) (by rw [FlagPair.residual_Y]; decide)
  simpa using this

/-- `L_1` of the pair of `N = 2`, `X = {2}`, `Y = {0}`, with the single vacancy `1` and the two
reverse even hops `j = 0, 1`, each of sign `-1`: `L_1 = -2 h₁`.

**No consumer here:** a non-vacuity witness for `prop:signed-last-even` at `k = 1`. -/
theorem signedLastEven_one_exPair2 : exPair2.signedLastEven 1 = -2 * hh 1 := by
  classical
  unfold FlagPair.signedLastEven
  have hpc : exPair2.vac.powersetCard 1 = {{1}} := by decide
  rw [hpc, sum_singleton]
  simp only [show range 2 = {0, 1} by decide]
  rw [sum_pair (by decide)]
  have c0 : ({1} : Finset ℕ) ⊆ exPair2.vac ∧ exPair2.RevEven {1} 0 :=
    ⟨by decide, (exPair2_revEven_iff 0).2 (Or.inl rfl)⟩
  have c1 : ({1} : Finset ℕ) ⊆ exPair2.vac ∧ exPair2.RevEven {1} 1 :=
    ⟨by decide, exPair2_revEven_one⟩
  simp only [c0, c1, and_self, ↓reduceDIte]
  rw [exPair2_res0_s, exPair2_res1_s, exPair2_relSign0, exPair2_relSign1]
  simp; ring
end SkewParityWord
