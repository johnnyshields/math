/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ExpPositivity.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.RowCount
import SkewRestorationClock.Domino.SkewCount

/-!
# Positivity of the Jacobi--Trudi determinants at `h_n = 1/n!`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "A skew minor of weight `m` specializes to its number of standard
tableaux divided by `m!`".

For a skew shape `λ/μ` with `m` cells, `jacobiTrudiDet (1/k!) λ μ rows ≥ 1/m! > 0`: the
determinant with the entries `h_k(1^b) / b^k` is `N(b) / b^m` (`jtDet_scaled`), where `N(b)` is the
number of tableaux with entries below `b` (`jacobiTrudiDet_eq_skewSchur`), `N(b) ≥ C(b, m)`
(`choose_le_card_skew`), and the entries converge to `1/k!` (`tendsto_completeHom_scaled`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Shields Finset Filter Topology

theorem card_cells_eq_sum (lam : YoungDiagram) (m : ℕ) (hrow : ∀ i, m ≤ i → lam.rowLen i = 0) :
    lam.cells.card = ∑ i ∈ range m, lam.rowLen i := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range m)]
  · refine sum_congr rfl fun i _ => ?_
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row]
  · intro c hc
    obtain ⟨i, j⟩ := c
    refine Finset.mem_coe.mpr (mem_range.mpr ?_)
    by_contra h
    have := hrow i (not_lt.mp h)
    have hmem : (i, j) ∈ lam := hc
    have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    omega

/-- Scaling the entries `d_k` of a Jacobi--Trudi determinant by `b^{-k}` scales the determinant by
`b^{|μ| - |λ|}`. -/
theorem jtDet_scaled (c : ℕ → ℝ) {b : ℝ} (hb : 0 < b) (lam mu : YoungDiagram) (m : ℕ) :
    jacobiTrudiDet (fun k => c k / b ^ k) lam mu m =
      jacobiTrudiDet c lam mu m *
        (b ^ (∑ v ∈ range m, mu.rowLen v) / b ^ (∑ u ∈ range m, lam.rowLen u)) := by
  unfold jacobiTrudiDet
  have hb0 : b ≠ 0 := hb.ne'
  have hent : (Matrix.of fun u v : Fin m => jtCoeff (fun k => c k / b ^ k)
      (lam.rowLen u + v) (mu.rowLen v + u)) =
      Matrix.of fun u v : Fin m => (b ^ (u : ℕ) / b ^ lam.rowLen u) *
        ((b ^ mu.rowLen v / b ^ (v : ℕ)) * (jtCoeff c (lam.rowLen u + v) (mu.rowLen v + u))) := by
    ext u v
    simp only [Matrix.of_apply, jtCoeff]
    split_ifs with h
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
      have : lam.rowLen u + v = mu.rowLen v + u + e := he
      rw [show lam.rowLen u + v - (mu.rowLen v + u) = e by omega]
      have h2 : b ^ (lam.rowLen u + (v : ℕ)) = b ^ (mu.rowLen v + (u : ℕ)) * b ^ e := by
        rw [this, pow_add]
      rw [pow_add, pow_add] at h2
      field_simp
      linear_combination c e * h2
    · simp
  rw [hent]
  have key : (Matrix.of fun u v : Fin m => (b ^ (u : ℕ) / b ^ lam.rowLen u) *
        ((b ^ mu.rowLen v / b ^ (v : ℕ)) * (jtCoeff c (lam.rowLen u + v) (mu.rowLen v + u)))).det =
      (∏ u : Fin m, b ^ (u : ℕ) / b ^ lam.rowLen u) *
        ((∏ v : Fin m, b ^ mu.rowLen v / b ^ (v : ℕ)) *
          (Matrix.of fun u v : Fin m => jtCoeff c (lam.rowLen u + v) (mu.rowLen v + u)).det) := by
    have h1 := Matrix.det_mul_row (fun v : Fin m => b ^ mu.rowLen v / b ^ (v : ℕ))
      (Matrix.of fun u v : Fin m => jtCoeff c (lam.rowLen u + v) (mu.rowLen v + u))
    have h2 := Matrix.det_mul_column (fun u : Fin m => b ^ (u : ℕ) / b ^ lam.rowLen u)
      (Matrix.of fun u v : Fin m => (b ^ mu.rowLen v / b ^ (v : ℕ)) *
        jtCoeff c (lam.rowLen u + v) (mu.rowLen v + u))
    simp only [Matrix.of_apply] at h1 h2
    rw [h2, h1]
  rw [key]
  have e1 : ∏ u : Fin m, b ^ (u : ℕ) / b ^ lam.rowLen u =
      b ^ (∑ i ∈ range m, i) / b ^ (∑ u ∈ range m, lam.rowLen u) := by
    rw [prod_div_distrib, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, Fin.prod_univ_eq_prod_range
      (fun i => b ^ i), Fin.prod_univ_eq_prod_range (fun u => b ^ lam.rowLen u)]
  have e2 : ∏ v : Fin m, b ^ mu.rowLen v / b ^ (v : ℕ) =
      b ^ (∑ v ∈ range m, mu.rowLen v) / b ^ (∑ i ∈ range m, i) := by
    rw [prod_div_distrib, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, Fin.prod_univ_eq_prod_range
      (fun u => b ^ mu.rowLen u), Fin.prod_univ_eq_prod_range (fun i => b ^ i)]
  rw [e1, e2]
  have : (0 : ℝ) < b ^ (∑ i ∈ range m, i) := by positivity
  field_simp

theorem card_skewCells_eq (lam mu : YoungDiagram) (hmu : mu ≤ lam) (m : ℕ)
    (hrow : ∀ i, m ≤ i → lam.rowLen i = 0) :
    ∑ u ∈ range m, lam.rowLen u = ∑ v ∈ range m, mu.rowLen v + (skewCells lam mu).card := by
  have hrowmu : ∀ i, m ≤ i → mu.rowLen i = 0 := by
    intro i hi
    by_contra h
    have h0 : (i, 0) ∈ mu := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
    have := YoungDiagram.mem_iff_lt_rowLen.mp (hmu h0)
    have := hrow i hi
    omega
  rw [← card_cells_eq_sum lam m hrow, ← card_cells_eq_sum mu m hrowmu, skewCells,
    card_sdiff_of_subset (fun c hc => hmu hc)]
  have : mu.cells.card ≤ lam.cells.card := card_le_card fun c hc => hmu hc
  omega

/-- **Positivity at `h_n = 1/n!`.**  For a skew shape with `M` cells inside `m` rows, the
Jacobi--Trudi determinant with the entries `1/k!` is at least `1/M!`. -/
theorem jtDet_exp_ge (lam mu : YoungDiagram) (hmu : mu ≤ lam) (m : ℕ)
    (hrow : ∀ i, m ≤ i → lam.rowLen i = 0) :
    1 / (((skewCells lam mu).card).factorial : ℝ) ≤
      jacobiTrudiDet (fun k => ((k.factorial : ℕ) : ℝ)⁻¹) lam mu m := by
  set M := (skewCells lam mu).card with hM
  have hsum := card_skewCells_eq lam mu hmu m hrow
  rw [← hM] at hsum
  -- the scaled determinants
  let db : ℕ → ℕ → ℝ := fun b k => completeHom b k (fun _ => (1 : ℝ)) / (b : ℝ) ^ k
  have hval : ∀ b : ℕ, 0 < b → jacobiTrudiDet (db b) lam mu m =
      (Fintype.card (BoundedSkewSSYT lam mu b) : ℝ) / (b : ℝ) ^ M := by
    intro b hb
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    rw [jtDet_scaled (fun k => completeHom b k (fun _ => (1 : ℝ))) hbR]
    rw [jacobiTrudiDet_eq_skewSchur (fun _ => (1 : ℝ)) lam mu hmu hrow]
    have : skewSchur lam mu b (fun _ => (1 : ℝ)) = Fintype.card (BoundedSkewSSYT lam mu b) := by
      simp [skewSchur]
    rw [this]
    have e : (b : ℝ) ^ (∑ v ∈ range m, mu.rowLen v) / (b : ℝ) ^ (∑ u ∈ range m, lam.rowLen u) =
        1 / (b : ℝ) ^ M := by
      rw [hsum, pow_add]
      field_simp
    rw [e]; ring
  have hlow : ∀ᶠ b : ℕ in atTop, ((Nat.choose b M : ℕ) : ℝ) / (b : ℝ) ^ M ≤
      jacobiTrudiDet (db b) lam mu m := by
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [hval b hb]
    have hbp : (0 : ℝ) < (b : ℝ) ^ M := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast choose_le_card_skew lam mu b) hbp.le
  have hlim1 : Tendsto (fun b : ℕ => ((Nat.choose b M : ℕ) : ℝ) / (b : ℝ) ^ M) atTop
      (𝓝 (1 / (M.factorial : ℝ))) := by simpa using tendsto_choose_div M 0
  have hlim2 : Tendsto (fun b : ℕ => jacobiTrudiDet (db b) lam mu m) atTop
      (𝓝 (jacobiTrudiDet (fun k => ((k.factorial : ℕ) : ℝ)⁻¹) lam mu m)) := by
    unfold jacobiTrudiDet
    refine ((continuous_id.matrix_det).tendsto _).comp ?_
    refine tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr fun v => ?_
    simp only [Matrix.of_apply, jtCoeff]
    split_ifs with h
    · simpa [db] using tendsto_completeHom_scaled (lam.rowLen u + v - (mu.rowLen v + u))
    · exact tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlim1 hlim2 hlow

theorem jtDet_exp_pos (lam mu : YoungDiagram) (hmu : mu ≤ lam) (m : ℕ)
    (hrow : ∀ i, m ≤ i → lam.rowLen i = 0) :
    0 < jacobiTrudiDet (fun k => ((k.factorial : ℕ) : ℝ)⁻¹) lam mu m :=
  lt_of_lt_of_le (by positivity) (jtDet_exp_ge lam mu hmu m hrow)

/-- **The Toeplitz minors of `exp` of the form of a skew shape are positive.**  The minor of the
Toeplitz matrix of `1/k!` shifted by `k`, with rows `I ⊆ [0, n)` containing `[0, k)` and the
complementary columns `tailSet n k I`, is positive. -/
theorem toeplitzMinor_exp_pos {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n) (hnL : n ≤ Lk)
    {I : Finset ℕ} (hIn : I ⊆ range n) (hkI : ∀ x, x < k → x ∈ I) :
    0 < toeplitzMinor (fun j => ((j.factorial : ℕ) : ℝ)⁻¹) k I.card I (tailSet n k I) := by
  rw [toeplitzMinor_eq_jacobiTrudiDet hL hkn hnL hIn hkI]
  exact jtDet_exp_pos _ _ (betaDiagram_tailSet_le hL hkn hIn hkI) _
    fun _ hi => rowLen_betaDiagram_of_card_le hi

end SkewRestorationClock.Domino
