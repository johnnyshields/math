/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsGridWitness
import SkewRestorationClock.Strip.WordsCellBlocks
import SkewRestorationClock.Strip.WordsCellDual
import SkewRestorationClock.Strip.WordsGridBase
import SkewRestorationClock.Grid.LocalInverse

/-!
# The algebraic fields of the two-cell witness

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

For the witness of `Strip.WordsGridWitness` (chart-figure mark, outer `(3,3,2)/(1)`) the proper
flags are `Pr = {1,4,7,8,10,13,14,16}`, `Pc = {1,3,4,6,9,10,12,15}` and the eliminated flags
`Qr = {1,4,7,10,13,16}`, `Qc = {1,4,6,10,12,15}`.  Take `f` the minor of the window `[3, 9)`.

* `occ_eq`: the minor of the window `[9, 15)` is that of `[3, 9)` (`bd_toep_shift`, shift `6`).
* `q_ne`, `inner_ne`: the evaluation `φ` with `h₁ = 1`, `h_k = 0` for `k ≥ 2` kills `f` and sends
  the minors of `Q` to the products of the diagonals of lower triangular matrices (`1`), so none
  of them is a multiple of `f`.

`witness_profileOcc` is then an unconditional `ProfileOcc` with two occurrences on the profile of
`ω ∘ A`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  MvPolynomial

/-- The evaluation `h₁ ↦ 1`, `h_k ↦ 0` (`k ≥ 2`). -/
noncomputable def specPhi : Lambda →+* ℚ := MvPolynomial.eval fun k => if (k : ℕ) = 1 then 1 else 0

theorem specPhi_X (j : ℕ+) : specPhi (X j) = if (j : ℕ) = 1 then 1 else 0 := by
  simp [specPhi]

theorem specPhi_hPos (k : ℕ) : specPhi (hPos k) = if k = 0 ∨ k = 1 then 1 else 0 := by
  unfold hPos
  by_cases h : 0 < k
  · rw [dif_pos h]
    refine (specPhi_X (⟨k, h⟩ : ℕ+)).trans ?_
    by_cases h1 : k = 1
    · simp [h1]
    · have h2 : ¬ k = 0 := by omega
      simp [h1, h2]
  · have : k = 0 := by omega
    simp [this, specPhi]

theorem specPhi_hh (z : ℤ) : specPhi (hh z) = if z = 0 ∨ z = 1 then 1 else 0 := by
  unfold hh
  by_cases hz : z < 0
  · rw [if_pos hz, if_neg (by omega)]; simp
  · rw [if_neg hz, specPhi_hPos]
    by_cases h : z = 0 ∨ z = 1
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]

theorem specPhi_toep (a b : ℕ) :
    specPhi (toep a b) = if ((a : ℤ) - b = 0 ∨ (a : ℤ) - b = 1) then 1 else 0 :=
  specPhi_hh _

/-- `φ` of a minor with enumerations `r`, `c`. -/
theorem specPhi_bd_enum {k : ℕ} (r c : Fin k → ℕ) (hr : StrictMono r) (hc : StrictMono c) :
    specPhi (bd toep (Finset.univ.image r) (Finset.univ.image c)) =
      (Matrix.of fun i j : Fin k => specPhi (toep (r i) (c j))).det := by
  rw [map_bd, bd_of_enum _ r c hr hc]

/-- `φ` of a minor whose matrix is lower triangular: the product of the diagonal. -/
theorem specPhi_bd_lower {k : ℕ} (r c : Fin k → ℕ) (hr : StrictMono r) (hc : StrictMono c)
    (hlow : ∀ i j, i < j → r i < c j) :
    specPhi (bd toep (Finset.univ.image r) (Finset.univ.image c)) =
      ∏ i, specPhi (toep (r i) (c i)) := by
  rw [specPhi_bd_enum r c hr hc]
  have : (Matrix.of fun i j : Fin k => specPhi (toep (r i) (c j))).BlockTriangular
      OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    have := hlow i j hij'
    simp only [Matrix.of_apply, specPhi_toep]
    rw [if_neg]
    omega
  rw [Matrix.det_of_lowerTriangular _ this]
  rfl

theorem not_mem_span_of_phi {f x : Lambda} (hf : specPhi f = 0) (hx : specPhi x ≠ 0) :
    x ∉ Ideal.span {f} := by
  intro h
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨g, rfl⟩ := h
  simp [hf] at hx

/-- Strict monotonicity of a vector literal. -/
theorem strictMono_vec {k : ℕ} (v : Fin (k + 1) → ℕ)
    (h : ∀ i : Fin k, v i.castSucc < v i.succ) : StrictMono v :=
  Fin.strictMono_iff_lt_succ.2 h

theorem witness_profCols :
    profCols (cellProfile witnessB).2 = {1, 3, 4, 6, 9, 10, 12, 15} := by
  have hs := witness_span
  ext y
  by_cases hy : y < 17
  · by_cases hy0 : y = 0
    · subst hy0
      constructor
      · intro h; have := Windows.cols_pos _ h; omega
      · intro h; simp at h
    · rw [mem_profCols_iff_word _ (by omega),
        (word_cells_of_translate witness_cells (k := y) (by rw [hs]; omega)).2]
      have key : ∀ y < 17, 1 ≤ y → (wordY witnessB y = 1 ↔
          y ∈ ({1, 3, 4, 6, 9, 10, 12, 15} : Finset ℕ)) := by decide +kernel
      exact key y hy (by omega)
  · constructor
    · intro h; have := Windows.cols_lt_span _ h; omega
    · intro h; simp at h; omega

theorem witness_profRows :
    profRows (cellProfile witnessB).2 = {1, 4, 7, 8, 10, 13, 14, 16} := by
  have hs := witness_span
  ext y
  by_cases hy : y < 17
  · by_cases hy0 : y = 0
    · subst hy0
      constructor
      · intro h; exact absurd h (profRows_zero_notMem _)
      · intro h; simp at h
    · rw [mem_profRows_iff_word _ (by omega) (by omega),
        (word_cells_of_translate witness_cells (k := y) (by rw [hs]; omega)).1]
      have key : ∀ y < 17, 1 ≤ y → (wordX witnessB y = 1 ↔
          y ∈ ({1, 4, 7, 8, 10, 13, 14, 16} : Finset ℕ)) := by decide +kernel
      exact key y hy (by omega)
  · constructor
    · intro h; have := Windows.rows_lt_span _ h; omega
    · intro h; simp at h; omega

theorem witness_Qr : OccFlags.Qr (profRows (cellProfile witnessB).2) 2 witnessE =
    {1, 4, 7, 10, 13, 16} := by
  rw [witness_profRows]; decide

theorem witness_Qc : OccFlags.Qc (profCols (cellProfile witnessB).2) 2 witnessA =
    {1, 4, 6, 10, 12, 15} := by
  rw [witness_profCols]; decide

/-- The prime of the witness: the minor of the window `[3, 9)`. -/
noncomputable def witnessF : Lambda := bd toep ({4, 7, 8} : Finset ℕ) ({3, 4, 6} : Finset ℕ)

theorem witnessF_phi : specPhi witnessF = 0 := by
  have e1 : ({4, 7, 8} : Finset ℕ) = Finset.univ.image ![4, 7, 8] := by decide
  have e2 : ({3, 4, 6} : Finset ℕ) = Finset.univ.image ![3, 4, 6] := by decide
  unfold witnessF
  rw [e1, e2, specPhi_bd_enum _ _ (strictMono_vec _ (by decide)) (strictMono_vec _ (by decide))]
  simp [Matrix.det_fin_three, specPhi_toep]

theorem witness_hocc : ∀ i, i < 2 → ∃ ε : ℤˣ,
    bd toep (window (profRows (cellProfile witnessB).2) (witnessA (i + 1)) (witnessE i + 1))
      (window (profCols (cellProfile witnessB).2) (witnessA (i + 1)) (witnessE i + 1)) =
      ((ε : ℤ) : Lambda) * witnessF := by
  intro i hi
  refine ⟨1, ?_⟩
  rw [witness_profRows, witness_profCols]
  interval_cases i
  · show bd toep (window {1, 4, 7, 8, 10, 13, 14, 16} 3 9) (window {1, 3, 4, 6, 9, 10, 12, 15} 3 9)
      = _
    have h1 : window ({1, 4, 7, 8, 10, 13, 14, 16} : Finset ℕ) 3 9 = {4, 7, 8} := by decide
    have h2 : window ({1, 3, 4, 6, 9, 10, 12, 15} : Finset ℕ) 3 9 = {3, 4, 6} := by decide
    rw [h1, h2]; simp [witnessF]
  · show bd toep (window {1, 4, 7, 8, 10, 13, 14, 16} 9 15)
      (window {1, 3, 4, 6, 9, 10, 12, 15} 9 15) = _
    have h1 : window ({1, 4, 7, 8, 10, 13, 14, 16} : Finset ℕ) 9 15 =
        ({4, 7, 8} : Finset ℕ).image (fun x => x + 6) := by decide
    have h2 : window ({1, 3, 4, 6, 9, 10, 12, 15} : Finset ℕ) 9 15 =
        ({3, 4, 6} : Finset ℕ).image (fun x => x + 6) := by decide
    rw [h1, h2, bd_toep_shift _ _ (by decide)]
    simp [witnessF]

theorem witness_hq : bd toep (OccFlags.Qr (profRows (cellProfile witnessB).2) 2 witnessE)
    (OccFlags.Qc (profCols (cellProfile witnessB).2) 2 witnessA) ∉ Ideal.span {witnessF} := by
  rw [witness_Qr, witness_Qc]
  refine not_mem_span_of_phi witnessF_phi ?_
  have e1 : ({1, 4, 7, 10, 13, 16} : Finset ℕ) = Finset.univ.image ![1, 4, 7, 10, 13, 16] := by
    decide
  have e2 : ({1, 4, 6, 10, 12, 15} : Finset ℕ) = Finset.univ.image ![1, 4, 6, 10, 12, 15] := by
    decide
  rw [e1, e2, specPhi_bd_lower _ _ (strictMono_vec _ (by decide)) (strictMono_vec _ (by decide))
    (by decide)]
  simp [Fin.prod_univ_succ, specPhi_toep]

theorem witness_hin : ∀ i, i ≤ 2 →
    innerMinor toep (OccFlags.Qr (profRows (cellProfile witnessB).2) 2 witnessE)
      (OccFlags.Qc (profCols (cellProfile witnessB).2) 2 witnessA) witnessA witnessE i ∉
      Ideal.span {witnessF} := by
  intro i hi
  rw [witness_Qr, witness_Qc]
  refine not_mem_span_of_phi witnessF_phi ?_
  interval_cases i
  · show specPhi (bd toep (window {1, 4, 7, 10, 13, 16} 0 9) (window {1, 4, 6, 10, 12, 15} 0 9))
      ≠ 0
    have h1 : window ({1, 4, 7, 10, 13, 16} : Finset ℕ) 0 9 = Finset.univ.image ![1, 4, 7] := by
      decide
    have h2 : window ({1, 4, 6, 10, 12, 15} : Finset ℕ) 0 9 = Finset.univ.image ![1, 4, 6] := by
      decide
    rw [h1, h2, specPhi_bd_lower _ _ (strictMono_vec _ (by decide)) (strictMono_vec _ (by decide))
      (by decide)]
    simp [Fin.prod_univ_succ, specPhi_toep]
  · show specPhi (bd toep (window {1, 4, 7, 10, 13, 16} 3 15) (window {1, 4, 6, 10, 12, 15} 3 15))
      ≠ 0
    have h1 : window ({1, 4, 7, 10, 13, 16} : Finset ℕ) 3 15 =
        Finset.univ.image ![4, 7, 10, 13] := by decide
    have h2 : window ({1, 4, 6, 10, 12, 15} : Finset ℕ) 3 15 =
        Finset.univ.image ![4, 6, 10, 12] := by decide
    rw [h1, h2, specPhi_bd_lower _ _ (strictMono_vec _ (by decide)) (strictMono_vec _ (by decide))
      (by decide)]
    simp [Fin.prod_univ_succ, specPhi_toep]
  · show specPhi (bd toep (window {1, 4, 7, 10, 13, 16} 9 18) (window {1, 4, 6, 10, 12, 15} 9 18))
      ≠ 0
    have h1 : window ({1, 4, 7, 10, 13, 16} : Finset ℕ) 9 18 = Finset.univ.image ![10, 13, 16] := by
      decide
    have h2 : window ({1, 4, 6, 10, 12, 15} : Finset ℕ) 9 18 = Finset.univ.image ![10, 12, 15] := by
      decide
    rw [h1, h2, specPhi_bd_lower _ _ (strictMono_vec _ (by decide)) (strictMono_vec _ (by decide))
      (by decide)]
    simp [Fin.prod_univ_succ, specPhi_toep]

/-- **A `ProfileOcc` on the witness.**  The profile of `ω ∘ A` (chart-figure mark, outer
`(3,3,2)/(1)`) carries a `ProfileOcc` of the prime `witnessF` of span `5` with two occurrences. -/
theorem witness_profileOcc : ∃ O : ProfileOcc (cellProfile witnessB).2 witnessF 5, O.r = 2 :=
  witness_profileOcc_of_alg witness_hocc witness_hq witness_hin

theorem witness_outer_heights : heightB witnessOuter 0 = 1 ∧ heightB witnessOuter 2 = 1 ∧
    heightB witnessOuter 4 = 1 := by decide +kernel

/-- **The two cells of the witness have the same projection block.**  The blocks of size
`p + w + 1 = 6` of the projection of the board of `ω ∘ A` at the cells `[3, 8]` and `[9, 14]`
coincide (`cellBlock_translate_compose`, `c = 1`, `c' = 3`). -/
theorem witness_cellBlock :
    Operators.blk (projOp (Prof.span (cellProfile witnessB).2) (bdL witnessB) jtSeries)
        (1 * 3) (1 * 3) (3 + 2 + 1) =
      Operators.blk (projOp (Prof.span (cellProfile witnessB).2) (bdL witnessB) jtSeries)
        (3 * 3) (3 * 3) (3 + 2 + 1) := by
  have hω := witness_legal
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s1, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t1, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨h0, h2, h4⟩ := witness_outer_heights
  have hp : chartFigureInner.period = ((3 : ℕ) : ℤ) := witness_period
  have hw := witness_width
  have hports := witness_facts.2.2.2.2
  have := cellBlock_translate_compose (ω := chartFigureInner) (p := 3) hω hp (by norm_num) hph
    witness_connected witness_facts.1 (c := 1) (c' := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h0 h2 h2 h4 hports.1 hports.2.1 hports.2.2.1 hports.2.2.2
  rw [hw] at this
  exact this

/-- **Star duality of the first cell of the witness**: the turned block at the mirror cell
`[9, 14]` is the adjoint of the block at the cell `[3, 8]`. -/
theorem witness_cellDual :
    Operators.blk (projOp (Prof.span (cellProfile witnessB).2) (antiT (bdL witnessB)) jtSeries)
        (3 * 3) (3 * 3) (3 + 2 + 1) =
      adj (gram (3 + 2) (jtSeries * gammaPair witnessB))
        (Operators.blk (projOp (Prof.span (cellProfile witnessB).2) (bdL witnessB) jtSeries)
          (1 * 3) (1 * 3) (3 + 2 + 1)) := by
  have hω := witness_legal
  obtain ⟨h0, h2, h4⟩ := witness_outer_heights
  have hp : chartFigureInner.period = ((3 : ℕ) : ℤ) := witness_period
  have hw := witness_width
  have := cellBlock_turn_adj (ω := chartFigureInner) (p := 3) hω hp (by norm_num)
    witness_connected witness_facts.1 (c := 1) (k := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h0 h2
  rw [hw] at this
  exact this

/-- **`HeadClear` and `PrivateClear` hold on the witness** (`p = 3`, `w = 2`, `M = 5`): the heights
at the head phases `r < 2` of the blocks `1 ≤ j < 5` are at least `2`; there is no private phase
`w < r < p - 1`. -/
theorem witness_clear :
    HeadClear witnessB 3 2 5 ∧ PrivateClear witnessB 3 2 5 := by
  refine ⟨?_, privateClear_of_le (by norm_num)⟩
  have key : ∀ j < 5, 1 ≤ j → ∀ r < 2, 2 ≤ heightB witnessB (j * 3 + r) := by decide +kernel
  exact fun j hj1 hj r hr => key j hj hj1 r hr

end SkewRestorationClock.Strip
