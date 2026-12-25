/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/LastCut/Core.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.LastCut.Components

/-!
# The first differing coefficient at a common first column

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The first differing coframe coefficient»
(`sec:fixed-caps`, `sc:last-cut-difference`, and the valuation comparison in the proof of
`sc:last-common-cut`).

Two increasing proper arrays share their first `v` rows and columns, with every shared row left of
the common first column `b` of the next block.  The two next blocks are distinct strict
components.  The coefficients of the two solutions agree below `v`, and the coefficient at the
first column of the blocks differs: it is the sum `-∑ G_{y_i} R_{b-y_i}` of
`sc:last-cut-difference`, whose summand at the last shared column has strictly the lowest
squared-index valuation by `sc:shifted-cap-separation`.

Sorry-free.
-/

namespace SkewCoframeRigidity.LastCut

open SkewCofactorIndependence SkewCoframeRigidity.RowCap Matrix

/-- A finite sum of fractions whose valuations all exceed a finite bound exceeds it. -/
lemma lt_fracVal_sum {ι : Type*} (s : Finset ι) (f : ι → K) (a : WithTop ℝ) (ha : a < ⊤)
    (h : ∀ i ∈ s, a < fracVal (f i)) : a < fracVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact lt_of_lt_of_le (lt_min h1 h2) (fracVal_add_ge _ _)

/-- A uniquely lowest summand makes a finite sum nonzero. -/
lemma sum_ne_zero_of_lowest {ι : Type*} (s : Finset ι) (f : ι → K) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (hne : f i₀ ≠ 0) (hlow : ∀ i ∈ s, i ≠ i₀ → fracVal (f i₀) < fracVal (f i)) :
    ∑ i ∈ s, f i ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  have hlt : fracVal (f i₀) < fracVal (∑ i ∈ s.erase i₀, f i) := by
    apply lt_fracVal_sum _ _ _ (by
      rw [lt_top_iff_ne_top]
      intro hz
      exact hne (fracVal_eq_top_iff.mp hz))
    intro i hi
    exact hlow i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  intro hz
  have := (frac_leading_add_of_lt hlt).1
  rw [hz, fracVal_zero] at this
  exact (fracVal_eq_top_iff.not.mpr hne) this.symm


/-- Truncation of a proper array to its first `v` indices. -/
def Arr.take {p : ℕ} (A : Arr p) (v : ℕ) (hv : v ≤ p) : Arr v :=
  { A.toBlk.take v hv with y_pos := fun j hj => A.y_pos j (by omega) }

/-- A strictly decreasing step chain is strictly below its start. -/
lemma chain_lt (w : ℕ → ℝ) (v : ℕ) (h : ∀ i, i < v → w (i + 1) < w i) :
    ∀ i, i < v → w v < w i := by
  have : ∀ d i, i + d + 1 = v → w v < w i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have := h i (by omega)
      rwa [show v = i + 1 by omega]
    | succ d ih =>
      intro i hi
      exact (ih (i + 1) (by omega)).trans (h i (by omega))
  intro i hi
  exact this (v - i - 1) i (by omega)

/-- The data of a fork without distinctness: two proper arrays sharing their first `v` rows and
columns, every shared row left of the common first column `b` of the next strict components
`E, E'`. -/
structure ForkBase {p p' : ℕ} (A : Arr p) (B : Arr p') (v : ℕ) (b : ℤ) (E E' : Component) :
    Prop where
  size_le : v + (E.size + 1) ≤ p
  size_le' : v + (E'.size + 1) ≤ p'
  agree_x : ∀ i, i < v → A.x i = B.x i
  agree_y : ∀ i, i < v → A.y i = B.y i
  rows_lt : ∀ i, i < v → A.x i < b
  cut : A.toBlk.Cut (v + (E.size + 1))
  cut' : B.toBlk.Cut (v + (E'.size + 1))
  block_x : ∀ l, l < E.size + 1 → A.x (v + l) = b + E.blk.x l
  block_y : ∀ l, l < E.size + 1 → A.y (v + l) = b + E.blk.y l
  block_x' : ∀ l, l < E'.size + 1 → B.x (v + l) = b + E'.blk.x l
  block_y' : ∀ l, l < E'.size + 1 → B.y (v + l) = b + E'.blk.y l

/-- A fork: the two strict components are distinct. -/
structure Fork {p p' : ℕ} (A : Arr p) (B : Arr p') (v : ℕ) (b : ℤ) (E E' : Component) :
    Prop extends ForkBase A B v b E E' where
  ne : ¬ E.Same E'


namespace ForkBase

variable {p p' : ℕ} {A : Arr p} {B : Arr p'} {v : ℕ} {b : ℤ} {E E' : Component}

lemma y_first (F : ForkBase A B v b E E') : A.y v = b ∧ B.y v = b := by
  have h1 := F.block_y 0 (Nat.succ_pos _)
  have h2 := F.block_y' 0 (Nat.succ_pos _)
  rw [E.blk_y_zero, add_zero] at h1
  rw [E'.blk_y_zero, add_zero] at h2
  exact ⟨by simpa using h1, by simpa using h2⟩

lemma v_le (F : ForkBase A B v b E E') : v ≤ p ∧ v ≤ p' :=
  ⟨by have := F.size_le; omega, by have := F.size_le'; omega⟩

lemma cut_v (F : ForkBase A B v b E E') : A.toBlk.Cut v ∧ B.toBlk.Cut v := by
  obtain ⟨hA, hB⟩ := F.y_first
  constructor
  · intro i j hi hj hjp
    have h1 := F.rows_lt i hi
    have h2 : A.y v ≤ A.y j := by
      rcases eq_or_lt_of_le hj with h | h
      · rw [h]
      · exact (A.y_lt v j h hjp).le
    omega
  · intro i j hi hj hjp
    have h1 := F.rows_lt i hi
    have h2 : B.y v ≤ B.y j := by
      rcases eq_or_lt_of_le hj with h | h
      · rw [h]
      · exact (B.y_lt v j h hjp).le
    have h3 := F.agree_x i hi
    omega

/-- The coefficients of two solutions agree below the cut `v`. -/
lemma coeff_prefix (F : ForkBase A B v b E E') {g g' : ℕ → K} (hA : A.toBlk.Solves g)
    (hB : B.toBlk.Solves g') : ∀ i, i < v → g i = g' i := by
  obtain ⟨vp, vq⟩ := F.v_le
  obtain ⟨cA, cB⟩ := F.cut_v
  exact fun i hi => Blk.prefix_eq vp vq cA cB F.agree_x F.agree_y hA hB hi

/-- The difference of the first block coefficients at a fork (`sc:last-cut-difference`):
`g_v - g'_v = -∑_{i=0}^{v} G_{y_i} (R_{b - y_i}(E) - R_{b - y_i}(E'))`, with `G_{y_0} = 1` and
`G_{y_{i+1}} = g_i`; the shifts `b - y_i` use the common prefix columns `y_0 = 0, y_1, …, y_v`. -/
lemma coeff_sub (F : ForkBase A B v b E E') {g g' : ℕ → K} (hA : A.toBlk.Solves g)
    (hB : B.toBlk.Solves g') :
    g v - g' v = -∑ i ∈ Finset.range (v + 1), Blk.gpred g i *
      (E.ratio (b - ypred A.y i) - E'.ratio (b - ypred A.y i)) := by
  have hpre := F.coeff_prefix hA hB
  have eA := hA.block_first F.size_le F.cut E.blk b F.block_x F.block_y
  have eB := hB.block_first F.size_le' F.cut' E'.blk b F.block_x' F.block_y'
  have hy : ∀ i, i ≤ v → ypred B.y i = ypred A.y i := by
    intro i hi
    unfold ypred
    split_ifs with h
    · rfl
    · exact (F.agree_y (i - 1) (by omega)).symm
  have hG : ∀ i, i ≤ v → Blk.gpred g' i = Blk.gpred g i := by
    intro i hi
    unfold Blk.gpred
    split_ifs with h
    · rfl
    · exact (hpre (i - 1) (by omega)).symm
  rw [eA, eB, neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ v := by simpa [Nat.lt_succ_iff] using hi
  simp only [E.ratio_eq_cap, E'.ratio_eq_cap, hG i hi', hy i hi']
  ring


end ForkBase

namespace Fork

variable {p p' : ℕ} {A : Arr p} {B : Arr p'} {v : ℕ} {b : ℤ} {E E' : Component}

/-- At a fork the coefficients agree below `v` and differ at `v`
(`sc:last-cut-difference` with the valuation comparison of `sc:last-common-cut`). -/
theorem coeff {g g' : ℕ → K} (F : Fork A B v b E E') (hA : A.toBlk.Solves g)
    (hB : B.toBlk.Solves g') : (∀ i, i < v → g i = g' i) ∧ g v ≠ g' v := by
  classical
  obtain ⟨hAy, hBy⟩ := F.y_first
  obtain ⟨vp, vq⟩ := F.v_le
  obtain ⟨cA, cB⟩ := F.cut_v
  have hpre := F.coeff_prefix hA hB
  refine ⟨hpre, ?_⟩
  have hvp : v < p := by have := F.size_le; omega
  obtain ⟨Kc, hsep⟩ := Component.shifted_cap_separation E E' F.ne
  set α : ℝ := ((min E.firstRow E'.firstRow : ℤ) : ℝ) with hαdef
  have hα : 0 ≤ α := by
    rw [hαdef]
    exact_mod_cast le_min E.firstRow_nonneg E'.firstRow_nonneg
  let s : ℕ → ℤ := fun i => b - ypred A.y i
  have hs_pos : ∀ i, i ≤ v → 0 < s i := by
    intro i hi
    simp only [s, ypred]
    split_ifs with h
    · have := A.y_pos v (by omega)
      omega
    · have := A.y_lt (i - 1) v (by omega) (by omega)
      omega
  let f : ℕ → K := fun i => Blk.gpred g i * (E.ratio (s i) - E'.ratio (s i))
  have hdiff : g v - g' v = -∑ i ∈ Finset.range (v + 1), f i := by
    rw [F.coeff_sub hA hB]
  intro hz
  have hz' : ∑ i ∈ Finset.range (v + 1), f i = 0 := by
    have := hdiff
    rw [sub_eq_zero.mpr hz, eq_comm, neg_eq_zero] at this
    exact this
  let ν : ℕ → ℝ := fun i => ∑ k ∈ Finset.range i,
    ((((A.x k : ℤ) : ℝ) - (ypred A.y k : ℤ)) ^ 2 - (((A.x k : ℤ) : ℝ) - (A.y k : ℤ)) ^ 2)
  have hvals : ∀ i, i ≤ v → fracVal (Blk.gpred g i) = ((ν i : ℝ) : WithTop ℝ) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have h1 : Blk.gpred g 0 = hh 0 := by simp [Blk.gpred]
      rw [h1]
      have := fracVal_complete (le_refl (0 : ℤ))
      simpa [hh, ν] using this
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h1 : Blk.gpred g (j + 1) = g j := by simp [Blk.gpred]
      rw [h1]
      have hAt : (A.take v vp).toBlk.Solves g := hA.take vp cA
      exact Arr.Solves.fracVal_coeff (A := A.take v vp) hAt ⟨j, by omega⟩
  let w : ℕ → ℝ := fun i => ν i + (((s i : ℤ) : ℝ) ^ 2 + 2 * α * ((s i : ℤ) : ℝ) + Kc)
  have hfv : ∀ i, i ≤ v → fracVal (f i) = ((w i : ℝ) : WithTop ℝ) := by
    intro i hi
    simp only [f]
    rw [fracVal_mul, hvals i hi, hsep (s i) (hs_pos i hi), ← WithTop.coe_add]
  have hstep : ∀ i, i < v → w (i + 1) < w i := by
    intro i hi
    have hZ : ypred A.y i < A.y i := by
      unfold ypred
      split_ifs with h
      · exact A.y_pos i (by omega)
      · exact A.y_lt (i - 1) i (by omega) (by omega)
    have hx := F.rows_lt i hi
    have hZ' : (ypred A.y i : ℝ) < (A.y i : ℝ) := by exact_mod_cast hZ
    have hx' : (A.x i : ℝ) < (b : ℝ) := by exact_mod_cast hx
    have hpr : ypred A.y (i + 1) = A.y i := by simp [ypred]
    have e : w (i + 1) - w i =
        2 * ((A.y i : ℝ) - (ypred A.y i : ℝ)) * ((A.x i : ℝ) - (b : ℝ) - α) := by
      simp only [w, ν, s, Finset.sum_range_succ, hpr]
      push_cast
      ring
    have : 2 * ((A.y i : ℝ) - (ypred A.y i : ℝ)) * ((A.x i : ℝ) - (b : ℝ) - α) < 0 := by
      apply mul_neg_of_pos_of_neg
      · linarith
      · linarith
    linarith
  have hchain := chain_lt w v hstep
  have hne : f v ≠ 0 := by
    intro h0
    have := hfv v le_rfl
    rw [h0, fracVal_zero] at this
    exact WithTop.top_ne_coe this
  refine sum_ne_zero_of_lowest (Finset.range (v + 1)) f v (by simp) hne ?_ hz'
  intro i hi hne'
  have hi' : i < v := by
    have := Finset.mem_range.mp hi
    omega
  rw [hfv v le_rfl, hfv i hi'.le, WithTop.coe_lt_coe]
  exact hchain i hi'

end Fork

end SkewCoframeRigidity.LastCut
